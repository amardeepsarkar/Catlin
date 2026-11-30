import Catlin.Standard.Holomorphic.W4FormalInverse
import Catlin.C84.W1a.MainTheorem

/-!
# Catlin.Cited.W4FormalInverse

Foundational result `found:W4-formal-inverse` (Chapter W4 Foundations): the multivariate formal
inverse function theorem on `ℂ⟦w₁, …, wₙ⟧ⁿ` and associativity of composition of formal power
series without constant term.

Proved completely without `sorry` or custom axioms via
`Catlin.Standard.Holomorphic.W4FormalInverse`.

## Main declarations

* `Catlin.Cited.w4FormalInverse`: canonical `[found:W4-formal-inverse]` theorem (existence and
  uniqueness of the two-sided formal inverse `Φhat` with zero constant term, formula for its
  linear part as the matrix inverse, and associativity of formal composition without constant term).
* `w4FormalInverse_existsUnique`, `w4FormalInverse_of_det_ne_zero`,
  `w4FormalInverse_unique_right`, `w4FormalInverse_unique_left`: convenience projections and
  determinant / one-sided uniqueness variants.
* `w4FormalInverse_isFormalBiholomorphism`, `w4FormalInverse_isFormalBiholomorphism_of_det_ne_zero`,
  `w4FormalInverse_formalComp_assoc`, `formalConjSeries_subst`, `formalPairSubst_formalComp`,
  `formalPullback_formalComp`, `formalHolMapLimit`, `truncTotal_formalHolMapLimit_eq`,
  `constantCoeff_formalHolMapLimit`, `formalLinearPart_formalHolMapLimit_eq`,
  `formalBicoeff_subst_formalPairSubst_congr_of_truncTotal_eq`: direct adapters for
  `Catlin.C84.FormalHolMap`, `IsFormalBiholomorphism`, and `formalPullback` in `c84:aux:W4-main-3`.
-/

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84 Catlin.Standard.Holomorphic

namespace Catlin.Cited

/-- [found:W4-formal-inverse] Formal inverse function theorem on `ℂ⟦w₁, …, wₙ⟧ⁿ`.
Let `Ψhat ∈ ℂ⟦w₁, …, wₙ⟧ⁿ` have zero constant term (`∀ k, MvPowerSeries.constantCoeff (Ψhat k) = 0`)
and invertible linear part
(`IsUnit (Matrix.of fun k j : Fin n => MvPowerSeries.coeff (Finsupp.single j 1) (Ψhat k))`).
1. There exists a unique `Φhat ∈ ℂ⟦z₁, …, zₙ⟧ⁿ` with zero constant term
   (`∀ k, MvPowerSeries.constantCoeff (Φhat k) = 0`) such that
   `Ψhat ∘ Φhat = id` (`(fun k => MvPowerSeries.subst Φhat (Ψhat k)) = fun k => MvPowerSeries.X k`)
   and `Φhat ∘ Ψhat = id`
   (`(fun k => MvPowerSeries.subst Ψhat (Φhat k)) = fun k => MvPowerSeries.X k`);
   moreover its linear part is the inverse matrix of the linear part of `Ψhat`.
2. Composition of formal power series without constant term is associative: for all `m, p, q : ℕ`
   and `f : MvPowerSeries (Fin m) ℂ`, `Ψ : Fin m → MvPowerSeries (Fin p) ℂ`,
   `Χ : Fin p → MvPowerSeries (Fin q) ℂ` with zero constant terms,
   `MvPowerSeries.subst Χ (MvPowerSeries.subst Ψ f) = MvPowerSeries.subst (fun j => MvPowerSeries.subst Χ (Ψ j)) f`.

Reference: N. Bourbaki, *Algèbre*, Ch. IV, §4, no. 7; S. G. Krantz & H. R. Parks,
*A Primer of Real Analytic Functions*, §1.5. -/
theorem w4FormalInverse :
    (∀ ⦃n : ℕ⦄ (Ψhat : Fin n → MvPowerSeries (Fin n) ℂ),
      (∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) →
      IsUnit (Matrix.of fun k j : Fin n => MvPowerSeries.coeff (Finsupp.single j 1) (Ψhat k)) →
      ∃ Φhat : Fin n → MvPowerSeries (Fin n) ℂ,
        ((∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0) ∧
         (fun k => MvPowerSeries.subst Φhat (Ψhat k)) = (fun k => MvPowerSeries.X k) ∧
         (fun k => MvPowerSeries.subst Ψhat (Φhat k)) = (fun k => MvPowerSeries.X k)) ∧
        (Matrix.of fun k j : Fin n => MvPowerSeries.coeff (Finsupp.single j 1) (Φhat k)) =
          (Matrix.of fun k j : Fin n => MvPowerSeries.coeff (Finsupp.single j 1) (Ψhat k))⁻¹ ∧
        (∀ Φ' : Fin n → MvPowerSeries (Fin n) ℂ,
          (∀ k : Fin n, MvPowerSeries.constantCoeff (Φ' k) = 0) →
          (fun k => MvPowerSeries.subst Φ' (Ψhat k)) = (fun k => MvPowerSeries.X k) →
          (fun k => MvPowerSeries.subst Ψhat (Φ' k)) = (fun k => MvPowerSeries.X k) →
          Φ' = Φhat)) ∧
    (∀ ⦃m p q : ℕ⦄ (f : MvPowerSeries (Fin m) ℂ)
      (Ψ : Fin m → MvPowerSeries (Fin p) ℂ) (Χ : Fin p → MvPowerSeries (Fin q) ℂ),
      MvPowerSeries.constantCoeff f = 0 →
      (∀ j : Fin m, MvPowerSeries.constantCoeff (Ψ j) = 0) →
      (∀ k : Fin p, MvPowerSeries.constantCoeff (Χ k) = 0) →
      MvPowerSeries.subst Χ (MvPowerSeries.subst Ψ f) =
        MvPowerSeries.subst (fun j => MvPowerSeries.subst Χ (Ψ j)) f) := by
  refine ⟨?_, ?_⟩
  · intro n Ψhat hΨ0 hΨunit
    obtain ⟨Φhat, hΦ0, hRight, hLeft, hJac, hUniqR, _⟩ :=
      formalInverse_exists Ψhat hΨ0 hΨunit
    exact ⟨Φhat, ⟨hΦ0, hRight, hLeft⟩, hJac, fun Φ' hΦ'0 hR' _ => hUniqR Φ' hΦ'0 hR'⟩
  · intro m p q f Ψ Χ _ hΨ hΧ
    exact mvPowerSeries_subst_assoc f hΨ hΧ

/-! ### Convenience projections and `Catlin.C84.FormalHolMap` adapters -/

/-- `∃!` projection of `Catlin.Cited.w4FormalInverse`. -/
theorem w4FormalInverse_existsUnique {n : ℕ} (Ψhat : FormalHolMap n)
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨunit : IsUnit (formalLinearPart Ψhat)) :
    ∃! Φhat : FormalHolMap n,
      (∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0) ∧
      formalComp Ψhat Φhat = formalId ∧
      formalComp Φhat Ψhat = formalId :=
  formalInverse_existsUnique Ψhat hΨ0 hΨunit

/-- Variant of `w4FormalInverse` taking `(formalLinearPart Ψhat).det ≠ 0`. -/
theorem w4FormalInverse_of_det_ne_zero {n : ℕ} (Ψhat : FormalHolMap n)
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hdet : (formalLinearPart Ψhat).det ≠ 0) :
    ∃ Φhat : FormalHolMap n,
      (∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0) ∧
      formalComp Ψhat Φhat = formalId ∧
      formalComp Φhat Ψhat = formalId ∧
      formalLinearPart Φhat = (formalLinearPart Ψhat)⁻¹ ∧
      (∀ Φ' : FormalHolMap n,
        (∀ k : Fin n, MvPowerSeries.constantCoeff (Φ' k) = 0) →
        formalComp Ψhat Φ' = formalId →
        Φ' = Φhat) ∧
      (∀ Φ' : FormalHolMap n,
        (∀ k : Fin n, MvPowerSeries.constantCoeff (Φ' k) = 0) →
        formalComp Φ' Ψhat = formalId →
        Φ' = Φhat) :=
  formalInverse_exists Ψhat hΨ0
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- One-sided right-inverse uniqueness for `FormalHolMap n`. -/
theorem w4FormalInverse_unique_right {n : ℕ} {Ψhat Φ₁ Φ₂ : FormalHolMap n}
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨunit : IsUnit (formalLinearPart Ψhat))
    (h₁0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φ₁ k) = 0)
    (h₂0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φ₂ k) = 0)
    (hR₁ : formalComp Ψhat Φ₁ = formalId)
    (hR₂ : formalComp Ψhat Φ₂ = formalId) :
    Φ₁ = Φ₂ := by
  obtain ⟨Φ, _, _, _, _, hUniqR, _⟩ := formalInverse_exists Ψhat hΨ0 hΨunit
  exact (hUniqR Φ₁ h₁0 hR₁).trans (hUniqR Φ₂ h₂0 hR₂).symm

/-- One-sided left-inverse uniqueness for `FormalHolMap n`. -/
theorem w4FormalInverse_unique_left {n : ℕ} {Ψhat Φ₁ Φ₂ : FormalHolMap n}
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨunit : IsUnit (formalLinearPart Ψhat))
    (h₁0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φ₁ k) = 0)
    (h₂0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φ₂ k) = 0)
    (hL₁ : formalComp Φ₁ Ψhat = formalId)
    (hL₂ : formalComp Φ₂ Ψhat = formalId) :
    Φ₁ = Φ₂ := by
  obtain ⟨Φ, _, _, _, _, _, hUniqL⟩ := formalInverse_exists Ψhat hΨ0 hΨunit
  exact (hUniqL Φ₁ h₁0 hL₁).trans (hUniqL Φ₂ h₂0 hL₂).symm

/-- Direct `IsFormalBiholomorphism` constructor from `Ψhat` with zero constant term and
invertible linear part (tailored to `c84:aux:W4-main-3`, Step 9). -/
theorem w4FormalInverse_isFormalBiholomorphism {n : ℕ} (Ψhat : FormalHolMap n)
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨunit : IsUnit (formalLinearPart Ψhat)) :
    ∃ Φhat : FormalHolMap n,
      IsFormalBiholomorphism Φhat Ψhat ∧
      formalLinearPart Φhat = (formalLinearPart Ψhat)⁻¹ ∧
      (∀ Φ' : FormalHolMap n, IsFormalBiholomorphism Φ' Ψhat → Φ' = Φhat) := by
  obtain ⟨Φhat, hΦ0, hRight, hLeft, hJac, hUniqR, _⟩ :=
    formalInverse_exists Ψhat hΨ0 hΨunit
  refine ⟨Φhat, IsFormalBiholomorphism.of_left_right_inv hΦ0 hΨ0 hRight hLeft, hJac, ?_⟩
  intro Φ' h'
  exact hUniqR Φ' h'.const_to h'.left_inv

/-- Variant of `w4FormalInverse_isFormalBiholomorphism` taking `(formalLinearPart Ψhat).det ≠ 0`. -/
theorem w4FormalInverse_isFormalBiholomorphism_of_det_ne_zero {n : ℕ} (Ψhat : FormalHolMap n)
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hdet : (formalLinearPart Ψhat).det ≠ 0) :
    ∃ Φhat : FormalHolMap n,
      IsFormalBiholomorphism Φhat Ψhat ∧
      formalLinearPart Φhat = (formalLinearPart Ψhat)⁻¹ ∧
      (∀ Φ' : FormalHolMap n, IsFormalBiholomorphism Φ' Ψhat → Φ' = Φhat) :=
  w4FormalInverse_isFormalBiholomorphism Ψhat hΨ0
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Associativity of `formalComp` for formal holomorphic maps with zero constant term. -/
theorem w4FormalInverse_formalComp_assoc {n : ℕ} (Φhat : FormalHolMap n)
    {Ψhat Χhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΧ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Χhat k) = 0) :
    formalComp (formalComp Φhat Ψhat) Χhat = formalComp Φhat (formalComp Ψhat Χhat) :=
  formalMapComp_assoc Φhat hΨ hΧ

/-! ### Conjugated substitution and `formalPullback` associativity for `c84:aux:W4-main-3` -/

/-- Coefficientwise complex conjugation commutes with `MvPowerSeries.subst`. -/
theorem formalConjSeries_subst {n : ℕ} (φ : MvPowerSeries (Fin n) ℂ)
    {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    formalConjSeries (MvPowerSeries.subst Ψhat φ) =
      MvPowerSeries.subst (fun k => formalConjSeries (Ψhat k)) (formalConjSeries φ) :=
  MvPowerSeries.map_subst (hasSubst_of_const_zero hΨ) φ

private theorem rename_subst_eq_subst_rename {σ τ R : Type*} [Finite σ] [Finite τ] [CommRing R]
    (emb : σ ↪ τ) (g : σ → MvPowerSeries σ R) (hg : MvPowerSeries.HasSubst g)
    (F : τ → MvPowerSeries τ R) (hF : MvPowerSeries.HasSubst F)
    (hcompat : ∀ k, MvPowerSeries.rename emb (g k) = F (emb k))
    (p : MvPowerSeries σ R) :
    MvPowerSeries.rename emb (MvPowerSeries.subst g p) =
      MvPowerSeries.subst F (MvPowerSeries.rename emb p) := by
  rw [MvPowerSeries.rename_eq_subst (⇑emb) (MvPowerSeries.subst g p),
    MvPowerSeries.rename_eq_subst (⇑emb) p,
    MvPowerSeries.subst_comp_subst_apply (S := R) hg (MvPowerSeries.HasSubst.X_comp (⇑emb)),
    MvPowerSeries.subst_comp_subst_apply (S := R) (MvPowerSeries.HasSubst.X_comp (⇑emb)) hF]
  congr 1
  funext k
  rw [Function.comp_apply, MvPowerSeries.subst_X hF, ← hcompat k,
    MvPowerSeries.rename_eq_subst (⇑emb) (g k)]

/-- Substitution-family associativity:
`formalPairSubst (formalComp Φhat Ψhat) s = MvPowerSeries.subst (formalPairSubst Ψhat) (formalPairSubst Φhat s)`. -/
theorem formalPairSubst_formalComp {n : ℕ} (Φhat : FormalHolMap n)
    {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (s : Fin n ⊕ Fin n) :
    formalPairSubst (formalComp Φhat Ψhat) s =
      MvPowerSeries.subst (formalPairSubst Ψhat) (formalPairSubst Φhat s) := by
  have hΨ_subst : MvPowerSeries.HasSubst Ψhat := hasSubst_of_const_zero hΨ
  have hΨc : ∀ k : Fin n, MvPowerSeries.constantCoeff (formalConjSeries (Ψhat k)) = 0 := by
    intro k
    simp [hΨ k]
  have hΨc_subst : MvPowerSeries.HasSubst (fun k : Fin n => formalConjSeries (Ψhat k)) :=
    hasSubst_of_const_zero hΨc
  have hpair_subst : MvPowerSeries.HasSubst (formalPairSubst Ψhat) :=
    hasSubst_formalPairSubst hΨ
  cases s with
  | inl j =>
    exact rename_subst_eq_subst_rename Function.Embedding.inl Ψhat hΨ_subst
      (formalPairSubst Ψhat) hpair_subst (fun _ => rfl) (Φhat j)
  | inr j =>
    simp only [formalPairSubst, Sum.elim_inr, formalComp]
    rw [formalConjSeries_subst (Φhat j) hΨ]
    exact rename_subst_eq_subst_rename Function.Embedding.inr _ hΨc_subst
      (formalPairSubst Ψhat) hpair_subst (fun _ => rfl) (formalConjSeries (Φhat j))

/-- Associativity of `formalPullback` with `formalComp` (`\hat r \circ (\Phi \circ \Psi) = (\hat r \circ \Phi) \circ \Psi`). -/
theorem formalPullback_formalComp {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    {Φhat Ψhat : FormalHolMap n}
    (hΦ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0)
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    formalPullback f z₀ (formalComp Φhat Ψhat) =
      MvPowerSeries.subst (formalPairSubst Ψhat) (formalPullback f z₀ Φhat) := by
  rw [formalPullback, formalPullback,
    MvPowerSeries.subst_comp_subst_apply
      (hasSubst_formalPairSubst hΦ) (hasSubst_formalPairSubst hΨ)]
  congr 1
  funext s
  exact formalPairSubst_formalComp Φhat hΨ s

/-! ### Stabilizing formal limits and truncation agreement for `c84:aux:W4-main-3` -/

/-- Formal limit of a sequence `S : ℕ → FormalHolMap n` whose degree-`≤ N` truncations
(`MvPowerSeries.truncTotal (N + 1)`) stabilize for every `N`. -/
noncomputable def formalHolMapLimit {n : ℕ} (S : ℕ → FormalHolMap n)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (S i k) = MvPowerSeries.truncTotal (N + 1) (S i₀ k)) :
    FormalHolMap n :=
  fun k => formalLimit (fun i => S i k) fun N =>
    let ⟨i₀, hi₀⟩ := hstab N
    ⟨i₀, fun i hi => hi₀ i hi k⟩

theorem truncTotal_formalHolMapLimit_eq {n : ℕ} (S : ℕ → FormalHolMap n)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (S i k) = MvPowerSeries.truncTotal (N + 1) (S i₀ k))
    {N i₀ : ℕ}
    (hi₀ : ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (S i k) = MvPowerSeries.truncTotal (N + 1) (S i₀ k))
    (k : Fin n) :
    MvPowerSeries.truncTotal (N + 1) (formalHolMapLimit S hstab k) =
      MvPowerSeries.truncTotal (N + 1) (S i₀ k) :=
  truncTotal_formalLimit_eq (fun i => S i k) _ (fun i hi => hi₀ i hi k)

theorem constantCoeff_formalHolMapLimit {n : ℕ} (S : ℕ → FormalHolMap n)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (S i k) = MvPowerSeries.truncTotal (N + 1) (S i₀ k))
    (h0 : ∀ i k, MvPowerSeries.constantCoeff (S i k) = 0) (k : Fin n) :
    MvPowerSeries.constantCoeff (formalHolMapLimit S hstab k) = 0 :=
  constantCoeff_formalLimit (fun i => S i k) _ (fun i => h0 i k)

theorem formalLinearPart_formalHolMapLimit_eq {n : ℕ} (S : ℕ → FormalHolMap n)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (S i k) = MvPowerSeries.truncTotal (N + 1) (S i₀ k))
    {i₀ : ℕ}
    (hi₀ : ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal 2 (S i k) = MvPowerSeries.truncTotal 2 (S i₀ k)) :
    formalLinearPart (formalHolMapLimit S hstab) = formalLinearPart (S i₀) := by
  ext k j
  have htr := truncTotal_formalHolMapLimit_eq S hstab (N := 1) hi₀ k
  have hdeg : (Finsupp.single j 1 : Fin n →₀ ℕ).degree < 2 := by
    simp [Finsupp.degree_single]
  exact coeff_eq_of_truncTotal_eq htr hdeg

private theorem coeff_rename_emb_eq_of_truncTotal_eq {σ τ R : Type*}
    [Finite σ] [Finite τ] [CommRing R] (emb : σ ↪ τ) {N : ℕ}
    {p q : MvPowerSeries σ R}
    (h : MvPowerSeries.truncTotal N p = MvPowerSeries.truncTotal N q) :
    MvPowerSeries.truncTotal N (MvPowerSeries.rename emb p) =
      MvPowerSeries.truncTotal N (MvPowerSeries.rename emb q) := by
  classical
  ext d
  by_cases hd : d.degree < N
  · simp only [MvPowerSeries.coeff_truncTotal, hd]
    by_cases hr : d ∈ Set.range (Finsupp.mapDomain emb)
    · rcases hr with ⟨e, rfl⟩
      rw [← Finsupp.embDomain_eq_mapDomain] at hd ⊢
      rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
      have hed : e.degree = (Finsupp.embDomain emb e).degree := by
        change (∑ i ∈ e.support, e i) =
          ∑ j ∈ (Finsupp.embDomain emb e).support, (Finsupp.embDomain emb e) j
        rw [Finsupp.support_embDomain, Finset.sum_map]
        simp
      exact coeff_eq_of_truncTotal_eq h (hed ▸ hd)
    · rw [MvPowerSeries.coeff_rename_eq_zero emb p hr, MvPowerSeries.coeff_rename_eq_zero emb q hr]
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp hd]

theorem truncTotal_formalPairSubst_eq {n : ℕ} {Ψ₁ Ψ₂ : FormalHolMap n} {N : ℕ}
    (h : ∀ k : Fin n, MvPowerSeries.truncTotal N (Ψ₁ k) = MvPowerSeries.truncTotal N (Ψ₂ k))
    (s : Fin n ⊕ Fin n) :
    MvPowerSeries.truncTotal N (formalPairSubst Ψ₁ s) =
      MvPowerSeries.truncTotal N (formalPairSubst Ψ₂ s) := by
  cases s with
  | inl j =>
    exact coeff_rename_emb_eq_of_truncTotal_eq Function.Embedding.inl (h j)
  | inr j =>
    refine coeff_rename_emb_eq_of_truncTotal_eq Function.Embedding.inr ?_
    ext e
    by_cases he : e.degree < N
    · simp only [MvPowerSeries.coeff_truncTotal, he, formalConjSeries, MvPowerSeries.coeff_map]
      exact congrArg star (coeff_eq_of_truncTotal_eq (h j) he)
    · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

theorem formalBicoeff_subst_formalPairSubst_congr_of_truncTotal_eq {n N : ℕ}
    (F : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    {Ψ₁ Ψ₂ : FormalHolMap n}
    (h₁ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψ₁ k) = 0)
    (h₂ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψ₂ k) = 0)
    (htr : ∀ k : Fin n,
      MvPowerSeries.truncTotal (N + 1) (Ψ₁ k) = MvPowerSeries.truncTotal (N + 1) (Ψ₂ k))
    {α β : Fin n → ℕ} (hdeg : midxAbs α + midxAbs β ≤ N) :
    formalBicoeff (MvPowerSeries.subst (formalPairSubst Ψ₁) F) α β =
      formalBicoeff (MvPowerSeries.subst (formalPairSubst Ψ₂) F) α β := by
  have hsub1 : MvPowerSeries.truncTotal (N + 1)
      (MvPowerSeries.subst (formalPairSubst Ψ₁) F) =
      MvPowerSeries.truncTotal (N + 1)
        (MvPowerSeries.subst (formalPairSubst Ψ₂) F) := by
    rw [MvPowerSeries.truncTotal_subst (constantCoeff_formalPairSubst h₁),
      MvPowerSeries.truncTotal_subst (constantCoeff_formalPairSubst h₂)]
    have hfun : (fun s : Fin n ⊕ Fin n =>
          ((MvPowerSeries.truncTotal (N + 1) (formalPairSubst Ψ₁ s) :
            MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPowerSeries (Fin n ⊕ Fin n) ℂ)) =
        (fun s : Fin n ⊕ Fin n =>
          ((MvPowerSeries.truncTotal (N + 1) (formalPairSubst Ψ₂ s) :
            MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPowerSeries (Fin n ⊕ Fin n) ℂ)) := by
      funext s
      rw [truncTotal_formalPairSubst_eq htr s]
    rw [hfun]
  have hbi_deg : (Poly.biIdx α β).degree < N + 1 := by
    have heq : (Poly.biIdx α β).degree = midxAbs α + midxAbs β := by
      rw [show (Poly.biIdx α β).degree = ∑ x : Fin n ⊕ Fin n, Poly.biIdx α β x from
        Finsupp.sum_fintype (Poly.biIdx α β) (fun _ m => m) (fun _ => rfl),
        Fintype.sum_sum_type]
      rfl
    omega
  exact coeff_eq_of_truncTotal_eq hsub1 hbi_deg

end Catlin.Cited
