import Mathlib
import Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

/-!
# Catlin.Standard.AnalyticGeometry.Length.PidFreeDetLength

Module length over `HoloGerm n` vs `ℂ` (`idealMult`), Smith normal form determinant length
formula over the DVR `HoloGerm 1` (Matsumura Thm. 17.11), and the associativity formula
expanding `idealMult (J ⊔ Ideal.span {f})` as a localization-length-weighted sum over the
minimal primes of `HoloGerm m ⧸ J` (Matsumura Thm. 14.7).

Supporting infrastructure for `pf-p10-length-pidDet` and `LengthFormulaGeTwo`.

## Main declarations

* `residueFieldHoloGermAlgEquiv` (`0 sorry` / `Std3`), `length_complex_eq_length_holoGerm`,
  `idealMult_eq_length_complex`, `idealMult_sup_singleton_eq_length_quot`,
  `primeLocalLength` (`0 sorry` / `Std3`).
* `ord_det_eq_length_quot_of_free`, `length_quot_smul_zCoord1_eq_finrank`.
* `length_atMinimalPrime_eq_count_relSeries`, `finrank_holo1_eq_sum_length_mul_finrank`.
* `idealMult_eq_sum_prime_lengths` (target of `pf-p10-length-pidDet`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators Polynomial nonZeroDivisors Pointwise TensorProduct
open TensorProduct AlgebraTensorModule
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

namespace Catlin.Standard.AnalyticGeometry.Length.PidFreeDetLength

/-! ### 1. Residue field, `ℂ`-length vs `O_n`-length, and localization length wrapper -/

/-- Canonical `ℂ`-algebra isomorphism `IsLocalRing.ResidueField (HoloGerm n) ≃ₐ[ℂ] ℂ`
(`0 sorry` / `Std3`). -/
noncomputable def residueFieldHoloGermAlgEquiv (n : ℕ) :
    IsLocalRing.ResidueField (HoloGerm n) ≃ₐ[ℂ] ℂ :=
  let φ : IsLocalRing.ResidueField (HoloGerm n) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal (HoloGerm n)) (HoloGerm.eval0AlgHom n)
      fun a ha => by
        rw [maximalIdeal_holoGerm_eq_maxIdeal n] at ha
        exact ha
  AlgEquiv.ofAlgHom φ (Algebra.ofId ℂ (IsLocalRing.ResidueField (HoloGerm n)))
    (AlgHom.ext fun c => by
      change φ (algebraMap ℂ (IsLocalRing.ResidueField (HoloGerm n)) c) = c
      exact AlgHom.commutes φ c)
    (AlgHom.ext fun x => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (HoloGerm n))
        (algebraMap ℂ (HoloGerm n) (HoloGerm.eval0AlgHom n g)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (HoloGerm n)) g
      rw [Ideal.Quotient.eq, maximalIdeal_holoGerm_eq_maxIdeal n, mem_maxIdeal_iff]
      show HoloGerm.eval0AlgHom n (algebraMap ℂ (HoloGerm n) (HoloGerm.eval0AlgHom n g) - g) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])

theorem length_complex_eq_length_holoGerm (n : ℕ) (M : Type*) [AddCommGroup M]
    [Module (HoloGerm n) M] [Module ℂ M] [IsScalarTower ℂ (HoloGerm n) M] :
    Module.length ℂ M = Module.length (HoloGerm n) M := by
  have hres : Module.length (IsLocalRing.ResidueField ℂ)
      (IsLocalRing.ResidueField (HoloGerm n)) = 1 := by
    rw [← Module.length_eq_of_surjective (M := IsLocalRing.ResidueField (HoloGerm n))
      (IsLocalRing.residue_surjective (R := ℂ))]
    rw [(residueFieldHoloGermAlgEquiv n).toLinearEquiv.length_eq]
    rw [Module.length_eq_finrank]
    simp
  rw [IsLocalRing.length_restrictScalars ℂ (HoloGerm n) M, hres, mul_one]

theorem idealMult_eq_length_complex {n : ℕ} (I : Ideal (HoloGerm n)) :
    idealMult I = Module.length ℂ (HoloGerm n ⧸ I) := by
  unfold idealMult
  rw [Module.length_eq_rank]

theorem idealMult_sup_singleton_eq_length_quot {m : ℕ} (I : Ideal (HoloGerm m)) (f : HoloGerm m) :
    idealMult (I ⊔ Ideal.span {f}) =
      Module.length ℂ ((HoloGerm m ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I f}) := by
  rw [idealMult_eq_length_complex]
  have hmap : Ideal.span {Ideal.Quotient.mk I f} =
      (Ideal.span {f}).map (Ideal.Quotient.mkₐ ℂ I) := by
    change Ideal.span {Ideal.Quotient.mk I f} = (Ideal.span {f}).map (Ideal.Quotient.mk I)
    rw [Ideal.map_span, Set.image_singleton]
  let e1 : ((HoloGerm m ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I f}) ≃ₐ[ℂ]
      ((HoloGerm m ⧸ I) ⧸ (Ideal.span {f}).map (Ideal.Quotient.mkₐ ℂ I)) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq hmap) fun _ => rfl
  let e : ((HoloGerm m ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I f}) ≃ₐ[ℂ]
      (HoloGerm m ⧸ (I ⊔ Ideal.span {f})) :=
    e1.trans (DoubleQuot.quotQuotEquivQuotSupₐ ℂ I (Ideal.span {f}))
  exact e.symm.toLinearEquiv.length_eq

/-- Length of the localized ring `R_P` over itself (`0 sorry` / `Std3`), abstracted over an
arbitrary `[CommRing R]` to keep typeclass synthesis instantaneous. -/
noncomputable def primeLocalLength {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P) (Localization.AtPrime P)

/-! ### 2. Smith normal form determinant length over DVR / `HoloGerm 1` -/

theorem ord_det_eq_length_quot_of_free {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Free A M] [Module.Finite A M] (T : M →ₗ[A] M) (hT : Function.Injective T) :
    Module.length A (M ⧸ LinearMap.range T) = Ring.ord A (LinearMap.det T) := by
  let b := Module.finBasis A M
  let N := LinearMap.range T
  let e : M ≃ₗ[A] N := LinearEquiv.ofInjective T hT
  have hrank : Module.finrank A N = Module.finrank A M := e.symm.finrank_eq
  let a := Submodule.smithNormalFormCoeffs b hrank
  let b' := Submodule.smithNormalFormTopBasis b hrank
  let ab' := Submodule.smithNormalFormBotBasis b hrank
  have hlen : Module.length A (M ⧸ N) = ∑ i, Ring.ord A (a i) := by
    rw [(Submodule.quotientEquivPiSpan N b hrank).length_eq, Module.length_pi_of_fintype]
    rfl
  let e_iso : M ≃ₗ[A] N := b'.equiv ab' (Equiv.refl _)
  let f_diag : M →ₗ[A] M := N.subtype ∘ₗ e_iso.toLinearMap
  let u : M ≃ₗ[A] M := e_iso.trans e.symm
  have hcomp : ∀ x, f_diag x = T (u x) := fun x => by
    change ((e_iso x : N) : M) = T (e.symm (e_iso x))
    have hTe : ∀ y : N, T (e.symm y) = y := fun y =>
      congrArg Subtype.val (e.apply_symm_apply y)
    exact (hTe (e_iso x)).symm
  have hassoc : Associated (LinearMap.det f_diag) (LinearMap.det T) :=
    LinearMap.associated_det_of_eq_comp u f_diag T hcomp
  have hmat : LinearMap.toMatrix b' b' f_diag = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b'.equiv_apply]
    change b'.repr (ab' j : M) i = Matrix.diagonal a i j
    rw [Submodule.smithNormalFormBotBasis_def b hrank j, map_smul, Finsupp.smul_apply,
      b'.repr_self, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [a]
    · simp [hij, Ne.symm hij]
  have hdet : LinearMap.det f_diag = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', hmat, Matrix.det_diagonal]
  have hord_prod : ∀ (s : Finset (Fin (Module.finrank A M))),
      (∀ i ∈ s, a i ≠ 0) → Ring.ord A (∏ i ∈ s, a i) = ∑ i ∈ s, Ring.ord A (a i) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert i s his ih =>
      have hs0 : ∀ j ∈ s, a j ≠ 0 := fun j hj => hs j (Finset.mem_insert_of_mem hj)
      have hprod_nzd : (∏ j ∈ s, a j) ∈ nonZeroDivisors A := by
        rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
        exact hs0
      rw [Finset.prod_insert his, Finset.sum_insert his, Ring.ord_mul A hprod_nzd, ih hs0]
  rw [hlen, ← Ring.ord_eq_of_associated hassoc, hdet]
  exact (hord_prod Finset.univ fun i _ => Submodule.smithNormalFormCoeffs_ne_zero b hrank i).symm

theorem length_quot_smul_zCoord1_eq_finrank {M : Type*} [AddCommGroup M]
    [Module (HoloGerm 1) M] [Module ℂ M] [IsScalarTower ℂ (HoloGerm 1) M]
    [Module.Free (HoloGerm 1) M] [Module.Finite (HoloGerm 1) M] :
    Module.length ℂ (M ⧸ (zCoord1 • (⊤ : Submodule (HoloGerm 1) M))) =
      Ring.ord (HoloGerm 1) (LinearMap.det (LinearMap.lsmul (HoloGerm 1) M zCoord1)) ∧
    Module.length ℂ (M ⧸ (zCoord1 • (⊤ : Submodule (HoloGerm 1) M))) =
      (Module.finrank (HoloGerm 1) M : ℕ∞) := by
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  have : IsDiscreteValuationRing (HoloGerm 1) := isDiscreteValuationRing_holoGerm_one
  let T : M →ₗ[HoloGerm 1] M := LinearMap.lsmul (HoloGerm 1) M zCoord1
  have hrange : LinearMap.range T = zCoord1 • (⊤ : Submodule (HoloGerm 1) M) := by
    ext x
    simp [T, Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (smul_eq_zero.mp hx).resolve_left zCoord1_ne_zero
  have hpart1 : Module.length ℂ (M ⧸ (zCoord1 • (⊤ : Submodule (HoloGerm 1) M))) =
      Ring.ord (HoloGerm 1) (LinearMap.det T) := by
    rw [length_complex_eq_length_holoGerm 1, ← hrange]
    exact ord_det_eq_length_quot_of_free T hT_inj
  have hdet : LinearMap.det T = zCoord1 ^ Module.finrank (HoloGerm 1) M := by
    have hT_eq : T = zCoord1 • (LinearMap.id : M →ₗ[HoloGerm 1] M) := by
      ext x; rfl
    rw [hT_eq, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hord_z1 : Ring.ord (HoloGerm 1) zCoord1 = 1 := by
    rw [Ring.ord, ← length_complex_eq_length_holoGerm 1, ← idealMult_eq_length_complex]
    simpa using idealMult_span_zCoord_pow 1
  have hz1_nzd : zCoord1 ∈ nonZeroDivisors (HoloGerm 1) :=
    mem_nonZeroDivisors_of_ne_zero zCoord1_ne_zero
  refine ⟨hpart1, ?_⟩
  rw [hpart1, hdet, Ring.ord_pow hz1_nzd, hord_z1, nsmul_one]

/-! ### 3. Localization multiplicities and associativity formula -/

private lemma length_baseChange_relSeries_step {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P : Ideal R} [P.IsPrime] (hP : P ∈ minimalPrimes R)
    (N₁ N₂ : Submodule R R) (hle : N₁ ≤ N₂) (Q : Ideal R) [Q.IsPrime]
    (e : (↥N₂ ⧸ N₁.submoduleOf N₂) ≃ₗ[R] R ⧸ Q) :
    let RP := Localization.AtPrime P;
    Module.length RP (RP ⊗[R] N₂) =
      Module.length RP (RP ⊗[R] N₁) + (if Q = P then (1 : ℕ∞) else 0) := by
  intro RP
  have : Module.Flat R RP := IsLocalization.flat RP P.primeCompl
  let f : N₁ →ₗ[R] N₂ := Submodule.inclusion hle
  let g : N₂ →ₗ[R] R ⧸ Q := e.toLinearMap ∘ₗ ((N₁.submoduleOf N₂).mkQ)
  have hf_inj : Function.Injective f := Submodule.inclusion_injective hle
  have hg_surj : Function.Surjective g := e.surjective.comp (Submodule.mkQ_surjective _)
  have hfg_ex : Function.Exact f g := by
    rw [LinearMap.exact_iff, LinearMap.ker_comp, e.ker, Submodule.comap_bot,
      Submodule.ker_mkQ, Submodule.range_inclusion]
    rfl
  have hf_bc : Function.Injective (f.baseChange RP) := by
    change Function.Injective (f.lTensor RP)
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have hg_bc : Function.Surjective (g.baseChange RP) :=
    LinearMap.baseChange_surjective RP hg_surj
  have hfg_bc : Function.Exact (f.baseChange RP) (g.baseChange RP) := by
    change Function.Exact (f.lTensor RP) (g.lTensor RP)
    exact Module.Flat.lTensor_exact RP hfg_ex
  rw [Module.length_eq_add_of_exact (f.baseChange RP) (g.baseChange RP) hf_bc hg_bc hfg_bc]
  congr 1
  rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot RP Q).toLinearEquiv.length_eq]
  by_cases hQP : Q = P
  · simp only [hQP, ↓reduceIte]
    have hmap_max : Q.map (algebraMap R RP) = IsLocalRing.maximalIdeal RP := by
      rw [hQP]; exact IsLocalization.AtPrime.map_eq_maximalIdeal P RP
    rw [hmap_max]
    have : IsSimpleModule RP (RP ⧸ IsLocalRing.maximalIdeal RP) :=
      isSimpleModule_iff_quot_maximal.mpr
        ⟨IsLocalRing.maximalIdeal RP, IsLocalRing.maximalIdeal.isMaximal RP, ⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one RP _
  · simp only [hQP, ↓reduceIte]
    have hnotle : ¬ Q ≤ P := fun hle' =>
      hQP (le_antisymm hle' (hP.2 ⟨‹Q.IsPrime›, bot_le⟩ hle'))
    obtain ⟨x, hxQ, hxP⟩ := SetLike.not_le_iff_exists.mp hnotle
    have hx_unit : IsUnit (algebraMap R RP x) :=
      IsLocalization.map_units RP (⟨x, hxP⟩ : P.primeCompl)
    have htop : Q.map (algebraMap R RP) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxQ) hx_unit
    have : Subsingleton (RP ⧸ Q.map (algebraMap R RP)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact Module.length_eq_zero

theorem length_atMinimalPrime_eq_count_relSeries {R : Type*} [CommRing R] [IsNoetherianRing R]
    (s : RelSeries {(N₁, N₂) | Submodule.IsQuotientEquivQuotientPrime (A := R) (M := R) N₁ N₂})
    (hs1 : s.head = ⊥) (hs2 : s.last = ⊤)
    (q : Fin s.length → PrimeSpectrum R)
    (hq : ∀ i : Fin s.length,
      Nonempty ((↥(s i.succ) ⧸ (s i.castSucc).submoduleOf (s i.succ)) ≃ₗ[R] R ⧸ (q i).1))
    {P : Ideal R} [P.IsPrime] (hP : P ∈ minimalPrimes R) :
    primeLocalLength P = ∑ i : Fin s.length, if (q i).1 = P then (1 : ℕ∞) else 0 := by
  let RP := Localization.AtPrime P
  have hprefix : ∀ k : Fin (s.length + 1),
      Module.length RP (RP ⊗[R] s k) =
        ∑ i : Fin s.length, if (i : ℕ) < (k : ℕ) then (if (q i).1 = P then (1 : ℕ∞) else 0) else 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hhead : s 0 = ⊥ := hs1
      have : Subsingleton (s 0) := by rw [hhead]; infer_instance
      simp [Module.length_eq_zero]
    | succ i ih =>
      have hstep : s i.castSucc ≤ s i.succ := (s.step i).1
      have : (q i).1.IsPrime := (q i).2
      have hlen_step := length_baseChange_relSeries_step hP (s i.castSucc) (s i.succ) hstep
        (q i).1 (Classical.choice (hq i))
      rw [hlen_step, ih]
      let f_val : Fin s.length → ℕ∞ := fun j => if (q j).1 = P then 1 else 0
      have hpoint : ∀ j : Fin s.length,
          (if (j : ℕ) < (i.succ : ℕ) then f_val j else 0) =
            (if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
              (if j = i then f_val j else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ↓reduceIte, add_zero]
          have hlt : (j : ℕ) < (i.succ : ℕ) ↔ (j : ℕ) < (i.castSucc : ℕ) := by
            change (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ)
            have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
            omega
          simp only [hlt]
      calc (∑ j : Fin s.length, if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) + f_val i
          = (∑ j : Fin s.length, if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
              ∑ j : Fin s.length, if j = i then f_val j else 0 := by
            simp [Finset.sum_ite_eq']
        _ = ∑ j : Fin s.length,
              ((if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
                (if j = i then f_val j else 0)) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin s.length, if (j : ℕ) < (i.succ : ℕ) then f_val j else 0 := by
            refine Finset.sum_congr rfl fun j _ => (hpoint j).symm
  have hlast := hprefix (Fin.last s.length)
  have hlast_rhs : (∑ i : Fin s.length,
      if (i : ℕ) < (Fin.last s.length : ℕ) then (if (q i).1 = P then (1 : ℕ∞) else 0) else 0) =
      ∑ i : Fin s.length, if (q i).1 = P then (1 : ℕ∞) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have htop : s (Fin.last s.length) = ⊤ := hs2
  let e1 : ↥(s (Fin.last s.length)) ≃ₗ[R] ↥(⊤ : Submodule R R) := LinearEquiv.ofEq _ _ htop
  let e_top : (RP ⊗[R] ↥(s (Fin.last s.length))) ≃ₗ[RP] RP :=
    ((e1.trans Submodule.topEquiv).baseChange R RP _ _).trans (AlgebraTensorModule.rid R RP RP)
  rw [primeLocalLength, ← e_top.length_eq, hlast, hlast_rhs]

private lemma length_self_pos_ne_top_of_krullDim_zero (A : Type*) [CommRing A]
    [IsNoetherianRing A] [Nontrivial A] (h0 : ringKrullDim A ≤ 0) :
    Module.length A A ≠ ⊤ ∧ 1 ≤ (Module.length A A).toNat := by
  have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr h0
  have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr hle
  have hne : Module.length A A ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length A A := Module.length_pos
  exact ⟨hne, ENat.toNat_pos hpos.ne' hne⟩

private lemma primeLocalLength_ne_top_and_pos {R : Type*} [CommRing R] [IsNoetherianRing R]
    (P : Ideal R) [P.IsPrime] (hP : P ∈ minimalPrimes R) :
    primeLocalLength P ≠ ⊤ ∧ 1 ≤ (primeLocalLength P).toNat := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ ‹_›
  have : IsLocalRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isLocalRing (Localization.AtPrime P) P
  have h0 : ringKrullDim (Localization.AtPrime P) ≤ 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
      Ideal.height_eq_zero_iff.mpr hP]
    simp
  exact length_self_pos_ne_top_of_krullDim_zero (Localization.AtPrime P) h0

private lemma ringKrullDim_quot_quot_eq_comap
    (A : Type*) [CommRing A] (J : Ideal A) (P : Ideal (A ⧸ J)) :
    ringKrullDim ((A ⧸ J) ⧸ P) = ringKrullDim (A ⧸ P.comap (Ideal.Quotient.mk J)) := by
  have hker_P : RingHom.ker ((Ideal.Quotient.mk P).comp (Ideal.Quotient.mk J)) =
      P.comap (Ideal.Quotient.mk J) := by
    ext x; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj_P : Function.Surjective ((Ideal.Quotient.mk P).comp (Ideal.Quotient.mk J)) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let eP : (A ⧸ P.comap (Ideal.Quotient.mk J)) ≃+* ((A ⧸ J) ⧸ P) :=
    (Ideal.quotEquivOfEq hker_P.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_P)
  exact (ringKrullDim_eq_of_ringEquiv eP).symm

private lemma isMaximal_of_gt_minimalPrime_of_dim_one
    (R : Type*) [CommRing R] [IsLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hP_lt_Q : P < Q) (hkrull_RP : ringKrullDim (R ⧸ P) = 1) :
    Q = IsLocalRing.maximalIdeal R := by
  let Q' : Ideal (R ⧸ P) := Q.map (Ideal.Quotient.mk P)
  have hker_le : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by
    simpa [Ideal.mk_ker] using hP_lt_Q.le
  have : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le
  have hQ'_ne_bot : Q' ≠ ⊥ := by
    obtain ⟨x, hxQ, hxP⟩ := SetLike.exists_of_lt hP_lt_Q
    intro hbot
    have hx' : Ideal.Quotient.mk P x ∈ Q' := Ideal.mem_map_of_mem _ hxQ
    rw [hbot, Ideal.mem_bot] at hx'
    exact hxP (Ideal.Quotient.eq_zero_iff_mem.mp hx')
  let eQ : ((R ⧸ P) ⧸ Q') ≃+* (R ⧸ Q) := DoubleQuot.quotQuotEquivQuotOfLE hP_lt_Q.le
  have hkrull_Q' : ringKrullDim ((R ⧸ P) ⧸ Q') ≤ 0 := by
    rw [ringKrullDim, Order.krullDim, iSup_le_iff]
    intro s
    have hcomap_mono : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk Q')) := fun a b hab =>
      lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq =>
        hab.ne (PrimeSpectrum.ext
          (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
            (congrArg PrimeSpectrum.asIdeal heq)))
    let s1 := s.map (PrimeSpectrum.comap (Ideal.Quotient.mk Q')) hcomap_mono
    have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    let botP : PrimeSpectrum (R ⧸ P) := ⟨⊥, inferInstance⟩
    have hbot_lt : botP < s1.head := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      change (⊥ : Ideal (R ⧸ P)) < (s.head).asIdeal.comap (Ideal.Quotient.mk Q')
      refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hQ'_ne_bot) ?_
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _
    let s2 : LTSeries (PrimeSpectrum (R ⧸ P)) := s1.cons botP hbot_lt
    have hs2_len : (s2.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) :=
      Order.LTSeries.length_le_krullDim s2
    rw [hkrull_RP] at hs2_len
    have hlen_eq : s2.length = s.length + 1 := by simp [s2, s1]
    rw [hlen_eq] at hs2_len
    have hnat : s.length + 1 ≤ 1 := by exact_mod_cast hs2_len
    have hs_len : s.length ≤ 0 := by omega
    exact by exact_mod_cast hs_len
  have hkrull_Q : ringKrullDim (R ⧸ Q) ≤ 0 := by
    rwa [← ringKrullDim_eq_of_ringEquiv eQ]
  have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
  have hle_Q : Ring.KrullDimLE 0 (R ⧸ Q) := Ring.krullDimLE_iff.mpr hkrull_Q
  have hfield_Q : IsField (R ⧸ Q) := Ring.KrullDimLE.isField_of_isDomain
  have hQ_max : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield_Q
  exact IsLocalRing.eq_maximalIdeal hQ_max

private lemma module_finite_free_quot_of_zCoord1_notMem
    (R : Type*) [CommRing R] [Algebra (HoloGerm 1) R] [Module.Finite (HoloGerm 1) R]
    (P : Ideal R) [P.IsPrime] (hz_not_mem : algebraMap (HoloGerm 1) R zCoord1 ∉ P) :
    Module.Finite (HoloGerm 1) (R ⧸ P) ∧ Module.Free (HoloGerm 1) (R ⧸ P) := by
  have hfin_P : Module.Finite (HoloGerm 1) (R ⧸ P) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ (HoloGerm 1) P).toLinearMap Ideal.Quotient.mk_surjective
  have hmkz_ne : Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R zCoord1) ≠ 0 := by
    intro h0
    exact hz_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have htf_P : Module.IsTorsionFree (HoloGerm 1) (R ⧸ P) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      obtain ⟨r, u, ha_eq, _⟩ := holoGerm_one_factorization ha0
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsmul : a • Ideal.Quotient.mk P y =
          ((Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R zCoord1)) ^ r *
            Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R (u : HoloGerm 1))) *
            Ideal.Quotient.mk P y := by
        change (Ideal.Quotient.mkₐ (HoloGerm 1) P) (a • y) = _
        rw [Algebra.smul_def a y]
        simp only [ha_eq, map_mul, map_pow, mul_assoc]
        rfl
      have hu_unit : IsUnit (Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R (u : HoloGerm 1))) :=
        (u.isUnit.map (algebraMap (HoloGerm 1) R)).map (Ideal.Quotient.mk P)
      have halg_ne : (Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R zCoord1)) ^ r *
          Ideal.Quotient.mk P (algebraMap (HoloGerm 1) R (u : HoloGerm 1)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero r hmkz_ne) hu_unit.ne_zero
      rw [hsmul] at hax
      exact (mul_eq_zero.mp hax).resolve_left halg_ne
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  have : IsPrincipalIdealRing (HoloGerm 1) := isPrincipalIdealRing_holoGerm_one
  exact ⟨hfin_P, Module.free_of_finite_type_torsion_free'⟩

private lemma module_finite_free_quot_minimalPrime {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hiso : idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)})
    (hf : f ∈ maxIdeal m) (P : Ideal (HoloGerm m ⧸ J)) [P.IsPrime]
    (hP : P ∈ minimalPrimes (HoloGerm m ⧸ J)) :
    letI : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra;
    Module.Finite (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P) ∧
    Module.Free (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P) := by
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  obtain ⟨_, _, _, _, _, _, _, hfin_J, _, _⟩ :=
    complete_inter_cm_free_over_holo1 hm hgen hdim hiso
  have hp_min : P.comap (Ideal.Quotient.mk J) ∈ J.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  have hf_not_mem : f ∉ P.comap (Ideal.Quotient.mk J) :=
    (isSMulRegular_quotient_of_isolated_zero hm hgen hdim hiso).2.1 _ hp_min
  have hz_not_mem : algebraMap (HoloGerm 1) (HoloGerm m ⧸ J) zCoord1 ∉ P := by
    change Ideal.Quotient.mk J (evalHolo1AlgHom f hf zCoord1) ∉ P
    rw [evalHolo1AlgHom_zCoord1]
    exact hf_not_mem
  exact module_finite_free_quot_of_zCoord1_notMem (HoloGerm m ⧸ J) P hz_not_mem

private lemma subsingleton_fractionRing_tensor_of_zCoord1_mem
    (R : Type*) [CommRing R] [Algebra (HoloGerm 1) R]
    (Q : Ideal R) [Q.IsPrime] (hz_mem : algebraMap (HoloGerm 1) R zCoord1 ∈ Q) :
    Subsingleton (FractionRing (HoloGerm 1) ⊗[HoloGerm 1] (R ⧸ Q)) := by
  have hz_smul_zero : ∀ x : R ⧸ Q, zCoord1 • x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (zCoord1 • y) = 0
    rw [Algebra.smul_def zCoord1 y, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hz_mem, zero_mul]
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  let K := FractionRing (HoloGerm 1)
  have hzK_ne : algebraMap (HoloGerm 1) K zCoord1 ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective (HoloGerm 1) K).ne zCoord1_ne_zero
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ t : K ⊗[HoloGerm 1] (R ⧸ Q), t = 0 := fun t => by
    refine t.inductionOn (fun k m' => ?_) (fun a b ha hb => by rw [ha, hb, add_zero])
    let zK := algebraMap (HoloGerm 1) K zCoord1
    have hk_eq : zCoord1 • (k * zK⁻¹) = k := by
      rw [Algebra.smul_def zCoord1 (k * zK⁻¹), mul_comm, mul_assoc, inv_mul_cancel₀ hzK_ne, mul_one]
    calc k ⊗ₜ[HoloGerm 1] m'
        = (zCoord1 • (k * zK⁻¹)) ⊗ₜ[HoloGerm 1] m' := by rw [hk_eq]
      _ = (k * zK⁻¹) ⊗ₜ[HoloGerm 1] (zCoord1 • m') := TensorProduct.smul_tmul _ _ _
      _ = (k * zK⁻¹) ⊗ₜ[HoloGerm 1] 0 := by rw [hz_smul_zero]
      _ = 0 := TensorProduct.tmul_zero _ _
  rw [hzero x, hzero y]

private lemma subsingleton_fractionRing_tensor_of_not_mem_minimalPrimes
    {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hf : f ∈ maxIdeal m) (Q : Ideal (HoloGerm m ⧸ J)) [Q.IsPrime]
    (hQ : Q ∉ minimalPrimes (HoloGerm m ⧸ J)) :
    letI : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra;
    Subsingleton (FractionRing (HoloGerm 1) ⊗[HoloGerm 1] ((HoloGerm m ⧸ J) ⧸ Q)) := by
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  obtain ⟨hJ_le, _, hp_props, _⟩ :=
    minimalPrimes_dim_one_and_pure_of_complete_inter hm hgen hdim
  have hJ_ne : J ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal m]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top) hJ_le
  have : Nontrivial (HoloGerm m ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
  have : IsLocalRing (HoloGerm m ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal _) ≤ Q)
  have hP_ne_Q : P ≠ Q := fun heq => hQ (heq ▸ hP)
  have hP_lt_Q : P < Q := lt_of_le_of_ne hPQ hP_ne_Q
  have hp_min : P.comap (Ideal.Quotient.mk J) ∈ J.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  let p := P.comap (Ideal.Quotient.mk J)
  have hkrull_p : ringKrullDim (HoloGerm m ⧸ p) = 1 := (hp_props p hp_min).2.1
  have : P.IsPrime := hP.isPrime
  have hkrull_RP : ringKrullDim ((HoloGerm m ⧸ J) ⧸ P) = 1 := by
    rw [ringKrullDim_quot_quot_eq_comap (HoloGerm m) J P]
    exact hkrull_p
  have hQ_eq_max : Q = IsLocalRing.maximalIdeal (HoloGerm m ⧸ J) :=
    isMaximal_of_gt_minimalPrime_of_dim_one (HoloGerm m ⧸ J) P Q hP_lt_Q hkrull_RP
  have hf_mem_Q : Ideal.Quotient.mk J f ∈ Q := by
    rw [hQ_eq_max, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑hu.unit⁻¹ : HoloGerm m ⧸ J)
    have h1 : Ideal.Quotient.mk J (f * v) = Ideal.Quotient.mk J 1 := by
      rw [map_mul, map_one, hv, IsUnit.mul_val_inv]
    have hsub : f * v - 1 ∈ J := Ideal.Quotient.eq.mp h1
    have hfv_max : f * v ∈ maxIdeal m := Ideal.mul_mem_right v _ hf
    have h1_max : (1 : HoloGerm m) ∈ maxIdeal m := by
      simpa using Ideal.sub_mem _ hfv_max (hJ_le hsub)
    rw [← maximalIdeal_holoGerm_eq_maxIdeal m] at h1_max
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
  have hz_mem : algebraMap (HoloGerm 1) (HoloGerm m ⧸ J) zCoord1 ∈ Q := by
    change Ideal.Quotient.mk J (evalHolo1AlgHom f hf zCoord1) ∈ Q
    rw [evalHolo1AlgHom_zCoord1]
    exact hf_mem_Q
  exact subsingleton_fractionRing_tensor_of_zCoord1_mem (HoloGerm m ⧸ J) Q hz_mem

open Classical in
private lemma finrank_holo1_eq_sum_length_mul_finrank_abstract
    (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Algebra (HoloGerm 1) R] [Module.Finite (HoloGerm 1) R] [Module.Free (HoloGerm 1) R]
    (hquot_rk : ∀ (Q : Ideal R) [Q.IsPrime],
      Module.finrank (FractionRing (HoloGerm 1)) (FractionRing (HoloGerm 1) ⊗[HoloGerm 1] (R ⧸ Q)) =
        if Q ∈ minimalPrimes R then Module.finrank (HoloGerm 1) (R ⧸ Q) else 0) :
    let hfin := minimalPrimes.finite_of_isNoetherianRing R;
    Module.finrank (HoloGerm 1) R =
      ∑ P ∈ hfin.toFinset.attach,
        (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
         (primeLocalLength P.1).toNat) *
          Module.finrank (HoloGerm 1) (R ⧸ P.1) := by
  let hfin := minimalPrimes.finite_of_isNoetherianRing R
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  have : IsPrincipalIdealRing (HoloGerm 1) := isPrincipalIdealRing_holoGerm_one
  have : IsNoetherianRing (HoloGerm 1) := PrincipalIdealRing.isNoetherianRing
  let K := FractionRing (HoloGerm 1)
  have : Module.Flat (HoloGerm 1) K := IsLocalization.flat K (nonZeroDivisors (HoloGerm 1))
  obtain ⟨s, hs1, hs2⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime R R
  have hstep_ex : ∀ i : Fin s.length, ∃ q : PrimeSpectrum R,
      Nonempty ((↥(s i.succ) ⧸ (s i.castSucc).submoduleOf (s i.succ)) ≃ₗ[R] R ⧸ q.1) :=
    fun i => (s.step i).2
  choose q hq using hstep_ex
  have hsub_fin : ∀ N : Submodule R R, Module.Finite (HoloGerm 1) N := fun N => by
    have : IsNoetherian (HoloGerm 1) R := isNoetherian_of_isNoetherianRing_of_finite _ _
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (N.restrictScalars (HoloGerm 1)))
  have hquot_fin : ∀ Q : Ideal R, Module.Finite (HoloGerm 1) (R ⧸ Q) := fun Q =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (HoloGerm 1) Q).toLinearMap
      Ideal.Quotient.mk_surjective
  have hprefix : ∀ k : Fin (s.length + 1),
      Module.finrank K (K ⊗[HoloGerm 1] ↥(s k)) =
        ∑ i : Fin s.length,
          if (i : ℕ) < (k : ℕ) then Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q i).1)) else 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hhead : s 0 = ⊥ := hs1
      have : Subsingleton (s 0) := by rw [hhead]; infer_instance
      simp [Module.finrank_zero_of_subsingleton]
    | succ i ih =>
      have hstep : s i.castSucc ≤ s i.succ := (s.step i).1
      let e_step := Classical.choice (hq i)
      let f_R : s i.castSucc →ₗ[R] s i.succ := Submodule.inclusion hstep
      let g_R : s i.succ →ₗ[R] R ⧸ (q i).1 :=
        e_step.toLinearMap ∘ₗ ((s i.castSucc).submoduleOf (s i.succ)).mkQ
      let f_1 := f_R.restrictScalars (HoloGerm 1)
      let g_1 := g_R.restrictScalars (HoloGerm 1)
      have hf_inj : Function.Injective f_1 := Submodule.inclusion_injective hstep
      have hg_surj : Function.Surjective g_1 := e_step.surjective.comp (Submodule.mkQ_surjective _)
      have hfg_ex : Function.Exact f_1 g_1 := by
        rw [LinearMap.exact_iff]
        have hR : LinearMap.ker g_R = LinearMap.range f_R := by
          rw [LinearMap.ker_comp, e_step.ker, Submodule.comap_bot, Submodule.ker_mkQ,
            Submodule.range_inclusion]
          rfl
        ext x
        exact SetLike.ext_iff.mp hR x
      have hf_bc : Function.Injective (f_1.baseChange K) := by
        change Function.Injective (f_1.lTensor K)
        exact Module.Flat.lTensor_preserves_injective_linearMap f_1 hf_inj
      have hg_bc : Function.Surjective (g_1.baseChange K) :=
        LinearMap.baseChange_surjective K hg_surj
      have hfg_bc : Function.Exact (f_1.baseChange K) (g_1.baseChange K) := by
        change Function.Exact (f_1.lTensor K) (g_1.lTensor K)
        exact Module.Flat.lTensor_exact K hfg_ex
      have : Module.Finite (HoloGerm 1) (s i.castSucc) := hsub_fin (s i.castSucc)
      have : Module.Finite (HoloGerm 1) (s i.succ) := hsub_fin (s i.succ)
      have : Module.Finite (HoloGerm 1) (R ⧸ (q i).1) := hquot_fin (q i).1
      have h_rk_step : Module.finrank K (K ⊗[HoloGerm 1] ↥(s i.succ)) =
          Module.finrank K (K ⊗[HoloGerm 1] ↥(s i.castSucc)) +
            Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q i).1)) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (g_1.baseChange K)
        rw [LinearMap.range_eq_top.mpr hg_bc, finrank_top] at h1
        have hker : LinearMap.ker (g_1.baseChange K) = LinearMap.range (f_1.baseChange K) :=
          LinearMap.exact_iff.mp hfg_bc
        have h2 : Module.finrank K (LinearMap.range (f_1.baseChange K)) =
            Module.finrank K (K ⊗[HoloGerm 1] ↥(s i.castSucc)) :=
          (LinearEquiv.ofInjective (f_1.baseChange K) hf_bc).symm.finrank_eq
        rw [hker, h2] at h1
        omega
      rw [h_rk_step, ih]
      let f_val : Fin s.length → ℕ :=
        fun j => Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q j).1))
      have hpoint : ∀ j : Fin s.length,
          (if (j : ℕ) < (i.succ : ℕ) then f_val j else 0) =
            (if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
              (if j = i then f_val j else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ↓reduceIte, add_zero]
          have hlt : (j : ℕ) < (i.succ : ℕ) ↔ (j : ℕ) < (i.castSucc : ℕ) := by
            change (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ)
            have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
            omega
          simp only [hlt]
      calc (∑ j : Fin s.length, if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) + f_val i
          = (∑ j : Fin s.length, if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
              ∑ j : Fin s.length, if j = i then f_val j else 0 := by
            simp [Finset.sum_ite_eq']
        _ = ∑ j : Fin s.length,
              ((if (j : ℕ) < (i.castSucc : ℕ) then f_val j else 0) +
                (if j = i then f_val j else 0)) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin s.length, if (j : ℕ) < (i.succ : ℕ) then f_val j else 0 := by
            refine Finset.sum_congr rfl fun j _ => (hpoint j).symm
  have hlast := hprefix (Fin.last s.length)
  have hlast_rhs : (∑ i : Fin s.length,
      if (i : ℕ) < (Fin.last s.length : ℕ) then
        Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q i).1)) else 0) =
      ∑ i : Fin s.length, Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q i).1)) := by
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have htop : s (Fin.last s.length) = ⊤ := hs2
  let e_top : ↥(s (Fin.last s.length)) ≃ₗ[HoloGerm 1] R :=
    ((LinearEquiv.ofEq (s (Fin.last s.length)) (⊤ : Submodule R R) htop).trans
      (Submodule.topEquiv (R := R) (M := R))).restrictScalars (HoloGerm 1)
  have h_finrank_R : Module.finrank (HoloGerm 1) R = Module.finrank K (K ⊗[HoloGerm 1] R) := by
    let bR := Module.finBasis (HoloGerm 1) R
    rw [Module.finrank_eq_card_basis (bR.baseChange K), Module.finrank_eq_card_basis bR]
    simp
  have h_top_eq : Module.finrank K (K ⊗[HoloGerm 1] ↥(s (Fin.last s.length))) =
      Module.finrank K (K ⊗[HoloGerm 1] R) :=
    (e_top.baseChange (HoloGerm 1) K _ _).finrank_eq
  rw [h_finrank_R, ← h_top_eq, hlast, hlast_rhs]
  have hterm : ∀ i : Fin s.length,
      Module.finrank K (K ⊗[HoloGerm 1] (R ⧸ (q i).1)) =
        if (q i).1 ∈ minimalPrimes R then Module.finrank (HoloGerm 1) (R ⧸ (q i).1) else 0 :=
    fun i => by have : (q i).1.IsPrime := (q i).2; exact hquot_rk (q i).1
  simp_rw [hterm]
  have hcount : ∀ P : hfin.toFinset,
      (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
       (primeLocalLength P.1).toNat) =
        ∑ i : Fin s.length, if (q i).1 = P.1 then 1 else 0 := fun P => by
    have hP_min : P.1 ∈ minimalPrimes R := hfin.mem_toFinset.mp P.2
    have : P.1.IsPrime := hP_min.isPrime
    have hlen := length_atMinimalPrime_eq_count_relSeries s hs1 hs2 q hq hP_min
    have hfin_sum : (∑ i : Fin s.length, if (q i).1 = P.1 then (1 : ℕ∞) else 0) =
        ((∑ i : Fin s.length, if (q i).1 = P.1 then (1 : ℕ) else 0 : ℕ) : ℕ∞) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hlen, hfin_sum, ENat.toNat_natCast]
  calc (∑ i : Fin s.length,
          if (q i).1 ∈ minimalPrimes R then Module.finrank (HoloGerm 1) (R ⧸ (q i).1) else 0)
      = ∑ i : Fin s.length, ∑ P ∈ hfin.toFinset.attach,
          (if (q i).1 = P.1 then 1 else 0) * Module.finrank (HoloGerm 1) (R ⧸ P.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hqi : (q i).1 ∈ minimalPrimes R
        · simp only [hqi, ↓reduceIte]
          have hmem : (q i).1 ∈ hfin.toFinset := hfin.mem_toFinset.mpr hqi
          rw [Finset.sum_eq_single ⟨(q i).1, hmem⟩]
          · simp
          · intro P _ hne
            have hne' : (q i).1 ≠ P.1 := fun heq => hne (Subtype.ext heq.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
        · simp only [hqi, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun P _ => ?_
          have hne' : (q i).1 ≠ P.1 := fun heq => hqi (heq ▸ hfin.mem_toFinset.mp P.2)
          simp [hne']
    _ = ∑ P ∈ hfin.toFinset.attach, ∑ i : Fin s.length,
          (if (q i).1 = P.1 then 1 else 0) * Module.finrank (HoloGerm 1) (R ⧸ P.1) :=
        Finset.sum_comm
    _ = ∑ P ∈ hfin.toFinset.attach,
          (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
           (primeLocalLength P.1).toNat) *
            Module.finrank (HoloGerm 1) (R ⧸ P.1) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [← Finset.sum_mul, hcount P]

theorem finrank_holo1_eq_sum_length_mul_finrank {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hiso : idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)})
    (hf : f ∈ maxIdeal m) :
    haveI : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
    let hfin := minimalPrimes.finite_of_isNoetherianRing (HoloGerm m ⧸ J)
    letI : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
    Module.finrank (HoloGerm 1) (HoloGerm m ⧸ J) =
      ∑ P ∈ hfin.toFinset.attach,
        (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
         (primeLocalLength P.1).toNat) *
          Module.finrank (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P.1) := by
  classical
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  have : IsNoetherianRing (HoloGerm m ⧸ J) := Ideal.Quotient.isNoetherianRing J
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  obtain ⟨_, _, _, _, _, _, _, hfin_R, _, hfree_R⟩ :=
    complete_inter_cm_free_over_holo1 hm hgen hdim hiso
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  refine finrank_holo1_eq_sum_length_mul_finrank_abstract (HoloGerm m ⧸ J) fun Q _ => ?_
  by_cases hQ : Q ∈ minimalPrimes (HoloGerm m ⧸ J)
  · simp only [hQ, ↓reduceIte]
    obtain ⟨_, hfree_Q⟩ := module_finite_free_quot_minimalPrime hm hgen hdim hiso hf Q hQ
    let bQ := Module.finBasis (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ Q)
    rw [Module.finrank_eq_card_basis (bQ.baseChange (FractionRing (HoloGerm 1))),
      Module.finrank_eq_card_basis bQ]
    simp
  · simp only [hQ, ↓reduceIte]
    have := subsingleton_fractionRing_tensor_of_not_mem_minimalPrimes hm hgen hdim hf Q hQ
    exact Module.finrank_zero_of_subsingleton

private lemma length_quot_ideal_eq_finrank_of_algebra
    (R : Type*) [CommRing R] [Algebra ℂ R] [Algebra (HoloGerm 1) R]
    [IsScalarTower ℂ (HoloGerm 1) R] [Module.Free (HoloGerm 1) R] [Module.Finite (HoloGerm 1) R] :
    Module.length ℂ (R ⧸ Ideal.span {algebraMap (HoloGerm 1) R zCoord1}) =
      (Module.finrank (HoloGerm 1) R : ℕ∞) := by
  have hsub : (Ideal.span {algebraMap (HoloGerm 1) R zCoord1} : Submodule R R).restrictScalars ℂ =
      (zCoord1 • (⊤ : Submodule (HoloGerm 1) R)).restrictScalars ℂ := by
    ext x
    simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, Algebra.smul_def,
      dvd_iff_exists_eq_mul_left]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩
  let e : (R ⧸ Ideal.span {algebraMap (HoloGerm 1) R zCoord1}) ≃ₗ[ℂ]
      (R ⧸ (zCoord1 • (⊤ : Submodule (HoloGerm 1) R))) :=
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).symm.trans
      ((Submodule.quotEquivOfEq _ _ hsub).trans
        (Submodule.Quotient.restrictScalarsEquiv ℂ _))
  rw [e.length_eq]
  exact (length_quot_smul_zCoord1_eq_finrank (M := R)).2

private lemma length_quot_sup_eq_length_quot_quot
    (A : Type*) [CommRing A] [Algebra ℂ A] (J : Ideal A) (P : Ideal (A ⧸ J)) (f : A) :
    Module.length ℂ ((A ⧸ P.comap (Ideal.Quotient.mk J)) ⧸
        Ideal.span {Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk J)) f}) =
      Module.length ℂ (((A ⧸ J) ⧸ P) ⧸
        Ideal.span {Ideal.Quotient.mk P (Ideal.Quotient.mk J f)}) := by
  have hker_P : RingHom.ker ((Ideal.Quotient.mk P).comp (Ideal.Quotient.mk J)) =
      P.comap (Ideal.Quotient.mk J) := by
    ext x; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj_P : Function.Surjective ((Ideal.Quotient.mk P).comp (Ideal.Quotient.mk J)) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let eP : (A ⧸ P.comap (Ideal.Quotient.mk J)) ≃ₐ[ℂ] ((A ⧸ J) ⧸ P) :=
    AlgEquiv.ofRingEquiv
      (f := (Ideal.quotEquivOfEq hker_P.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_P))
      fun _ => rfl
  have hmap_span : Ideal.span {Ideal.Quotient.mk P (Ideal.Quotient.mk J f)} =
      (Ideal.span {Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk J)) f}).map eP.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eQ : ((A ⧸ P.comap (Ideal.Quotient.mk J)) ⧸
        Ideal.span {Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk J)) f}) ≃ₐ[ℂ]
      (((A ⧸ J) ⧸ P) ⧸
        Ideal.span {Ideal.Quotient.mk P (Ideal.Quotient.mk J f)}) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv _ _ eP.toRingEquiv hmap_span) fun _ => rfl
  exact eQ.toLinearEquiv.length_eq

/-- Associativity formula for `idealMult (J ⊔ Ideal.span {f})` (`pf-p10-length-pidDet` target). -/
theorem idealMult_eq_sum_prime_lengths {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hiso : idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    haveI : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
    let hfin := minimalPrimes.finite_of_isNoetherianRing (HoloGerm m ⧸ J)
    (∀ (P : Ideal (HoloGerm m ⧸ J)) (hP : P ∈ minimalPrimes (HoloGerm m ⧸ J)),
      haveI : P.IsPrime := hP.isPrime
      primeLocalLength P ≠ ⊤ ∧ 1 ≤ (primeLocalLength P).toNat) ∧
    idealMult (J ⊔ Ideal.span {f}) =
      ∑ P ∈ hfin.toFinset.attach,
        (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
         primeLocalLength P.1) *
          idealMult (P.1.comap (Ideal.Quotient.mk J) ⊔ Ideal.span {f}) := by
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  have : IsNoetherianRing (HoloGerm m ⧸ J) := Ideal.Quotient.isNoetherianRing J
  let hfin := minimalPrimes.finite_of_isNoetherianRing (HoloGerm m ⧸ J)
  refine ⟨fun P hP => by
    have : P.IsPrime := hP.isPrime
    exact primeLocalLength_ne_top_and_pos P hP, ?_⟩
  obtain ⟨_, _, _, _, _, hf, _, hfin_J, _, hfree_J⟩ :=
    complete_inter_cm_free_over_holo1 hm hgen hdim hiso
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  have : IsScalarTower ℂ (HoloGerm 1) (HoloGerm m ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change Ideal.Quotient.mk J (algebraMap ℂ (HoloGerm m) c) =
        Ideal.Quotient.mk J (evalHolo1AlgHom f hf (algebraMap ℂ (HoloGerm 1) c))
      rw [AlgHom.commutes]
  have hlhs_alg : algebraMap (HoloGerm 1) (HoloGerm m ⧸ J) zCoord1 = Ideal.Quotient.mk J f := by
    change Ideal.Quotient.mk J (evalHolo1AlgHom f hf zCoord1) = Ideal.Quotient.mk J f
    rw [evalHolo1AlgHom_zCoord1]
  have hlhs : idealMult (J ⊔ Ideal.span {f}) =
      (Module.finrank (HoloGerm 1) (HoloGerm m ⧸ J) : ℕ∞) := by
    rw [idealMult_sup_singleton_eq_length_quot, ← hlhs_alg]
    exact length_quot_ideal_eq_finrank_of_algebra (HoloGerm m ⧸ J)
  have hrhs_term : ∀ P : hfin.toFinset,
      (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
       primeLocalLength P.1) *
        idealMult (P.1.comap (Ideal.Quotient.mk J) ⊔ Ideal.span {f}) =
      (((haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).isPrime
         (primeLocalLength P.1).toNat) *
          Module.finrank (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P.1) : ℕ) : ℕ∞) := by
    intro P
    have hP_min : P.1 ∈ minimalPrimes (HoloGerm m ⧸ J) := hfin.mem_toFinset.mp P.2
    have : P.1.IsPrime := hP_min.isPrime
    obtain ⟨hfin_P, hfree_P⟩ :=
      module_finite_free_quot_minimalPrime hm hgen hdim hiso hf P.1 hP_min
    have : IsScalarTower ℂ (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P.1) :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change Ideal.Quotient.mk P.1 (Ideal.Quotient.mk J (algebraMap ℂ (HoloGerm m) c)) =
          Ideal.Quotient.mk P.1 (Ideal.Quotient.mk J (evalHolo1AlgHom f hf (algebraMap ℂ (HoloGerm 1) c)))
        rw [AlgHom.commutes]
    have halg_P : algebraMap (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P.1) zCoord1 =
        Ideal.Quotient.mk P.1 (Ideal.Quotient.mk J f) := by
      change Ideal.Quotient.mk P.1 (Ideal.Quotient.mk J (evalHolo1AlgHom f hf zCoord1)) = _
      rw [evalHolo1AlgHom_zCoord1]
    have hmult_eq : idealMult (P.1.comap (Ideal.Quotient.mk J) ⊔ Ideal.span {f}) =
        (Module.finrank (HoloGerm 1) ((HoloGerm m ⧸ J) ⧸ P.1) : ℕ∞) := by
      rw [idealMult_sup_singleton_eq_length_quot,
        length_quot_sup_eq_length_quot_quot (HoloGerm m) J P.1 f, ← halg_P]
      exact length_quot_ideal_eq_finrank_of_algebra ((HoloGerm m ⧸ J) ⧸ P.1)
    have hne_top : primeLocalLength P.1 ≠ ⊤ := (primeLocalLength_ne_top_and_pos P.1 hP_min).1
    have hlen_coe : primeLocalLength P.1 = ↑(primeLocalLength P.1).toNat :=
      (ENat.natCast_toNat hne_top).symm
    conv_lhs => rw [hlen_coe, hmult_eq]
    rw [Nat.cast_mul]
  rw [hlhs, finrank_holo1_eq_sum_length_mul_finrank hm hgen hdim hiso hf, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => (hrhs_term P).symm

end Catlin.Standard.AnalyticGeometry.Length.PidFreeDetLength
