import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

/-!
# Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim

Proof of `found:projective-generic` part (c): for a projective algebraic set `Y ⊆ ℙ(ℂⁿ)` of
dimension `d` with `n - 1 ≤ d + (m - 1)`, outside a proper Zariski closed subset `Z ⊆ Gr(m, n)`,
the linear section satisfies `projDimWithBot (ℙ(S) ∩ Y) = d + m - n`
(`Whitney, Thm. 7P; Harris, Lect. 11`).

Supporting infrastructure for `pf-p10-proj-coreC`, `BertiniTransverse`, and
`rm-projectiveGeneric_core_c`.

## Main declarations

* `section_projDim_ge_universal`, `section_projDim_le_generic`.
* `projectiveGeneric_core_c_std` (target of `pf-p10-proj-coreC` / `rm-projectiveGeneric_core_c`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
open Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

namespace Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim

/-! ### Private Helpers for Universal Lower Bound -/

private lemma mvZeroLocusCn_coneVanishingIdeal_self {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    mvZeroLocusCn (coneVanishingIdeal Y) = insert (0 : Cn n) (affineCone Y) := by
  obtain ⟨k, P, _, _, hXeq⟩ := hY.isHomogAlgebraicSet_insert_zero_affineCone
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range P)
  have hloc : {x : Fin n → ℂ | Cn.mk x ∈ insert (0 : Cn n) (affineCone Y)} =
      MvPolynomial.zeroLocus ℂ I := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff, hXeq]
    simp only [Set.mem_ofPred_eq, MvPolynomial.aeval_def, Algebra.algebraMap_self,
      MvPolynomial.eval₂_id]
    constructor
    · intro hx f hf
      have hle : I ≤ RingHom.ker (MvPolynomial.eval x) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hx i
      exact hle hf
    · intro hx i
      exact hx (P i) (Ideal.subset_span (Set.mem_range_self i))
  have hcone_eq : coneVanishingIdeal Y = I.radical := by
    unfold coneVanishingIdeal affineVanishingIdeal
    rw [hloc, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  rw [hcone_eq]
  ext z
  simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hx : (fun j => z j) ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have hev := hz f (Ideal.le_radical hf)
      simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hev
    rw [← hloc] at hx
    exact hx
  · intro hz f ⟨m, hm⟩
    have hx : (fun j => z j) ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [← hloc]
      exact hz
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hpow : MvPolynomial.eval (fun j => z j) f ^ m = 0 := by
      rw [← map_pow]
      simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
        hx (f ^ m) hm
    exact eq_zero_of_pow_eq_zero hpow

private lemma exists_ltSeries_of_le_krullDim {α : Type*} [Preorder α] {k : ℕ} (hk : 1 ≤ k)
    (hdim : ((k : ℕ) : WithBot ℕ∞) ≤ Order.krullDim α) :
    ∃ L : LTSeries α, k ≤ L.length := by
  by_contra hnone
  push Not at hnone
  have hle : Order.krullDim α ≤ ((k - 1 : ℕ) : WithBot ℕ∞) := by
    unfold Order.krullDim
    refine iSup_le fun L => ?_
    have hL : L.length ≤ k - 1 := Nat.le_pred_of_lt (hnone L)
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hL)
  have hcontr : ((k : ℕ) : WithBot ℕ∞) ≤ ((k - 1 : ℕ) : WithBot ℕ∞) := hdim.trans hle
  have hnat : k ≤ k - 1 := by exact_mod_cast hcontr
  omega

private lemma le_ringKrullDim_quotient_of_ltSeries {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) (L : LTSeries (PrimeSpectrum S)) :
    ((L.length : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (R ⧸ ((L 0).asIdeal.comap π)) := by
  let Qt : Ideal R := (L 0).asIdeal.comap π
  have hQ_le : ∀ i : Fin (L.length + 1), Qt ≤ (L i).asIdeal.comap π := fun i =>
    Ideal.comap_mono (L.strictMono.monotone (Fin.zero_le i))
  have hp_prime : ∀ i : Fin (L.length + 1),
      (((L i).asIdeal.comap π).map (Ideal.Quotient.mk Qt)).IsPrime := fun i => by
    have : ((L i).asIdeal.comap π).IsPrime := Ideal.IsPrime.comap π
    exact Ideal.isPrime_map_quotientMk_of_isPrime (hQ_le i)
  let q_fun : Fin (L.length + 1) → PrimeSpectrum (R ⧸ Qt) := fun i =>
    ⟨((L i).asIdeal.comap π).map (Ideal.Quotient.mk Qt), hp_prime i⟩
  have hcomap_bot : Ideal.comap (Ideal.Quotient.mk Qt) ⊥ = Qt := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hq_strict : StrictMono q_fun := by
    intro i j hij
    have hcomap : (L i).asIdeal.comap π < (L j).asIdeal.comap π :=
      RingHom.strictMono_comap_of_surjective hπ (L.strictMono hij)
    have hle : (q_fun i).asIdeal ≤ (q_fun j).asIdeal :=
      Ideal.map_mono hcomap.le
    have hne : (q_fun i).asIdeal ≠ (q_fun j).asIdeal := by
      intro heq
      have h1 : (q_fun i).asIdeal.comap (Ideal.Quotient.mk Qt) = (L i).asIdeal.comap π := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hcomap_bot]
        exact sup_eq_left.mpr (hQ_le i)
      have h2 : (q_fun j).asIdeal.comap (Ideal.Quotient.mk Qt) = (L j).asIdeal.comap π := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hcomap_bot]
        exact sup_eq_left.mpr (hQ_le j)
      have heq' : (L i).asIdeal.comap π = (L j).asIdeal.comap π := by
        rw [← h1, ← h2, heq]
      exact hcomap.ne heq'
    exact lt_of_le_of_ne (show q_fun i ≤ q_fun j from hle) (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
  let L' : LTSeries (PrimeSpectrum (R ⧸ Qt)) :=
    { length := L.length
      toFun := q_fun
      step := fun i => hq_strict i.castSucc_lt_succ }
  exact le_iSup (fun L'' : LTSeries (PrimeSpectrum (R ⧸ Qt)) =>
    ((L''.length : ℕ) : WithBot ℕ∞)) L'

private lemma exists_max_minimalPrime_of_projDimWithBot {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) {d : ℕ} (hd : projDimWithBot Y = (d : WithBot ℕ)) :
    ∃ P₀ ∈ (coneVanishingIdeal Y).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P₀) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  have h_alg : projAlgDimWithBot Y = (d : WithBot ℕ) := by
    rw [← projDimWithBot_eq_algebraic_dim hY, hd]
  let S_min := (coneVanishingIdeal Y).minimalPrimes
  let A_set : Set (WithBot ℕ) :=
    {k : WithBot ℕ | ∃ P ∈ S_min, ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d₀ : WithBot ℕ∞) ∧
      k = ((d₀ - 1 : ℕ) : WithBot ℕ)}
  have hA_ne : A_set.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : projAlgDimWithBot Y = ⊥ := by
      change sSup A_set = ⊥
      rw [hemp, csSup_empty]
    rw [h_alg] at hbot
    exact absurd hbot WithBot.coe_ne_bot
  have hA_fin : A_set.Finite := by
    refine Set.Finite.subset
      ((Finset.range (n + 1)).finite_toSet.image (fun j : ℕ => (j : WithBot ℕ))) ?_
    rintro k ⟨P, hP, d₀, _, hd₀, rfl⟩
    have : P.IsPrime := hP.1.1
    have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) ≤
        ringKrullDim (MvPolynomial (Fin n) ℂ) :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P))
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
    rw [hd₀, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
    have hdn : d₀ ≤ n := by exact_mod_cast hle
    exact ⟨d₀ - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  have hd_mem : (d : WithBot ℕ) ∈ A_set := by
    rw [← h_alg]
    exact hA_ne.csSup_mem hA_fin
  obtain ⟨P₀, hP₀, d₀, hd₀_ge1, hd₀_dim, hd₀_eq⟩ := hd_mem
  have hd₀_val : d₀ = d + 1 := by
    have h1 : d₀ - 1 = d := WithBot.coe_injective hd₀_eq.symm
    omega
  exact ⟨P₀, hP₀, hd₀_val ▸ hd₀_dim⟩

private lemma le_of_add_nat_le_withBot_enat {a b : ℕ} {x : WithBot ℕ∞}
    (h : ((a + b : ℕ) : WithBot ℕ∞) ≤ x + ((b : ℕ) : WithBot ℕ∞)) :
    ((a : ℕ) : WithBot ℕ∞) ≤ x := by
  cases x with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h (by simp)
  | coe y =>
    cases y with
    | top => simp
    | coe c =>
      have h1 : ((a + b : ℕ) : ℕ∞) ≤ ((c + b : ℕ) : ℕ∞) := by
        have h0 := WithBot.coe_le_coe.mp h
        simpa [Nat.cast_add] using h0
      have h2 : a ≤ c := by
        have h3 := Nat.cast_le.mp h1
        omega
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h2)

private lemma mMax_height_eq {n d : ℕ}
    (P₀ : Ideal (MvPolynomial (Fin n) ℂ)) [P₀.IsPrime] (hP₀_hom : IsHomogIdeal P₀)
    (hd₀_dim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P₀) = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ mMax : Ideal (MvPolynomial (Fin n) ℂ ⧸ P₀),
      mMax.IsMaximal ∧ mMax.height = ((d + 1 : ℕ) : ℕ∞) ∧
      ∀ ℓ : Cn n →ₗ[ℂ] ℂ, Ideal.Quotient.mk P₀ (linearFormMvPoly ℓ) ∈ mMax := by
  let ev₀_poly : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (0 : Fin n → ℂ)
  have hP₀_le : ∀ f ∈ P₀, ev₀_poly f = 0 := by
    intro f hf
    have h0 : MvPolynomial.homogeneousComponent 0 f ∈ P₀ := hP₀_hom f hf 0
    rw [MvPolynomial.homogeneousComponent_zero] at h0
    have hev0 : ev₀_poly f = f.coeff 0 := by
      simp only [ev₀_poly, MvPolynomial.aeval_zero]
      rfl
    rw [hev0]
    by_contra hc0
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ P₀ := by
      have hmul := P₀.mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) h0
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul
      exact hmul
    exact ‹P₀.IsPrime›.ne_top ((Ideal.eq_top_iff_one P₀).mpr h1)
  let A₀ := MvPolynomial (Fin n) ℂ ⧸ P₀
  have : IsDomain A₀ := Ideal.Quotient.isDomain P₀
  have : Algebra.FiniteType ℂ A₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P₀) (Ideal.Quotient.mkₐ_surjective ℂ P₀)
  let ev₀ : A₀ →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P₀ ev₀_poly hP₀_le
  let mMax : Ideal A₀ := RingHom.ker ev₀.toRingHom
  have hev₀_surj : Function.Surjective ev₀.toRingHom := fun c => by
    refine ⟨Ideal.Quotient.mk P₀ (MvPolynomial.C c), ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ P₀]
    change (ev₀.comp (Ideal.Quotient.mkₐ ℂ P₀)) (MvPolynomial.C c) = c
    rw [Ideal.Quotient.liftₐ_comp]
    simp [ev₀_poly]
  have hm_max : mMax.IsMaximal := RingHom.ker_isMaximal_of_surjective ev₀.toRingHom hev₀_surj
  have hdim_quot_m : ringKrullDim (A₀ ⧸ mMax) = (0 : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hev₀_surj),
      ringKrullDim_eq_zero_of_field ℂ]
  obtain ⟨h_ht, q_dim, hh_ht, hq_dim, hsum_ht⟩ :=
    FibreDimIneq.height_add_dim_quotient_eq_dim mMax hd₀_dim
  have hq0 : q_dim = 0 := by
    rw [hq_dim] at hdim_quot_m
    have h0 : ((q_dim : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) := WithBot.coe_injective hdim_quot_m
    exact Nat.cast_injective h0
  have hm_height : mMax.height = ((d + 1 : ℕ) : ℕ∞) := by
    rw [hh_ht, show h_ht = d + 1 by omega]
  refine ⟨mMax, hm_max, hm_height, fun ℓ => ?_⟩
  rw [RingHom.mem_ker]
  change ev₀ (Ideal.Quotient.mk P₀ (linearFormMvPoly ℓ)) = 0
  rw [← Ideal.Quotient.mkₐ_eq_mk ℂ P₀, Ideal.Quotient.liftₐ_apply]
  change ev₀_poly (linearFormMvPoly ℓ) = 0
  have h0 : ev₀_poly (linearFormMvPoly ℓ) =
      MvPolynomial.eval (fun r => (0 : Cn n) r) (linearFormMvPoly ℓ) := rfl
  rw [h0, eval_linearFormMvPoly, map_zero]

private lemma exists_prime_pullback_of_max_height {R : Type*} [CommRing R] [IsNoetherianRing R]
    (P₀ : Ideal R) (mMax : Ideal (R ⧸ P₀)) [mMax.IsPrime]
    {d r : ℕ} (hrd : r ≤ d) (hm_height : mMax.height = ((d + 1 : ℕ) : ℕ∞))
    (g : Fin r → R) (hg_mem : ∀ j, Ideal.Quotient.mk P₀ (g j) ∈ mMax) :
    ∃ Qt : Ideal R, Qt.IsPrime ∧ P₀ ≤ Qt ∧ Ideal.span (Set.range g) ≤ Qt ∧
      ((d + 1 - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Qt) := by
  let s_gen : Set (R ⧸ P₀) := Set.range (fun j : Fin r => Ideal.Quotient.mk P₀ (g j))
  have hs_le : s_gen ⊆ mMax := by
    rintro _ ⟨j, rfl⟩
    exact hg_mem j
  have hs_encard : s_gen.encard ≤ (r : ℕ∞) := by
    calc s_gen.encard
      _ = ((fun j : Fin r => Ideal.Quotient.mk P₀ (g j)) '' Set.univ).encard := by
          rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin r)).encard := Set.encard_image_le _ _
      _ ≤ ENat.card (Fin r) := Set.encard_le_card
      _ = (r : ℕ∞) := by simp
  have h_krull := Ideal.height_le_ringKrullDim_quotient_add_encard s_gen hs_le
  have h1 : (((d + 1 - r) + r : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim ((R ⧸ P₀) ⧸ Ideal.span s_gen) + (r : WithBot ℕ∞) := by
    have h2 : (mMax.height : WithBot ℕ∞) ≤
        ringKrullDim ((R ⧸ P₀) ⧸ Ideal.span s_gen) + (s_gen.encard : WithBot ℕ∞) := h_krull
    rw [hm_height, show d + 1 = (d + 1 - r) + r by omega] at h2
    have h3 : (s_gen.encard : WithBot ℕ∞) ≤ (r : ℕ∞) :=
      WithBot.coe_le_coe.mpr hs_encard
    exact h2.trans (add_le_add_right h3 (ringKrullDim ((R ⧸ P₀) ⧸ Ideal.span s_gen)))
  have hdim_I_S : ((d + 1 - r : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim ((R ⧸ P₀) ⧸ Ideal.span s_gen) :=
    le_of_add_nat_le_withBot_enat h1
  obtain ⟨L, hL_len⟩ := exists_ltSeries_of_le_krullDim (by omega : 1 ≤ d + 1 - r) hdim_I_S
  let π_Q : R →+* (R ⧸ P₀) ⧸ Ideal.span s_gen :=
    (Ideal.Quotient.mk (Ideal.span s_gen)).comp (Ideal.Quotient.mk P₀)
  have hπ_surj : Function.Surjective π_Q :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let Qt : Ideal R := (L 0).asIdeal.comap π_Q
  have hQt_prime : Qt.IsPrime := Ideal.IsPrime.comap π_Q
  have hP₀_Qt : P₀ ≤ Qt := fun f hf => by
    change π_Q f ∈ (L 0).asIdeal
    have h0 : π_Q f = 0 := by
      change Ideal.Quotient.mk (Ideal.span s_gen) (Ideal.Quotient.mk P₀ f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    rw [h0]
    exact (L 0).asIdeal.zero_mem
  have hJ_Qt : Ideal.span (Set.range g) ≤ Qt := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change π_Q (g j) ∈ (L 0).asIdeal
    have h0 : π_Q (g j) = 0 := by
      change Ideal.Quotient.mk (Ideal.span s_gen) (Ideal.Quotient.mk P₀ (g j)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [h0]
    exact (L 0).asIdeal.zero_mem
  have hQt_dim : ((d + 1 - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Qt) :=
    (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hL_len)).trans
      (le_ringKrullDim_quotient_of_ltSeries π_Q hπ_surj L)
  exact ⟨Qt, hQt_prime, hP₀_Qt, hJ_Qt, hQt_dim⟩

private lemma exists_prime_containing_homogPrime_and_linear {n m d : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hge : n - 1 ≤ d + (m - 1))
    (P₀ : Ideal (MvPolynomial (Fin n) ℂ)) [P₀.IsPrime] (hP₀_hom : IsHomogIdeal P₀)
    (hd₀_dim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P₀) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (ℓ : Fin (n - m) → (Cn n →ₗ[ℂ] ℂ)) :
    ∃ Qt : Ideal (MvPolynomial (Fin n) ℂ), Qt.IsPrime ∧
      P₀ ≤ Qt ∧
      Ideal.span (Set.range fun j => linearFormMvPoly (ℓ j)) ≤ Qt ∧
      ((d + m - n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Qt) := by
  obtain ⟨mMax, hm_max, hm_height, hm_mem⟩ := mMax_height_eq P₀ hP₀_hom hd₀_dim
  have : mMax.IsPrime := hm_max.isPrime
  rw [show d + m - n + 1 = d + 1 - (n - m) by omega]
  exact exists_prime_pullback_of_max_height P₀ mMax (by omega) hm_height
    (fun j => linearFormMvPoly (ℓ j)) (fun j => hm_mem (ℓ j))

/-! ### Private Helpers for Cone Slicing -/

private noncomputable def dropCoordCLM {n : ℕ} (k : Fin n) : Cn n →L[ℂ] Cn (n - 1) :=
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk (fun i : Fin (n - 1) => z (e.symm ((e k).succAbove i)))
      map_add' := fun z₁ z₂ => Cn.ext fun i => by simp
      map_smul' := fun c z => Cn.ext fun i => by simp }

private noncomputable def insertZeroCLM {n : ℕ} (k : Fin n) : Cn (n - 1) →L[ℂ] Cn n :=
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  LinearMap.toContinuousLinearMap
    { toFun := insertCoord k 0
      map_add' := fun z₁ z₂ => by
        apply Cn.ext
        intro j
        simp only [insertCoord, PiLp.add_apply, Cn.mk_apply]
        rcases eq_or_ne (e j) (e k) with hjk | hne
        · have hj : j = k := e.injective hjk
          subst hj
          simp
        · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
          have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
              (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
          rw [heq]
          simp
      map_smul' := fun c z => by
        apply Cn.ext
        intro j
        simp only [insertCoord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Cn.mk_apply]
        rcases eq_or_ne (e j) (e k) with hjk | hne
        · have hj : j = k := e.injective hjk
          subst hj
          simp
        · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
          have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
              (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
          rw [heq]
          simp }

private noncomputable def coord1InvCLM : ℂ →L[ℂ] Cn 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => Cn.mk (fun _ => c)
      map_add' := fun _ _ => Cn.ext fun _ => by simp
      map_smul' := fun _ _ => Cn.ext fun _ => by simp }

private lemma insertCoord_eq_smul_add {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) :
    insertCoord k c z' = c • (Cn.e k : Cn n) + insertZeroCLM k z' := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext
  intro j
  simp only [insertCoord, insertZeroCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cn.mk_apply]
  rcases eq_or_ne (e j) (e k) with hjk | hne
  · have hj : j = k := e.injective hjk
    subst hj
    simp [Cn.e]
  · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
    have hjk_ne : j ≠ k := fun h => hne (by rw [h])
    have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
        (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
    rw [heq]
    simp [Cn.e, hjk_ne]

private lemma dropCoordCLM_insertCoord {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) :
    dropCoordCLM k (insertCoord k c z') = z' := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext
  intro i
  simp only [dropCoordCLM, insertCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Cn.mk_apply]
  change Fin.insertNth (α := fun _ => ℂ) (e k) c (fun r => z' r)
    (e (e.symm ((e k).succAbove i))) = z' i
  rw [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]

private lemma insertCoord_dropCoordCLM {n : ℕ} (k : Fin n) (z : Cn n) :
    insertCoord k (z k) (dropCoordCLM k z) = z := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext
  intro j
  simp only [dropCoordCLM, insertCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Cn.mk_apply]
  rcases eq_or_ne (e j) (e k) with hjk | hne
  · have hj : j = k := e.injective hjk
    subst hj
    simp
  · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
    have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
        (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
    rw [heq, Fin.insertNth_apply_succAbove]
    have hj_eq : j = e.symm ((e k).succAbove i) := by
      rw [hij, Equiv.symm_apply_apply]
    rw [hj_eq]

private lemma exists_insertCoord_smul' {n : ℕ} (v : Cn n) (hv : v ≠ 0) :
    ∃ (k : Fin n) (c : ℂ) (z' : Cn (n - 1)),
      c ≠ 0 ∧ c • v = insertCoord k 1 z' := by
  have hcoord : ∃ k : Fin n, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (Cn.ext hall)
  obtain ⟨k, hvk⟩ := hcoord
  let c : ℂ := (v k)⁻¹
  let z' : Cn (n - 1) := dropCoordCLM k (c • v)
  have hc0 : c ≠ 0 := inv_ne_zero hvk
  have hck : (c • v) k = 1 := by
    simp [c, inv_mul_cancel₀ hvk]
  refine ⟨k, c, z', hc0, ?_⟩
  have h := insertCoord_dropCoordCLM k (c • v)
  rw [hck] at h
  exact h.symm

private lemma slice_isComplexManifoldAt_of_cone {n r : ℕ} (k : Fin n) (z₀' : Cn (n - 1))
    {X : Set (Cn n)} (hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    (hman : IsComplexManifoldAt (r + 1) X (insertCoord k 1 z₀')) :
    IsComplexManifoldAt r {z' : Cn (n - 1) | insertCoord k 1 z' ∈ X} z₀' := by
  classical
  let p : Cn n := insertCoord k 1 z₀'
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := hman
  have hp_mem : p ∈ φ '' O := himg.symm ▸ ⟨hpX, hpW⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hp_mem
  have hψp : ψ p = u₀ := by rw [← hu₀_eq]; exact hleft u₀ hu₀O
  let pk : Cn n →L[ℂ] ℂ := EuclideanSpace.proj k
  let h_k : Cn (r + 1) → ℂ := pk ∘ φ
  have hh_k : DifferentiableOn ℂ h_k O := pk.differentiable.comp_differentiableOn hφ
  have hh_k_at : DifferentiableAt ℂ h_k u₀ := hh_k.differentiableAt (hOo.mem_nhds hu₀O)
  let L : Cn (r + 1) →L[ℂ] ℂ := fderiv ℂ h_k u₀
  have hL_ne : L ≠ 0 := by
    have hγ_cont : ContinuousAt (fun c : ℂ => c • p) 1 :=
      (continuous_id.smul continuous_const).continuousAt
    have hW_nhd : ∀ᶠ c : ℂ in 𝓝 1, c • p ∈ W :=
      hγ_cont.eventually (by simpa using hWo.mem_nhds hpW)
    have h_ev : (fun c : ℂ => h_k (ψ (c • p))) =ᶠ[𝓝 1] id := by
      filter_upwards [hW_nhd, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with c hcW hc0
      have hcpX : c • p ∈ X := hcone c hc0 p hpX
      have hcp_img : c • p ∈ φ '' O := himg.symm ▸ ⟨hcpX, hcW⟩
      obtain ⟨u, huO, hu_eq⟩ := hcp_img
      have hψφ : ψ (c • p) = u := by rw [← hu_eq]; exact hleft u huO
      have hφψ : φ (ψ (c • p)) = c • p := by rw [hψφ, hu_eq]
      dsimp only [h_k, Function.comp_apply, id_eq]
      change (φ (ψ (c • p))) k = c
      rw [hφψ]
      simp [p, insertCoord, Fin.insertNth_apply_same]
    have hψ_at : DifferentiableAt ℂ ψ ((1 : ℂ) • p) := by
      rw [one_smul]
      exact hψ.differentiableAt (hWo.mem_nhds hpW)
    have hγ_at : DifferentiableAt ℂ (fun c : ℂ => c • p) (1 : ℂ) :=
      differentiableAt_id.smul_const p
    have hψγ_at : DifferentiableAt ℂ (fun c : ℂ => ψ (c • p)) (1 : ℂ) :=
      DifferentiableAt.comp (1 : ℂ) hψ_at hγ_at
    have hh_k_at' : HasFDerivAt h_k L (ψ ((1 : ℂ) • p)) := by
      rw [one_smul, hψp]
      exact hh_k_at.hasFDerivAt
    have hf1 : HasFDerivAt (fun c : ℂ => h_k (ψ (c • p)))
        (L.comp (fderiv ℂ (fun c : ℂ => ψ (c • p)) (1 : ℂ))) (1 : ℂ) :=
      hh_k_at'.comp (1 : ℂ) hψγ_at.hasFDerivAt
    have hf2 : HasFDerivAt (fun c : ℂ => h_k (ψ (c • p))) (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) :=
      (hasFDerivAt_id (1 : ℂ)).congr_of_eventuallyEq h_ev
    have heq := hf1.unique hf2
    have hval := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hval
    intro hL0
    rw [hL0] at hval
    simp at hval
  have hex_j₀ : ∃ j₀ : Fin (r + 1), L (Cn.e j₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hL_ne
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ j : Fin (r + 1), v j • (Cn.e j : Cn (r + 1)) := by
      apply Cn.ext
      intro i
      simp [Cn.e]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hnone j, smul_zero]
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let E₁ : Cn 1 →L[ℂ] Cn (r + 1) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 1)) (Cn.e j₀)
  let E : Cn 1 × Cn r →L[ℂ] Cn (r + 1) :=
    (E₁.comp (ContinuousLinearMap.fst ℂ (Cn 1) (Cn r))) +
      ((insertZeroCLM j₀).comp (ContinuousLinearMap.snd ℂ (Cn 1) (Cn r)))
  have hE_eq : ∀ (t : Cn 1) (u' : Cn r), E (t, u') = insertCoord j₀ (t 0) u' := fun t u' => by
    change E₁ t + insertZeroCLM j₀ u' = insertCoord j₀ (t 0) u'
    change (t 0) • (Cn.e j₀ : Cn (r + 1)) + insertZeroCLM j₀ u' = insertCoord j₀ (t 0) u'
    exact (insertCoord_eq_smul_add j₀ (t 0) u').symm
  let t₀ : Cn 1 := coord1InvCLM (u₀ j₀)
  let u₀' : Cn r := dropCoordCLM j₀ u₀
  have hEu₀ : E (t₀, u₀') = u₀ := by
    rw [hE_eq]
    have ht₀0 : t₀ 0 = u₀ j₀ := by simp [t₀, coord1InvCLM]
    rw [ht₀0]
    exact insertCoord_dropCoordCLM j₀ u₀
  let Ω : Set (Cn 1 × Cn r) := E ⁻¹' O
  have hΩ_open : IsOpen Ω := hOo.preimage E.continuous
  have h0_mem : (t₀, u₀') ∈ Ω := by change E (t₀, u₀') ∈ O; rwa [hEu₀]
  let F : Cn 1 × Cn r → Cn 1 := fun q => coord1InvCLM (h_k (E q) - 1)
  have hF_diff : DifferentiableOn ℂ F Ω := by
    refine coord1InvCLM.differentiable.comp_differentiableOn ?_
    refine DifferentiableOn.sub_const ?_ 1
    exact hh_k.comp E.differentiable.differentiableOn (fun _ hq => hq)
  have hku₀ : h_k u₀ = 1 := by
    dsimp only [h_k, Function.comp_apply]
    change (φ u₀) k = 1
    rw [hu₀_eq]
    simp [p, insertCoord, Fin.insertNth_apply_same]
  have hF0 : F (t₀, u₀') = 0 := by
    dsimp only [F]
    rw [hEu₀, hku₀, sub_self, map_zero]
  have hfderiv_F : fderiv ℂ (fun t => F (t, u₀')) t₀ = coord1InvCLM.comp (L.comp E₁) := by
    have h_eu_eq : (fun t : Cn 1 => E (t, u₀')) = fun t => E₁ t + insertZeroCLM j₀ u₀' := by
      ext t i; simp [E]
    have h1 : HasFDerivAt (fun t : Cn 1 => E (t, u₀')) E₁ t₀ := by
      rw [h_eu_eq]
      exact E₁.hasFDerivAt.add_const (insertZeroCLM j₀ u₀')
    have hh_k_E : HasFDerivAt h_k L (E (t₀, u₀')) := by
      rw [hEu₀]
      exact hh_k_at.hasFDerivAt
    have h2 : HasFDerivAt (fun t : Cn 1 => h_k (E (t, u₀')) - 1) (L.comp E₁) t₀ :=
      (hh_k_E.comp t₀ h1).sub_const 1
    have h3 : HasFDerivAt (fun t : Cn 1 => F (t, u₀')) (coord1InvCLM.comp (L.comp E₁)) t₀ :=
      coord1InvCLM.hasFDerivAt.comp t₀ h2
    exact h3.fderiv
  have hBij : Function.Bijective (fderiv ℂ (fun t => F (t, u₀')) t₀) := by
    rw [hfderiv_F]
    constructor
    · intro t₁ t₂ ht
      have h0 := congrArg (fun w : Cn 1 => w 0) ht
      simp only [ContinuousLinearMap.comp_apply, E₁, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, map_smul, smul_eq_mul, coord1InvCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply] at h0
      have ht0 : t₁ 0 = t₂ 0 := mul_right_cancel₀ hj₀ h0
      exact Cn.ext fun i => by rw [Fin.fin_one_eq_zero i, ht0]
    · intro w
      refine ⟨coord1InvCLM (w 0 / L (Cn.e j₀)), ?_⟩
      apply Cn.ext
      intro i
      rw [Fin.fin_one_eq_zero i]
      simp only [ContinuousLinearMap.comp_apply, E₁, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, map_smul, smul_eq_mul, coord1InvCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply]
      exact div_mul_cancel₀ (w 0) hj₀
  obtain ⟨ε, σ, t_star, _, hσ, hsub, ht_diff, _, ht_maps, _, ht_iff, _⟩ :=
    Catlin.Standard.Holomorphic.holomorphic_implicit_function_cn hΩ_open h0_mem hF_diff hF0 hBij
  let O' : Set (Cn r) := Metric.ball u₀' σ
  let W_u : Set (Cn (r + 1)) :=
    {u | coord1InvCLM (u j₀) ∈ Metric.ball t₀ ε ∧ dropCoordCLM j₀ u ∈ O'}
  have hW_u_open : IsOpen W_u := by
    have h1 : IsOpen {u : Cn (r + 1) | coord1InvCLM (u j₀) ∈ Metric.ball t₀ ε} :=
      Metric.isOpen_ball.preimage (coord1InvCLM.continuous.comp (EuclideanSpace.proj j₀).continuous)
    have h2 : IsOpen {u : Cn (r + 1) | dropCoordCLM j₀ u ∈ O'} :=
      Metric.isOpen_ball.preimage (dropCoordCLM j₀).continuous
    exact h1.inter h2
  let W_n : Set (Cn n) := W ∩ ψ ⁻¹' W_u
  have hW_n_open : IsOpen W_n := hψ.continuousOn.isOpen_inter_preimage hWo hW_u_open
  let inc : Cn (n - 1) → Cn n := fun z' => insertCoord k 1 z'
  have hinc_cont : Continuous inc := by
    have h_eq : inc = fun z' => (Cn.e k : Cn n) + insertZeroCLM k z' := by
      ext z' j
      have h := insertCoord_eq_smul_add k 1 z'
      rw [one_smul] at h
      exact congrArg (fun w : Cn n => w j) h
    rw [h_eq]
    exact continuous_const.add (insertZeroCLM k).continuous
  have hinc_diff : Differentiable ℂ inc := by
    have h_eq : inc = fun z' => (Cn.e k : Cn n) + insertZeroCLM k z' := by
      ext z' j
      have h := insertCoord_eq_smul_add k 1 z'
      rw [one_smul] at h
      exact congrArg (fun w : Cn n => w j) h
    rw [h_eq]
    exact (differentiable_const _).add (insertZeroCLM k).differentiable
  let W' : Set (Cn (n - 1)) := inc ⁻¹' W_n
  have hW'_open : IsOpen W' := hW_n_open.preimage hinc_cont
  have hz₀'W' : z₀' ∈ W' := by
    refine ⟨hpW, ?_, ?_⟩
    · change coord1InvCLM (ψ p j₀) ∈ Metric.ball t₀ ε
      rw [hψp]
      exact Metric.mem_ball_self (by positivity)
    · change dropCoordCLM j₀ (ψ p) ∈ O'
      rw [hψp]
      exact Metric.mem_ball_self hσ
  let φ' : Cn r → Cn (n - 1) := fun u' => dropCoordCLM k (φ (E (t_star u', u')))
  let ψ' : Cn (n - 1) → Cn r := fun z' => dropCoordCLM j₀ (ψ (inc z'))
  have hφ'_diff : DifferentiableOn ℂ φ' O' := by
    have hE_diff : DifferentiableOn ℂ (fun u' => E (t_star u', u')) O' :=
      E.differentiable.comp_differentiableOn (ht_diff.prodMk differentiableOn_id)
    have hE_maps : Set.MapsTo (fun u' => E (t_star u', u')) O' O := fun u' hu' =>
      hsub (Set.mk_mem_prod (ht_maps hu') hu')
    exact (dropCoordCLM k).differentiable.comp_differentiableOn (hφ.comp hE_diff hE_maps)
  have hψ'_diff : DifferentiableOn ℂ ψ' W' := by
    have hinc_maps : Set.MapsTo inc W' W := fun _ hz' => hz'.1
    exact (dropCoordCLM j₀).differentiable.comp_differentiableOn
      (hψ.comp hinc_diff.differentiableOn hinc_maps)
  have hφ_inc : ∀ u' ∈ O', inc (φ' u') = φ (E (t_star u', u')) := fun u' hu' => by
    have hF_zero : F (t_star u', u') = 0 := (ht_iff u' hu' (t_star u') (ht_maps hu')).mpr rfl
    have hk_eq : h_k (E (t_star u', u')) = 1 := by
      have h0 := congrArg (fun w : Cn 1 => w 0) hF_zero
      simp only [F, coord1InvCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Cn.mk_apply, PiLp.zero_apply] at h0
      exact sub_eq_zero.mp h0
    dsimp only [inc, φ']
    have h1 := insertCoord_dropCoordCLM k (φ (E (t_star u', u')))
    change insertCoord k 1 (dropCoordCLM k (φ (E (t_star u', u')))) = φ (E (t_star u', u'))
    conv_lhs => rw [← hk_eq]
    exact h1
  refine ⟨hpX, W', O', φ', ψ', hW'_open, hz₀'W', Metric.isOpen_ball, hφ'_diff, hψ'_diff, ?_, ?_⟩
  · ext z'
    constructor
    · rintro ⟨u', hu', rfl⟩
      have hE_memO : E (t_star u', u') ∈ O := hsub (Set.mk_mem_prod (ht_maps hu') hu')
      have hφ_XW : φ (E (t_star u', u')) ∈ X ∩ W := himg ▸ ⟨E (t_star u', u'), hE_memO, rfl⟩
      have hinc_eq := hφ_inc u' hu'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change inc (φ' u') ∈ X
        rw [hinc_eq]
        exact hφ_XW.1
      · rw [hinc_eq]
        exact hφ_XW.2
      · rw [hinc_eq, hleft _ hE_memO]
        have hE_coord : (E (t_star u', u')) j₀ = (t_star u') 0 := by
          rw [hE_eq]
          simp [insertCoord, Fin.insertNth_apply_same]
        have hc_eq : coord1InvCLM ((t_star u') 0) = t_star u' :=
          Cn.ext fun i => by rw [Fin.fin_one_eq_zero i]; simp [coord1InvCLM]
        rw [hE_coord, hc_eq]
        exact ht_maps hu'
      · rw [hinc_eq, hleft _ hE_memO, hE_eq, dropCoordCLM_insertCoord]
        exact hu'
    · rintro ⟨hz'X, hz'W, hz't, hz'u⟩
      have hz'_XW : inc z' ∈ X ∩ W := ⟨hz'X, hz'W⟩
      have hz'_img : inc z' ∈ φ '' O := himg.symm ▸ hz'_XW
      obtain ⟨u, huO, hu_eq⟩ := hz'_img
      have hψ_eq : ψ (inc z') = u := by rw [← hu_eq]; exact hleft u huO
      rw [hψ_eq] at hz't hz'u
      let t : Cn 1 := coord1InvCLM (u j₀)
      let u' : Cn r := dropCoordCLM j₀ u
      have ht_mem : t ∈ Metric.ball t₀ ε := hz't
      have hu'_mem : u' ∈ O' := hz'u
      have hE_tu' : E (t, u') = u := by
        rw [hE_eq]
        have ht0 : t 0 = u j₀ := by simp [t, coord1InvCLM]
        rw [ht0]
        exact insertCoord_dropCoordCLM j₀ u
      have hku : h_k u = 1 := by
        dsimp only [h_k, Function.comp_apply]
        change (φ u) k = 1
        rw [hu_eq]
        simp [inc, insertCoord, Fin.insertNth_apply_same]
      have hF_tu' : F (t, u') = 0 := by
        dsimp only [F]
        rw [hE_tu', hku, sub_self, map_zero]
      have ht_eq : t = t_star u' := (ht_iff u' hu'_mem t ht_mem).mp hF_tu'
      refine ⟨u', hu'_mem, ?_⟩
      dsimp only [φ']
      rw [← ht_eq, hE_tu', hu_eq]
      exact dropCoordCLM_insertCoord k 1 z'
  · intro u' hu'
    have hE_memO : E (t_star u', u') ∈ O := hsub (Set.mk_mem_prod (ht_maps hu') hu')
    dsimp only [ψ']
    rw [hφ_inc u' hu', hleft _ hE_memO, hE_eq, dropCoordCLM_insertCoord]

/-! ### Main Theorems -/

/-- Universal projective dimension lower bound for linear sections: when
`projDimWithBot Y = d` and `n - 1 ≤ d + (m - 1)`, every `S ∈ Gr(m, n)` satisfies
`d + m - n ≤ projDimWithBot (ℙ(S) ∩ Y)`. -/
theorem section_projDim_ge_universal {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (d : ℕ) (hd : projDimWithBot Y = (d : WithBot ℕ)) (hge : n - 1 ≤ d + (m - 1))
    (S : Gr m n) :
    ((d + m - n : ℕ) : WithBot ℕ) ≤ projDimWithBot (projOfSet (S : Set (Cn n)) ∩ Y) := by
  classical
  obtain ⟨P₀, hP₀, hd₀_dim⟩ := exists_max_minimalPrime_of_projDimWithBot hY hd
  have : P₀.IsPrime := hP₀.1.1
  have hP₀_hom : IsHomogIdeal P₀ := (isHomogIdeal_coneVanishingIdeal hY).2 P₀ hP₀
  obtain ⟨ℓ, hS_eq⟩ := AnalyticGerms.submodule_eq_iInf_ker_linear S.subspace S.finrank_eq
  obtain ⟨Qt, hQt_prime, hP₀_Qt, hJ_Qt, hQt_dim⟩ :=
    exists_prime_containing_homogPrime_and_linear hm1 hmn hge P₀ hP₀_hom hd₀_dim ℓ
  let g : Fin (n - m) → MvPolynomial (Fin n) ℂ := fun j => linearFormMvPoly (ℓ j)
  let J_S : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range g)
  let SY : Set (ProjCn n) := projOfSet (S : Set (Cn n)) ∩ Y
  have hSY_alg : IsProjectiveAlgebraicSet SY :=
    (isProjectiveAlgebraicSet_projOfSet_gr S).inter hY
  have hSY_loc : {x : Fin n → ℂ | Cn.mk x ∈ insert (0 : Cn n) (affineCone SY)} =
      MvPolynomial.zeroLocus ℂ (coneVanishingIdeal Y ⊔ J_S) := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    have hcone_S : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
      fun c _ z hz => S.subspace.smul_mem c hz
    have hiff_SY : Cn.mk x ∈ insert (0 : Cn n) (affineCone SY) ↔
        Cn.mk x ∈ insert (0 : Cn n) (affineCone Y) ∧ Cn.mk x ∈ (S : Set (Cn n)) := by
      by_cases hx0 : Cn.mk x = 0
      · simp only [hx0, Set.mem_insert_iff, true_or, true_and, true_iff]
        exact S.subspace.zero_mem
      · simp only [Set.mem_insert_iff, hx0, false_or, affineCone, Set.mem_ofPred_eq,
          Set.mem_inter_iff, SY]
        constructor
        · rintro ⟨_, hS_y, hY_y⟩
          refine ⟨⟨hx0, hY_y⟩, ?_⟩
          have hmem : Cn.mk x ∈ affineCone (projOfSet (S : Set (Cn n))) := ⟨hx0, hS_y⟩
          rw [affineCone_projOfSet_of_cone hcone_S] at hmem
          exact hmem.1
        · rintro ⟨⟨_, hY_y⟩, hxS⟩
          have hmem : Cn.mk x ∈ affineCone (projOfSet (S : Set (Cn n))) := by
            rw [affineCone_projOfSet_of_cone hcone_S]
            exact ⟨hxS, hx0⟩
          exact ⟨hx0, hmem.2, hY_y⟩
    have hiff_Y : Cn.mk x ∈ insert (0 : Cn n) (affineCone Y) ↔
        ∀ f ∈ coneVanishingIdeal Y, MvPolynomial.aeval x f = 0 := by
      rw [← mvZeroLocusCn_coneVanishingIdeal_self hY]
      simp only [mvZeroLocusCn, Set.mem_ofPred_eq, MvPolynomial.aeval_def,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    have hiff_S : Cn.mk x ∈ (S : Set (Cn n)) ↔
        ∀ f ∈ J_S, MvPolynomial.aeval x f = 0 := by
      change Cn.mk x ∈ (S.subspace : Set (Cn n)) ↔ _
      rw [hS_eq]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hx f hf
        have hle : J_S ≤ RingHom.ker (MvPolynomial.eval x) := by
          rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          change MvPolynomial.eval x (linearFormMvPoly (ℓ j)) = 0
          simpa using (eval_linearFormMvPoly (ℓ j) (Cn.mk x)).trans (hx j)
        simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
          hle hf
      · intro hx j
        have hev : MvPolynomial.eval (fun r => (Cn.mk x) r) (linearFormMvPoly (ℓ j)) = 0 := by
          simpa [g, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
            hx (g j) (Ideal.subset_span ⟨j, rfl⟩)
        rwa [eval_linearFormMvPoly] at hev
    rw [Set.mem_ofPred_eq, hiff_SY, hiff_Y, hiff_S]
    constructor
    · rintro ⟨h1, h2⟩ f hf
      rw [Submodule.mem_sup] at hf
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hf
      rw [map_add, h1 f₁ hf₁, h2 f₂ hf₂, add_zero]
    · intro h
      exact ⟨fun f hf => h f (Submodule.mem_sup_left hf),
        fun f hf => h f (Submodule.mem_sup_right hf)⟩
  have hSY_cone : coneVanishingIdeal SY = (coneVanishingIdeal Y ⊔ J_S).radical := by
    change MvPolynomial.vanishingIdeal ℂ
      {x : Fin n → ℂ | Cn.mk x ∈ insert (0 : Cn n) (affineCone SY)} = _
    rw [hSY_loc, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  have h_sup_le : coneVanishingIdeal Y ⊔ J_S ≤ Qt :=
    sup_le (hP₀.1.2.trans hP₀_Qt) hJ_Qt
  have hSY_le_Qt : coneVanishingIdeal SY ≤ Qt := by
    rw [hSY_cone]
    exact (Ideal.radical_mono h_sup_le).trans_eq hQt_prime.isRadical.radical
  obtain ⟨Q, hQ, hQ_le⟩ := Ideal.exists_minimalPrimes_le hSY_le_Qt
  have : Q.IsPrime := hQ.1.1
  have hQ_dim_ge : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Qt) ≤
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Q) :=
    Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (Ideal.quotientMap Qt (RingHom.id _) (by simpa using hQ_le)))
      (RingHom.strictMono_comap_of_surjective (Ideal.quotientMap_surjective Function.surjective_id))
  obtain ⟨d_Q, hd_Q, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ Q)
  have hk_le_dQ : d + m - n + 1 ≤ d_Q := by
    have h1 : ((d + m - n + 1 : ℕ) : WithBot ℕ∞) ≤ (d_Q : WithBot ℕ∞) :=
      hQt_dim.trans (hQ_dim_ge.trans_eq hd_Q)
    exact_mod_cast h1
  rw [projDimWithBot_eq_algebraic_dim hSY_alg]
  refine le_trans (WithBot.coe_le_coe.mpr (by omega : d + m - n ≤ d_Q - 1)) ?_
  refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨Q, hQ, d_Q, by omega, hd_Q, rfl⟩
  rintro _ ⟨P', hP', d', _, hd', rfl⟩
  have : P'.IsPrime := hP'.1.1
  have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P') ≤
      ringKrullDim (MvPolynomial (Fin n) ℂ) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P'))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  rw [hd', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
  have hdn : d' ≤ n := by exact_mod_cast hle
  exact_mod_cast (by omega : d' - 1 ≤ n)

/-- Generic projective dimension upper bound for linear sections via `IncidenceVariety`. -/
theorem section_projDim_le_generic {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (d : ℕ) (hd : projDimWithBot Y = (d : WithBot ℕ)) (hge : n - 1 ≤ d + (m - 1)) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      ∀ S : Gr m n, S ∉ Z →
        projDimWithBot (projOfSet (S : Set (Cn n)) ∩ Y) ≤ ((d + m - n : ℕ) : WithBot ℕ) := by
  by_cases hmn_eq : m = n
  · subst hmn_eq
    refine ⟨∅, ProjectiveGeneric.isProperZariskiClosed_empty le_rfl, fun S _ => ?_⟩
    have hS_top : S.subspace = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [S.finrank_eq]; simp [Cn])
    have hproj_univ : projOfSet (S : Set (Cn m)) = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      refine ⟨y.rep, y.rep_nonzero, ?_, ?_⟩
      · change y.rep ∈ S.subspace
        rw [hS_top]
        exact Submodule.mem_top
      · exact ProjCn.mk_rep y
    rw [hproj_univ, Set.univ_inter, hd, Nat.add_sub_cancel]
  · have hm_lt : m < n := lt_of_le_of_ne hmn hmn_eq
    have hn_m_le_d : n - m ≤ d := by omega
    obtain ⟨Z, hZ_prop, hZ_fib⟩ :=
      incidence_generic_fibre_dim_le hm1 hm_lt hY hd.le hn_m_le_d
    refine ⟨Z, hZ_prop, fun S hS => ?_⟩
    unfold projDimWithBot
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨y, _, hman_y⟩ := hr
    obtain ⟨k, c, z₀', hc0, hc_eq⟩ := exists_insertCoord_smul' y.rep y.rep_nonzero
    let X_SY : Set (Cn n) := affineCone (projOfSet (S : Set (Cn n)) ∩ Y)
    have hcone_SY : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X_SY, t • z ∈ X_SY := fun t ht z hz =>
      (affineCone_smul_iff _ ht z).mpr hz
    have hman_slice_pt : IsComplexManifoldAt (r + 1) X_SY (insertCoord k 1 z₀') := by
      rw [← hc_eq]
      exact (isComplexManifoldAt_smul_iff hc0 (fun z => affineCone_smul_iff _ hc0 z) y.rep).mp
        hman_y
    have hman_slice :
        IsComplexManifoldAt r {z' : Cn (n - 1) | insertCoord k 1 z' ∈ X_SY} z₀' :=
      slice_isComplexManifoldAt_of_cone k z₀' hcone_SY hman_slice_pt
    have hle_alg := affine_isComplexManifoldAt_le_algDim hman_slice
    exact hle_alg.trans (hZ_fib S hS k)

/-- Standard-library theorem discharging `Catlin.Cited.projectiveGeneric_core_c`:
when `projDimWithBot Y = d` and `n - 1 ≤ d + (m - 1)`, for every `S ∈ Gr(m, n)` outside a
`ProjectiveGeneric.IsProperZariskiClosed` subset `Z`, `projDimWithBot (ℙ(S) ∩ Y) = d + m - n`. -/
theorem projectiveGeneric_core_c_std {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (d : ℕ) (hd : projDimWithBot Y = (d : WithBot ℕ)) (hge : n - 1 ≤ d + (m - 1)) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      ∀ S : Gr m n, S ∉ Z →
        projDimWithBot (projOfSet (S : Set (Cn n)) ∩ Y) = ((d + m - n : ℕ) : WithBot ℕ) := by
  obtain ⟨Z, hZ_prop, hZ_le⟩ := section_projDim_le_generic hm1 hmn hY d hd hge
  exact ⟨Z, hZ_prop, fun S hS =>
    le_antisymm (hZ_le S hS) (section_projDim_ge_universal hm1 hmn hY d hd hge S)⟩

end Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim
