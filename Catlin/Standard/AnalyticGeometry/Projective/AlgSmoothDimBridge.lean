import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.Holomorphic.RiemannExtension

/-!
# Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge

Bridge between algebraic Krull dimension of homogeneous ideals (`coneVanishingIdeal`),
complex-manifold dimension (`projDimWithBot`, `IsComplexManifoldAt`), pure dimension
(`IsPureProjAlgebraicSet`), and Jacobian regularity/singular loci for projective algebraic sets,
without using Weierstrass preparation.

Supporting infrastructure for `pf-p10-proj-algDimBridge` and downstream `Projective` modules.

## Main declarations

* `affineVanishingIdeal`, `affineAlgDimWithBot`, `coneVanishingIdeal`, `projAlgDimWithBot`,
  `IsHomogIdeal`, `mvZeroLocusCn`.
* `homogeneous_minimalPrimes_of_homogeneous`, `isHomogIdeal_coneVanishingIdeal`.
* `ringKrullDim_eq_of_injective_isIntegral`, `dim_eq_trdeg_of_fg_domain`,
  `linear_noether_normalization`, `noether_normalization_fg_domain`.
* `prime_locus_isIrreducibleAnalyticGerm_dim`, `affine_isComplexManifoldAt_le_algDim`.
* `projDimWithBot_eq_algebraic_dim` (target of `pf-p10-proj-algDimBridge`).
* `isPureProjAlgebraicSet_iff_minimalPrimes_dim`, `exists_singularLocus_of_pure`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.Holomorphic

namespace Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge

/-! ### Core definitions -/

/-- Vanishing ideal in `ℂ[z₁, …, zₙ]` of an affine subset `V ⊆ ℂⁿ`. -/
noncomputable def affineVanishingIdeal {N : ℕ} (V : Set (Cn N)) :
    Ideal (MvPolynomial (Fin N) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ {x : Fin N → ℂ | Cn.mk x ∈ V}

/-- Algebraic Krull dimension (`WithBot ℕ`) of `V ⊆ ℂⁿ` via minimal primes of its vanishing ideal. -/
noncomputable def affineAlgDimWithBot {N : ℕ} (V : Set (Cn N)) : WithBot ℕ :=
  sSup {k : WithBot ℕ | ∃ P ∈ (affineVanishingIdeal V).minimalPrimes,
    ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin N) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧
      k = (d : WithBot ℕ)}

/-- Homogeneous vanishing ideal in `ℂ[z₁, …, zₙ]` of the affine cone `insert 0 (affineCone Y)` of
`Y ⊆ ℙ(ℂⁿ)`. -/
noncomputable def coneVanishingIdeal {n : ℕ} (Y : Set (ProjCn n)) :
    Ideal (MvPolynomial (Fin n) ℂ) :=
  affineVanishingIdeal (insert (0 : Cn n) (affineCone Y))

/-- Algebraic projective dimension (`WithBot ℕ`) of `Y ⊆ ℙ(ℂⁿ)`: `max (dim(ℂ[X]/P) - 1)` over
minimal primes `P` of `coneVanishingIdeal Y` with `dim(ℂ[X]/P) ≥ 1` (`⊥` when none exist). -/
noncomputable def projAlgDimWithBot {n : ℕ} (Y : Set (ProjCn n)) : WithBot ℕ :=
  sSup {k : WithBot ℕ | ∃ P ∈ (coneVanishingIdeal Y).minimalPrimes,
    ∃ d : ℕ, 1 ≤ d ∧ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧
      k = ((d - 1 : ℕ) : WithBot ℕ)}

/-- An ideal of `ℂ[z₁, …, zₙ]` is homogeneous if it is closed under taking homogeneous components. -/
def IsHomogIdeal {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I

/-- Zero locus in `Cn N` (`ℂᴺ`) of an ideal `I ≤ ℂ[z₁, …, zₙ]`. -/
def mvZeroLocusCn {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) : Set (Cn N) :=
  {z : Cn N | ∀ f ∈ I, MvPolynomial.eval (fun j => z j) f = 0}

/-! ### 1. Homogeneous minimal primes -/

private lemma homogeneousComponent_zero_poly {N : ℕ} (d : ℕ) :
    MvPolynomial.homogeneousComponent d (0 : MvPolynomial (Fin N) ℂ) = 0 := by
  ext m
  simp

private lemma homogeneousComponent_add {N : ℕ} (d : ℕ) (f g : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.homogeneousComponent d (f + g) =
      MvPolynomial.homogeneousComponent d f + MvPolynomial.homogeneousComponent d g := by
  ext m
  have hL : (f + g).coeff m = f.coeff m + g.coeff m := by
    have h := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) m
    rw [Finsupp.add_apply] at h
    exact h
  have hR : (MvPolynomial.homogeneousComponent d f +
      MvPolynomial.homogeneousComponent d g).coeff m =
      (MvPolynomial.homogeneousComponent d f).coeff m +
        (MvPolynomial.homogeneousComponent d g).coeff m := by
    have h := DFunLike.congr_fun
      (AddMonoidAlgebra.coeff_add (MvPolynomial.homogeneousComponent d f)
        (MvPolynomial.homogeneousComponent d g)) m
    rw [Finsupp.add_apply] at h
    exact h
  rw [MvPolynomial.coeff_homogeneousComponent, hL, hR,
    MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> ring

private lemma homogeneousComponent_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℂ) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (∑ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.homogeneousComponent d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogeneousComponent_zero_poly]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homogeneousComponent_add, ih]

private lemma homogeneousComponent_mul_eq {N : ℕ} (d : ℕ) (f g : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.homogeneousComponent d (f * g) =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if d = i + j then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0 := by
  conv_lhs =>
    rw [← MvPolynomial.sum_homogeneousComponent f, ← MvPolynomial.sum_homogeneousComponent g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, homogeneousComponent_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : (MvPolynomial.homogeneousComponent i f *
      MvPolynomial.homogeneousComponent j g).IsHomogeneous (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
  exact MvPolynomial.homogeneousComponent_of_mem hij

private noncomputable def homogCore {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℂ)) :
    Ideal (MvPolynomial (Fin N) ℂ) where
  carrier := {f | ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ P}
  zero_mem' d := by
    rw [homogeneousComponent_zero_poly]
    exact P.zero_mem
  add_mem' {f g} hf hg d := by
    rw [homogeneousComponent_add]
    exact P.add_mem (hf d) (hg d)
  smul_mem' c {f} hf d := by
    rw [smul_eq_mul, homogeneousComponent_mul_eq]
    refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
    split_ifs
    · exact P.mul_mem_left _ (hf j)
    · exact P.zero_mem

private lemma homogCore_le {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℂ)) : homogCore P ≤ P := by
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  exact P.sum_mem fun d _ => hf d

private lemma homogCore_isPrime {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℂ)) [hP : P.IsPrime] :
    (homogCore P).IsPrime := by
  refine ⟨fun h => hP.ne_top (top_unique (h ▸ homogCore_le P)), fun {f g} hfg => ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hf, hg⟩ := hnot
  change ¬ ∀ d, MvPolynomial.homogeneousComponent d f ∈ P at hf
  change ¬ ∀ d, MvPolynomial.homogeneousComponent d g ∈ P at hg
  push Not at hf hg
  classical
  let d₁ := Nat.find hf
  let d₂ := Nat.find hg
  have hd₁ : MvPolynomial.homogeneousComponent d₁ f ∉ P := Nat.find_spec hf
  have hd₂ : MvPolynomial.homogeneousComponent d₂ g ∉ P := Nat.find_spec hg
  have hd₁_le : d₁ ≤ f.totalDegree := by
    by_contra hlt
    apply hd₁
    rw [MvPolynomial.homogeneousComponent_eq_zero d₁ f (Nat.lt_of_not_le hlt)]
    exact P.zero_mem
  have hd₂_le : d₂ ≤ g.totalDegree := by
    by_contra hlt
    apply hd₂
    rw [MvPolynomial.homogeneousComponent_eq_zero d₂ g (Nat.lt_of_not_le hlt)]
    exact P.zero_mem
  have hmem : MvPolynomial.homogeneousComponent (d₁ + d₂) (f * g) ∈ P := hfg (d₁ + d₂)
  rw [homogeneousComponent_mul_eq] at hmem
  let F : ℕ → ℕ → MvPolynomial (Fin N) ℂ := fun i j =>
    if d₁ + d₂ = i + j then
      MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
    else 0
  have hrest : (∑ i ∈ Finset.range (f.totalDegree + 1),
      ∑ j ∈ Finset.range (g.totalDegree + 1),
        if i = d₁ ∧ j = d₂ then 0 else F i j) ∈ P := by
    refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
    by_cases hij : i = d₁ ∧ j = d₂
    · simp [hij, P.zero_mem]
    · simp only [hij, ↓reduceIte, F]
      split_ifs with heq
      · have hlt : i < d₁ ∨ j < d₂ := by omega
        rcases hlt with hi | hj
        · exact P.mul_mem_right _ (by simpa using Nat.find_min hf hi)
        · exact P.mul_mem_left _ (by simpa using Nat.find_min hg hj)
      · exact P.zero_mem
  have hsplit : (∑ i ∈ Finset.range (f.totalDegree + 1),
      ∑ j ∈ Finset.range (g.totalDegree + 1), F i j) =
      MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g +
        (∑ i ∈ Finset.range (f.totalDegree + 1),
          ∑ j ∈ Finset.range (g.totalDegree + 1),
            if i = d₁ ∧ j = d₂ then 0 else F i j) := by
    have hpt : ∀ i, (∑ j ∈ Finset.range (g.totalDegree + 1), F i j) =
        (∑ j ∈ Finset.range (g.totalDegree + 1),
          if i = d₁ ∧ j = d₂ then F d₁ d₂ else 0) +
        (∑ j ∈ Finset.range (g.totalDegree + 1),
          if i = d₁ ∧ j = d₂ then 0 else F i j) := fun i => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = d₁ ∧ j = d₂
      · simp [hij]
      · simp [hij]
    have houter : (∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1), F i j) =
        (∑ i ∈ Finset.range (f.totalDegree + 1),
          ∑ j ∈ Finset.range (g.totalDegree + 1),
            if i = d₁ ∧ j = d₂ then F d₁ d₂ else 0) +
        (∑ i ∈ Finset.range (f.totalDegree + 1),
          ∑ j ∈ Finset.range (g.totalDegree + 1),
            if i = d₁ ∧ j = d₂ then 0 else F i j) := by
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [houter]
    congr 1
    have hd₁_mem : d₁ ∈ Finset.range (f.totalDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hd₁_le)
    have hd₂_mem : d₂ ∈ Finset.range (g.totalDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hd₂_le)
    rw [Finset.sum_eq_single d₁ (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])
      (fun h => False.elim (h hd₁_mem))]
    rw [Finset.sum_eq_single d₂ (fun j _ hj => by simp [hj])
      (fun h => False.elim (h hd₂_mem))]
    simp [F]
  change (∑ i ∈ Finset.range (f.totalDegree + 1),
      ∑ j ∈ Finset.range (g.totalDegree + 1), F i j) ∈ P at hmem
  rw [hsplit] at hmem
  have hprod : MvPolynomial.homogeneousComponent d₁ f *
      MvPolynomial.homogeneousComponent d₂ g ∈ P := by
    simpa [add_sub_cancel_right] using P.sub_mem hmem hrest
  exact (hP.mem_or_mem hprod).elim hd₁ hd₂

theorem homogeneous_minimalPrimes_of_homogeneous {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) ℂ)}
    (hgen : ∃ S : Set (MvPolynomial (Fin n) ℂ),
      (∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d) ∧ I = Ideal.span S) :
    IsHomogIdeal I.radical ∧ ∀ P ∈ I.minimalPrimes, IsHomogIdeal P := by
  obtain ⟨S, hShom, rfl⟩ := hgen
  have hmin : ∀ P ∈ (Ideal.span S).minimalPrimes, IsHomogIdeal P := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    have hSP : Ideal.span S ≤ P := hP.1.2
    have hS_core : Ideal.span S ≤ homogCore P := by
      rw [Ideal.span_le]
      intro f hf d
      obtain ⟨df, hdf⟩ := hShom f hf
      rw [MvPolynomial.homogeneousComponent_of_mem hdf]
      split_ifs
      · exact hSP (Ideal.subset_span hf)
      · exact P.zero_mem
    have hP_min : Minimal (fun q => q.IsPrime ∧ Ideal.span S ≤ q) P := hP
    have heq : homogCore P = P :=
      le_antisymm (homogCore_le P)
        (hP_min.le_of_le ⟨@homogCore_isPrime n P hPp, hS_core⟩ (homogCore_le P))
    intro f hf d
    change f ∈ P at hf
    rw [← heq] at hf
    exact hf d
  refine ⟨?_, hmin⟩
  intro f hf d
  rw [← Ideal.sInf_minimalPrimes] at hf ⊢
  rw [Ideal.mem_sInf] at hf ⊢
  intro P hP
  exact hmin P hP f (hf hP) d

theorem isHomogIdeal_coneVanishingIdeal {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    IsHomogIdeal (coneVanishingIdeal Y) ∧
      ∀ P ∈ (coneVanishingIdeal Y).minimalPrimes, IsHomogIdeal P := by
  obtain ⟨k, P, d, hhom, hXeq⟩ := hY.isHomogAlgebraicSet_insert_zero_affineCone
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range P)
  have hgen : ∃ S : Set (MvPolynomial (Fin n) ℂ),
      (∀ f ∈ S, ∃ deg : ℕ, f.IsHomogeneous deg) ∧ I = Ideal.span S :=
    ⟨Set.range P, by rintro _ ⟨i, rfl⟩; exact ⟨d i, hhom i⟩, rfl⟩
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
  rw [hcone_eq, Ideal.radical_minimalPrimes]
  exact homogeneous_minimalPrimes_of_homogeneous hgen

/-! ### 2. Krull dimension, transcendence degree, and linear Noether normalization -/

theorem ringKrullDim_eq_of_injective_isIntegral {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) :
    ringKrullDim R = ringKrullDim S := by
  algebraize [φ]
  have : Algebra.IsIntegral R S := ⟨hint⟩
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    refine iSup_le fun l => ?_
    have hbot : Ideal.under R (⊥ : Ideal S) ≤ l.head.asIdeal := by
      have h0 : Ideal.under R (⊥ : Ideal S) = ⊥ := by
        ext r
        change algebraMap R S r ∈ (⊥ : Ideal S) ↔ r ∈ (⊥ : Ideal R)
        simp only [Ideal.mem_bot, RingHom.algebraMap_toAlgebra, ← map_zero φ, hinj.eq_iff]
      rw [h0]
      exact bot_le
    obtain ⟨Q, -, hQp, hQover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S) hbot
    have : Q.LiesOver l.head.asIdeal := ⟨hQover.symm⟩
    obtain ⟨L, hLlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    exact hLlen ▸ le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ)
      (fun _ _ h => Ideal.IsIntegral.under_lt_under h)

private lemma trdeg_frac_eq_of_alg_frac {d : ℕ} {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)
    (hinj : Function.Injective ψ) (hint : ψ.toRingHom.IsIntegral) :
    Algebra.trdeg ℂ (FractionRing A) = (d : Cardinal) := by
  let P := MvPolynomial (Fin d) ℂ
  let K := FractionRing P
  let L := FractionRing A
  let g : P →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A L).comp ψ
  have hginj : Function.Injective g :=
    (IsFractionRing.injective A L).comp hinj
  let Φ : K →ₐ[ℂ] L := IsFractionRing.liftAlgHom hginj
  let : Algebra K L := Φ.toRingHom.toAlgebra
  have hcomp : Φ.toRingHom.comp (algebraMap P K) = (algebraMap A L).comp ψ.toRingHom := by
    apply RingHom.ext
    intro p
    change Φ (algebraMap P K p) = algebraMap A L (ψ p)
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hginj p
  have : IsScalarTower ℂ K L :=
    ⟨fun c k l => by
      have hk1 : c • k = algebraMap ℂ K c * k := Algebra.smul_def c k
      have hkl : ∀ (x : K) (y : L), x • y = Φ x * y := fun _ _ => rfl
      have hcl : ∀ (y : L), c • y = algebraMap ℂ L c * y := fun y => Algebra.smul_def c y
      rw [hkl, hkl, hk1, hcl, map_mul, Φ.commutes, mul_assoc]⟩
  have hKL_alg : Algebra.IsAlgebraic K L := by
    refine ⟨fun z => IsIntegral.isAlgebraic ?_⟩
    rw [← mem_integralClosure_iff]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    have hint_elt : ∀ x : A, (algebraMap A L x) ∈ integralClosure K L := by
      intro x
      rw [mem_integralClosure_iff]
      obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint x
      refine ⟨Q.map (algebraMap P K), hQ_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ (Φ.toRingHom.comp (algebraMap P K)) (algebraMap A L x) Q = 0
      rw [hcomp, ← Polynomial.hom_eval₂ Q ψ.toRingHom (algebraMap A L), hQ_ev, map_zero]
    rw [div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (hint_elt a) ?_
    have hb_int : IsIntegral K (algebraMap A L b) :=
      (mem_integralClosure_iff (R := K) (A := L)).mp (hint_elt b)
    exact (integralClosure K L).inv_mem_of_algebraic
      (x := ⟨algebraMap A L b, hint_elt b⟩) hb_int.isAlgebraic
  have hPK_alg : Algebra.IsAlgebraic P K := by
    refine ⟨fun x => ?_⟩
    rw [IsFractionRing.isAlgebraic_iff P K K]
    exact Algebra.IsAlgebraic.isAlgebraic x
  have : FaithfulSMul ℂ P :=
    (faithfulSMul_iff_algebraMap_injective ℂ P).mpr (RingHom.injective (algebraMap ℂ P))
  have : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).mpr (IsFractionRing.injective P K)
  have : FaithfulSMul ℂ K :=
    (faithfulSMul_iff_algebraMap_injective ℂ K).mpr (RingHom.injective (algebraMap ℂ K))
  have : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective K L).mpr (RingHom.injective (algebraMap K L))
  have htrd : Algebra.trdeg ℂ P = (d : Cardinal) := by
    simp [P, MvPolynomial.trdeg_of_isDomain]
  have hK : Algebra.trdeg ℂ K = (d : Cardinal) := by
    have h := trdeg_add_eq ℂ P (A := K)
    rw [trdeg_eq_zero_iff.mpr hPK_alg, add_zero, htrd] at h
    exact h.symm
  have hKL := lift_trdeg_add_eq ℂ K L
  rw [trdeg_eq_zero_iff.mpr hKL_alg, Cardinal.lift_zero, add_zero, hK, Cardinal.lift_natCast] at hKL
  exact Cardinal.lift_eq_nat_iff.mp hKL.symm

theorem dim_eq_trdeg_of_fg_domain {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧
      Algebra.trdeg ℂ (FractionRing A) = (d : Cardinal) := by
  obtain ⟨d, ψ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  refine ⟨d, ?_, trdeg_frac_eq_of_alg_frac ψ hinj hint⟩
  rw [← ringKrullDim_eq_of_injective_isIntegral ψ.toRingHom hinj hint,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]

private lemma poly_coeff_mul_natDegree_le {R : Type*} [CommSemiring R]
    {p q : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hx' : x.1 + x.2 = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hgt : m < x.1 ∨ n < x.2 := by
      by_contra hle
      rw [not_or, not_lt, not_lt] at hle
      exact hne (Prod.ext (by omega) (by omega))
    rcases hgt with hm | hn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hm), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn), mul_zero]
  · simp

private lemma poly_pow_natDegree_le_one {R : Type*} [CommSemiring R]
    {p : R[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (p ^ n).natDegree ≤ n ∧ (p ^ n).coeff n = (p.coeff 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact poly_coeff_mul_natDegree_le ih.1 hp |>.imp id (fun h => by rw [h, ih.2])

private lemma poly_prod_natDegree_le {R ι : Type*} [CommSemiring R]
    (t : Finset ι) (p : ι → R[X]) (d : ι → ℕ)
    (hp : ∀ i ∈ t, (p i).natDegree ≤ d i) :
    (∏ i ∈ t, p i).natDegree ≤ ∑ i ∈ t, d i ∧
      (∏ i ∈ t, p i).coeff (∑ i ∈ t, d i) = ∏ i ∈ t, (p i).coeff (d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_le : (p a).natDegree ≤ d a := hp a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    exact poly_coeff_mul_natDegree_le ha_le hs.1 |>.imp id (fun h => by rw [h, hs.2])

private lemma linear_noether_poly_lift {m : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    (j₀ : Fin (m + 1)) (w : Fin (m + 1) → ℂ) (hwj₀ : w j₀ = 1)
    (G : MvPolynomial (Fin (m + 1)) ℂ)
    (hwG : MvPolynomial.eval w (MvPolynomial.homogeneousComponent G.totalDegree G) ≠ 0)
    (φ₀ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B)
    (φ₁ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B)
    (hrel : ∀ r : Fin m, φ₁ (MvPolynomial.X r) =
      φ₀ (MvPolynomial.X (j₀.succAbove r)) -
        w (j₀.succAbove r) • φ₀ (MvPolynomial.X j₀))
    (hGker : φ₀ G = 0) :
    φ₁.toRingHom.IsIntegralElem (φ₀ (MvPolynomial.X j₀)) := by
  let R := MvPolynomial (Fin m) ℂ
  let k := G.totalDegree
  let Gtop := MvPolynomial.homogeneousComponent k G
  let a : Fin (m + 1) → R := j₀.insertNth 0 MvPolynomial.X
  let g : Fin (m + 1) → R[X] := fun j =>
    Polynomial.C (a j) + Polynomial.C (MvPolynomial.C (w j)) * Polynomial.X
  let σ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] R[X] := MvPolynomial.aeval g
  let H : R[X] := σ G
  have hg_deg : ∀ j, (g j).natDegree ≤ 1 := fun j =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hg_c1 : ∀ j, (g j).coeff 1 = MvPolynomial.C (w j) := fun j => by
    simp [g]
  have hmon_deg : ∀ (s : Fin (m + 1) →₀ ℕ) (c : ℂ),
      (σ (MvPolynomial.monomial s c)).natDegree ≤ s.degree ∧
        (σ (MvPolynomial.monomial s c)).coeff s.degree =
          MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.monomial s c)) := by
    intro s c
    have hσ : σ (MvPolynomial.monomial s c) =
        Polynomial.C (MvPolynomial.C c) * ∏ j ∈ s.support, (g j) ^ s j := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd, Finsupp.prod]
      have halgC : algebraMap ℂ R[X] c = Polynomial.C (MvPolynomial.C c) := rfl
      rw [halgC]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, MvPolynomial.aeval_X]
    rw [hσ]
    have hprod := poly_prod_natDegree_le s.support (fun j => (g j) ^ s j) (fun j => s j)
      fun j _ => (poly_pow_natDegree_le_one (hg_deg j) (s j)).1
    have hsum : ∑ j ∈ s.support, s j = s.degree := rfl
    rw [hsum] at hprod
    have hmul := poly_coeff_mul_natDegree_le (p := Polynomial.C (MvPolynomial.C c)) (m := 0)
      (by simp) hprod.1
    rw [zero_add] at hmul
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, Polynomial.coeff_C_zero, hprod.2]
    have hpowc : ∏ j ∈ s.support, ((g j) ^ s j).coeff (s j) =
        ∏ j ∈ s.support, MvPolynomial.C (w j ^ s j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(poly_pow_natDegree_le_one (hg_deg j) (s j)).2, hg_c1 j, ← map_pow]
    rw [hpowc, ← map_prod, ← map_mul, MvPolynomial.eval_monomial]
    rfl
  have hH_sum : H = ∑ s ∈ G.support, σ (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => dsimp [H]; rw [MvPolynomial.as_sum G, map_sum]
  have hH_deg : H.natDegree ≤ k := by
    rw [hH_sum]
    have hsub_deg : ∀ t : Finset (Fin (m + 1) →₀ ℕ), t ⊆ G.support →
        (∑ s ∈ t, σ (MvPolynomial.monomial s (G.coeff s))).natDegree ≤ k := by
      classical
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (hmon_deg a (G.coeff a)).1.trans
            (Finset.le_sup (f := Finsupp.degree) (ht (Finset.mem_insert_self a t)))
        · exact ih (fun x hx => ht (Finset.mem_insert_of_mem hx))
    exact hsub_deg G.support Finset.Subset.rfl
  have hH_ck : H.coeff k = MvPolynomial.C (MvPolynomial.eval w Gtop) := by
    rw [hH_sum, Polynomial.finsetSum_coeff]
    have hGtop_eq : (MvPolynomial.C (MvPolynomial.eval w Gtop) : R) =
        ∑ s ∈ G.support, if s.degree = k then
          (MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.monomial s (G.coeff s))) : R)
        else 0 := by
      dsimp [Gtop]
      rw [MvPolynomial.homogeneousComponent_apply k G, map_sum, map_sum, Finset.sum_filter]
    rw [hGtop_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg_le : s.degree ≤ k := Finset.le_sup (f := Finsupp.degree) hs
    by_cases hsk : s.degree = k
    · simp only [hsk, ↓reduceIte]
      rw [← hsk]
      exact (hmon_deg s (G.coeff s)).2
    · simp only [hsk, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hmon_deg s (G.coeff s)).1.trans_lt (lt_of_le_of_ne hdeg_le hsk))
  let cLead : ℂ := MvPolynomial.eval w Gtop
  have hcLead0 : cLead ≠ 0 := hwG
  have H_monic : (Polynomial.C (MvPolynomial.C cLead⁻¹) * H).Monic := by
    have hH_nat : H.natDegree = k :=
      le_antisymm hH_deg (Polynomial.le_natDegree_of_ne_zero (by
        rw [hH_ck, ne_eq, MvPolynomial.C_eq_zero]; exact hcLead0))
    have hH_lead : H.leadingCoeff = MvPolynomial.C cLead := by
      rw [Polynomial.leadingCoeff, hH_nat, hH_ck]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' (by
      rw [Polynomial.leadingCoeff_C, hH_lead, ← map_mul, inv_mul_cancel₀ hcLead0, map_one]
      exact one_ne_zero)]
    rw [Polynomial.leadingCoeff_C, hH_lead, ← map_mul, inv_mul_cancel₀ hcLead0, map_one]
  have hev_eq : ∀ p : MvPolynomial (Fin (m + 1)) ℂ,
      Polynomial.eval₂ φ₁.toRingHom (φ₀ (MvPolynomial.X j₀)) (σ p) = φ₀ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change Polynomial.eval₂ φ₁.toRingHom (φ₀ (MvPolynomial.X j₀)) (σ (algebraMap ℂ _ c)) =
        φ₀ (algebraMap ℂ _ c)
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ R R[X],
        Polynomial.algebraMap_eq, Polynomial.eval₂_C]
      change φ₁ (algebraMap ℂ R c) = algebraMap ℂ B c
      rw [φ₁.commutes]
    | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p i ihp =>
      simp only [map_mul, Polynomial.eval₂_mul, ihp]
      congr 1
      rcases eq_or_ne i j₀ with rfl | hne
      · simp [σ, g, a, Fin.insertNth_apply_same, hwj₀]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [σ, MvPolynomial.aeval_X, g, a, Fin.insertNth_apply_succAbove,
          Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrel r]
        change (φ₀ (MvPolynomial.X (j₀.succAbove r)) - w (j₀.succAbove r) • φ₀ (MvPolynomial.X j₀)) +
          φ₁ (algebraMap ℂ R (w (j₀.succAbove r))) * φ₀ (MvPolynomial.X j₀) =
          φ₀ (MvPolynomial.X (j₀.succAbove r))
        rw [φ₁.commutes, Algebra.smul_def]
        ring
  refine ⟨Polynomial.C (MvPolynomial.C cLead⁻¹) * H, H_monic, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hev_eq G, hGker, mul_zero]

private lemma linear_noether_aux {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hP : P.IsPrime] :
    ∀ (m : ℕ) (π₀ : Cn n →L[ℂ] Cn m) (L₀ : Fin m → MvPolynomial (Fin n) ℂ),
      Function.Surjective π₀ →
      (∀ i : Fin m, (L₀ i).IsHomogeneous 1 ∧
        ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L₀ i) = (π₀ z) i) →
      ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L₀)).toRingHom.IsIntegral →
      ∃ (d : ℕ) (π : Cn n →L[ℂ] Cn d) (L : Fin d → MvPolynomial (Fin n) ℂ),
        d ≤ m ∧ Function.Surjective π ∧
        (∀ i : Fin d, (L i).IsHomogeneous 1 ∧
          ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i) ∧
        let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
          (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)
        Function.Injective ψ ∧ ψ.toRingHom.IsIntegral := by
  intro m
  induction m with
  | zero =>
    intro π₀ L₀ hsurj₀ hL₀ hint₀
    refine ⟨0, π₀, L₀, le_rfl, hsurj₀, hL₀, ?_, hint₀⟩
    have hnt : Nontrivial (MvPolynomial (Fin n) ℂ ⧸ P) :=
      Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    let e := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    intro a b hab
    have ha : ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L₀)) a =
        algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P) (e a) := by
      have h1 : a = MvPolynomial.C (e a) := by
        simpa [e] using (e.symm_apply_apply a).symm
      conv_lhs => rw [h1]
      simp
    have hb : ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L₀)) b =
        algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P) (e b) := by
      have h1 : b = MvPolynomial.C (e b) := by
        simpa [e] using (e.symm_apply_apply b).symm
      conv_lhs => rw [h1]
      simp
    rw [ha, hb] at hab
    exact e.injective ((algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P)).injective hab)
  | succ m ih =>
    intro π₀ L₀ hsurj₀ hL₀ hint₀
    let φ₀ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
      (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L₀)
    by_cases hinj₀ : Function.Injective φ₀
    · exact ⟨m + 1, π₀, L₀, le_rfl, hsurj₀, hL₀, hinj₀, hint₀⟩
    · have hker : ∃ G : MvPolynomial (Fin (m + 1)) ℂ, G ≠ 0 ∧ φ₀ G = 0 := by
        by_contra hall
        push Not at hall
        apply hinj₀
        intro a b hab
        rw [← sub_eq_zero]
        by_contra hne
        exact hall (a - b) hne (by rw [map_sub, hab, sub_self])
      obtain ⟨G, hG0, hGker⟩ := hker
      let k := G.totalDegree
      have hGsupp : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG0
      obtain ⟨c₀, hc₀_mem, hc₀_deg⟩ := Finset.exists_mem_eq_sup G.support hGsupp Finsupp.degree
      let Gtop := MvPolynomial.homogeneousComponent k G
      have hGtop0 : Gtop ≠ 0 := by
        intro h0
        have hcoeff : Gtop.coeff c₀ = 0 := by rw [h0]; simp
        have hc_deg : c₀.degree = k := hc₀_deg.symm
        simp [Gtop, MvPolynomial.coeff_homogeneousComponent, hc_deg] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hc₀_mem) hcoeff
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hsupp0 : ∀ s ∈ G.support, s = 0 := fun s hs => by
          have hdeg : s.degree = 0 := by
            have hle := Finset.le_sup (f := Finsupp.degree) hs
            change s.degree ≤ k at hle
            omega
          ext j
          by_cases hj0 : s j = 0
          · exact hj0
          · have hle : s j ≤ s.degree :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj0)
            exact absurd (Nat.eq_zero_of_le_zero (hle.trans hdeg.le)) hj0
        have hGeq : G = MvPolynomial.C (G.coeff 0) := by
          ext s
          by_cases hs : s = 0
          · subst hs; simp
          · have hnot : s ∉ G.support := fun hmem => hs (hsupp0 s hmem)
            rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C]
            simp [Ne.symm hs]
        have hcne : G.coeff 0 ≠ 0 := by
          intro hc
          apply hG0
          rw [hGeq, hc, map_zero]
        have hnt : Nontrivial (MvPolynomial (Fin n) ℂ ⧸ P) :=
          Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
        have h0 : algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P) (G.coeff 0) = 0 := by
          rw [hGeq] at hGker
          change φ₀ (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ) (G.coeff 0)) = 0 at hGker
          rw [φ₀.commutes] at hGker
          exact hGker
        exact hcne ((algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P)).injective (h0.trans (map_zero _).symm))
      obtain ⟨v, hv⟩ := mvPolynomial_exists_eval_ne_zero_cn hGtop0
      have hv0 : ∃ j₀ : Fin (m + 1), v j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hhom : Gtop.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k G
        have hsm := isHomogeneous_eval_smul hhom 0 (0 : Cn (m + 1))
        rw [smul_zero, zero_pow (Nat.pos_iff_ne_zero.mp hk_pos), zero_mul] at hsm
        apply hv
        have heq0 : (fun j => v j) = (fun j => ((0 : Cn (m + 1)) j)) :=
          funext fun j => by simpa using hall j
        rw [heq0]
        exact hsm
      obtain ⟨j₀, hvj₀⟩ := hv0
      let w : Fin (m + 1) → ℂ := fun j => v j / v j₀
      have hwj₀ : w j₀ = 1 := div_self hvj₀
      have hGtop_w : MvPolynomial.eval w Gtop ≠ 0 := by
        have hsm := isHomogeneous_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k G)
          ((v j₀)⁻¹) v
        have hsm' : MvPolynomial.eval w Gtop = (v j₀)⁻¹ ^ k * MvPolynomial.eval (fun j => v j) Gtop := by
          simpa [w, div_eq_inv_mul] using hsm
        rw [hsm']
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hvj₀)) hv
      let L₁ : Fin m → MvPolynomial (Fin n) ℂ := fun i =>
        L₀ (j₀.succAbove i) - MvPolynomial.C (w (j₀.succAbove i)) * L₀ j₀
      let π₁Lin : Cn n →ₗ[ℂ] Cn m :=
        { toFun := fun z => Cn.mk fun i => (π₀ z) (j₀.succAbove i) - w (j₀.succAbove i) * (π₀ z) j₀
          map_add' := fun x y => by ext i; simp [mul_add]; ring
          map_smul' := fun c x => by ext i; simp [smul_eq_mul]; ring }
      let π₁ : Cn n →L[ℂ] Cn m :=
        { toLinearMap := π₁Lin
          cont := π₁Lin.continuous_of_finiteDimensional }
      have hsurj₁ : Function.Surjective π₁ := by
        intro y
        let yLift : Cn (m + 1) := Cn.mk (j₀.insertNth 0 fun i => y i)
        obtain ⟨z, hz⟩ := hsurj₀ yLift
        refine ⟨z, ?_⟩
        ext i
        change (π₀ z) (j₀.succAbove i) - w (j₀.succAbove i) * (π₀ z) j₀ = y i
        rw [hz]
        simp [yLift, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hL₁ : ∀ i : Fin m, (L₁ i).IsHomogeneous 1 ∧
          ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L₁ i) = (π₁ z) i := by
        intro i
        refine ⟨(hL₀ (j₀.succAbove i)).1.sub
          (MvPolynomial.IsHomogeneous.C_mul (hL₀ j₀).1 _), fun z => ?_⟩
        simp [L₁, π₁, π₁Lin, (hL₀ _).2 z]
      let φ₁ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
        (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L₁)
      have hint₁ : φ₁.toRingHom.IsIntegral := by
        let R := MvPolynomial (Fin m) ℂ
        let B := MvPolynomial (Fin n) ℂ ⧸ P
        have hj₀_int : φ₁.toRingHom.IsIntegralElem (φ₀ (MvPolynomial.X j₀)) :=
          linear_noether_poly_lift j₀ w hwj₀ G hGtop_w φ₀ φ₁ (fun r => by
            simp only [φ₀, φ₁, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
              L₁, map_sub, map_mul, Ideal.Quotient.mkₐ_eq_mk]
            show (Ideal.Quotient.mk P) (L₀ (j₀.succAbove r)) -
                algebraMap ℂ B (w (j₀.succAbove r)) * (Ideal.Quotient.mk P) (L₀ j₀) =
              (Ideal.Quotient.mk P) (L₀ (j₀.succAbove r)) -
                w (j₀.succAbove r) • (Ideal.Quotient.mk P) (L₀ j₀)
            rw [← Algebra.smul_def]) hGker
        let S : Subalgebra ℂ B := φ₀.range
        let α : R →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
          MvPolynomial.aeval fun i =>
            MvPolynomial.X (j₀.succAbove i) -
              MvPolynomial.C (w (j₀.succAbove i)) * MvPolynomial.X j₀
        have hcomp_α : φ₁ = φ₀.comp α := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [α, φ₀, φ₁, L₁]
        let φ₁' : R →ₐ[ℂ] S :=
          { toFun := fun p => ⟨φ₁ p, ⟨α p, by rw [hcomp_α]; rfl⟩⟩
            map_one' := Subtype.ext (map_one φ₁)
            map_mul' := fun x y => Subtype.ext (map_mul φ₁ x y)
            map_zero' := Subtype.ext (map_zero φ₁)
            map_add' := fun x y => Subtype.ext (map_add φ₁ x y)
            commutes' := fun c => Subtype.ext (φ₁.commutes c) }
        have hint₁' : φ₁'.toRingHom.IsIntegral := by
          let : Algebra R S := φ₁'.toRingHom.toAlgebra
          have hj₀_S : IsIntegral R (⟨φ₀ (MvPolynomial.X j₀), ⟨MvPolynomial.X j₀, rfl⟩⟩ : S) := by
            obtain ⟨P_poly, hP_monic, hP_ev⟩ := hj₀_int
            refine ⟨P_poly, hP_monic, Subtype.ext ?_⟩
            change S.val.toRingHom (Polynomial.eval₂ φ₁'.toRingHom
              ⟨φ₀ (MvPolynomial.X j₀), ⟨MvPolynomial.X j₀, rfl⟩⟩ P_poly) = 0
            rw [Polynomial.hom_eval₂ P_poly φ₁'.toRingHom S.val.toRingHom]
            exact hP_ev
          have hu_int : ∀ u : MvPolynomial (Fin (m + 1)) ℂ,
              (⟨φ₀ u, ⟨u, rfl⟩⟩ : S) ∈ integralClosure R S := by
            intro u
            induction u using MvPolynomial.induction_on with
            | C c =>
              have heq : (⟨φ₀ (MvPolynomial.C c), ⟨MvPolynomial.C c, rfl⟩⟩ : S) =
                  algebraMap R S (MvPolynomial.C c) := Subtype.ext (by
                change φ₀ (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ) c) =
                  φ₁ (algebraMap ℂ R c)
                rw [φ₀.commutes, φ₁.commutes])
              rw [heq]
              exact algebraMap_mem _ _
            | add p q hp hq =>
              have heq : (⟨φ₀ (p + q), ⟨p + q, rfl⟩⟩ : S) =
                  ⟨φ₀ p, ⟨p, rfl⟩⟩ + ⟨φ₀ q, ⟨q, rfl⟩⟩ := Subtype.ext (map_add φ₀ p q)
              rw [heq]
              exact Subalgebra.add_mem _ hp hq
            | mul_X p j ihp =>
              have heq : (⟨φ₀ (p * MvPolynomial.X j), ⟨p * MvPolynomial.X j, rfl⟩⟩ : S) =
                  ⟨φ₀ p, ⟨p, rfl⟩⟩ * ⟨φ₀ (MvPolynomial.X j), ⟨MvPolynomial.X j, rfl⟩⟩ :=
                Subtype.ext (map_mul φ₀ p (MvPolynomial.X j))
              rw [heq]
              refine Subalgebra.mul_mem _ ihp ?_
              rw [mem_integralClosure_iff]
              rcases eq_or_ne j j₀ with rfl | hne
              · exact hj₀_S
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
                have hx_eq : (⟨φ₀ (MvPolynomial.X (j₀.succAbove r)),
                    ⟨MvPolynomial.X (j₀.succAbove r), rfl⟩⟩ : S) =
                    algebraMap R S (MvPolynomial.X r) +
                      algebraMap R S (MvPolynomial.C (w (j₀.succAbove r))) *
                        ⟨φ₀ (MvPolynomial.X j₀), ⟨MvPolynomial.X j₀, rfl⟩⟩ := by
                  ext
                  change φ₀ (MvPolynomial.X (j₀.succAbove r)) =
                    φ₁ (MvPolynomial.X r) +
                      φ₁ (algebraMap ℂ R (w (j₀.succAbove r))) * φ₀ (MvPolynomial.X j₀)
                  rw [φ₁.commutes]
                  simp only [φ₀, φ₁, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
                    Ideal.Quotient.mkₐ_eq_mk, L₁, map_sub, map_mul]
                  change (Ideal.Quotient.mk P) (L₀ (j₀.succAbove r)) =
                    ((Ideal.Quotient.mk P) (L₀ (j₀.succAbove r)) -
                      algebraMap ℂ B (w (j₀.succAbove r)) * (Ideal.Quotient.mk P) (L₀ j₀)) +
                    algebraMap ℂ B (w (j₀.succAbove r)) * (Ideal.Quotient.mk P) (L₀ j₀)
                  ring
                rw [hx_eq]
                exact IsIntegral.add isIntegral_algebraMap (IsIntegral.mul isIntegral_algebraMap hj₀_S)
          intro x
          obtain ⟨u, hu⟩ := x.2
          change IsIntegral R x
          rw [← mem_integralClosure_iff]
          have hxu : x = ⟨φ₀ u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
          rw [hxu]
          exact hu_int u
        have hintS : S.val.toRingHom.IsIntegral := by
          intro x
          obtain ⟨Q_poly, hQ_monic, hQ_ev⟩ := hint₀ x
          refine ⟨Q_poly.map φ₀.rangeRestrict.toRingHom, hQ_monic.map _, ?_⟩
          rw [Polynomial.eval₂_map]
          exact hQ_ev
        exact RingHom.IsIntegral.trans φ₁'.toRingHom S.val.toRingHom hint₁' hintS
      obtain ⟨d, π, L, hdm, hsurj, hL, hinj, hint⟩ := ih π₁ L₁ hsurj₁ hL₁ hint₁
      exact ⟨d, π, L, Nat.le_succ_of_le hdm, hsurj, hL, hinj, hint⟩

theorem linear_noether_normalization {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [P.IsPrime] :
    ∃ (d : ℕ) (π : Cn n →L[ℂ] Cn d) (L : Fin d → MvPolynomial (Fin n) ℂ),
      d ≤ n ∧ Function.Surjective π ∧
      (∀ i : Fin d, (L i).IsHomogeneous 1 ∧
        ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i) ∧
      let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
        (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)
      Function.Injective ψ ∧ ψ.toRingHom.IsIntegral := by
  refine linear_noether_aux P n (ContinuousLinearMap.id ℂ (Cn n)) MvPolynomial.X
    Function.surjective_id (fun i => ⟨MvPolynomial.isHomogeneous_X (R := ℂ) i, by simp⟩) ?_
  have hcomp : (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval MvPolynomial.X) =
      Ideal.Quotient.mkₐ ℂ P := by
    ext j; simp
  rw [hcomp]
  exact RingHom.isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ P)

theorem noether_normalization_fg_domain {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] {d : ℕ}
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    ∃ ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A,
      Function.Injective ψ ∧ ψ.toRingHom.IsIntegral := by
  obtain ⟨s, ψ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  have hs : ringKrullDim A = (s : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_injective_isIntegral ψ.toRingHom hinj hint,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]
  rw [hs] at hd
  have hsd : s = d := by
    norm_cast at hd
  subst hsd
  exact ⟨ψ, hinj, hint⟩

/-! ### 3. Prime cones, analytic irreducibility, and manifold dimension bounds -/

private lemma mvPolynomial_exists_eval_map_ne_zero_of_complex {E : Type*} [Field E] [Algebra ℂ E]
    {N : ℕ} {f : MvPolynomial (Fin N) E} (hf : f ≠ 0) :
    ∃ c : Fin N → ℂ, MvPolynomial.eval (fun j => algebraMap ℂ E (c j)) f ≠ 0 := by
  classical
  induction N with
  | zero =>
    have hf_eq : f = MvPolynomial.C (f.coeff 0) :=
      ((MvPolynomial.isEmptyAlgEquiv E (Fin 0)).symm_apply_apply f).symm
    have hc : f.coeff 0 ≠ 0 := fun h => hf (by rw [hf_eq, h, map_zero])
    exact ⟨Fin.elim0, by rw [hf_eq, MvPolynomial.eval_C]; exact hc⟩
  | succ N ih =>
    let p : (MvPolynomial (Fin N) E)[X] := MvPolynomial.finSuccEquiv E N f
    have hp0 : p ≠ 0 := fun h =>
      hf ((MvPolynomial.finSuccEquiv E N).injective (by simpa [p] using h))
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨c', hc'⟩ := ih hlc
    let v' : Fin N → E := fun j => algebraMap ℂ E (c' j)
    let ev : MvPolynomial (Fin N) E →+* E := MvPolynomial.eval v'
    let q : E[X] := p.map ev
    have hq0 : q ≠ 0 := by
      intro h
      have hcq : q.coeff p.natDegree = 0 := by rw [h]; simp
      rw [Polynomial.coeff_map] at hcq
      exact hc' hcq
    have hfin : (q.roots.toFinset : Set E).Finite := Finset.finite_toSet _
    have hinf : (Set.range (algebraMap ℂ E : ℂ → E)).Infinite :=
      Set.infinite_range_of_injective (RingHom.injective (algebraMap ℂ E))
    obtain ⟨_, ⟨c₀, rfl⟩, hc₀_not⟩ := hinf.sdiff hfin |>.nonempty
    have hc₀_ne : q.eval (algebraMap ℂ E c₀) ≠ 0 := fun hroot =>
      hc₀_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr hroot))
    have heval_eq : ∀ g : MvPolynomial (Fin (N + 1)) E,
        (MvPolynomial.finSuccEquiv E N g).eval₂ ev (algebraMap ℂ E c₀) =
          MvPolynomial.eval (fun j => algebraMap ℂ E (Fin.cons (α := fun _ => ℂ) c₀ c' j)) g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r =>
        rw [show MvPolynomial.C r = algebraMap E (MvPolynomial (Fin (N + 1)) E) r from rfl,
          AlgEquiv.commutes]
        change Polynomial.eval₂ ev (algebraMap ℂ E c₀) (Polynomial.C (MvPolynomial.C r)) =
          MvPolynomial.eval (fun j => algebraMap ℂ E (Fin.cons (α := fun _ => ℂ) c₀ c' j))
            (MvPolynomial.C r)
        simp [ev]
      | add g₁ g₂ h₁ h₂ =>
        simp only [map_add, Polynomial.eval₂_add, h₁, h₂]
      | mul_X g i ihg =>
        rw [map_mul, Polynomial.eval₂_mul, ihg, map_mul]
        congr 1
        cases i using Fin.cases with
        | zero =>
          rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X, MvPolynomial.eval_X, Fin.cons_zero]
        | succ j =>
          rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C, MvPolynomial.eval_X]
          simp [v']
    refine ⟨Fin.cons (α := fun _ => ℂ) c₀ c', ?_⟩
    rw [← heval_eq f]
    simpa [q, p, Polynomial.eval_map] using hc₀_ne

private lemma isHomogeneous_one_eq_sum {N : ℕ} {f : MvPolynomial (Fin N) ℂ}
    (hf : f.IsHomogeneous 1) :
    f = ∑ j : Fin N, MvPolynomial.C (f.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext s
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s.degree = 1
  · have hsupp1 : ∃ j : Fin N, s = Finsupp.single j 1 := by
      have hne : s.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : s = 0 := Finsupp.support_eq_empty.mp hemp
        rw [h0, map_zero] at hs
        exact one_ne_zero hs.symm
      obtain ⟨j, hj⟩ := hne
      have hsj : 1 ≤ s j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      have hle : s j ≤ s.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
      have hsj1 : s j = 1 := by omega
      refine ⟨j, Finsupp.ext fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [hsj1]
      · rw [Finsupp.single_eq_of_ne hkj]
        by_contra hne0
        have hk : k ∈ s.support := Finsupp.mem_support_iff.mpr hne0
        have hsk : 1 ≤ s k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)
        have h2 : s j + s k ≤ s.degree := by
          have hsub : ({j, k} : Finset (Fin N)) ⊆ s.support := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hj
            · rw [Finset.mem_singleton] at hx; subst hx; exact hk
          have hsum_sub := Finset.sum_le_sum_of_subset (f := fun x => s x) hsub
          rw [Finset.sum_pair (fun h => hkj h.symm)] at hsum_sub
          exact hsum_sub
        omega
    obtain ⟨j, rfl⟩ := hsupp1
    rw [Finset.sum_eq_single j]
    · simp [MvPolynomial.coeff_C_mul]
    · intro k _ hkj
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with heq
      · exfalso
        have hc := congrArg (fun u : Fin N →₀ ℕ => u j) heq
        simp [Finsupp.single_eq_same, hkj.symm] at hc
      · exact mul_zero _
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rw [hf.coeff_eq_zero hs]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with heq
    · exfalso; apply hs; rw [← heq, Finsupp.degree_single]
    · exact mul_zero _

private lemma mvPolynomial_eval_norm_le {d : ℕ} (a : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Cn d, ‖MvPolynomial.eval (fun i => t i) a‖ ≤ C * (1 + ‖t‖) ^ a.totalDegree := by
  refine ⟨∑ s ∈ a.support, ‖a.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  conv_lhs => rw [MvPolynomial.as_sum a, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [MvPolynomial.eval_monomial, norm_mul]
  have hprod : ‖∏ i ∈ s.support, (t i) ^ s i‖ ≤ (1 + ‖t‖) ^ a.totalDegree := by
    rw [norm_prod]
    calc ∏ i ∈ s.support, ‖(t i) ^ s i‖
        = ∏ i ∈ s.support, ‖t i‖ ^ s i := by simp [norm_pow]
      _ ≤ ∏ i ∈ s.support, (1 + ‖t‖) ^ s i := by
          gcongr with i
          exact (PiLp.norm_apply_le t i).trans (le_add_of_nonneg_left zero_le_one)
      _ = (1 + ‖t‖) ^ s.degree := by
          rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ (1 + ‖t‖) ^ a.totalDegree :=
          pow_le_pow_right₀ (by linarith [norm_nonneg t]) (Finset.le_sup (f := Finsupp.degree) hs)
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

private lemma poly_derivative_natDegree_le {R : Type*} [CommRing R] (p : R[X]) :
    p.derivative.natDegree ≤ p.natDegree - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

private lemma monic_derivative_natDegree {R : Type*} [CommRing R] [CharZero R]
    {p : R[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  apply le_antisymm (poly_derivative_natDegree_le p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hp.coeff_natDegree, one_mul,
    show ((p.natDegree - 1 : ℕ) : R) + 1 = ((p.natDegree - 1 + 1 : ℕ) : R) by push_cast; rfl]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma prime_param_minpoly_bridge {d : ℕ} {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B) (hinj : Function.Injective ψ)
    (hint : ψ.toRingHom.IsIntegral) (α₀ : B) :
    ∃ F : (MvPolynomial (Fin d) ℂ)[X],
      F.Monic ∧ F.eval₂ ψ.toRingHom α₀ = 0 ∧
      (∀ P_poly : (MvPolynomial (Fin d) ℂ)[X],
        P_poly.eval₂ ψ.toRingHom α₀ = 0 → F ∣ P_poly) := by
  let A₀ := MvPolynomial (Fin d) ℂ
  let : Algebra A₀ B := ψ.toRingHom.toAlgebra
  have : FaithfulSMul A₀ B :=
    (faithfulSMul_iff_algebraMap_injective A₀ B).mpr hinj
  have hα₀_int : IsIntegral A₀ α₀ := hint α₀
  refine ⟨minpoly A₀ α₀, minpoly.monic hα₀_int, minpoly.aeval A₀ α₀, fun P_poly hP => ?_⟩
  exact minpoly.isIntegrallyClosed_dvd hα₀_int hP

private structure PrimeParamData (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℂ)) [P.IsPrime] where
  d : ℕ
  hd_le : d ≤ n
  π : Cn n →L[ℂ] Cn d
  hsurj : Function.Surjective π
  L : Fin d → MvPolynomial (Fin n) ℂ
  hL : ∀ i : Fin d, (L i).IsHomogeneous 1 ∧
    ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i
  ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P
  hψ_eq : ψ = (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)
  hinj : Function.Injective ψ
  hint : ψ.toRingHom.IsIntegral
  hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)
  α_poly : MvPolynomial (Fin n) ℂ
  hα_hom : α_poly.IsHomogeneous 1
  F : (MvPolynomial (Fin d) ℂ)[X]
  hF_monic : F.Monic
  hF_deg : 1 ≤ F.natDegree
  hF_irred : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
  F_eval_mem : F.eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom α_poly ∈ P
  q : MvPolynomial (Fin d) ℂ
  hq0 : q ≠ 0
  H : Fin n → (MvPolynomial (Fin d) ℂ)[X]
  hH_deg : ∀ j : Fin n, (H j).natDegree < F.natDegree
  H_eval_mem : ∀ j : Fin n,
    (MvPolynomial.aeval L) q * MvPolynomial.X j -
      (H j).eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom α_poly ∈ P
  D : MvPolynomial (Fin d) ℂ
  hD0 : D ≠ 0
  hD_eq : D = F.resultant F.derivative F.natDegree (F.natDegree - 1)
  π_rel : ∀ i : Fin d, F ∣
    (Polynomial.C (q * MvPolynomial.X i) -
      ∑ j : Fin n, Polynomial.C (MvPolynomial.C ((L i).coeff (Finsupp.single j 1))) * H j)
  α_dvd : F ∣
    (Polynomial.C q * Polynomial.X -
      ∑ j : Fin n, Polynomial.C (MvPolynomial.C (α_poly.coeff (Finsupp.single j 1))) * H j)
  M_dvd : ∀ M ∈ P,
    let r := M.totalDegree
    let Mtilde : (MvPolynomial (Fin d) ℂ)[X] :=
      ∑ s ∈ M.support,
        Polynomial.C (MvPolynomial.C (M.coeff s) * q ^ (r - s.degree)) *
          ∏ j ∈ s.support, H j ^ s j
    F ∣ Mtilde
  P_coord : Fin n → (MvPolynomial (Fin d) ℂ)[X]
  hP_coord_monic : ∀ j : Fin n, (P_coord j).Monic
  hP_coord_mem : ∀ j : Fin n,
    (P_coord j).eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
      (MvPolynomial.X j) ∈ P

private structure PrimeParamPrim (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℂ))
    (d : ℕ) (L : Fin d → MvPolynomial (Fin n) ℂ) where
  α_poly : MvPolynomial (Fin n) ℂ
  hα_hom : α_poly.IsHomogeneous 1
  F : (MvPolynomial (Fin d) ℂ)[X]
  hF_monic : F.Monic
  hF_deg : 1 ≤ F.natDegree
  hF_irred : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
  F_eval_mem : F.eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom α_poly ∈ P
  F_dvd : ∀ P_poly : (MvPolynomial (Fin d) ℂ)[X],
    P_poly.eval₂ ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)).toRingHom
      ((Ideal.Quotient.mk P) α_poly) = 0 → F ∣ P_poly
  q : MvPolynomial (Fin d) ℂ
  hq0 : q ≠ 0
  H : Fin n → (MvPolynomial (Fin d) ℂ)[X]
  hH_deg : ∀ j : Fin n, (H j).natDegree < F.natDegree
  H_eval_mem : ∀ j : Fin n,
    (MvPolynomial.aeval L) q * MvPolynomial.X j -
      (H j).eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom α_poly ∈ P

private theorem primeParam_prim_sep_aux {n : ℕ} {K L_f : Type*} [Field K] [Field L_f]
    [CharZero K] [Algebra ℂ K] [Algebra ℂ L_f] [Algebra K L_f] [IsScalarTower ℂ K L_f]
    (x_gen : Fin n → L_f) (hx_int : ∀ j : Fin n, IsIntegral K (x_gen j))
    (hF_if_top : IntermediateField.adjoin K (Set.range x_gen) = ⊤) :
    ∃ c : Fin n → ℂ,
      Algebra.adjoin K {∑ j : Fin n, c j • x_gen j} = ⊤ ∧
        IsIntegral K (∑ j : Fin n, c j • x_gen j) := by
  classical
  let F_if : IntermediateField K L_f := IntermediateField.adjoin K (Set.range x_gen)
  have hfin_if : FiniteDimensional K F_if :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨j, hj⟩ => hj ▸ hx_int j
  let e_if_top : F_if ≃ₗ[K] L_f :=
    (F_if.equivOfEq hF_if_top).toLinearEquiv.trans
      { toFun := Subtype.val
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have : FiniteDimensional K L_f := LinearEquiv.finiteDimensional e_if_top
  have : Algebra.IsSeparable K L_f := inferInstance
  have : Algebra.IsAlgebraic K L_f := Algebra.IsAlgebraic.of_finite K L_f
  let E := AlgebraicClosure K
  have hsplits : ∀ x : L_f, (Polynomial.map (algebraMap K E) (minpoly K x)).Splits :=
    fun x => IsAlgClosed.splits _
  have h_lin_sep : ∃ c : Fin n → ℂ,
      ∀ σ τ : L_f →ₐ[K] E, σ ≠ τ →
        ∑ j : Fin n, algebraMap ℂ E (c j) * (σ (x_gen j) - τ (x_gen j)) ≠ 0 := by
    let pairs : Finset ((L_f →ₐ[K] E) × (L_f →ₐ[K] E)) :=
      (Finset.univ : Finset ((L_f →ₐ[K] E) × (L_f →ₐ[K] E))).filter fun p => p.1 ≠ p.2
    let Q_prod : MvPolynomial (Fin n) E :=
      ∏ p ∈ pairs, ∑ j : Fin n, MvPolynomial.C (p.1 (x_gen j) - p.2 (x_gen j)) * MvPolynomial.X j
    have hQ_prod0 : Q_prod ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hex : ∃ j : Fin n, p.1 (x_gen j) - p.2 (x_gen j) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext y
        let S_eq : IntermediateField K L_f :=
          { carrier := {x : L_f | p.1 x = p.2 x}
            mul_mem' := fun hx hy => by
              change p.1 (_ * _) = p.2 (_ * _)
              rw [map_mul, map_mul, hx, hy]
            one_mem' := (map_one p.1).trans (map_one p.2).symm
            add_mem' := fun hx hy => by
              change p.1 (_ + _) = p.2 (_ + _)
              rw [map_add, map_add, hx, hy]
            zero_mem' := (map_zero p.1).trans (map_zero p.2).symm
            algebraMap_mem' := fun r => (p.1.commutes r).trans (p.2.commutes r).symm
            inv_mem' := fun x (hx : x ∈ {x : L_f | p.1 x = p.2 x}) => by
              change p.1 x⁻¹ = p.2 x⁻¹
              have hx' : p.1 x = p.2 x := hx
              rw [map_inv₀, map_inv₀, hx'] }
        have hle : IntermediateField.adjoin K (Set.range x_gen) ≤ S_eq := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact sub_eq_zero.mp (hall j)
        have htop_eq : S_eq = ⊤ := eq_top_iff.mpr (hF_if_top ▸ hle)
        exact (htop_eq ▸ trivial : y ∈ S_eq)
      obtain ⟨j, hj⟩ := hex
      intro hzero
      have hcoeff := congrArg (fun p : MvPolynomial (Fin n) E => p.coeff (Finsupp.single j 1)) hzero
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hcoeff
      rw [show (0 : MvPolynomial (Fin n) E).coeff (Finsupp.single j 1) = 0 from rfl] at hcoeff
      rw [Finset.sum_eq_single j] at hcoeff
      · simp at hcoeff; exact hj hcoeff
      · intro k _ hkj
        rw [MvPolynomial.coeff_X]
        split_ifs with h1
        · exfalso
          have hc := congrArg (fun u : Fin n →₀ ℕ => u j) h1
          simp [Finsupp.single_eq_same, hkj.symm] at hc
        · exact mul_zero _
      · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
    obtain ⟨c, hc⟩ := mvPolynomial_exists_eval_map_ne_zero_of_complex hQ_prod0
    refine ⟨c, fun σ τ hστ => ?_⟩
    rw [MvPolynomial.eval_prod] at hc
    have hmem : (σ, τ) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hστ⟩
    have hfac := Finset.prod_ne_zero_iff.mp hc (σ, τ) hmem
    simpa [MvPolynomial.eval_sum, mul_comm] using hfac
  obtain ⟨c, hc_sep⟩ := h_lin_sep
  let α : L_f := ∑ j : Fin n, c j • x_gen j
  have hα_prim : IntermediateField.adjoin K {α} = ⊤ := by
    rw [Field.primitive_element_iff_algHom_eq_of_eval' K E hsplits α]
    intro σ τ hστ_eq
    by_contra hne
    apply hc_sep σ τ hne
    have hdiff : σ α - τ α = 0 := sub_eq_zero.mpr hστ_eq
    rw [show α = ∑ j : Fin n, c j • x_gen j from rfl, map_sum, map_sum,
      ← Finset.sum_sub_distrib] at hdiff
    have hsm : ∀ (φ : L_f →ₐ[K] E) (j : Fin n),
        φ (c j • x_gen j) = algebraMap ℂ E (c j) * φ (x_gen j) := fun φ j => by
      rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℂ K L_f, φ.commutes,
        ← IsScalarTower.algebraMap_apply ℂ K E]
    rw [← hdiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsm σ j, hsm τ j, mul_sub]
  have hα_alg : IsAlgebraic K α := Algebra.IsAlgebraic.isAlgebraic α
  exact ⟨c, Algebra.adjoin_eq_top_of_primitive_element hα_alg hα_prim, hα_alg.isIntegral⟩

private theorem primeParam_qH_aux {n : ℕ} {A₀ K L_f : Type*}
    [CommRing A₀] [IsDomain A₀] [Field K] [Algebra A₀ K] [IsFractionRing A₀ K]
    [Field L_f] [Algebra K L_f]
    (x_gen : Fin n → L_f) (α : L_f) (hα_adjoin : Algebra.adjoin K {α} = ⊤)
    (hα_int : IsIntegral K α)
    (F : A₀[X]) (hF_monic : F.Monic)
    (hFK_min : F.map (algebraMap A₀ K) = minpoly K α)
    (hF_irred : Irreducible (F.map (algebraMap A₀ K))) (hF_deg : 1 ≤ F.natDegree) :
    ∃ (q : A₀) (H : Fin n → A₀[X]), q ≠ 0 ∧
      (∀ j : Fin n, (H j).natDegree < F.natDegree) ∧
      (∀ j : Fin n,
        Polynomial.eval₂ (algebraMap K L_f) α ((H j).map (algebraMap A₀ K)) =
          (algebraMap K L_f) (algebraMap A₀ K q) * x_gen j) := by
  classical
  have hx_poly : ∀ j : Fin n, ∃ p : K[X], p.natDegree < F.natDegree ∧
      p.aeval α = x_gen j := by
    intro j
    have hmem : x_gen j ∈ Algebra.adjoin K {α} := hα_adjoin ▸ trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p₀, hp₀⟩ := hmem
    let p := p₀ %ₘ (minpoly K α)
    have hpm : p.aeval α = x_gen j := by
      have hdiv := Polynomial.modByMonic_add_div p₀ (minpoly K α)
      have hev := congrArg (Polynomial.aeval α) hdiv
      simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at hev
      exact hev.trans hp₀
    have hp_deg : p.natDegree < F.natDegree := by
      rw [← hF_monic.natDegree_map (algebraMap A₀ K), hFK_min]
      by_cases hp0 : p = 0
      · rw [hp0, Polynomial.natDegree_zero]
        have hmp := (hF_monic.map (algebraMap A₀ K)).natDegree_pos_of_not_isUnit hF_irred.not_isUnit
        rwa [hFK_min] at hmp
      · exact Polynomial.natDegree_lt_natDegree hp0
          (Polynomial.degree_modByMonic_lt p₀ (minpoly.monic hα_int))
    exact ⟨p, hp_deg, hpm⟩
  let p_K : Fin n → K[X] := fun j => (hx_poly j).choose
  have hp_K_spec : ∀ j, (p_K j).natDegree < F.natDegree ∧ (p_K j).aeval α = x_gen j :=
    fun j => (hx_poly j).choose_spec
  have hfrac : ∀ (j : Fin n) (m : Fin F.natDegree), ∃ num den : A₀, den ≠ 0 ∧
      (p_K j).coeff (m : ℕ) * algebraMap A₀ K den = algebraMap A₀ K num := by
    intro j m
    obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective A₀ ((p_K j).coeff (m : ℕ))
    refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
    rw [← hdiv, div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden)]
  let num : Fin n → Fin F.natDegree → A₀ := fun j m => (hfrac j m).choose
  let den : Fin n → Fin F.natDegree → A₀ := fun j m => (hfrac j m).choose_spec.choose
  have hden0 : ∀ (j : Fin n) (m : Fin F.natDegree), den j m ≠ 0 :=
    fun j m => (hfrac j m).choose_spec.choose_spec.1
  have hden_eq : ∀ (j : Fin n) (m : Fin F.natDegree),
      (p_K j).coeff (m : ℕ) * algebraMap A₀ K (den j m) =
        algebraMap A₀ K (num j m) := fun j m => (hfrac j m).choose_spec.choose_spec.2
  let q : A₀ := ∏ p : Fin n × Fin F.natDegree, den p.1 p.2
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hden0 p.1 p.2
  let H : Fin n → A₀[X] := fun j =>
    ∑ m : Fin F.natDegree,
      Polynomial.C (num j m * ∏ p ∈ Finset.univ.erase (j, m), den p.1 p.2) *
        Polynomial.X ^ (m : ℕ)
  have hH_deg : ∀ j : Fin n, (H j).natDegree < F.natDegree := by
    intro j
    have hsub : ∀ s : Finset (Fin F.natDegree),
        (∑ m ∈ s, Polynomial.C (num j m * ∏ p ∈ Finset.univ.erase (j, m), den p.1 p.2) *
          Polynomial.X ^ (m : ℕ)).natDegree < F.natDegree := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hF_deg
      | @insert m s hms ih =>
        rw [Finset.sum_insert hms]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ih)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt m.isLt
    exact hsub Finset.univ
  have hH_K : ∀ j : Fin n, (H j).map (algebraMap A₀ K) =
      Polynomial.C (algebraMap A₀ K q) * p_K j := by
    intro j
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < F.natDegree
    · let m₀ : Fin F.natDegree := ⟨k, hk⟩
      rw [Finset.sum_eq_single m₀]
      · simp only [m₀, ↓reduceIte, map_mul, map_prod]
        have hq_split : algebraMap A₀ K q =
            algebraMap A₀ K (den j m₀) *
              ∏ p ∈ Finset.univ.erase (j, m₀), algebraMap A₀ K (den p.1 p.2) := by
          dsimp [q]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (j, m₀)), map_mul, map_prod]
        rw [hq_split, mul_comm (algebraMap A₀ K (den j m₀)), mul_assoc, mul_comm _ ((p_K j).coeff k),
          hden_eq j m₀, mul_comm]
      · intro m _ hmm₀
        have hk_ne : k ≠ (m : ℕ) := fun h => hmm₀ (Fin.ext h.symm)
        simp [hk_ne]
      · intro h; exact False.elim (h (Finset.mem_univ m₀))
    · have hp_zero : (p_K j).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hp_K_spec j).1.trans_le (not_lt.mp hk))
      rw [hp_zero, mul_zero, Finset.sum_eq_zero]
      · simp
      · intro m _
        have hk_ne : k ≠ (m : ℕ) := fun h => hk (h.symm ▸ m.isLt)
        simp [hk_ne]
  refine ⟨q, H, hq0, hH_deg, fun j => ?_⟩
  rw [hH_K j, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.aeval_def, (hp_K_spec j).2]

private noncomputable def mkPrimeParamPrim {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hP : P.IsPrime] (d : ℕ) (L : Fin d → MvPolynomial (Fin n) ℂ)
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)))
    (hint : ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)).toRingHom.IsIntegral) :
    PrimeParamPrim n P d L := by
  classical
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
    (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)
  let A₀ := MvPolynomial (Fin d) ℂ
  let K := FractionRing A₀
  let B := MvPolynomial (Fin n) ℂ ⧸ P
  let L_f := FractionRing B
  let g_B : A₀ →ₐ[ℂ] L_f := (IsScalarTower.toAlgHom ℂ B L_f).comp ψ
  have hg_inj : Function.Injective g_B := (IsFractionRing.injective B L_f).comp hinj
  let Φ : K →ₐ[ℂ] L_f := IsFractionRing.liftAlgHom hg_inj
  let : Algebra K L_f := Φ.toRingHom.toAlgebra
  have hcomp : Φ.toRingHom.comp (algebraMap A₀ K) = (algebraMap B L_f).comp ψ.toRingHom := by
    apply RingHom.ext
    intro a
    change Φ (algebraMap A₀ K a) = algebraMap B L_f (ψ a)
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hg_inj a
  have : IsScalarTower ℂ K L_f :=
    ⟨fun c k l => by
      have hk1 : c • k = algebraMap ℂ K c * k := Algebra.smul_def c k
      have hkl : ∀ (x : K) (y : L_f), x • y = Φ x * y := fun _ _ => rfl
      have hcl : ∀ (y : L_f), c • y = algebraMap ℂ L_f c * y := fun y => Algebra.smul_def c y
      rw [hkl, hkl, hk1, hcl, map_mul, Φ.commutes, mul_assoc]⟩
  let x_gen : Fin n → L_f := fun j => algebraMap B L_f ((Ideal.Quotient.mk P) (MvPolynomial.X j))
  have hx_int : ∀ j : Fin n, IsIntegral K (x_gen j) := by
    intro j
    obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint ((Ideal.Quotient.mk P) (MvPolynomial.X j))
    refine ⟨Q.map (algebraMap A₀ K), hQ_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (Φ.toRingHom.comp (algebraMap A₀ K)) (x_gen j) Q = 0
    rw [hcomp, ← Polynomial.hom_eval₂ Q ψ.toRingHom (algebraMap B L_f), hQ_ev, map_zero]
  have hF_if_top : IntermediateField.adjoin K (Set.range x_gen) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
    have hmem_B : ∀ y : B, algebraMap B L_f y ∈ IntermediateField.adjoin K (Set.range x_gen) := by
      intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C c =>
        change algebraMap B L_f (algebraMap ℂ B c) ∈ _
        rw [← IsScalarTower.algebraMap_apply ℂ B L_f, IsScalarTower.algebraMap_apply ℂ K L_f]
        exact (IntermediateField.adjoin K (Set.range x_gen)).algebraMap_mem _
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact (IntermediateField.adjoin K (Set.range x_gen)).add_mem h₁ h₂
      | mul_X p j ihp =>
        rw [map_mul, map_mul]
        exact (IntermediateField.adjoin K (Set.range x_gen)).mul_mem ihp
          (IntermediateField.subset_adjoin _ _ (Set.mem_range_self j))
    exact (IntermediateField.adjoin K (Set.range x_gen)).div_mem (hmem_B a) (hmem_B b)
  have hc_ex : ∃ c : Fin n → ℂ,
      Algebra.adjoin K {∑ j : Fin n, c j • x_gen j} = ⊤ ∧
        IsIntegral K (∑ j : Fin n, c j • x_gen j) :=
    primeParam_prim_sep_aux x_gen hx_int hF_if_top
  let c := hc_ex.choose
  have hc_adjoin : Algebra.adjoin K {∑ j : Fin n, c j • x_gen j} = ⊤ := hc_ex.choose_spec.1
  have hc_int : IsIntegral K (∑ j : Fin n, c j • x_gen j) := hc_ex.choose_spec.2
  let α_poly : MvPolynomial (Fin n) ℂ :=
    ∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X j
  have hα_hom : α_poly.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X (R := ℂ) j) _
  let α₀ : B := (Ideal.Quotient.mk P) α_poly
  let α : L_f := algebraMap B L_f α₀
  have hα_eq : α = ∑ j : Fin n, c j • x_gen j := by
    simp only [α, α₀, α_poly, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change algebraMap B L_f (algebraMap ℂ B (c j)) * x_gen j = c j • x_gen j
    rw [← IsScalarTower.algebraMap_apply ℂ B L_f, Algebra.smul_def]
  have hα_adjoin : Algebra.adjoin K {α} = ⊤ := hα_eq ▸ hc_adjoin
  have hα_int : IsIntegral K α := hα_eq ▸ hc_int
  have hF_bridge := prime_param_minpoly_bridge ψ hinj hint α₀
  let F := hF_bridge.choose
  have hF_monic : F.Monic := hF_bridge.choose_spec.1
  have hF_eval : F.eval₂ ψ.toRingHom α₀ = 0 := hF_bridge.choose_spec.2.1
  have hF_dvd : ∀ P_poly : A₀[X], P_poly.eval₂ ψ.toRingHom α₀ = 0 → F ∣ P_poly :=
    hF_bridge.choose_spec.2.2
  have hFK_min : F.map (algebraMap A₀ K) = minpoly K α := by
    have hFK_ev : (F.map (algebraMap A₀ K)).aeval α = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (Φ.toRingHom.comp (algebraMap A₀ K)) (algebraMap B L_f α₀) F = 0
      rw [hcomp, ← Polynomial.hom_eval₂ F ψ.toRingHom (algebraMap B L_f), hF_eval, map_zero]
    have hdvd1 : minpoly K α ∣ F.map (algebraMap A₀ K) := minpoly.dvd K α hFK_ev
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hF_monic hdvd1
    rw [(minpoly.monic hα_int).leadingCoeff, Polynomial.C_1, mul_one] at hg'
    have hg'_ev : g'.eval₂ ψ.toRingHom α₀ = 0 := by
      apply IsFractionRing.injective B L_f
      rw [Polynomial.hom_eval₂ g' ψ.toRingHom (algebraMap B L_f), ← hcomp, ← Polynomial.eval₂_map,
        hg']
      change Polynomial.eval₂ (algebraMap K L_f) α (minpoly K α) = (algebraMap B L_f) 0
      rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have hdvd2 : F ∣ g' := hF_dvd g' hg'_ev
    have hdvd2K : F.map (algebraMap A₀ K) ∣ minpoly K α := by
      rw [← hg']
      exact Polynomial.map_dvd (algebraMap A₀ K) hdvd2
    exact Polynomial.eq_of_monic_of_associated (hF_monic.map _) (minpoly.monic hα_int)
      (associated_of_dvd_dvd hdvd2K hdvd1)
  have hF_irred : Irreducible (F.map (algebraMap A₀ K)) := hFK_min ▸ minpoly.irreducible hα_int
  have hF_deg : 1 ≤ F.natDegree := by
    rw [← hF_monic.natDegree_map (algebraMap A₀ K)]
    exact Nat.succ_le_of_lt ((hF_monic.map (algebraMap A₀ K)).natDegree_pos_of_not_isUnit
      hF_irred.not_isUnit)
  have F_eval_mem : F.eval₂ (MvPolynomial.aeval L : A₀ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
      α_poly ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
        ψ.toRingHom := by
      ext a <;> rfl
    change (Ideal.Quotient.mk P) (F.eval₂ _ α_poly) = 0
    rw [Polynomial.hom_eval₂ F _ (Ideal.Quotient.mk P), hq_comp]
    exact hF_eval
  have hqH_ex := primeParam_qH_aux x_gen α hα_adjoin hα_int F hF_monic hFK_min hF_irred hF_deg
  let q := hqH_ex.choose
  let H := hqH_ex.choose_spec.choose
  have hq0 : q ≠ 0 := hqH_ex.choose_spec.choose_spec.1
  have hH_deg : ∀ j : Fin n, (H j).natDegree < F.natDegree :=
    hqH_ex.choose_spec.choose_spec.2.1
  have hH_ev := hqH_ex.choose_spec.choose_spec.2.2
  have H_eval_mem : ∀ j : Fin n,
      (MvPolynomial.aeval L) q * MvPolynomial.X j -
        (H j).eval₂ (MvPolynomial.aeval L : A₀ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom α_poly ∈ P := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
        ψ.toRingHom := by
      ext a <;> rfl
    rw [map_sub, map_mul, Polynomial.hom_eval₂ (H j) _ (Ideal.Quotient.mk P), hq_comp]
    apply IsFractionRing.injective B L_f
    rw [map_zero, map_sub, map_mul]
    rw [Polynomial.hom_eval₂ (H j) ψ.toRingHom (algebraMap B L_f), ← hcomp, ← Polynomial.eval₂_map]
    change algebraMap B L_f (ψ q) * x_gen j -
      Polynomial.eval₂ (algebraMap K L_f) α ((H j).map (algebraMap A₀ K)) = 0
    rw [hH_ev j]
    change algebraMap B L_f (ψ q) * x_gen j - Φ (algebraMap A₀ K q) * x_gen j = 0
    rw [show Φ (algebraMap A₀ K q) = algebraMap B L_f (ψ q) from RingHom.congr_fun hcomp q, sub_self]
  exact ⟨α_poly, hα_hom, F, hF_monic, hF_deg, hF_irred, F_eval_mem, hF_dvd, q, hq0, H, hH_deg,
    H_eval_mem⟩

private noncomputable def mkPrimeParamData_aux {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hP : P.IsPrime] (d : ℕ) (hd_le : d ≤ n) (π : Cn n →L[ℂ] Cn d)
    (hsurj : Function.Surjective π) (L : Fin d → MvPolynomial (Fin n) ℂ)
    (hL : ∀ i : Fin d, (L i).IsHomogeneous 1 ∧
      ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i)
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)))
    (hint : ((Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)).toRingHom.IsIntegral) :
    PrimeParamData n P := by
  classical
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
    (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval L)
  have hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_injective_isIntegral ψ.toRingHom hinj hint,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]
  let A₀ := MvPolynomial (Fin d) ℂ
  let K := FractionRing A₀
  let B := MvPolynomial (Fin n) ℂ ⧸ P
  let S1 := mkPrimeParamPrim P d L hinj hint
  let α_poly := S1.α_poly
  have hα_hom := S1.hα_hom
  let F := S1.F
  have hF_monic := S1.hF_monic
  have hF_deg := S1.hF_deg
  have hF_irred := S1.hF_irred
  have F_eval_mem := S1.F_eval_mem
  have hF_dvd : ∀ P_poly : A₀[X], P_poly.eval₂ ψ.toRingHom ((Ideal.Quotient.mk P) α_poly) = 0 → F ∣ P_poly :=
    S1.F_dvd
  let q := S1.q
  have hq0 := S1.hq0
  let H := S1.H
  have hH_deg := S1.hH_deg
  have H_eval_mem := S1.H_eval_mem
  let α₀ : B := (Ideal.Quotient.mk P) α_poly
  let D : A₀ := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hD0 : D ≠ 0 := by
    intro hD
    have hDK : algebraMap A₀ K D = 0 := by rw [hD, map_zero]
    dsimp [D] at hDK
    rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map] at hDK
    have hFK_deg : (F.map (algebraMap A₀ K)).natDegree = F.natDegree :=
      hF_monic.natDegree_map (algebraMap A₀ K)
    have hFK_der_deg : (F.map (algebraMap A₀ K)).derivative.natDegree =
        (F.map (algebraMap A₀ K)).natDegree - 1 := by
      rw [monic_derivative_natDegree (hF_monic.map (algebraMap A₀ K)) (hFK_deg.symm ▸ hF_deg)]
    rw [← hFK_deg, ← hFK_der_deg] at hDK
    have hres0 := Polynomial.resultant_eq_zero_iff.mp hDK
    have hsep : (F.map (algebraMap A₀ K)).Separable :=
      PerfectField.separable_of_irreducible hF_irred
    exact hres0.2 hsep
  have π_rel : ∀ i : Fin d, F ∣
      (Polynomial.C (q * MvPolynomial.X i) -
        ∑ j : Fin n, Polynomial.C (MvPolynomial.C ((L i).coeff (Finsupp.single j 1))) * H j) := by
    intro i
    apply hF_dvd
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum]
    have hL_sum := isHomogeneous_one_eq_sum (hL i).1
    have hL_ev : ψ (MvPolynomial.X i) = (Ideal.Quotient.mk P) (L i) := by
      simp [ψ]
    have hterm : ∀ j : Fin n,
        Polynomial.eval₂ ψ.toRingHom α₀
          (Polynomial.C (MvPolynomial.C ((L i).coeff (Finsupp.single j 1))) * H j) =
        ψ q * (algebraMap ℂ B ((L i).coeff (Finsupp.single j 1)) *
          (Ideal.Quotient.mk P) (MvPolynomial.X j)) := by
      intro j
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hC : ψ.toRingHom (MvPolynomial.C ((L i).coeff (Finsupp.single j 1))) =
          algebraMap ℂ B ((L i).coeff (Finsupp.single j 1)) := ψ.commutes _
      rw [hC]
      have hH_j := Ideal.Quotient.eq_zero_iff_mem.mpr (H_eval_mem j)
      rw [map_sub, map_mul, sub_eq_zero] at hH_j
      have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
          ψ.toRingHom := by
        ext a <;> rfl
      rw [Polynomial.hom_eval₂ (H j) _ (Ideal.Quotient.mk P), hq_comp] at hH_j
      change ψ q * (Ideal.Quotient.mk P) (MvPolynomial.X j) = _ at hH_j
      rw [← hH_j]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    rw [map_mul]
    change ψ q * ψ (MvPolynomial.X i) - _ = 0
    rw [hL_ev]
    have hL_sum_q : (Ideal.Quotient.mk P) (∑ j : Fin n,
        MvPolynomial.C ((L i).coeff (Finsupp.single j 1)) * MvPolynomial.X j) =
        ∑ j : Fin n, algebraMap ℂ B ((L i).coeff (Finsupp.single j 1)) *
          (Ideal.Quotient.mk P) (MvPolynomial.X j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      rfl
    have hL_ev_sum : (Ideal.Quotient.mk P) (L i) =
        ∑ j : Fin n, algebraMap ℂ B ((L i).coeff (Finsupp.single j 1)) *
          (Ideal.Quotient.mk P) (MvPolynomial.X j) := by
      conv_lhs => rw [hL_sum]
      exact hL_sum_q
    rw [hL_ev_sum, sub_self]
  have α_dvd : F ∣
      (Polynomial.C q * Polynomial.X -
        ∑ j : Fin n, Polynomial.C (MvPolynomial.C (α_poly.coeff (Finsupp.single j 1))) * H j) := by
    apply hF_dvd
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum]
    have hα_sum := isHomogeneous_one_eq_sum hα_hom
    have hterm : ∀ j : Fin n,
        Polynomial.eval₂ ψ.toRingHom α₀
          (Polynomial.C (MvPolynomial.C (α_poly.coeff (Finsupp.single j 1))) * H j) =
        ψ q * (algebraMap ℂ B (α_poly.coeff (Finsupp.single j 1)) *
          (Ideal.Quotient.mk P) (MvPolynomial.X j)) := by
      intro j
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [show ψ.toRingHom (MvPolynomial.C (α_poly.coeff (Finsupp.single j 1))) =
          algebraMap ℂ B (α_poly.coeff (Finsupp.single j 1)) from ψ.commutes _]
      have hH_j := Ideal.Quotient.eq_zero_iff_mem.mpr (H_eval_mem j)
      rw [map_sub, map_mul, sub_eq_zero] at hH_j
      have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
          ψ.toRingHom := by
        ext a <;> rfl
      rw [Polynomial.hom_eval₂ (H j) _ (Ideal.Quotient.mk P), hq_comp] at hH_j
      change ψ q * (Ideal.Quotient.mk P) (MvPolynomial.X j) = _ at hH_j
      rw [← hH_j]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    have hα_sum_q : α₀ = ∑ j : Fin n, algebraMap ℂ B (α_poly.coeff (Finsupp.single j 1)) *
        (Ideal.Quotient.mk P) (MvPolynomial.X j) := by
      dsimp [α₀]
      conv_lhs => rw [show α_poly = S1.α_poly from rfl, hα_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; rfl
    rw [← hα_sum_q]
    change ψ q * α₀ - ψ q * α₀ = 0
    exact sub_self _
  have M_dvd : ∀ M ∈ P,
      let r := M.totalDegree
      let Mtilde : A₀[X] :=
        ∑ s ∈ M.support,
          Polynomial.C (MvPolynomial.C (M.coeff s) * q ^ (r - s.degree)) *
            ∏ j ∈ s.support, H j ^ s j
      F ∣ Mtilde := by
    intro M hMP r Mtilde
    apply hF_dvd
    rw [Polynomial.eval₂_finsetSum]
    have hterm : ∀ s ∈ M.support,
        Polynomial.eval₂ ψ.toRingHom α₀
          (Polynomial.C (MvPolynomial.C (M.coeff s) * q ^ (r - s.degree)) *
            ∏ j ∈ s.support, H j ^ s j) =
        ψ q ^ r * (Ideal.Quotient.mk P) (MvPolynomial.monomial s (M.coeff s)) := by
      intro s hs
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, map_pow,
        show ψ.toRingHom (MvPolynomial.C (M.coeff s)) = algebraMap ℂ B (M.coeff s) from ψ.commutes _,
        ← Polynomial.coe_eval₂RingHom, map_prod]
      simp_rw [Polynomial.coe_eval₂RingHom]
      have hprod : ∏ j ∈ s.support, Polynomial.eval₂ ψ.toRingHom α₀ (H j ^ s j) =
          ψ q ^ s.degree * ∏ j ∈ s.support, ((Ideal.Quotient.mk P) (MvPolynomial.X j)) ^ s j := by
        have hpt : ∀ j ∈ s.support, Polynomial.eval₂ ψ.toRingHom α₀ (H j ^ s j) =
            ψ q ^ s j * ((Ideal.Quotient.mk P) (MvPolynomial.X j)) ^ s j := by
          intro j _
          rw [Polynomial.eval₂_pow, ← mul_pow]
          congr 1
          have hH_j := Ideal.Quotient.eq_zero_iff_mem.mpr (H_eval_mem j)
          rw [map_sub, map_mul, sub_eq_zero] at hH_j
          have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
              ψ.toRingHom := by
            ext a <;> rfl
          rw [Polynomial.hom_eval₂ (H j) _ (Ideal.Quotient.mk P), hq_comp] at hH_j
          change Polynomial.eval₂ ψ.toRingHom α₀ (H j) = ψ q * (Ideal.Quotient.mk P) (MvPolynomial.X j)
          exact hH_j.symm
        rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, MvPolynomial.monomial_eq, map_mul, map_finsuppProd, Finsupp.prod]
      have hM_c : (Ideal.Quotient.mk P) (MvPolynomial.C (M.coeff s)) =
          algebraMap ℂ B (M.coeff s) := rfl
      rw [hM_c]
      simp_rw [map_pow]
      have hdeg_le : s.degree ≤ r := Finset.le_sup (f := Finsupp.degree) hs
      calc (algebraMap ℂ B (M.coeff s) * ψ q ^ (r - s.degree)) *
              (ψ q ^ s.degree * ∏ j ∈ s.support, (Ideal.Quotient.mk P) (MvPolynomial.X j) ^ s j)
          = (ψ q ^ (r - s.degree) * ψ q ^ s.degree) *
              (algebraMap ℂ B (M.coeff s) *
                ∏ j ∈ s.support, (Ideal.Quotient.mk P) (MvPolynomial.X j) ^ s j) := by ring
        _ = ψ q ^ r * (algebraMap ℂ B (M.coeff s) *
              ∏ j ∈ s.support, (Ideal.Quotient.mk P) (MvPolynomial.X j) ^ s j) := by
            rw [← pow_add, Nat.sub_add_cancel hdeg_le]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← MvPolynomial.as_sum M,
      Ideal.Quotient.eq_zero_iff_mem.mpr hMP, mul_zero]
  let P_coord : Fin n → A₀[X] := fun j =>
    (prime_param_minpoly_bridge ψ hinj hint ((Ideal.Quotient.mk P) (MvPolynomial.X j))).choose
  have hP_coord_monic : ∀ j : Fin n, (P_coord j).Monic := fun j =>
    (prime_param_minpoly_bridge ψ hinj hint _).choose_spec.1
  have hP_coord_mem : ∀ j : Fin n,
      (P_coord j).eval₂ (MvPolynomial.aeval L : A₀ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
        (MvPolynomial.X j) ∈ P := fun j => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval L : A₀ →ₐ[ℂ] _).toRingHom =
        ψ.toRingHom := by
      ext a <;> rfl
    rw [Polynomial.hom_eval₂ (P_coord j) _ (Ideal.Quotient.mk P), hq_comp]
    exact (prime_param_minpoly_bridge ψ hinj hint _).choose_spec.2.1
  exact ⟨d, hd_le, π, hsurj, L, hL, ψ, rfl, hinj, hint, hdim, α_poly, hα_hom,
    F, hF_monic, hF_deg, hF_irred, F_eval_mem, q, hq0, H, hH_deg, H_eval_mem, D, hD0, rfl,
    π_rel, α_dvd, M_dvd, P_coord, hP_coord_monic, hP_coord_mem⟩

private noncomputable def mkPrimeParamData {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hP : P.IsPrime] : PrimeParamData n P :=
  let norm := linear_noether_normalization P
  let d := norm.choose
  let h1 := norm.choose_spec
  let π := h1.choose
  let h2 := h1.choose_spec
  let L := h2.choose
  let h3 := h2.choose_spec
  mkPrimeParamData_aux P d h3.1 π h3.2.1 L h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2

private lemma eval_aeval_L {n d : ℕ} (L : Fin d → MvPolynomial (Fin n) ℂ) (π : Cn n →L[ℂ] Cn d)
    (hL : ∀ i, ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i)
    (a : MvPolynomial (Fin d) ℂ) (z : Cn n) :
    MvPolynomial.eval (fun j => z j) (MvPolynomial.aeval L a) =
      MvPolynomial.eval (fun i => (π z) i) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i ihp => rw [map_mul, map_mul, MvPolynomial.aeval_X, map_mul, ihp, hL i z, MvPolynomial.eval_X]

private lemma eval_poly_aeval_L {n d : ℕ} (L : Fin d → MvPolynomial (Fin n) ℂ) (π : Cn n →L[ℂ] Cn d)
    (hL : ∀ i, ∀ z : Cn n, MvPolynomial.eval (fun j => z j) (L i) = (π z) i)
    (Q : (MvPolynomial (Fin d) ℂ)[X]) (p : MvPolynomial (Fin n) ℂ) (z : Cn n) :
    MvPolynomial.eval (fun j => z j)
        (Q.eval₂ (MvPolynomial.aeval L : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom p) =
      (Q.map (MvPolynomial.eval (fun i => (π z) i))).eval (MvPolynomial.eval (fun j => z j) p) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  apply RingHom.ext
  intro a
  exact eval_aeval_L L π hL a z

private lemma prime_param_fiber_finite {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) (t₀ : Cn D.d) :
    (mvZeroLocusCn P ∩ D.π ⁻¹' {t₀}).Finite := by
  let ev : MvPolynomial (Fin D.d) ℂ →+* ℂ := MvPolynomial.eval fun i => t₀ i
  let finSet : Finset (Fin n → ℂ) :=
    Fintype.piFinset fun j => ((D.P_coord j).map ev).roots.toFinset
  have hsub : mvZeroLocusCn P ∩ D.π ⁻¹' {t₀} ⊆ (finSet.image Cn.mk : Set (Cn n)) := by
    intro z ⟨hzP, hzt⟩
    have hzt' : D.π z = t₀ := hzt
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun j => z j, ?_, Cn.ext fun _ => rfl⟩)
    rw [Fintype.mem_piFinset]
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((D.hP_coord_monic j).map ev).ne_zero,
      Polynomial.IsRoot.def]
    have hm := hzP _ (D.hP_coord_mem j)
    rw [eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) (D.P_coord j) (MvPolynomial.X j) z,
      hzt', MvPolynomial.eval_X] at hm
    exact hm
  exact (Finset.finite_toSet _).subset hsub

private lemma prime_param_preimage_closedBall_compact {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime] (D : PrimeParamData n P) (t₀ : Cn D.d) :
    IsCompact (mvZeroLocusCn P ∩ D.π ⁻¹' Metric.closedBall t₀ 1) := by
  have hbound : ∀ j : Fin n, ∃ Rj : ℝ, ∀ z ∈ mvZeroLocusCn P ∩ D.π ⁻¹' Metric.closedBall t₀ 1,
      ‖z j‖ ≤ Rj := by
    intro j
    let Q := D.P_coord j
    have hcoeff_bd : ∀ k : Fin Q.natDegree, ∃ Ck : ℝ, 0 ≤ Ck ∧
        ∀ t ∈ Metric.closedBall t₀ 1, ‖(Q.coeff (k : ℕ)).eval fun i => t i‖ ≤ Ck := by
      intro k
      obtain ⟨Ck, hCk_nn, hCk⟩ := mvPolynomial_eval_norm_le (Q.coeff (k : ℕ))
      refine ⟨Ck * (1 + (‖t₀‖ + 1)) ^ (Q.coeff (k : ℕ)).totalDegree, by positivity, fun t ht => ?_⟩
      have hnt : ‖t‖ ≤ ‖t₀‖ + 1 := by
        calc ‖t‖ = ‖(t - t₀) + t₀‖ := by abel_nf
          _ ≤ ‖t - t₀‖ + ‖t₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖t₀‖ := by linarith [Metric.mem_closedBall.mp ht, dist_eq_norm t t₀]
          _ = ‖t₀‖ + 1 := add_comm _ _
      exact (hCk t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [norm_nonneg t]) (by linarith) _) hCk_nn)
    let Cfin : ℝ := (∑ k : Fin Q.natDegree, (hcoeff_bd k).choose) + 1
    refine ⟨Cfin, fun z ⟨hzP, hzt⟩ => ?_⟩
    let ev := MvPolynomial.eval fun i => D.π z i
    have hmon := (D.hP_coord_monic j).map ev
    have hroot : (Q.map ev).IsRoot (z j) := by
      rw [Polynomial.IsRoot.def]
      have hm := hzP _ (D.hP_coord_mem j)
      rwa [eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) Q (MvPolynomial.X j) z,
        MvPolynomial.eval_X] at hm
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hmon.ne_zero hroot
    have hcb_le : ((Q.map ev).cauchyBound : ℝ) ≤ Cfin := by
      rw [Polynomial.cauchyBound, hmon.leadingCoeff, nnnorm_one, div_one,
        (D.hP_coord_monic j).natDegree_map ev]
      push_cast
      rw [add_le_add_iff_right]
      have hsup : (↑((Finset.range Q.natDegree).sup fun k => ‖(Q.map ev).coeff k‖₊) : ℝ) ≤
          ∑ k : Fin Q.natDegree, (hcoeff_bd k).choose := by
        have hnn : 0 ≤ ∑ k : Fin Q.natDegree, (hcoeff_bd k).choose :=
          Finset.sum_nonneg fun m _ => (hcoeff_bd m).choose_spec.1
        rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe, Finset.sup_le_iff]
        intro k hk
        rw [Finset.mem_range] at hk
        let k' : Fin Q.natDegree := ⟨k, hk⟩
        have hk_bd : ‖(Q.coeff k).eval fun i => D.π z i‖ ≤ (hcoeff_bd k').choose :=
          (hcoeff_bd k').choose_spec.2 (D.π z) hzt
        have hle_sum : (hcoeff_bd k').choose ≤ ∑ m : Fin Q.natDegree, (hcoeff_bd m).choose :=
          Finset.single_le_sum (fun m _ => (hcoeff_bd m).choose_spec.1) (Finset.mem_univ k')
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]
        change ‖(Q.map ev).coeff k‖ ≤ ∑ m : Fin Q.natDegree, (hcoeff_bd m).choose
        rw [Polynomial.coeff_map]
        exact hk_bd.trans hle_sum
      exact hsup
    exact (show (‖z j‖ : ℝ) < (Q.map ev).cauchyBound from hlt).le.trans hcb_le
  let R := ∑ j : Fin n, max ((hbound j).choose) 0
  have hsub : mvZeroLocusCn P ∩ D.π ⁻¹' Metric.closedBall t₀ 1 ⊆ Metric.closedBall (0 : Cn n) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = ∑ j : Fin n, ‖z j‖ ^ 2 := EuclideanSpace.norm_sq_eq z
    have hle : ‖z‖ ≤ ∑ j : Fin n, ‖z j‖ := by
      calc ‖z‖ ≤ √(∑ j : Fin n, ‖z j‖ ^ 2) := by rw [← hsq, Real.sqrt_sq (norm_nonneg z)]
        _ ≤ ∑ j : Fin n, ‖z j‖ := by
            rw [Real.sqrt_le_iff]
            refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
            have : ∀ s : Finset (Fin n), ∑ j ∈ s, ‖z j‖ ^ 2 ≤ (∑ j ∈ s, ‖z j‖) ^ 2 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert j s hj ih =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sq]
                have hnn : 0 ≤ 2 * ‖z j‖ * ∑ k ∈ s, ‖z k‖ :=
                  mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
                    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                linarith
            exact this Finset.univ
    exact hle.trans (Finset.sum_le_sum fun j _ =>
      ((hbound j).choose_spec z hz).trans (le_max_left _ 0))
  have hclosed_P : IsClosed (mvZeroLocusCn P) := by
    have heq : mvZeroLocusCn P = ⋂ f ∈ (P : Set (MvPolynomial (Fin n) ℂ)),
        {z : Cn n | MvPolynomial.eval (fun j => z j) f = 0} := by
      ext z; simp [mvZeroLocusCn]
    rw [heq]
    exact isClosed_biInter fun f _ =>
      isClosed_singleton.preimage (differentiable_mvPolynomial_cn f).continuous
  have hclosed_pre : IsClosed (D.π ⁻¹' Metric.closedBall t₀ 1) :=
    Metric.isClosed_closedBall.preimage D.π.continuous
  exact (isCompact_closedBall (0 : Cn n) R).of_isClosed_subset
    (hclosed_P.inter hclosed_pre) hsub

private noncomputable def primeGoodBase {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) : Set (Cn D.d) :=
  {t : Cn D.d | MvPolynomial.eval (fun i => t i) (D.q * D.D) ≠ 0}

private noncomputable def primeLiftFn {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) (t : Cn D.d) (τ : ℂ) : Cn n :=
  Cn.mk fun j =>
    (MvPolynomial.eval (fun i => t i) D.q)⁻¹ *
      ((D.H j).map (MvPolynomial.eval fun i => t i)).eval τ

private lemma primeGoodBase_open_dense_connected {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [P.IsPrime] (D : PrimeParamData n P) :
    IsOpen (primeGoodBase D) ∧ Dense (primeGoodBase D) ∧ IsConnected (primeGoodBase D) :=
  mvPolynomial_compl_univ_open_dense_connected (mul_ne_zero D.hq0 D.hD0)

private lemma differentiableAt_cn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : E → Fin m → ℂ} {x : E} (hf : ∀ j, DifferentiableAt ℂ (fun y => f y j) x) :
    DifferentiableAt ℂ (fun y => Cn.mk (f y)) x := by
  have heq : (fun y => Cn.mk (f y)) = fun y => ∑ j : Fin m, (f y j) • (Cn.e j : Cn m) := by
    ext y i
    simp [Finset.sum_apply, Cn.e, Pi.single_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ => (hf j).smul_const (Cn.e j : Cn m)

private lemma primeLiftFn_differentiableOn {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) :
    DifferentiableOn ℂ (fun p : Cn D.d × ℂ => primeLiftFn D p.1 p.2)
      (primeGoodBase D ×ˢ Set.univ) := by
  intro p hp
  have hq_ne : MvPolynomial.eval (fun i => p.1 i) D.q ≠ 0 := by
    have hmul : MvPolynomial.eval (fun i => p.1 i) (D.q * D.D) ≠ 0 := hp.1
    rw [map_mul] at hmul
    exact left_ne_zero_of_mul hmul
  have hcoord : ∀ j : Fin n, DifferentiableAt ℂ
      (fun x : Cn D.d × ℂ =>
        (MvPolynomial.eval (fun i => x.1 i) D.q)⁻¹ *
          ((D.H j).map (MvPolynomial.eval fun i => x.1 i)).eval x.2) p := by
    intro j
    have hq_diff : Differentiable ℂ (fun x : Cn D.d × ℂ => MvPolynomial.eval (fun i => x.1 i) D.q) :=
      (differentiable_mvPolynomial_cn D.q).comp differentiable_fst
    have hinv_diff : DifferentiableAt ℂ
        (fun x : Cn D.d × ℂ => (MvPolynomial.eval (fun i => x.1 i) D.q)⁻¹) p :=
      (hq_diff.differentiableAt).inv hq_ne
    have hHj_diff : Differentiable ℂ
        (fun x : Cn D.d × ℂ => ((D.H j).map (MvPolynomial.eval fun i => x.1 i)).eval x.2) := by
      have heq : (fun x : Cn D.d × ℂ =>
            ((D.H j).map (MvPolynomial.eval fun i => x.1 i)).eval x.2) =
          fun x : Cn D.d × ℂ => ∑ k ∈ Finset.range ((D.H j).natDegree + 1),
            MvPolynomial.eval (fun i => x.1 i) ((D.H j).coeff k) * x.2 ^ k := by
        ext x
        rw [Polynomial.eval_eq_sum_range'
          (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_map]
      rw [heq]
      refine Differentiable.fun_sum fun k _ => ?_
      exact ((differentiable_mvPolynomial_cn ((D.H j).coeff k)).comp differentiable_fst).mul
        (differentiable_snd.pow k)
    exact hinv_diff.mul hHj_diff.differentiableAt
  exact (differentiableAt_cn_mk hcoord).differentiableWithinAt

private lemma primeParam_q_ne_zero_of_good {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {t : Cn D.d} (ht : t ∈ primeGoodBase D) :
    MvPolynomial.eval (fun i => t i) D.q ≠ 0 := by
  have hmul : MvPolynomial.eval (fun i => t i) (D.q * D.D) ≠ 0 := ht
  rw [map_mul] at hmul
  exact left_ne_zero_of_mul hmul

private lemma primeParam_D_ne_zero_of_good {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {t : Cn D.d} (ht : t ∈ primeGoodBase D) :
    MvPolynomial.eval (fun i => t i) D.D ≠ 0 := by
  have hmul : MvPolynomial.eval (fun i => t i) (D.q * D.D) ≠ 0 := ht
  rw [map_mul] at hmul
  exact right_ne_zero_of_mul hmul

private lemma primeParam_separable_of_good {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {t : Cn D.d} (ht : t ∈ primeGoodBase D) :
    (D.F.map (MvPolynomial.eval fun i => t i)).Separable := by
  let ev : MvPolynomial (Fin D.d) ℂ →+* ℂ := MvPolynomial.eval fun i => t i
  let Ft : ℂ[X] := D.F.map ev
  have hFt_monic : Ft.Monic := D.hF_monic.map ev
  have hFt_deg : Ft.natDegree = D.F.natDegree := D.hF_monic.natDegree_map ev
  have hFt_der_deg : Ft.derivative.natDegree = D.F.natDegree - 1 := by
    rw [monic_derivative_natDegree hFt_monic (hFt_deg.symm ▸ D.hF_deg), hFt_deg]
  have hres_ne : Polynomial.resultant Ft Ft.derivative ≠ 0 := by
    change Ft.resultant Ft.derivative Ft.natDegree Ft.derivative.natDegree ≠ 0
    rw [hFt_deg, hFt_der_deg]
    have hD_ev : ev D.D = Ft.resultant Ft.derivative D.F.natDegree (D.F.natDegree - 1) := by
      calc ev D.D = ev (D.F.resultant D.F.derivative D.F.natDegree (D.F.natDegree - 1)) := by
            rw [D.hD_eq]
        _ = Ft.resultant (D.F.derivative.map ev) D.F.natDegree (D.F.natDegree - 1) := by
            rw [← Polynomial.resultant_map_map]
        _ = Ft.resultant Ft.derivative D.F.natDegree (D.F.natDegree - 1) := by
            rw [Polynomial.derivative_map]
    rw [← hD_ev]
    exact primeParam_D_ne_zero_of_good D ht
  rw [Polynomial.separable_def]
  by_contra hnot
  exact hres_ne (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hFt_monic.ne_zero, hnot⟩)

private lemma primeParam_derivative_ne_zero {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {t : Cn D.d} (ht : t ∈ primeGoodBase D) {τ : ℂ}
    (hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0) :
    (D.F.map (MvPolynomial.eval fun i => t i)).derivative.eval τ ≠ 0 := by
  have hsep : IsCoprime (D.F.map (MvPolynomial.eval fun i => t i))
      (D.F.map (MvPolynomial.eval fun i => t i)).derivative :=
    primeParam_separable_of_good D ht
  obtain ⟨a, b, hab⟩ := hsep
  intro hder0
  have h1 := congrArg (Polynomial.eval τ) hab
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hroot, hder0, mul_zero, mul_zero, add_zero, Polynomial.eval_one] at h1
  exact zero_ne_one h1

private lemma primeLiftFn_forward {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {z : Cn n} (hz : z ∈ mvZeroLocusCn P)
    (ht : D.π z ∈ primeGoodBase D) :
    (D.F.map (MvPolynomial.eval fun i => D.π z i)).eval
        (MvPolynomial.eval (fun j => z j) D.α_poly) = 0 ∧
      z = primeLiftFn D (D.π z) (MvPolynomial.eval (fun j => z j) D.α_poly) := by
  let ev : MvPolynomial (Fin D.d) ℂ →+* ℂ := MvPolynomial.eval fun i => D.π z i
  let τ : ℂ := MvPolynomial.eval (fun j => z j) D.α_poly
  have hF0 : (D.F.map ev).eval τ = 0 := by
    have hm := hz _ D.F_eval_mem
    rwa [eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) D.F D.α_poly z] at hm
  refine ⟨hF0, Cn.ext fun j => ?_⟩
  have hq_ne : ev D.q ≠ 0 := primeParam_q_ne_zero_of_good D ht
  have hm := hz _ (D.H_eval_mem j)
  rw [map_sub, map_mul, eval_aeval_L D.L D.π (fun i => (D.hL i).2) D.q z,
    eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) (D.H j) D.α_poly z,
    MvPolynomial.eval_X, sub_eq_zero] at hm
  change z j = (ev D.q)⁻¹ * ((D.H j).map ev).eval τ
  exact eq_inv_mul_iff_mul_eq₀ hq_ne |>.mpr hm

private lemma primeLiftFn_backward {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) {t : Cn D.d} (ht : t ∈ primeGoodBase D) {τ : ℂ}
    (hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0) :
    primeLiftFn D t τ ∈ mvZeroLocusCn P ∧
      D.π (primeLiftFn D t τ) = t ∧
      MvPolynomial.eval (fun j => primeLiftFn D t τ j) D.α_poly = τ := by
  let ev : MvPolynomial (Fin D.d) ℂ →+* ℂ := MvPolynomial.eval fun i => t i
  let z : Cn n := primeLiftFn D t τ
  have hq_ne : ev D.q ≠ 0 := primeParam_q_ne_zero_of_good D ht
  have hqz : ∀ j : Fin n, ev D.q * z j = ((D.H j).map ev).eval τ := fun j => by
    change ev D.q * ((ev D.q)⁻¹ * ((D.H j).map ev).eval τ) = ((D.H j).map ev).eval τ
    rw [← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  have hzP : z ∈ mvZeroLocusCn P := by
    intro M hMP
    let r := M.totalDegree
    let Mtilde : (MvPolynomial (Fin D.d) ℂ)[X] :=
      ∑ s ∈ M.support,
        Polynomial.C (MvPolynomial.C (M.coeff s) * D.q ^ (r - s.degree)) *
          ∏ j ∈ s.support, D.H j ^ s j
    have hdvd : (D.F.map ev) ∣ (Mtilde.map ev) :=
      (Polynomial.mapRingHom ev).map_dvd (D.M_dvd M hMP)
    have hMtilde0 : (Mtilde.map ev).eval τ = 0 := by
      obtain ⟨Q, hQ⟩ := hdvd
      rw [hQ, Polynomial.eval_mul, hroot, zero_mul]
    have hpow_mul : (ev D.q) ^ r * MvPolynomial.eval (fun j => z j) M = (Mtilde.map ev).eval τ := by
      conv_lhs => rw [MvPolynomial.as_sum M, map_sum, Finset.mul_sum]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod]
      have hlhs_mon : MvPolynomial.eval (fun j => z j) (MvPolynomial.monomial s (M.coeff s)) =
          M.coeff s * ∏ j ∈ s.support, (z j) ^ s j := by
        rw [MvPolynomial.eval_monomial]
        rfl
      rw [hlhs_mon]
      have hdeg_le : s.degree ≤ r := Finset.le_sup (f := Finsupp.degree) hs
      have hpow_split : (ev D.q) ^ r = (ev D.q) ^ (r - s.degree) * (ev D.q) ^ s.degree := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]
      have hprod_eq : (ev D.q) ^ s.degree * ∏ j ∈ s.support, (z j) ^ s j =
          ∏ j ∈ s.support, (((D.H j).map ev) ^ s j).eval τ := by
        have hdeg_sum : (ev D.q) ^ s.degree = ∏ j ∈ s.support, (ev D.q) ^ s j := by
          rw [Finset.prod_pow_eq_pow_sum]; rfl
        rw [hdeg_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.eval_pow, ← mul_pow, hqz j]
      have hc : ev (MvPolynomial.C (M.coeff s) * D.q ^ (r - s.degree)) =
          M.coeff s * (ev D.q) ^ (r - s.degree) := by
        rw [map_mul, map_pow, MvPolynomial.eval_C]
      rw [hc]
      calc (ev D.q) ^ r * (M.coeff s * ∏ j ∈ s.support, (z j) ^ s j)
          = (M.coeff s * ((ev D.q) ^ (r - s.degree))) *
              ((ev D.q) ^ s.degree * ∏ j ∈ s.support, (z j) ^ s j) := by
            rw [hpow_split]; ring
        _ = (M.coeff s * (ev D.q) ^ (r - s.degree)) *
              ∏ j ∈ s.support, (((D.H j).map ev) ^ s j).eval τ := by
            rw [hprod_eq]
        _ = (M.coeff s * (ev D.q) ^ (r - s.degree)) *
              ∏ j ∈ s.support, (Polynomial.map ev (D.H j ^ s j)).eval τ := by
            congr 1; refine Finset.prod_congr rfl fun j _ => ?_; rw [Polynomial.map_pow]
    rw [hMtilde0] at hpow_mul
    exact (mul_eq_zero.mp hpow_mul).resolve_left (pow_ne_zero r hq_ne)
  have hpi : D.π z = t := by
    apply Cn.ext
    intro i
    apply mul_left_cancel₀ hq_ne
    have hL_ev : (D.π z) i = ∑ j : Fin n, (D.L i).coeff (Finsupp.single j 1) * z j := by
      rw [← (D.hL i).2 z]
      conv_lhs => rw [isHomogeneous_one_eq_sum (D.hL i).1, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hL_ev, Finset.mul_sum]
    have hprod_sum : (∑ j : Fin n, ev D.q * ((D.L i).coeff (Finsupp.single j 1) * z j)) =
        ∑ j : Fin n, (D.L i).coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ev D.q * ((D.L i).coeff (Finsupp.single j 1) * z j)
          = (D.L i).coeff (Finsupp.single j 1) * (ev D.q * z j) := by ring
        _ = (D.L i).coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := by rw [hqz j]
    rw [hprod_sum]
    have hdvd := Polynomial.map_dvd ev (D.π_rel i)
    obtain ⟨Q, hQ⟩ := hdvd
    have hev0 := congrArg (Polynomial.eval τ) hQ
    rw [Polynomial.eval_mul, hroot, zero_mul, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_sum, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum] at hev0
    have hleft_ev : ev (D.q * MvPolynomial.X i) = ev D.q * t i := by
      rw [map_mul, MvPolynomial.eval_X]
    have hright_ev : ∀ j : Fin n,
        ((Polynomial.C (MvPolynomial.C ((D.L i).coeff (Finsupp.single j 1))) * D.H j).map ev).eval τ =
          (D.L i).coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := fun j => by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_C]
    simp_rw [hright_ev] at hev0
    rw [hleft_ev, sub_eq_zero] at hev0
    exact hev0.symm
  have hα : MvPolynomial.eval (fun j => z j) D.α_poly = τ := by
    apply mul_left_cancel₀ hq_ne
    have hα_ev : MvPolynomial.eval (fun j => z j) D.α_poly =
        ∑ j : Fin n, D.α_poly.coeff (Finsupp.single j 1) * z j := by
      conv_lhs => rw [isHomogeneous_one_eq_sum D.hα_hom, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hα_ev, Finset.mul_sum]
    have hprod_sum : (∑ j : Fin n, ev D.q * (D.α_poly.coeff (Finsupp.single j 1) * z j)) =
        ∑ j : Fin n, D.α_poly.coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ev D.q * (D.α_poly.coeff (Finsupp.single j 1) * z j)
          = D.α_poly.coeff (Finsupp.single j 1) * (ev D.q * z j) := by ring
        _ = D.α_poly.coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := by rw [hqz j]
    rw [hprod_sum]
    have hdvd := Polynomial.map_dvd ev D.α_dvd
    obtain ⟨Q, hQ⟩ := hdvd
    have hev0 := congrArg (Polynomial.eval τ) hQ
    rw [Polynomial.eval_mul, hroot, zero_mul, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum] at hev0
    have hright_ev : ∀ j : Fin n,
        ((Polynomial.C (MvPolynomial.C (D.α_poly.coeff (Finsupp.single j 1))) * D.H j).map ev).eval τ =
          D.α_poly.coeff (Finsupp.single j 1) * ((D.H j).map ev).eval τ := fun j => by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_C]
    simp_rw [hright_ev] at hev0
    rw [sub_eq_zero] at hev0
    exact hev0.symm
  exact ⟨hzP, hpi, hα⟩

private lemma cn1_norm_eq (w : Cn 1) : ‖w‖ = ‖w 0‖ := by
  have hsq : ‖w‖ ^ 2 = ∑ i : Fin 1, ‖w i‖ ^ 2 := EuclideanSpace.norm_sq_eq w
  rw [Fin.sum_univ_one] at hsq
  calc ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ = √(‖w 0‖ ^ 2) := by rw [hsq]
    _ = ‖w 0‖ := Real.sqrt_sq (norm_nonneg _)

private lemma eval_map_mvPolynomial_eq_sum {d : ℕ} (F : (MvPolynomial (Fin d) ℂ)[X])
    (u : Cn d) (τ : ℂ) :
    (F.map (MvPolynomial.eval fun i => u i)).eval τ =
      ∑ k ∈ Finset.range (F.natDegree + 1),
        MvPolynomial.eval (fun i => u i) (F.coeff k) * τ ^ k := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]

private lemma prime_locus_good_branch_exists {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [P.IsPrime] (D : PrimeParamData n P) {t₀ : Cn D.d} (ht₀ : t₀ ∈ primeGoodBase D)
    {τ₀ : ℂ} (hF0_base : (D.F.map (MvPolynomial.eval fun i => t₀ i)).eval τ₀ = 0) :
    ∃ (ε σ : ℝ) (t_star : Cn D.d → ℂ),
      0 < ε ∧ 0 < σ ∧ Metric.ball t₀ σ ⊆ primeGoodBase D ∧
      DifferentiableOn ℂ t_star (Metric.ball t₀ σ) ∧
      (∀ u ∈ Metric.ball t₀ σ, t_star u ∈ Metric.ball τ₀ ε) ∧
      (∀ u ∈ Metric.ball t₀ σ, ∀ τ ∈ Metric.ball τ₀ ε,
        (D.F.map (MvPolynomial.eval fun i => u i)).eval τ = 0 ↔ τ = t_star u) := by
  let w₀ : Cn 1 := Cn.mk fun _ => τ₀
  let G : Cn 1 × Cn D.d → Cn 1 := fun p =>
    Cn.mk fun _ => ∑ k ∈ Finset.range (D.F.natDegree + 1),
      MvPolynomial.eval (fun i => p.2 i) (D.F.coeff k) * (p.1 0) ^ k
  let Ω : Set (Cn 1 × Cn D.d) := Set.univ ×ˢ primeGoodBase D
  have hΩ : IsOpen Ω := isOpen_univ.prod (primeGoodBase_open_dense_connected D).1
  have h0_mem : (w₀, t₀) ∈ Ω := ⟨trivial, ht₀⟩
  have hG0 : G (w₀, t₀) = 0 := Cn.ext fun _ => by
    dsimp [G, w₀]
    rw [← eval_map_mvPolynomial_eq_sum]
    exact hF0_base
  let proj0 : Cn 1 →L[ℂ] ℂ :=
    { toFun := fun w => w 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0 }
  have hG_diff_all : Differentiable ℂ G := by
    intro p
    have hcoord : ∀ _ : Fin 1, DifferentiableAt ℂ
        (fun x : Cn 1 × Cn D.d => ∑ k ∈ Finset.range (D.F.natDegree + 1),
          MvPolynomial.eval (fun i => x.2 i) (D.F.coeff k) * (proj0 x.1) ^ k) p := fun _ => by
      have hp1 : Differentiable ℂ (fun x : Cn 1 × Cn D.d => proj0 x.1) :=
        proj0.differentiable.comp differentiable_fst
      refine (Differentiable.fun_sum fun k _ => ?_).differentiableAt
      exact ((differentiable_mvPolynomial_cn (D.F.coeff k)).comp differentiable_snd).mul
        (hp1.pow k)
    exact differentiableAt_cn_mk hcoord
  have hBij : Function.Bijective (fderiv ℂ (fun w => G (w, t₀)) w₀) := by
    let lift0_lm : ℂ →ₗ[ℂ] Cn 1 :=
      { toFun := fun c => Cn.mk fun _ => c
        map_add' := fun _ _ => Cn.ext fun _ => rfl
        map_smul' := fun _ _ => Cn.ext fun _ => rfl }
    let lift0 : ℂ →L[ℂ] Cn 1 :=
      { toLinearMap := lift0_lm
        cont := lift0_lm.continuous_of_finiteDimensional }
    let Ft₀ : ℂ[X] := D.F.map (MvPolynomial.eval fun i => t₀ i)
    let derVal : ℂ := Ft₀.derivative.eval τ₀
    have hder_ne : derVal ≠ 0 := primeParam_derivative_ne_zero D ht₀ hF0_base
    have h1 : HasDerivAt (fun τ => Ft₀.eval τ) derVal τ₀ := Ft₀.hasDerivAt τ₀
    have h1' : HasFDerivAt (fun τ => Ft₀.eval τ)
        (ContinuousLinearMap.toSpanSingleton ℂ derVal) (proj0 w₀) :=
      h1.hasFDerivAt
    have h2 : HasFDerivAt (fun w : Cn 1 => Ft₀.eval (proj0 w))
        ((ContinuousLinearMap.toSpanSingleton ℂ derVal).comp proj0) w₀ :=
      h1'.comp w₀ proj0.hasFDerivAt
    have h3 : HasFDerivAt (fun w : Cn 1 => lift0 (Ft₀.eval (proj0 w)))
        (lift0.comp ((ContinuousLinearMap.toSpanSingleton ℂ derVal).comp proj0)) w₀ :=
      lift0.hasFDerivAt.comp w₀ h2
    have heqG : (fun w : Cn 1 => G (w, t₀)) = fun w => lift0 (Ft₀.eval (proj0 w)) :=
      funext fun w => Cn.ext fun _ => (eval_map_mvPolynomial_eq_sum D.F t₀ (w 0)).symm
    rw [heqG, h3.fderiv]
    constructor
    · intro v₁ v₂ hv
      have h0 := congrArg (fun u : Cn 1 => u 0) hv
      change (v₁ 0) • derVal = (v₂ 0) • derVal at h0
      rw [smul_eq_mul, smul_eq_mul] at h0
      have hv0 : v₁ 0 = v₂ 0 := mul_right_cancel₀ hder_ne h0
      exact Cn.ext fun i => (Fin.fin_one_eq_zero i).symm ▸ hv0
    · intro y
      refine ⟨Cn.mk fun _ => (y 0) * derVal⁻¹, Cn.ext fun i => ?_⟩
      change (y 0 * derVal⁻¹) • derVal = y i
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hder_ne, mul_one, Fin.fin_one_eq_zero i]
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, _, hmaps, _, hiff, _, _, _⟩ :=
    holomorphic_implicit_function_cn hΩ h0_mem hG_diff_all.differentiableOn hG0 hBij
  let t_star0 : Cn D.d → ℂ := fun u => (t_star u) 0
  have hsub_good : Metric.ball t₀ σ ⊆ primeGoodBase D := fun u hu => by
    have hmem : (w₀, u) ∈ Metric.ball w₀ ε ×ˢ Metric.ball t₀ σ :=
      Set.mk_mem_prod (Metric.mem_ball_self hε) hu
    exact (hsub hmem).2
  have hdiff0 : DifferentiableOn ℂ t_star0 (Metric.ball t₀ σ) := fun u hu =>
    (proj0.differentiableAt.comp u
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hu))).differentiableWithinAt
  have hmaps0 : ∀ u ∈ Metric.ball t₀ σ, t_star0 u ∈ Metric.ball τ₀ ε := fun u hu => by
    have hdist : dist (t_star u) w₀ < ε := hmaps hu
    rw [dist_eq_norm, cn1_norm_eq] at hdist
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist
  have hiff0 : ∀ u ∈ Metric.ball t₀ σ, ∀ τ ∈ Metric.ball τ₀ ε,
      (D.F.map (MvPolynomial.eval fun i => u i)).eval τ = 0 ↔ τ = t_star0 u :=
    fun u hu τ hτ => by
      let w : Cn 1 := Cn.mk fun _ => τ
      have hw_ball : w ∈ Metric.ball w₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, cn1_norm_eq]
        change ‖τ - τ₀‖ < ε
        rwa [← dist_eq_norm, ← Metric.mem_ball]
      have hG_iff := hiff u hu w hw_ball
      have hG_eq : ((D.F.map (MvPolynomial.eval fun i => u i)).eval τ = 0) ↔ G (w, u) = 0 := by
        rw [eval_map_mvPolynomial_eq_sum]
        constructor
        · intro h; exact Cn.ext fun _ => h
        · intro h; exact congrArg (fun v : Cn 1 => v 0) h
      rw [hG_eq, hG_iff]
      constructor
      · intro h; exact congrArg (fun v : Cn 1 => v 0) h
      · intro h; exact Cn.ext fun i => (Fin.fin_one_eq_zero i).symm ▸ h
  exact ⟨ε, σ, t_star0, hε, hσ, hsub_good, hdiff0, hmaps0, hiff0⟩

private lemma prime_locus_good_open_manifold {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [P.IsPrime] (D : PrimeParamData n P) {z₀ : Cn n}
    (hz₀ : z₀ ∈ mvZeroLocusCn P ∩ D.π ⁻¹' (primeGoodBase D)) :
    IsComplexManifoldAt D.d (mvZeroLocusCn P) z₀ := by
  let t₀ : Cn D.d := D.π z₀
  let τ₀ : ℂ := MvPolynomial.eval (fun j => z₀ j) D.α_poly
  have hF0_base : (D.F.map (MvPolynomial.eval fun i => t₀ i)).eval τ₀ = 0 :=
    (primeLiftFn_forward D hz₀.1 hz₀.2).1
  obtain ⟨ε, σ, t_star, hε, hσ, hO_sub_good, hdiff, hmaps, hiff⟩ :=
    prime_locus_good_branch_exists D hz₀.2 hF0_base
  let O : Set (Cn D.d) := Metric.ball t₀ σ
  let φ : Cn D.d → Cn n := fun t => primeLiftFn D t (t_star t)
  let W : Set (Cn n) :=
    {z : Cn n | D.π z ∈ Metric.ball t₀ σ ∧ MvPolynomial.eval (fun j => z j) D.α_poly ∈ Metric.ball τ₀ ε}
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.preimage D.π.continuous).inter
      (Metric.isOpen_ball.preimage (differentiable_mvPolynomial_cn D.α_poly).continuous)
  have hz₀_W : z₀ ∈ W := ⟨Metric.mem_ball_self hσ, Metric.mem_ball_self hε⟩
  have hφ_diff : DifferentiableOn ℂ φ O := by
    have h_eq_fn : φ = (fun p : Cn D.d × ℂ => primeLiftFn D p.1 p.2) ∘
        (fun x : Cn D.d => (x, t_star x)) := funext fun _ => rfl
    rw [h_eq_fn]
    intro t ht
    have hg_at : DifferentiableAt ℂ (fun x : Cn D.d => (x, t_star x)) t :=
      differentiableAt_id.prodMk (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds ht))
    have hf_open : IsOpen (primeGoodBase D ×ˢ (Set.univ : Set ℂ)) :=
      (primeGoodBase_open_dense_connected D).1.prod isOpen_univ
    have hf_at : DifferentiableAt ℂ (fun p : Cn D.d × ℂ => primeLiftFn D p.1 p.2) (t, t_star t) :=
      (primeLiftFn_differentiableOn D).differentiableAt
        (hf_open.mem_nhds ⟨hO_sub_good ht, trivial⟩)
    exact (hf_at.comp t hg_at).differentiableWithinAt
  refine ⟨hz₀.1, W, O, φ, D.π, hW_open, hz₀_W, Metric.isOpen_ball, hφ_diff,
    D.π.differentiable.differentiableOn, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u, huO, rfl⟩
      have hu_good : u ∈ primeGoodBase D := hO_sub_good huO
      have hroot_u : (D.F.map (MvPolynomial.eval fun i => u i)).eval (t_star u) = 0 :=
        (hiff u huO (t_star u) (hmaps u huO)).mpr rfl
      obtain ⟨hz_loc, hz_pi, hz_α⟩ := primeLiftFn_backward D hu_good hroot_u
      exact ⟨hz_loc, hz_pi.symm ▸ huO, hz_α.symm ▸ hmaps u huO⟩
    · rintro ⟨hz_loc, hpi_ball, hα_ball⟩
      have hz_good : D.π z ∈ primeGoodBase D := hO_sub_good hpi_ball
      obtain ⟨hroot_z, hz_lift⟩ := primeLiftFn_forward D hz_loc hz_good
      have hτz : MvPolynomial.eval (fun j => z j) D.α_poly = t_star (D.π z) :=
        (hiff (D.π z) hpi_ball _ hα_ball).mp hroot_z
      refine ⟨D.π z, hpi_ball, ?_⟩
      dsimp [φ]
      rw [← hτz]
      exact hz_lift.symm
  · intro u huO
    have hu_good : u ∈ primeGoodBase D := hO_sub_good huO
    have hroot_u : (D.F.map (MvPolynomial.eval fun i => u i)).eval (t_star u) = 0 :=
      (hiff u huO (t_star u) (hmaps u huO)).mpr rfl
    exact (primeLiftFn_backward D hu_good hroot_u).2.1

private lemma prime_locus_good_dense {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [hPp : P.IsPrime] (D : PrimeParamData n P) :
    mvZeroLocusCn P ⊆ closure (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D) := by
  intro z₀ hz₀
  let t₀ : Cn D.d := D.π z₀
  let S_fin : Finset (Cn n) := (prime_param_fiber_finite D t₀).toFinset
  let F_other : Finset (Cn n) := S_fin.erase z₀
  let Q_sep : MvPolynomial (Fin n) ℂ :=
    ∏ w ∈ F_other, ∑ j : Fin n, MvPolynomial.C (w j - z₀ j) * MvPolynomial.X j
  have hQ_sep0 : Q_sep ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w hw
    have hw_ne : w ≠ z₀ := (Finset.mem_erase.mp hw).1
    have hex : ∃ j : Fin n, w j - z₀ j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw_ne
      exact Cn.ext fun j => sub_eq_zero.mp (hall j)
    obtain ⟨j, hj⟩ := hex
    intro hzero
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (Finsupp.single j 1)) hzero
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hcoeff
    rw [show (0 : MvPolynomial (Fin n) ℂ).coeff (Finsupp.single j 1) = 0 from rfl] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simp at hcoeff; exact hj hcoeff
    · intro k _ hkj
      rw [MvPolynomial.coeff_X]
      split_ifs with h1
      · exfalso
        have hc := congrArg (fun u : Fin n →₀ ℕ => u j) h1
        simp [Finsupp.single_eq_same, hkj.symm] at hc
      · exact mul_zero _
    · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
  obtain ⟨c_sep, hc_sep⟩ := mvPolynomial_exists_eval_ne_zero_cn hQ_sep0
  let ℓ₀ : MvPolynomial (Fin n) ℂ :=
    (∑ j : Fin n, MvPolynomial.C (c_sep j) * MvPolynomial.X j) -
      MvPolynomial.C (∑ j : Fin n, c_sep j * z₀ j)
  have hℓ₀_z₀ : MvPolynomial.eval (fun j => z₀ j) ℓ₀ = 0 := by
    simp [ℓ₀, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hℓ₀_sep : ∀ w ∈ mvZeroLocusCn P ∩ D.π ⁻¹' {t₀},
      MvPolynomial.eval (fun j => w j) ℓ₀ = 0 → w = z₀ := by
    intro w hw hℓw
    by_contra hne
    have hw_other : w ∈ F_other :=
      Finset.mem_erase.mpr ⟨hne, (prime_param_fiber_finite D t₀).mem_toFinset.mpr hw⟩
    have hprod_ne : MvPolynomial.eval (fun j => c_sep j) Q_sep ≠ 0 := hc_sep
    rw [map_prod, Finset.prod_ne_zero_iff] at hprod_ne
    have hfac_ne := hprod_ne w hw_other
    rw [map_sum] at hfac_ne
    apply hfac_ne
    have hsum_eq : (∑ j : Fin n, MvPolynomial.eval (fun k => c_sep k)
          (MvPolynomial.C (w j - z₀ j) * MvPolynomial.X j)) =
        MvPolynomial.eval (fun j => w j) ℓ₀ := by
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ℓ₀, map_sub, map_sum]
      simp_rw [sub_mul, mul_comm]
      rw [Finset.sum_sub_distrib]
    exact hsum_eq.trans hℓw
  let A₀ := MvPolynomial (Fin D.d) ℂ
  let B := MvPolynomial (Fin n) ℂ ⧸ P
  let α₀ : B := Ideal.Quotient.mk P ℓ₀
  obtain ⟨Q₀, hQ₀_monic, hQ₀_eval, hQ₀_dvd⟩ :=
    prime_param_minpoly_bridge D.ψ D.hinj D.hint α₀
  have hQ₀_const0 : MvPolynomial.eval (fun i => t₀ i) (Q₀.coeff 0) = 0 := by
    have hmemP : Q₀.eval₂ (MvPolynomial.aeval D.L : A₀ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom ℓ₀ ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hq_comp : (Ideal.Quotient.mk P).comp (MvPolynomial.aeval D.L : A₀ →ₐ[ℂ] _).toRingHom =
          D.ψ.toRingHom := by
        rw [D.hψ_eq]
        rfl
      rw [Polynomial.hom_eval₂ Q₀ _ (Ideal.Quotient.mk P), hq_comp]
      exact hQ₀_eval
    have hz := hz₀ _ hmemP
    rw [eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) Q₀ ℓ₀ z₀, hℓ₀_z₀,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hz
    exact hz
  have hQ₀_deg : 1 ≤ Q₀.natDegree := by
    by_contra hlt
    have hdeg0 : Q₀.natDegree = 0 := by omega
    have hQ₁ : Q₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ₀_monic hdeg0
    have h1 := hQ₀_const0
    rw [hQ₁, Polynomial.coeff_one_zero, map_one] at h1
    exact one_ne_zero h1
  have hdense : Dense (primeGoodBase D) := (primeGoodBase_open_dense_connected D).2.1
  have hseq : ∀ m : ℕ, ∃ t : Cn D.d, t ∈ Metric.ball t₀ (1 / (m + 1 : ℝ)) ∧ t ∈ primeGoodBase D := by
    intro m
    have hr : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    obtain ⟨t, ht_ball, ht_good⟩ :=
      hdense.inter_open_nonempty (Metric.ball t₀ (1 / (m + 1 : ℝ))) Metric.isOpen_ball
        ⟨t₀, Metric.mem_ball_self hr⟩
    exact ⟨t, ht_ball, ht_good⟩
  let t_m : ℕ → Cn D.d := fun m => (hseq m).choose
  have ht_ball : ∀ m : ℕ, t_m m ∈ Metric.ball t₀ (1 / (m + 1 : ℝ)) := fun m => (hseq m).choose_spec.1
  have ht_good : ∀ m : ℕ, t_m m ∈ primeGoodBase D := fun m => (hseq m).choose_spec.2
  have h_lift_pt : ∀ m : ℕ, ∃ z_m : Cn n, ∃ τ_m : ℂ,
      z_m ∈ mvZeroLocusCn P ∧ D.π z_m = t_m m ∧ MvPolynomial.eval (fun j => z_m j) ℓ₀ = τ_m ∧
        ‖τ_m‖ ^ Q₀.natDegree ≤ ‖MvPolynomial.eval (fun i => t_m m i) (Q₀.coeff 0)‖ := by
    intro m
    let ev : A₀ →+* ℂ := MvPolynomial.eval fun i => t_m m i
    let Qm : ℂ[X] := Q₀.map ev
    have hQm_monic : Qm.Monic := hQ₀_monic.map ev
    have hQm_deg : Qm.natDegree = Q₀.natDegree := hQ₀_monic.natDegree_map ev
    have hQm_roots_ne : Qm.roots.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      have hcard : Qm.roots.card = Qm.natDegree :=
        IsAlgClosed.card_roots_eq_natDegree (p := Qm)
      intro hemp
      rw [hemp, Multiset.card_zero] at hcard
      omega
    obtain ⟨τ_m, hτ_mem, hτ_min⟩ :=
      Finset.exists_min_image Qm.roots.toFinset (fun r => ‖r‖) hQm_roots_ne
    have hτ_root : Qm.eval τ_m = 0 := by
      rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots hQm_monic.ne_zero]
      exact Multiset.mem_toFinset.mp hτ_mem
    have hnorm_le : ‖τ_m‖ ^ Q₀.natDegree ≤ ‖ev (Q₀.coeff 0)‖ := by
      have hprod_eval : Qm.eval 0 = (Qm.roots.map fun r => 0 - r).prod :=
        (IsAlgClosed.splits Qm).eval_eq_prod_roots_of_monic hQm_monic 0
      have hqm0 : Qm.eval 0 = ev (Q₀.coeff 0) := by
        dsimp [Qm]
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rw [hqm0] at hprod_eval
      have hnorm_prod : ‖ev (Q₀.coeff 0)‖ = (Qm.roots.map fun r => ‖r‖).prod := by
        rw [hprod_eval]
        have hmult : ∀ s : Multiset ℂ, ‖(s.map fun r : ℂ => 0 - r).prod‖ = (s.map fun r => ‖r‖).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | @cons a s ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, zero_sub, norm_neg, ih,
              Multiset.map_cons, Multiset.prod_cons]
        exact hmult Qm.roots
      rw [hnorm_prod]
      have hpow_le : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖τ_m‖ ≤ ‖r‖) →
          ‖τ_m‖ ^ s.card ≤ (s.map fun r => ‖r‖).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
            (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
            (by positivity) (norm_nonneg a)
      have hcard_eq : Qm.roots.card = Q₀.natDegree := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hQm_deg]
      rw [← hcard_eq]
      exact hpow_le Qm.roots fun r hr => hτ_min r (Multiset.mem_toFinset.mpr hr)
    let θ : A₀[X] →+* B := Polynomial.eval₂RingHom D.ψ.toRingHom α₀
    let e : A₀[X] →+* ℂ := Polynomial.eval₂RingHom ev τ_m
    have hker_le : RingHom.ker θ.rangeRestrict ≤ RingHom.ker e := by
      intro R_poly hR
      rw [RingHom.mem_ker, Subtype.ext_iff] at hR
      change θ R_poly = 0 at hR
      rw [RingHom.mem_ker]
      have hdvd := hQ₀_dvd R_poly hR
      obtain ⟨U, hU⟩ := hdvd
      rw [hU, map_mul]
      have heQ : e Q₀ = 0 := by
        change Q₀.eval₂ ev τ_m = 0
        rw [← Polynomial.eval_map]
        exact hτ_root
      rw [heQ, zero_mul]
    let g_quot : A₀[X] ⧸ RingHom.ker θ.rangeRestrict →+* ℂ :=
      Ideal.Quotient.lift (RingHom.ker θ.rangeRestrict) e hker_le
    let eqv_θ : (A₀[X] ⧸ RingHom.ker θ.rangeRestrict) ≃+* θ.range :=
      RingHom.quotientKerEquivOfSurjective θ.rangeRestrict_surjective
    let g₀ : θ.range →+* ℂ := g_quot.comp eqv_θ.symm.toRingHom
    have hg₀_apply : ∀ R_poly : A₀[X], g₀ (θ.rangeRestrict R_poly) = e R_poly := fun R_poly => by
      dsimp [g₀]
      have h1 : eqv_θ (Ideal.Quotient.mk (RingHom.ker θ.rangeRestrict) R_poly) = θ.rangeRestrict R_poly :=
        RingHom.quotientKerEquivOfSurjective_apply_mk θ.rangeRestrict_surjective R_poly
      rw [← h1, eqv_θ.symm_apply_apply]
      rfl
    have hg₀_surj : Function.Surjective g₀ := fun c =>
      ⟨θ.rangeRestrict (Polynomial.C (MvPolynomial.C c)), by
        rw [hg₀_apply]
        dsimp [e, ev]
        rw [Polynomial.eval₂_C, MvPolynomial.eval_C]⟩
    let 𝔪₀ : Ideal θ.range := RingHom.ker g₀
    have h𝔪₀_max : 𝔪₀.IsMaximal := RingHom.ker_isMaximal_of_surjective g₀ hg₀_surj
    have h𝔪₀_prime : 𝔪₀.IsPrime := h𝔪₀_max.isPrime
    have h_sub_int : θ.range.subtype.IsIntegral := by
      intro b
      obtain ⟨R_b, hRb_monic, hRb_ev⟩ := D.hint b
      let liftA : A₀ →+* θ.range := θ.rangeRestrict.comp Polynomial.C
      refine ⟨R_b.map liftA, hRb_monic.map liftA, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : θ.range.subtype.comp liftA = D.ψ.toRingHom := RingHom.ext fun a => by
        change θ (Polynomial.C a) = D.ψ a
        exact Polynomial.eval₂_C D.ψ.toRingHom α₀
      rw [hcomp]
      exact hRb_ev
    let : Algebra θ.range B := θ.range.subtype.toAlgebra
    have : Algebra.IsIntegral θ.range B := ⟨h_sub_int⟩
    have hbot_under : Ideal.under θ.range (⊥ : Ideal B) ≤ 𝔪₀ := by
      intro x hx
      rw [Ideal.mem_under] at hx
      change (x : B) ∈ (⊥ : Ideal B) at hx
      rw [Ideal.mem_bot] at hx
      have hx0 : x = 0 := Subtype.ext hx
      rw [hx0]
      exact 𝔪₀.zero_mem
    obtain ⟨𝔮, -, h𝔮_prime, h𝔮_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral 𝔪₀ (⊥ : Ideal B) hbot_under
    have hcomap_eq : Ideal.comap θ.range.subtype 𝔮 = 𝔪₀ := by
      rw [← h𝔮_over, Ideal.under_def]
      rfl
    let φ_q : θ.range ⧸ 𝔪₀ →+* B ⧸ 𝔮 :=
      Ideal.quotientMap 𝔮 θ.range.subtype (le_of_eq hcomap_eq.symm)
    have hφ_inj : Function.Injective φ_q :=
      Ideal.quotientMap_injective' (le_of_eq hcomap_eq)
    have hφ_int : φ_q.IsIntegral := by
      intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨R_b, hRb_monic, hRb_ev⟩ := h_sub_int b
      refine ⟨R_b.map (Ideal.Quotient.mk 𝔪₀), hRb_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp_mk : φ_q.comp (Ideal.Quotient.mk 𝔪₀) = (Ideal.Quotient.mk 𝔮).comp θ.range.subtype := by
        ext ⟨r, hr⟩
        rfl
      rw [hcomp_mk, ← Polynomial.hom_eval₂ R_b θ.range.subtype (Ideal.Quotient.mk 𝔮), hRb_ev, map_zero]
    have hθ_field : IsField (θ.range ⧸ 𝔪₀) := by
      let eqv_g₀ := RingHom.quotientKerEquivOfSurjective hg₀_surj
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
      refine ⟨eqv_g₀.symm (eqv_g₀ x)⁻¹, ?_⟩
      apply eqv_g₀.injective
      rw [map_mul, eqv_g₀.apply_symm_apply, map_one]
      have hx0 : eqv_g₀ x ≠ 0 := fun h => hx (eqv_g₀.injective (by simp [h]))
      exact mul_inv_cancel₀ hx0
    let : Algebra (θ.range ⧸ 𝔪₀) (B ⧸ 𝔮) := φ_q.toAlgebra
    have : Algebra.IsIntegral (θ.range ⧸ 𝔪₀) (B ⧸ 𝔮) := ⟨hφ_int⟩
    have : IsDomain (B ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
    have hB_field : IsField (B ⧸ 𝔮) :=
      (Algebra.IsIntegral.isField_iff_isField hφ_inj).mp hθ_field
    have h𝔮_max : 𝔮.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔮 hB_field
    let 𝔪 : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.comap (Ideal.Quotient.mk P) 𝔮
    have h𝔪_max : 𝔪.IsMaximal := by
      refine ⟨fun htop => h𝔮_max.ne_top ?_, fun J hJ => ?_⟩
      · have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ 𝔪 := htop ▸ Submodule.mem_top
        rw [Ideal.mem_comap, map_one] at h1
        exact Ideal.eq_top_of_isUnit_mem 𝔮 h1 isUnit_one
      · obtain ⟨hJ_le, f, hfJ, hf𝔪⟩ := SetLike.lt_iff_le_and_exists.mp hJ
        rw [Ideal.mem_comap] at hf𝔪
        have htop_𝔮 : 𝔮 ⊔ Ideal.span {(Ideal.Quotient.mk P) f} = ⊤ := by
          by_contra hnt
          exact hf𝔪 (h𝔮_max.eq_of_le hnt le_sup_left ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
        have h1mem : (1 : B) ∈ 𝔮 ⊔ Ideal.span {(Ideal.Quotient.mk P) f} := by
          rw [htop_𝔮]; exact Submodule.mem_top
        rw [Submodule.mem_sup] at h1mem
        obtain ⟨q_b, hq_b, s_b, hs_b, hsum⟩ := h1mem
        rw [Ideal.mem_span_singleton] at hs_b
        obtain ⟨c_b, rfl⟩ := hs_b
        obtain ⟨r_c, rfl⟩ := Ideal.Quotient.mk_surjective c_b
        have h_in_𝔪 : 1 - f * r_c ∈ 𝔪 := by
          rw [Ideal.mem_comap, map_sub, map_one, map_mul]
          have heq_q : 1 - (Ideal.Quotient.mk P) f * (Ideal.Quotient.mk P) r_c = q_b := by
            rw [← hsum]; ring
          rw [heq_q]
          exact hq_b
        have h1J : (1 : MvPolynomial (Fin n) ℂ) ∈ J := by
          have : 1 = (1 - f * r_c) + f * r_c := by ring
          rw [this]
          exact J.add_mem (hJ_le h_in_𝔪) (J.mul_mem_right r_c hfJ)
        exact Ideal.eq_top_of_isUnit_mem J h1J isUnit_one
    obtain ⟨z_raw, hz_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ h𝔪_max
    let z_m : Cn n := Cn.mk z_raw
    have hzP_m : z_m ∈ mvZeroLocusCn P := by
      intro f hfP
      have hf𝔪 : f ∈ 𝔪 := by rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hfP]; exact 𝔮.zero_mem
      rw [hz_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_def,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hf𝔪
      exact hf𝔪
    have hmem_eval : ∀ R_poly : A₀[X], ∀ g : MvPolynomial (Fin n) ℂ,
        Ideal.Quotient.mk P g = θ R_poly →
        g - MvPolynomial.C (e R_poly) ∈ 𝔪 := fun R_poly g hg_eq => by
      rw [Ideal.mem_comap, map_sub]
      let el : θ.range := θ.rangeRestrict R_poly - θ.rangeRestrict (Polynomial.C (MvPolynomial.C (e R_poly)))
      have hel_ker : el ∈ 𝔪₀ := by
        rw [RingHom.mem_ker, map_sub, hg₀_apply, hg₀_apply]
        dsimp [e, ev]
        rw [Polynomial.eval₂_C, MvPolynomial.eval_C, sub_self]
      have hel_𝔮 : (el : B) ∈ 𝔮 := by
        rw [← hcomap_eq, Ideal.mem_comap] at hel_ker
        exact hel_ker
      have hel_val : (el : B) = Ideal.Quotient.mk P g - Ideal.Quotient.mk P (MvPolynomial.C (e R_poly)) := by
        dsimp [el]
        rw [← hg_eq]
        congr 1
        change θ (Polynomial.C (MvPolynomial.C (e R_poly))) =
          Ideal.Quotient.mk P (MvPolynomial.C (e R_poly))
        dsimp [θ]
        rw [Polynomial.eval₂_C]
        exact (D.ψ.commutes (e R_poly)).trans rfl
      rwa [← hel_val]
    have hpi_m : D.π z_m = t_m m := by
      apply Cn.ext
      intro i
      have hm1 : D.L i - MvPolynomial.C (t_m m i) ∈ 𝔪 := by
        have hC_eq : e (Polynomial.C (MvPolynomial.X i)) = t_m m i := by
          dsimp [e, ev]
          rw [Polynomial.eval₂_C, MvPolynomial.eval_X]
        rw [← hC_eq]
        refine hmem_eval (Polynomial.C (MvPolynomial.X i)) (D.L i) ?_
        dsimp [θ]
        rw [Polynomial.eval₂_C, D.hψ_eq]
        change (Ideal.Quotient.mk P) (D.L i) =
          (Ideal.Quotient.mkₐ ℂ P) ((MvPolynomial.aeval D.L) (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      simp only [hz_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, MvPolynomial.aeval_def,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id, MvPolynomial.eval_C, sub_eq_zero] at hm1
      change MvPolynomial.eval (fun j => z_m j) (D.L i) = t_m m i at hm1
      rwa [(D.hL i).2 z_m] at hm1
    have hℓ_m : MvPolynomial.eval (fun j => z_m j) ℓ₀ = τ_m := by
      have hm1 : ℓ₀ - MvPolynomial.C τ_m ∈ 𝔪 := by
        have hX_eq : e Polynomial.X = τ_m := by
          dsimp [e]
          exact Polynomial.eval₂_X ev τ_m
        rw [← hX_eq]
        refine hmem_eval Polynomial.X ℓ₀ ?_
        dsimp [θ, α₀]
        exact (Polynomial.eval₂_X D.ψ.toRingHom ((Ideal.Quotient.mk P) ℓ₀)).symm
      simp only [hz_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, MvPolynomial.aeval_def,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id, MvPolynomial.eval_C, sub_eq_zero] at hm1
      exact hm1
    exact ⟨z_m, τ_m, hzP_m, hpi_m, hℓ_m, hnorm_le⟩
  let z_m : ℕ → Cn n := fun m => (h_lift_pt m).choose
  let τ_m : ℕ → ℂ := fun m => (h_lift_pt m).choose_spec.choose
  have hzP_m : ∀ m, z_m m ∈ mvZeroLocusCn P := fun m => (h_lift_pt m).choose_spec.choose_spec.1
  have hpi_m : ∀ m, D.π (z_m m) = t_m m := fun m => (h_lift_pt m).choose_spec.choose_spec.2.1
  have hℓ_m : ∀ m, MvPolynomial.eval (fun j => z_m m j) ℓ₀ = τ_m m :=
    fun m => (h_lift_pt m).choose_spec.choose_spec.2.2.1
  have hnorm_m : ∀ m, ‖τ_m m‖ ^ Q₀.natDegree ≤ ‖MvPolynomial.eval (fun i => t_m m i) (Q₀.coeff 0)‖ :=
    fun m => (h_lift_pt m).choose_spec.choose_spec.2.2.2
  have ht_lim : Filter.Tendsto t_m Filter.atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    have h1 := Metric.mem_ball.mp (ht_ball m)
    have h2 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
      gcongr
    exact h1.trans_le (h2.trans hN.le)
  have hτ_lim : Filter.Tendsto τ_m Filter.atTop (𝓝 0) := by
    have hcoeff_cont : ContinuousAt (fun t : Cn D.d => MvPolynomial.eval (fun i => t i) (Q₀.coeff 0)) t₀ :=
      (differentiable_mvPolynomial_cn (Q₀.coeff 0)).continuous.continuousAt
    have hev_lim : Filter.Tendsto (fun m => ‖MvPolynomial.eval (fun i => t_m m i) (Q₀.coeff 0)‖)
        Filter.atTop (𝓝 0) := by
      have h0 : ‖MvPolynomial.eval (fun i => t₀ i) (Q₀.coeff 0)‖ = 0 := by rw [hQ₀_const0, norm_zero]
      rw [← h0]
      exact (hcoeff_cont.tendsto.comp ht_lim).norm
    rw [Metric.tendsto_atTop] at hev_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hev_lim (ε ^ Q₀.natDegree) (pow_pos hε _)
    refine ⟨N, fun m hm => ?_⟩
    have hm_bd := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm_bd
    rw [dist_zero_right]
    have hpow_lt : ‖τ_m m‖ ^ Q₀.natDegree < ε ^ Q₀.natDegree := (hnorm_m m).trans_lt hm_bd
    exact lt_of_pow_lt_pow_left₀ Q₀.natDegree hε.le hpow_lt
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hnone
  push Not at hnone
  let K : Set (Cn n) := mvZeroLocusCn P ∩ D.π ⁻¹' Metric.closedBall t₀ 1
  have hK_cpt : IsCompact K := prime_param_preimage_closedBall_compact D t₀
  have hm_in_K : ∀ m : ℕ, z_m m ∈ K := fun m => by
    refine ⟨hzP_m m, ?_⟩
    rw [Set.mem_preimage, hpi_m m]
    have hlt := Metric.mem_ball.mp (ht_ball m)
    have hle1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact Metric.mem_closedBall.mpr (hlt.le.trans hle1)
  obtain ⟨z_lim, hz_lim_K, φ_sub, hφ_mono, hφ_lim⟩ := hK_cpt.tendsto_subseq hm_in_K
  have hpi_lim : Filter.Tendsto (fun k => D.π (z_m (φ_sub k))) Filter.atTop (𝓝 (D.π z_lim)) :=
    D.π.continuous.continuousAt.tendsto.comp hφ_lim
  have hpi_t : Filter.Tendsto (fun k => D.π (z_m (φ_sub k))) Filter.atTop (𝓝 t₀) := by
    have heq : (fun k => D.π (z_m (φ_sub k))) = fun k => t_m (φ_sub k) := funext fun k => hpi_m _
    rw [heq]
    exact ht_lim.comp hφ_mono.tendsto_atTop
  have hz_lim_pi : D.π z_lim = t₀ := tendsto_nhds_unique hpi_lim hpi_t
  have hℓ_lim : Filter.Tendsto (fun k => MvPolynomial.eval (fun j => z_m (φ_sub k) j) ℓ₀)
      Filter.atTop (𝓝 (MvPolynomial.eval (fun j => z_lim j) ℓ₀)) :=
    (differentiable_mvPolynomial_cn ℓ₀).continuous.continuousAt.tendsto.comp hφ_lim
  have hℓ_0 : Filter.Tendsto (fun k => MvPolynomial.eval (fun j => z_m (φ_sub k) j) ℓ₀)
      Filter.atTop (𝓝 0) := by
    have heq : (fun k => MvPolynomial.eval (fun j => z_m (φ_sub k) j) ℓ₀) = fun k => τ_m (φ_sub k) :=
      funext fun k => hℓ_m _
    rw [heq]
    exact hτ_lim.comp hφ_mono.tendsto_atTop
  have hz_lim_ℓ0 : MvPolynomial.eval (fun j => z_lim j) ℓ₀ = 0 := tendsto_nhds_unique hℓ_lim hℓ_0
  have hz_lim_eq : z_lim = z₀ := hℓ₀_sep z_lim ⟨hz_lim_K.1, hz_lim_pi⟩ hz_lim_ℓ0
  rw [hz_lim_eq] at hφ_lim
  have hnear := (Metric.tendsto_atTop.mp hφ_lim) ε hε
  obtain ⟨k₀, hk₀⟩ := hnear
  have hgood_k : z_m (φ_sub k₀) ∈ mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D :=
    ⟨hzP_m _, by simp only [Set.mem_preimage, hpi_m]; exact ht_good _⟩
  have hlt := hk₀ k₀ le_rfl
  exact absurd hlt (not_lt_of_ge (by rw [dist_comm]; exact hnone _ hgood_k))

private lemma affine_rank_le_dim_pos {N r s : ℕ}
    {P : Ideal (MvPolynomial (Fin N) ℂ)} [P.IsPrime] (D : PrimeParamData N P)
    {B₀ : Set (Cn r)} (hB₀_open : IsOpen B₀) {φ : Cn r → Cn N}
    (hφ_B₀ : DifferentiableOn ℂ φ B₀)
    {u_star : Cn r} (hu_star_mem : u_star ∈ B₀)
    (hs_max : ∀ u ∈ B₀,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun v => D.π (φ v)) u).toLinearMap) ≤ s)
    (hu_star_rk :
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun v => D.π (φ v)) u_star).toLinearMap) = s)
    (_hs_le_d : s ≤ D.d) (hDr : D.d < r)
    (hfib_inf : ∀ {m : ℕ} (_hm : 1 ≤ m) {y₀ : Cn m} {ρ : ℝ} (_hρ : 0 < ρ)
      (g : Cn m → Cn r), (∀ y ∈ Metric.ball y₀ ρ, g y ∈ B₀) →
      Set.InjOn g (Metric.ball y₀ ρ) →
      ∀ t_const : Cn D.d, (∀ y ∈ Metric.ball y₀ ρ, D.π (φ (g y)) = t_const) → False) :
    False := by
  classical
  let f : Cn r → Cn D.d := fun u => D.π (φ u)
  have hf_diff : DifferentiableOn ℂ f B₀ := fun u hu =>
    (D.π.differentiableAt.comp u (hφ_B₀.differentiableAt (hB₀_open.mem_nhds hu))).differentiableWithinAt
  let A : Cn r →L[ℂ] Cn D.d := fderiv ℂ f u_star
  let K : Submodule ℂ (Cn r) := LinearMap.ker A.toLinearMap
  let R_im : Submodule ℂ (Cn D.d) := LinearMap.range A.toLinearMap
  have hrk_R : Module.finrank ℂ R_im = s := hu_star_rk
  have hrk_K : Module.finrank ℂ K = r - s := by
    have hadd := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    change Module.finrank ℂ R_im + Module.finrank ℂ K = Module.finrank ℂ (Cn r) at hadd
    rw [hrk_R, finrank_euclideanSpace_fin] at hadd
    omega
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl K
  have hrk_W₁ : Module.finrank ℂ W₁ = s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW₁
    rw [hrk_K, finrank_euclideanSpace_fin] at hadd
    omega
  let b₁ : Module.Basis (Fin s) ℂ W₁ := Module.finBasisOfFinrankEq ℂ W₁ hrk_W₁
  let b₂ : Module.Basis (Fin (r - s)) ℂ K := Module.finBasisOfFinrankEq ℂ K hrk_K
  let proj₁ : Fin s → (Cn s →L[ℂ] ℂ) := fun i =>
    { toFun := fun w => w i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin s => ℂ) i }
  let L₁_clm : Cn s →L[ℂ] Cn r := ∑ i : Fin s, (proj₁ i).smulRight (b₁ i : Cn r)
  let proj₂ : Fin (r - s) → (Cn (r - s) →L[ℂ] ℂ) := fun j =>
    { toFun := fun y => y j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin (r - s) => ℂ) j }
  let L₂_clm : Cn (r - s) →L[ℂ] Cn r := ∑ j : Fin (r - s), (proj₂ j).smulRight (b₂ j : Cn r)
  let e_dom : Cn s × Cn (r - s) →L[ℂ] Cn r := L₁_clm.coprod L₂_clm
  have he_dom_apply : ∀ (w : Cn s) (y : Cn (r - s)),
      e_dom (w, y) = (∑ i : Fin s, w i • (b₁ i : Cn r)) + ∑ j : Fin (r - s), y j • (b₂ j : Cn r) :=
    fun w y => by
      change L₁_clm w + L₂_clm y = _
      dsimp [L₁_clm, L₂_clm]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl
  have he_inj : Function.Injective e_dom := by
    intro p₁ p₂ hp
    have hsub : e_dom (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    rw [he_dom_apply] at hsub
    let u₁ : Cn r := ∑ i : Fin s, (p₁.1 - p₂.1) i • (b₁ i : Cn r)
    let u₂ : Cn r := ∑ j : Fin (r - s), (p₁.2 - p₂.2) j • (b₂ j : Cn r)
    have hu₁W : u₁ ∈ W₁ := W₁.sum_mem fun i _ => W₁.smul_mem _ (b₁ i).2
    have hu₂K : u₂ ∈ K := K.sum_mem fun j _ => K.smul_mem _ (b₂ j).2
    have hu_sum : u₁ + u₂ = 0 := hsub
    have hu₂W : u₂ ∈ W₁ := by
      have : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hu_sum
      rw [this]
      exact W₁.neg_mem hu₁W
    have hu₂0 : u₂ = 0 := by
      have hmem : u₂ ∈ K ⊓ W₁ := ⟨hu₂K, hu₂W⟩
      rw [hW₁.inf_eq_bot] at hmem
      exact hmem
    have hu₁0 : u₁ = 0 := by rwa [hu₂0, add_zero] at hu_sum
    have hp1 : p₁.1 = p₂.1 := Cn.ext fun i => by
      have hb1 : (∑ k : Fin s, (p₁.1 - p₂.1) k • b₁ k) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul]
        exact hu₁0
      have hc := congrArg (fun v : W₁ => b₁.repr v i) hb1
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hc
      exact sub_eq_zero.mp hc
    have hp2 : p₁.2 = p₂.2 := Cn.ext fun j => by
      have hb2 : (∑ k : Fin (r - s), (p₁.2 - p₂.2) k • b₂ k) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul]
        exact hu₂0
      have hc := congrArg (fun v : K => b₂.repr v j) hb2
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hc
      exact sub_eq_zero.mp hc
    exact Prod.ext hp1 hp2
  have he_surj : Function.Surjective e_dom := fun x => by
    have hx_sup : x ∈ K ⊔ W₁ := hW₁.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨k, hk, w₁, hw₁, hkx⟩ := Submodule.mem_sup.mp hx_sup
    let w : Cn s := Cn.mk fun i => b₁.repr ⟨w₁, hw₁⟩ i
    let y : Cn (r - s) := Cn.mk fun j => b₂.repr ⟨k, hk⟩ j
    refine ⟨(w, y), ?_⟩
    rw [he_dom_apply]
    have hw_sum : (∑ i : Fin s, w i • (b₁ i : Cn r)) = w₁ := by
      have hs_eq : (∑ i : Fin s, b₁.repr ⟨w₁, hw₁⟩ i • b₁ i) = ⟨w₁, hw₁⟩ :=
        b₁.sum_repr ⟨w₁, hw₁⟩
      have hs_val := congrArg Subtype.val hs_eq
      rw [Submodule.coe_sum] at hs_val
      simpa only [SetLike.val_smul] using hs_val
    have hk_sum : (∑ j : Fin (r - s), y j • (b₂ j : Cn r)) = k := by
      have hs_eq : (∑ j : Fin (r - s), b₂.repr ⟨k, hk⟩ j • b₂ j) = ⟨k, hk⟩ :=
        b₂.sum_repr ⟨k, hk⟩
      have hs_val := congrArg Subtype.val hs_eq
      rw [Submodule.coe_sum] at hs_val
      simpa only [SetLike.val_smul] using hs_val
    rw [hw_sum, hk_sum, add_comm, hkx]
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl R_im
  let b_ran : Module.Basis (Fin s) ℂ R_im := Module.finBasisOfFinrankEq ℂ R_im hrk_R
  let L_Y : Cn D.d →ₗ[ℂ] Cn s :=
    (WithLp.linearEquiv 2 ℂ (Fin s → ℂ)).symm.toLinearMap ∘ₗ
      (b_ran.equivFun.toLinearMap ∘ₗ R_im.projectionOnto W₂ hW₂)
  let P_Y : Cn D.d →L[ℂ] Cn s := L_Y.toContinuousLinearMap
  have hPY_inj : ∀ v ∈ R_im, P_Y v = 0 → v = 0 := fun v hv hpv => by
    have hv1 : R_im.projectionOnto W₂ hW₂ v = 0 := by
      apply b_ran.equivFun.injective
      apply (WithLp.linearEquiv 2 ℂ (Fin s → ℂ)).symm.injective
      change L_Y v = 0 at hpv
      dsimp [L_Y] at hpv
      exact hpv.trans (Eq.symm (by simp only [map_zero]))
    rw [Submodule.projectionOnto_apply_of_mem_left hW₂ hv] at hv1
    exact congrArg Subtype.val hv1
  obtain ⟨⟨w₀, y₀⟩, hp₀_eq⟩ := he_surj u_star
  let Ω : Set (Cn s × Cn (r - s)) := e_dom ⁻¹' B₀
  have hΩ_open : IsOpen Ω := hB₀_open.preimage e_dom.continuous
  have hp₀_Ω : (w₀, y₀) ∈ Ω := by
    change e_dom (w₀, y₀) ∈ B₀
    rw [hp₀_eq]
    exact hu_star_mem
  let G₀ : Cn s × Cn (r - s) → Cn s := fun p => P_Y (f (e_dom p)) - P_Y (f u_star)
  have hG₀_diff : DifferentiableOn ℂ G₀ Ω := fun p hp => by
    have hf_at : DifferentiableAt ℂ f (e_dom p) :=
      hf_diff.differentiableAt (hB₀_open.mem_nhds hp)
    exact ((P_Y.differentiableAt.comp (e_dom p) hf_at).comp p
      e_dom.differentiableAt).sub_const _ |>.differentiableWithinAt
  have hG₀_0 : G₀ (w₀, y₀) = 0 := by
    dsimp [G₀]
    rw [hp₀_eq, sub_self]
  let e_left : Cn s →L[ℂ] Cn s × Cn (r - s) := ContinuousLinearMap.inl ℂ (Cn s) (Cn (r - s))
  have hdom_deriv : ∀ (w : Cn s) (y : Cn (r - s)),
      HasFDerivAt (fun w' : Cn s => e_dom (w', y)) (e_dom.comp e_left) w := fun w y => by
    have h1 : HasFDerivAt (fun w' : Cn s => e_left w' + (0, y)) e_left w :=
      e_left.hasFDerivAt.add_const (0, y)
    have h2 : (fun w' : Cn s => e_dom (e_left w' + (0, y))) = fun w' : Cn s => e_dom (w', y) :=
      funext fun w' => by simp [e_left]
    rw [← h2]
    exact e_dom.hasFDerivAt.comp w h1
  have hG₀_deriv : ∀ (w : Cn s) (y : Cn (r - s)), (w, y) ∈ Ω →
      fderiv ℂ (fun w' => G₀ (w', y)) w =
        P_Y.comp ((fderiv ℂ f (e_dom (w, y))).comp (e_dom.comp e_left)) :=
    fun w y hwy => by
      have hf_at : DifferentiableAt ℂ f (e_dom (w, y)) :=
        hf_diff.differentiableAt (hB₀_open.mem_nhds hwy)
      have hcomp1 : HasFDerivAt (fun w' => f (e_dom (w', y)))
          ((fderiv ℂ f (e_dom (w, y))).comp (e_dom.comp e_left)) w := by
        change HasFDerivAt (f ∘ fun w' => e_dom (w', y))
          ((fderiv ℂ f (e_dom (w, y))).comp (e_dom.comp e_left)) w
        exact hf_at.hasFDerivAt.comp w (hdom_deriv w y)
      have hcomp2 : HasFDerivAt (fun w' => P_Y (f (e_dom (w', y))) - P_Y (f u_star))
          (P_Y.comp ((fderiv ℂ f (e_dom (w, y))).comp (e_dom.comp e_left))) w :=
        (P_Y.hasFDerivAt.comp w hcomp1).sub_const _
      exact hcomp2.fderiv
  have hBij₀ : Function.Bijective (fderiv ℂ (fun w => G₀ (w, y₀)) w₀) := by
    rw [hG₀_deriv w₀ y₀ hp₀_Ω, hp₀_eq]
    change Function.Bijective (P_Y.comp (A.comp (e_dom.comp e_left)))
    have hinj0 : Function.Injective (P_Y.comp (A.comp (e_dom.comp e_left))) := by
      intro w₁ w₂ hw
      have hsub : (P_Y.comp (A.comp (e_dom.comp e_left))) (w₁ - w₂) = 0 := by
        rw [map_sub, hw, sub_self]
      have hAw : A (e_dom (w₁ - w₂, 0)) = 0 :=
        hPY_inj _ (LinearMap.mem_range_self _ _) hsub
      have h_in_K : e_dom (w₁ - w₂, 0) ∈ K := hAw
      have h_in_W₁ : e_dom (w₁ - w₂, 0) ∈ W₁ := by
        rw [he_dom_apply]
        have hz0 : (∑ j : Fin (r - s), (0 : Cn (r - s)) j • (b₂ j : Cn r)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            change (0 : ℂ) • (b₂ j : Cn r) = 0
            exact zero_smul _ _
        rw [hz0, add_zero]
        exact W₁.sum_mem fun i _ => W₁.smul_mem _ (b₁ i).2
      have h0 : e_dom (w₁ - w₂, 0) = 0 := by
        have hmem : e_dom (w₁ - w₂, 0) ∈ K ⊓ W₁ := ⟨h_in_K, h_in_W₁⟩
        rw [hW₁.inf_eq_bot] at hmem
        exact hmem
      have hpair : (w₁ - w₂, (0 : Cn (r - s))) = (0, 0) := he_inj (h0.trans (map_zero e_dom).symm)
      exact sub_eq_zero.mp (congrArg Prod.fst hpair)
    exact ⟨hinj0, LinearMap.injective_iff_surjective.mp hinj0⟩
  obtain ⟨ε, σ, w_star, hε, hσ, hsub, hdiff_w, _, hmaps, _, hiff, hpert, _, _⟩ :=
    holomorphic_implicit_function_cn hΩ_open hp₀_Ω hG₀_diff hG₀_0 hBij₀
  let g_y : Cn (r - s) → Cn r := fun y => e_dom (w_star y, y)
  have hgy_B₀ : ∀ y ∈ Metric.ball y₀ σ, g_y y ∈ B₀ := fun y hy =>
    hsub ⟨hmaps hy, hy⟩
  have hgy_diff : DifferentiableOn ℂ g_y (Metric.ball y₀ σ) := fun y hy =>
    (e_dom.differentiableAt.comp y
      ((hdiff_w.differentiableAt (Metric.isOpen_ball.mem_nhds hy)).prodMk differentiableAt_id)).differentiableWithinAt
  have hfgy_diff : DifferentiableOn ℂ (fun y => f (g_y y)) (Metric.ball y₀ σ) := fun y hy =>
    ((hf_diff.differentiableAt (hB₀_open.mem_nhds (hgy_B₀ y hy))).comp y
      (hgy_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy))).differentiableWithinAt
  have hfgy_deriv0 : ∀ y ∈ Metric.ball y₀ σ, fderiv ℂ (fun y' => f (g_y y')) y = 0 := by
    intro y hy
    let u_y := g_y y
    let R_y : Submodule ℂ (Cn D.d) := LinearMap.range (fderiv ℂ f u_y).toLinearMap
    have hwy_Ω : (w_star y, y) ∈ Ω := hsub ⟨hmaps hy, hy⟩
    have hBij_y : Function.Bijective (fderiv ℂ (fun w' => G₀ (w', y)) (w_star y)) :=
      (hpert (w_star y) (hmaps hy) y hy).1
    rw [hG₀_deriv (w_star y) y hwy_Ω] at hBij_y
    let PY_rest : R_y →ₗ[ℂ] Cn s := P_Y.toLinearMap.comp R_y.subtype
    have hPY_surj : Function.Surjective PY_rest := fun target => by
      obtain ⟨w, hw⟩ := hBij_y.2 target
      exact ⟨⟨(fderiv ℂ f u_y) (e_dom (w, 0)), LinearMap.mem_range_self _ _⟩, hw⟩
    have hPY_inj_y : Function.Injective PY_rest := by
      have hadd := LinearMap.finrank_range_add_finrank_ker PY_rest
      have hran : LinearMap.range PY_rest = ⊤ := LinearMap.range_eq_top.mpr hPY_surj
      rw [hran, finrank_top, finrank_euclideanSpace_fin] at hadd
      have hRy_le : Module.finrank ℂ R_y ≤ s := hs_max u_y (hgy_B₀ y hy)
      have hker0 : Module.finrank ℂ (LinearMap.ker PY_rest) = 0 := by omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    have hconst_G : ∀ y' ∈ Metric.ball y₀ σ, P_Y (f (g_y y')) = P_Y (f u_star) := fun y' hy' => by
      have h0 : G₀ (w_star y', y') = 0 := (hiff y' hy' (w_star y') (hmaps hy')).mpr rfl
      exact sub_eq_zero.mp h0
    have hderiv_PG0 : fderiv ℂ (fun y' => P_Y (f (g_y y'))) y = 0 := by
      have hev : (fun y' => P_Y (f (g_y y'))) =ᶠ[𝓝 y] fun _ => P_Y (f u_star) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hconst_G
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hfgy_at : DifferentiableAt ℂ (fun y' => f (g_y y')) y :=
      hfgy_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    have hchain_PG : fderiv ℂ (fun y' => P_Y (f (g_y y'))) y = P_Y.comp (fderiv ℂ (fun y' => f (g_y y')) y) :=
      (P_Y.hasFDerivAt.comp y hfgy_at.hasFDerivAt).fderiv
    have hf_at_uy : DifferentiableAt ℂ f u_y :=
      hf_diff.differentiableAt (hB₀_open.mem_nhds (hgy_B₀ y hy))
    have hgy_at : DifferentiableAt ℂ g_y y :=
      hgy_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    have hchain_f : fderiv ℂ (fun y' => f (g_y y')) y = (fderiv ℂ f u_y).comp (fderiv ℂ g_y y) := by
      change fderiv ℂ (f ∘ g_y) y = (fderiv ℂ f u_y).comp (fderiv ℂ g_y y)
      exact (hf_at_uy.hasFDerivAt.comp y hgy_at.hasFDerivAt).fderiv
    refine ContinuousLinearMap.ext fun v => ?_
    have hv_mem : (fderiv ℂ (fun y' => f (g_y y')) y) v ∈ R_y := by
      rw [hchain_f]
      exact LinearMap.mem_range_self _ _
    have hv_ker : PY_rest ⟨(fderiv ℂ (fun y' => f (g_y y')) y) v, hv_mem⟩ = 0 := by
      change P_Y ((fderiv ℂ (fun y' => f (g_y y')) y) v) = 0
      exact congrArg (fun L : Cn (r - s) →L[ℂ] Cn s => L v) (hchain_PG.symm.trans hderiv_PG0)
    have hv0 := hPY_inj_y (hv_ker.trans (map_zero PY_rest).symm)
    exact congrArg Subtype.val hv0
  have hconst_f : ∀ y ∈ Metric.ball y₀ σ, D.π (φ (g_y y)) = f (g_y y₀) := fun y hy =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y₀ σ).isPreconnected hfgy_diff
      hfgy_deriv0 hy (Metric.mem_ball_self hσ)
  have hgy_inj : Set.InjOn g_y (Metric.ball y₀ σ) := fun y₁ _ y₂ _ heq =>
    congrArg Prod.snd (he_inj heq)
  exact hfib_inf (by omega : 1 ≤ r - s) hσ g_y hgy_B₀ hgy_inj (f (g_y y₀)) hconst_f

private lemma affine_isComplexManifoldAt_le_algDim_aux {N r : ℕ} {V : Set (Cn N)} {z : Cn N}
    (h : IsComplexManifoldAt r V z) :
    (r : WithBot ℕ) ≤ affineAlgDimWithBot V := by
  classical
  obtain ⟨hzV, W, O, φ, ψ, hWo, hzW, hOo, hφ, hψ, himg, hleft⟩ := h
  have hz_im : z ∈ φ '' O := by rw [himg]; exact ⟨hzV, hzW⟩
  obtain ⟨u₀, hu₀O, rfl⟩ := hz_im
  obtain ⟨δ, hδ_pos, hball_O⟩ := Metric.isOpen_iff.mp hOo u₀ hu₀O
  let B₀ : Set (Cn r) := Metric.ball u₀ δ
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_pre : IsPreconnected B₀ := (convex_ball u₀ δ).isPreconnected
  have hB₀_ne : B₀.Nonempty := ⟨u₀, Metric.mem_ball_self hδ_pos⟩
  have hφ_B₀ : DifferentiableOn ℂ φ B₀ := hφ.mono hball_O
  have hφ_V : ∀ u ∈ B₀, φ u ∈ V := fun u hu =>
    (by rw [← himg]; exact ⟨u, hball_O hu, rfl⟩ : φ u ∈ V ∩ W).1
  let I : Ideal (MvPolynomial (Fin N) ℂ) := affineVanishingIdeal V
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin N) ℂ) ∈ I := htop ▸ Submodule.mem_top
    change (1 : MvPolynomial (Fin N) ℂ) ∈ affineVanishingIdeal V at h1
    rw [affineVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at h1
    have hmem : Cn.mk (fun j => φ u₀ j) ∈ V := by
      rw [show Cn.mk (fun j => φ u₀ j) = φ u₀ from Cn.ext fun _ => rfl]
      exact hzV
    have hz1 := h1 (fun j => φ u₀ j) hmem
    simp at hz1
  have hS_fin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  let F_min : Finset (Ideal (MvPolynomial (Fin N) ℂ)) := hS_fin.toFinset
  have hex_P : ∃ P ∈ I.minimalPrimes, φ '' B₀ ⊆ mvZeroLocusCn P := by
    by_contra hno
    push Not at hno
    have hpt : ∀ P ∈ F_min, ∃ u ∈ B₀, ∃ f ∈ P, MvPolynomial.eval (fun j => φ u j) f ≠ 0 := by
      intro P hP
      have hP' : P ∈ I.minimalPrimes := hS_fin.mem_toFinset.mp hP
      have hsub := hno P hP'
      rw [Set.not_subset] at hsub
      obtain ⟨_, ⟨u, hu, rfl⟩, hnot⟩ := hsub
      simp only [mvZeroLocusCn, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨f, hfP, hf0⟩ := hnot
      exact ⟨u, hu, f, hfP, hf0⟩
    let f_ch : Ideal (MvPolynomial (Fin N) ℂ) → MvPolynomial (Fin N) ℂ := fun P =>
      if hP : P ∈ F_min then (hpt P hP).choose_spec.2.choose else 0
    have hf_ch_eq : ∀ P (hP : P ∈ F_min), f_ch P = (hpt P hP).choose_spec.2.choose :=
      fun P hP => by simp [f_ch, hP]
    have hf_mem : ∀ P ∈ F_min, f_ch P ∈ P := fun P hP => by
      rw [hf_ch_eq P hP]
      exact (hpt P hP).choose_spec.2.choose_spec.1
    have hf_ne : ∀ P ∈ F_min, ∃ u ∈ B₀, MvPolynomial.eval (fun j => φ u j) (f_ch P) ≠ 0 :=
      fun P hP => by
        refine ⟨(hpt P hP).choose, (hpt P hP).choose_spec.1, ?_⟩
        rw [hf_ch_eq P hP]
        exact (hpt P hP).choose_spec.2.choose_spec.2
    have hall_ne : ∀ S : Finset (Ideal (MvPolynomial (Fin N) ℂ)),
        (∀ P ∈ S, ∃ u ∈ B₀, MvPolynomial.eval (fun j => φ u j) (f_ch P) ≠ 0) →
        ∀ V₀ : Set (Cn r), V₀ ⊆ B₀ → IsOpen V₀ → V₀.Nonempty →
          ∃ w ∈ V₀, ∀ P ∈ S, MvPolynomial.eval (fun j => φ w j) (f_ch P) ≠ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ V₀ _ _ hV₀_ne
        obtain ⟨w, hw⟩ := hV₀_ne
        exact ⟨w, hw, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | @insert P S hPS ih =>
        intro hne V₀ hV₀B hV₀_open hV₀_ne
        have hg_diff : DifferentiableOn ℂ
            (fun u : Cn r => MvPolynomial.eval (fun j => φ u j) (f_ch P)) B₀ :=
          fun u hu => ((differentiable_mvPolynomial_cn (f_ch P)).differentiableAt.comp u
            (hφ_B₀.differentiableAt (hB₀_open.mem_nhds hu))).differentiableWithinAt
        obtain ⟨w₁, hw₁⟩ := hne P (Finset.mem_insert_self P S)
        obtain ⟨w₂, hw₂V, hw₂_ne⟩ := differentiableOn_exists_ne_zero_of_open_subset
          hB₀_open hB₀_pre hg_diff ⟨w₁, hw₁⟩ hV₀_open hV₀_ne hV₀B
        let V₁ : Set (Cn r) := {u ∈ V₀ | MvPolynomial.eval (fun j => φ u j) (f_ch P) ≠ 0}
        have hV₁_open : IsOpen V₁ := by
          have hg_cont : ContinuousOn (fun u : Cn r => MvPolynomial.eval (fun j => φ u j) (f_ch P)) V₀ :=
            (hg_diff.mono hV₀B).continuousOn
          exact hg_cont.isOpen_inter_preimage hV₀_open isOpen_compl_singleton
        have hV₁_sub : V₁ ⊆ B₀ := fun _ hu => hV₀B hu.1
        have hV₁_ne : V₁.Nonempty := ⟨w₂, hw₂V, hw₂_ne⟩
        obtain ⟨w, hwV₁, hwS⟩ := ih (fun Q hQ => hne Q (Finset.mem_insert_of_mem hQ))
          V₁ hV₁_sub hV₁_open hV₁_ne
        refine ⟨w, hwV₁.1, fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQS
        · exact hwV₁.2
        · exact hwS Q hQS
    obtain ⟨w, hwB₀, hw_all⟩ := hall_ne F_min hf_ne B₀ Set.Subset.rfl hB₀_open hB₀_ne
    let f_prod : MvPolynomial (Fin N) ℂ := ∏ P ∈ F_min, f_ch P
    have hf_rad : f_prod ∈ I.radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro P hP
      have hPF : P ∈ F_min := hS_fin.mem_toFinset.mpr hP
      change f_prod ∈ P
      dsimp [f_prod]
      rw [← Finset.mul_prod_erase F_min f_ch hPF]
      exact P.mul_mem_right _ (hf_mem P hPF)
    obtain ⟨k, hkI⟩ := hf_rad
    have hpow0 : (MvPolynomial.eval (fun j => φ w j) f_prod) ^ k = 0 := by
      rw [← map_pow]
      have hkV : f_prod ^ k ∈ affineVanishingIdeal V := hkI
      rw [affineVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at hkV
      have hmem : Cn.mk (fun j => φ w j) ∈ V := by
        rw [show Cn.mk (fun j => φ w j) = φ w from Cn.ext fun _ => rfl]
        exact hφ_V w hwB₀
      exact hkV (fun j => φ w j) hmem
    have hf0 : MvPolynomial.eval (fun j => φ w j) f_prod = 0 := eq_zero_of_pow_eq_zero hpow0
    rw [map_prod, Finset.prod_eq_zero_iff] at hf0
    obtain ⟨P, hPF, hP0⟩ := hf0
    exact hw_all P hPF hP0
  obtain ⟨P, hP_min, hφ_sub⟩ := hex_P
  have hPp : P.IsPrime := hP_min.1.1
  let D := mkPrimeParamData P
  have hD_le : (D.d : WithBot ℕ) ≤ affineAlgDimWithBot V := by
    have hbdd : BddAbove {k : WithBot ℕ | ∃ Q ∈ I.minimalPrimes,
        ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin N) ℂ ⧸ Q) = (d : WithBot ℕ∞) ∧
          k = (d : WithBot ℕ)} := by
      refine ⟨(N : WithBot ℕ), ?_⟩
      rintro k ⟨Q, hQ, dQ, hdQ, rfl⟩
      have hQp : Q.IsPrime := hQ.1.1
      let DQ := mkPrimeParamData Q
      have hdeq : dQ = DQ.d := by
        have := hdQ.symm.trans DQ.hdim
        norm_cast at this
      rw [hdeq]
      exact WithBot.coe_le_coe.mpr DQ.hd_le
    exact le_csSup hbdd ⟨P, hP_min, D.d, D.hdim, rfl⟩
  suffices hr_le : r ≤ D.d from (WithBot.coe_le_coe.mpr hr_le).trans hD_le
  by_contra hlt_d
  have hDr : D.d < r := Nat.lt_of_not_le hlt_d
  let f : Cn r → Cn D.d := fun u => D.π (φ u)
  have hf_diff : DifferentiableOn ℂ f B₀ := fun u hu =>
    (D.π.differentiableAt.comp u (hφ_B₀.differentiableAt (hB₀_open.mem_nhds hu))).differentiableWithinAt
  let T : Cn r → ℕ := fun u => Module.finrank ℂ (LinearMap.range (fderiv ℂ f u).toLinearMap)
  have hT_le : ∀ u, T u ≤ D.d := fun u => by
    have h1 := Submodule.finrank_le (LinearMap.range (fderiv ℂ f u).toLinearMap)
    simpa [Cn, finrank_euclideanSpace_fin] using h1
  let rkSet : Finset ℕ := (Finset.range (D.d + 1)).filter fun s => ∃ u ∈ B₀, T u = s
  have hrk_ne : rkSet.Nonempty := ⟨T u₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_le u₀)), u₀, Metric.mem_ball_self hδ_pos, rfl⟩⟩
  let s : ℕ := rkSet.max' hrk_ne
  have hs_spec : s ∈ rkSet := Finset.max'_mem rkSet hrk_ne
  obtain ⟨u_star, hu_star_mem, hu_star_rk⟩ := (Finset.mem_filter.mp hs_spec).2
  have hs_max : ∀ u ∈ B₀, T u ≤ s := fun u hu =>
    Finset.le_max' rkSet (T u) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_le u)), u, hu, rfl⟩)
  have hs_le_d : s ≤ D.d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_spec).1)
  have hφ_inj_on : ∀ u₁ ∈ B₀, ∀ u₂ ∈ B₀, φ u₁ = φ u₂ → u₁ = u₂ := fun u₁ hu₁ u₂ hu₂ heq => by
    have := congrArg ψ heq
    rwa [hleft u₁ (hball_O hu₁), hleft u₂ (hball_O hu₂)] at this
  have hfib_inf : ∀ {m : ℕ} (_hm : 1 ≤ m) {y₀ : Cn m} {ρ : ℝ} (_hρ : 0 < ρ)
      (g : Cn m → Cn r), (∀ y ∈ Metric.ball y₀ ρ, g y ∈ B₀) →
      Set.InjOn g (Metric.ball y₀ ρ) →
      ∀ t_const : Cn D.d, (∀ y ∈ Metric.ball y₀ ρ, D.π (φ (g y)) = t_const) → False := by
    intro m hm y₀ ρ hρ g hgB hg_inj t_const hconst
    let idx : Fin m := ⟨0, hm⟩
    let pt : ℕ → Cn m := fun k => Cn.mk fun i =>
      y₀ i + if i = idx then ((ρ / (k + 2 : ℝ) : ℝ) : ℂ) else 0
    have hpt_ball : ∀ k : ℕ, pt k ∈ Metric.ball y₀ ρ := fun k => by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖pt k - y₀‖ ^ 2 = ∑ i : Fin m, ‖(pt k - y₀) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      have hpt_diff : ∀ i : Fin m, (pt k - y₀) i = if i = idx then ((ρ / (k + 2 : ℝ) : ℝ) : ℂ) else 0 :=
        fun i => by dsimp [pt]; ring
      have hterm : ∑ i : Fin m, ‖(pt k - y₀) i‖ ^ 2 = (ρ / (k + 2 : ℝ)) ^ 2 := by
        simp_rw [hpt_diff]
        rw [Finset.sum_eq_single idx]
        · simp only [↓reduceIte, Complex.norm_real,
            Real.norm_of_nonneg (show 0 ≤ ρ / (k + 2 : ℝ) by positivity)]
        · intro i _ hi
          simp [hi]
        · intro hi; exact False.elim (hi (Finset.mem_univ idx))
      rw [hterm] at hsq
      have hnorm_eq : ‖pt k - y₀‖ = ρ / (k + 2 : ℝ) := by
        calc ‖pt k - y₀‖ = √(‖pt k - y₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = √((ρ / (k + 2 : ℝ)) ^ 2) := by rw [hsq]
          _ = ρ / (k + 2 : ℝ) := Real.sqrt_sq (by positivity)
      rw [hnorm_eq, div_lt_iff₀ (by positivity)]
      have hk : (1 : ℝ) < k + 2 := by linarith
      nlinarith
    have hpt_inj : Function.Injective pt := fun a b hab => by
      have hc := congrArg (fun u : Cn m => u idx) hab
      change y₀ idx + ((ρ / (a + 2 : ℝ) : ℝ) : ℂ) = y₀ idx + ((ρ / (b + 2 : ℝ) : ℝ) : ℂ) at hc
      have hc' := congrArg Complex.re (add_left_cancel hc)
      simp only [Complex.ofReal_re] at hc'
      have hpa : (0 : ℝ) < a + 2 := by positivity
      have hpb : (0 : ℝ) < b + 2 := by positivity
      rw [div_eq_div_iff hpa.ne' hpb.ne'] at hc'
      exact_mod_cast add_right_cancel (mul_left_cancel₀ hρ.ne' hc'.symm)
    have h_to_fib : ∀ k : ℕ, φ (g (pt k)) ∈ mvZeroLocusCn P ∩ D.π ⁻¹' {t_const} := fun k =>
      ⟨hφ_sub ⟨g (pt k), hgB (pt k) (hpt_ball k), rfl⟩, hconst (pt k) (hpt_ball k)⟩
    have h_fib_inj : Function.Injective (fun k : ℕ => φ (g (pt k))) := fun a b hab =>
      hpt_inj (hg_inj (hpt_ball a) (hpt_ball b)
        (hφ_inj_on _ (hgB _ (hpt_ball a)) _ (hgB _ (hpt_ball b)) hab))
    have hS_inf : (mvZeroLocusCn P ∩ D.π ⁻¹' {t_const}).Infinite :=
      Set.infinite_of_injective_forall_mem h_fib_inj h_to_fib
    exact hS_inf (prime_param_fiber_finite D t_const)
  by_cases hs0 : s = 0
  · have hf0 : ∀ u ∈ B₀, fderiv ℂ f u = 0 := fun u hu => by
      have hle0 : T u ≤ 0 := hs0 ▸ hs_max u hu
      have hbot : LinearMap.range (fderiv ℂ f u).toLinearMap = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hle0)
      ext v
      have hv : (fderiv ℂ f u) v ∈ LinearMap.range (fderiv ℂ f u).toLinearMap :=
        LinearMap.mem_range_self _ v
      rw [hbot, Submodule.mem_bot] at hv
      change ((fderiv ℂ f u) v) _ = 0
      rw [hv]
      rfl
    have hconst : ∀ u ∈ B₀, D.π (φ u) = f u₀ := fun u hu =>
      hB₀_open.is_const_of_fderiv_eq_zero hB₀_pre hf_diff hf0 hu (Metric.mem_ball_self hδ_pos)
    exact hfib_inf (by omega : 1 ≤ r) hδ_pos id (fun _ hu => hu)
      (fun _ _ _ _ h => h) (f u₀) hconst
  · exact affine_rank_le_dim_pos D hB₀_open hφ_B₀ hu_star_mem hs_max
      hu_star_rk hs_le_d hDr hfib_inf

private noncomputable def lineSliceAlgHom {d : ℕ} (t v : Cn d) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval fun i => Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X

private lemma lineSliceAlgHom_eval {d : ℕ} (t v : Cn d) (p : MvPolynomial (Fin d) ℂ) (ζ : ℂ) :
    (lineSliceAlgHom t v p).eval ζ = MvPolynomial.eval (fun i => (t + ζ • v) i) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [lineSliceAlgHom, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Polynomial.eval_C, MvPolynomial.eval_C]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.eval_mul, ih]
    congr 1
    rw [lineSliceAlgHom, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm ζ (v i)]

private lemma lineSliceAlgHom_homog_natDegree_le_coeff {d : ℕ} (t v : Cn d)
    {h : MvPolynomial (Fin d) ℂ} {m : ℕ} (hh : h.IsHomogeneous m) :
    (lineSliceAlgHom t v h).natDegree ≤ m ∧
      (lineSliceAlgHom t v h).coeff m = MvPolynomial.eval (fun i => v i) h := by
  have h_as_sum : h = ∑ s ∈ h.support, MvPolynomial.monomial s (h.coeff s) := MvPolynomial.as_sum h
  have hterm : ∀ s ∈ h.support,
      (lineSliceAlgHom t v (MvPolynomial.monomial s (h.coeff s))).natDegree ≤ m ∧
        (lineSliceAlgHom t v (MvPolynomial.monomial s (h.coeff s))).coeff m =
          MvPolynomial.eval (fun i => v i) (MvPolynomial.monomial s (h.coeff s)) := by
    intro s hs
    have hs_deg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hh (MvPolynomial.mem_support_iff.mp hs)
    have hmon : MvPolynomial.monomial s (h.coeff s) =
        MvPolynomial.C (h.coeff s) * ∏ i ∈ s.support, MvPolynomial.X i ^ s i := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hmon, map_mul, map_prod]
    have hC_alg : lineSliceAlgHom t v (MvPolynomial.C (h.coeff s)) = Polynomial.C (h.coeff s) := by
      rw [lineSliceAlgHom, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    have hprod_eq : ∏ i ∈ s.support, lineSliceAlgHom t v (MvPolynomial.X i ^ s i) =
        ∏ i ∈ s.support, (Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X) ^ s i :=
      Finset.prod_congr rfl fun i _ => by rw [map_pow, lineSliceAlgHom, MvPolynomial.aeval_X]
    rw [hC_alg, hprod_eq]
    have hsum_deg : ∑ i ∈ s.support, s i = m := by
      rw [← hs_deg]; rfl
    have hlin : ∀ i : Fin d,
        (Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 ∧
          (Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X).coeff 1 = v i := fun i =>
      ⟨(Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_mul_le (p := Polynomial.C (v i)) (q := Polynomial.X)).trans
              (by simp))),
        by simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]⟩
    have hpow : ∀ i : Fin d,
        ((Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree ≤ s i ∧
          ((Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X) ^ s i).coeff (s i) = v i ^ s i :=
      fun i =>
        (poly_pow_natDegree_le_one (hlin i).1 (s i)).imp id fun h => by rw [h, (hlin i).2]
    have hprod := poly_prod_natDegree_le s.support
      (fun i => (Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X) ^ s i)
      (fun i => s i) fun i _ => (hpow i).1
    rw [hsum_deg] at hprod
    have hdeg_le : (Polynomial.C (h.coeff s) *
        ∏ i ∈ s.support, (Polynomial.C (t i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree ≤ m := by
      calc _ ≤ (Polynomial.C (h.coeff s)).natDegree + _ := Polynomial.natDegree_mul_le
        _ ≤ 0 + m := Nat.add_le_add (by simp) hprod.1
        _ = m := zero_add m
    refine ⟨hdeg_le, ?_⟩
    rw [Polynomial.coeff_C_mul, hprod.2, map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hpow i).2, map_pow, MvPolynomial.eval_X]
  have hsum_deg : ∀ S : Finset (Fin d →₀ ℕ), S ⊆ h.support →
      (lineSliceAlgHom t v (∑ s ∈ S, MvPolynomial.monomial s (h.coeff s))).natDegree ≤ m ∧
        (lineSliceAlgHom t v (∑ s ∈ S, MvPolynomial.monomial s (h.coeff s))).coeff m =
          MvPolynomial.eval (fun i => v i) (∑ s ∈ S, MvPolynomial.monomial s (h.coeff s)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      obtain ⟨ihd, ihc⟩ := ih (Finset.Subset.trans (Finset.subset_insert a S) hS)
      obtain ⟨had, hac⟩ := hterm a (hS (Finset.mem_insert_self a S))
      rw [Finset.sum_insert ha, map_add, map_add]
      exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le had ihd), by
        simp only [Polynomial.coeff_add, hac, ihc]⟩
  conv_lhs => rw [h_as_sum]
  conv_rhs => rw [h_as_sum]
  exact hsum_deg h.support Finset.Subset.rfl

private lemma mvPolynomial_eval_line_topCoeff {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) :
    ∃ v : Cn d, ∀ t : Cn d, lineSliceAlgHom t v Q ≠ 0 := by
  let Q_top : MvPolynomial (Fin d) ℂ := MvPolynomial.homogeneousComponent Q.totalDegree Q
  have hQ_top0 : Q_top ≠ 0 := by
    have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
    obtain ⟨s₀, hs₀, hs₀_deg⟩ := Finset.exists_mem_eq_sup Q.support hsupp Finsupp.degree
    intro hzero
    have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff s₀) hzero
    rw [MvPolynomial.coeff_homogeneousComponent] at hcoeff
    have hdeg : s₀.degree = Q.totalDegree := hs₀_deg.symm
    change (if s₀.degree = Q.totalDegree then Q.coeff s₀ else 0) = 0 at hcoeff
    simp only [hdeg, ↓reduceIte] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hs₀) hcoeff
  obtain ⟨v, hv⟩ := mvPolynomial_exists_eval_ne_zero_cn hQ_top0
  refine ⟨v, fun t hline => ?_⟩
  have hsum : MvPolynomial.homogeneousComponent Q.totalDegree Q +
      ∑ i ∈ Finset.range Q.totalDegree, MvPolynomial.homogeneousComponent i Q = Q := by
    rw [add_comm, ← Finset.sum_range_succ, MvPolynomial.sum_homogeneousComponent]
  have hsum_eq : lineSliceAlgHom t v Q = lineSliceAlgHom t v
      (MvPolynomial.homogeneousComponent Q.totalDegree Q +
        ∑ i ∈ Finset.range Q.totalDegree, MvPolynomial.homogeneousComponent i Q) :=
    congrArg (lineSliceAlgHom t v) hsum.symm
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff Q.totalDegree) hline
  rw [Polynomial.coeff_zero, hsum_eq, map_add, Polynomial.coeff_add] at hcoeff
  have hlow0 : (lineSliceAlgHom t v (∑ i ∈ Finset.range Q.totalDegree,
      MvPolynomial.homogeneousComponent i Q)).coeff Q.totalDegree = 0 := by
    rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    intro m hm
    have hm_lt : m < Q.totalDegree := Finset.mem_range.mp hm
    have hdeg_le := (lineSliceAlgHom_homog_natDegree_le_coeff t v
      (MvPolynomial.homogeneousComponent_isHomogeneous m Q)).1
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hm_lt)
  have htop_c : (lineSliceAlgHom t v Q_top).coeff Q.totalDegree =
      MvPolynomial.eval (fun i => v i) Q_top :=
    (lineSliceAlgHom_homog_natDegree_le_coeff t v
      (MvPolynomial.homogeneousComponent_isHomogeneous Q.totalDegree Q)).2
  rw [htop_c, hlow0, add_zero] at hcoeff
  exact hv hcoeff

private lemma holomorphic_remove_finset {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (S : Finset ℂ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (U₀ \ S))
    (hbdd : ∀ ζ₀ ∈ U₀, ∃ δ > 0, ∃ C : ℝ, ∀ ζ ∈ Metric.ball ζ₀ δ ∩ (U₀ \ S), ‖g ζ‖ ≤ C) :
    ∃ g_ext : ℂ → ℂ, DifferentiableOn ℂ g_ext U₀ ∧ ∀ ζ ∈ U₀ \ S, g_ext ζ = g ζ := by
  classical
  let g_ext : ℂ → ℂ := fun ζ => if ζ ∈ U₀ \ (S : Set ℂ) then g ζ else Filter.limUnder (𝓝[≠] ζ) g
  refine ⟨g_ext, fun ζ₀ hζ₀ => ?_, fun ζ hζ => by dsimp [g_ext]; simp only [hζ, ↓reduceIte]⟩
  by_cases hS : ζ₀ ∈ S
  · obtain ⟨δ₀, hδ₀, C, hC⟩ := hbdd ζ₀ hζ₀
    obtain ⟨δ₁, hδ₁, hball_U₀⟩ := Metric.isOpen_iff.mp hU₀ ζ₀ hζ₀
    let S' := S.erase ζ₀
    have hδ₂_ex : ∃ δ > 0, δ ≤ min δ₀ δ₁ ∧ ∀ s ∈ S', δ ≤ dist ζ₀ s := by
      by_cases hne : S'.Nonempty
      · let m := S'.inf' hne fun s => dist ζ₀ s
        have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun s hs =>
          dist_pos.mpr (Finset.ne_of_mem_erase hs).symm
        exact ⟨min (min δ₀ δ₁) m, lt_min (lt_min hδ₀ hδ₁) hm_pos, min_le_left _ _,
          fun s hs => (min_le_right _ _).trans (Finset.inf'_le _ hs)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, le_rfl, fun s hs => by simp [hne] at hs⟩
    obtain ⟨δ, hδ_pos, hδ_le, hδ_sep⟩ := hδ₂_ex
    have hball_sub : Metric.ball ζ₀ δ \ {ζ₀} ⊆ Metric.ball ζ₀ δ₀ ∩ (U₀ \ (S : Set ℂ)) := by
      intro ζ ⟨hζ_b, hζ_ne⟩
      have hζ_lt0 : dist ζ ζ₀ < δ₀ := (Metric.mem_ball.mp hζ_b).trans_le (hδ_le.trans (min_le_left _ _))
      have hζ_lt1 : dist ζ ζ₀ < δ₁ := (Metric.mem_ball.mp hζ_b).trans_le (hδ_le.trans (min_le_right _ _))
      refine ⟨Metric.mem_ball.mpr hζ_lt0, hball_U₀ (Metric.mem_ball.mpr hζ_lt1), fun hζS => ?_⟩
      have hζS' : ζ ∈ S' := Finset.mem_erase.mpr ⟨hζ_ne, hζS⟩
      have hle := hδ_sep ζ hζS'
      rw [dist_comm] at hle
      exact not_lt_of_ge hle (Metric.mem_ball.mp hζ_b)
    have hg_ball : DifferentiableOn ℂ g (Metric.ball ζ₀ δ \ {ζ₀}) :=
      hg.mono fun ζ hζ => (hball_sub hζ).2
    have hb_ball : BddAbove ((norm ∘ g) '' (Metric.ball ζ₀ δ \ {ζ₀})) :=
      ⟨C, fun y ⟨ζ, hζ, hy⟩ => hy ▸ hC ζ ⟨(hball_sub hζ).1, (hball_sub hζ).2⟩⟩
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) hg_ball hb_ball
    have hev : Function.update g ζ₀ (Filter.limUnder (𝓝[≠] ζ₀) g) =ᶠ[𝓝 ζ₀] g_ext := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
        fun ζ hζ => ?_
      by_cases heq : ζ = ζ₀
      · subst heq
        have hnot : ζ ∉ U₀ \ (S : Set ℂ) := fun h => h.2 hS
        dsimp [g_ext]
        simp only [Function.update_self, hnot, ↓reduceIte]
      · have hmem := (hball_sub ⟨hζ, heq⟩).2
        dsimp [g_ext]
        simp only [Function.update_of_ne heq, hmem, ↓reduceIte]
    exact (hupd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ_pos))).congr_of_eventuallyEq hev.symm |>.differentiableWithinAt
  · have hopen_sub : IsOpen (U₀ \ (S : Set ℂ)) := hU₀.sdiff S.finite_toSet.isClosed
    have hmem : ζ₀ ∈ U₀ \ (S : Set ℂ) := ⟨hζ₀, hS⟩
    have hev : g =ᶠ[𝓝 ζ₀] g_ext :=
      Filter.eventually_of_mem (hopen_sub.mem_nhds hmem) fun ζ hζ => by
        dsimp [g_ext]; simp only [hζ, ↓reduceIte]
    exact (hg.differentiableAt (hopen_sub.mem_nhds hmem)).congr_of_eventuallyEq
      hev.symm |>.differentiableWithinAt

private noncomputable def lineIntegrand {d : ℕ} (f : Cn d → ℂ) (v : Cn d) :
    ℂ × Cn d → ℂ := fun p => f (p.2 + p.1 • v)

private noncomputable def cauchyLineParam {d : ℕ} (f : Cn d → ℂ) (v : Cn d) (r₀ : ℝ) :
    ℂ × Cn d → ℂ := fun p =>
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ w in C(0, r₀), (w - p.1)⁻¹ • lineIntegrand f v (w, p.2)

private lemma entire_extension_tube_set {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    (v : Cn d) (t₀ : Cn d) (r₀ : ℝ)
    (hr₀_ge : ∀ ζ : ℂ, r₀ - 1 / 2 ≤ ‖ζ‖ → MvPolynomial.eval (fun i => (t₀ + ζ • v) i) Q ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ t ∈ Metric.ball t₀ δ₀,
        ∀ ζ ∈ Metric.ball (0 : ℂ) (r₀ + 1 / 2) \ Metric.closedBall 0 (r₀ - 1 / 2),
          MvPolynomial.eval (fun i => (t + ζ • v) i) Q ≠ 0 := by
  classical
  let U : Set (Cn d) := {z : Cn d | MvPolynomial.eval (fun i => z i) Q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (differentiable_mvPolynomial_cn Q).continuous
  let K_ann : Set ℂ := Metric.closedBall 0 (r₀ + 1 / 2) \ Metric.ball 0 (r₀ - 1 / 2)
  have hK_comp : IsCompact K_ann := isCompact_closedBall 0 (r₀ + 1 / 2) |>.diff Metric.isOpen_ball
  have hloc : ∀ ζ₀ ∈ K_ann, ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ t ∈ Metric.ball t₀ δ, ∀ ζ ∈ Metric.ball ζ₀ η, t + ζ • v ∈ U := by
    intro ζ₀ hζ₀
    have hnot : ζ₀ ∉ Metric.ball (0 : ℂ) (r₀ - 1 / 2) := hζ₀.2
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    have hmemU : t₀ + ζ₀ • v ∈ U := hr₀_ge ζ₀ hnot
    obtain ⟨ρ, hρ, hball_U⟩ := Metric.isOpen_iff.mp hU_open (t₀ + ζ₀ • v) hmemU
    refine ⟨ρ / 2, ρ / (2 * (‖v‖ + 1)), half_pos hρ, by positivity, fun t ht ζ hζ => ?_⟩
    apply hball_U
    rw [Metric.mem_ball, dist_eq_norm] at ht hζ ⊢
    have hdiff : (t + ζ • v) - (t₀ + ζ₀ • v) = (t - t₀) + (ζ - ζ₀) • v := by
      rw [sub_smul]; abel
    have hmul : ‖(ζ - ζ₀) • v‖ = ‖ζ - ζ₀‖ * ‖v‖ := norm_smul _ _
    have hbd2 : ‖ζ - ζ₀‖ * ‖v‖ < ρ / 2 := by
      have hpos : 0 < ‖v‖ + 1 := by positivity
      have hle : ‖ζ - ζ₀‖ * (‖v‖ + 1) < ρ / 2 := by
        have h' := (lt_div_iff₀ (show (0 : ℝ) < 2 * (‖v‖ + 1) by positivity)).mp hζ
        linarith
      nlinarith [norm_nonneg (ζ - ζ₀)]
    calc ‖(t + ζ • v) - (t₀ + ζ₀ • v)‖
        = ‖(t - t₀) + (ζ - ζ₀) • v‖ := by rw [hdiff]
      _ ≤ ‖t - t₀‖ + ‖(ζ - ζ₀) • v‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := add_halves ρ
  let δ_of : ℂ → ℝ := fun ζ => if h : ζ ∈ K_ann then (hloc ζ h).choose else 1
  let η_of : ℂ → ℝ := fun ζ => if h : ζ ∈ K_ann then (hloc ζ h).choose_spec.choose else 1
  have hcov : K_ann ⊆ ⋃ ζ ∈ K_ann, Metric.ball ζ (η_of ζ) := by
    intro ζ hζ
    refine Set.mem_iUnion₂.mpr ⟨ζ, hζ, Metric.mem_ball_self ?_⟩
    dsimp [η_of]
    split_ifs
    exact (hloc ζ hζ).choose_spec.choose_spec.2.1
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun ζ _ => Metric.isOpen_ball) hcov
  let F : Finset ℂ := hS_fin.toFinset
  by_cases hFne : F.Nonempty
  · let δ₀ : ℝ := F.inf' hFne δ_of
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hFne).mpr fun ζ hζ => by
      have hK : ζ ∈ K_ann := hS_sub (hS_fin.mem_toFinset.mp hζ)
      have hδ_pos : 0 < δ_of ζ := by
        dsimp [δ_of]
        split_ifs
        exact (hloc ζ hK).choose_spec.choose_spec.1
      exact hδ_pos
    refine ⟨δ₀, hδ₀_pos, fun t ht ζ hζ => ?_⟩
    have hζ_K : ζ ∈ K_ann := ⟨Metric.ball_subset_closedBall hζ.1,
      fun h => hζ.2 (Metric.ball_subset_closedBall h)⟩
    obtain ⟨ζ₀, hζ₀S, hζ_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hζ_K)
    have hζ₀K : ζ₀ ∈ K_ann := hS_sub hζ₀S
    have hδ_le : δ₀ ≤ δ_of ζ₀ := Finset.inf'_le δ_of (hS_fin.mem_toFinset.mpr hζ₀S)
    have ht' : t ∈ Metric.ball t₀ (δ_of ζ₀) := Metric.ball_subset_ball hδ_le ht
    have hspec := (hloc ζ₀ hζ₀K).choose_spec.choose_spec.2.2
    have hδ_eq : δ_of ζ₀ = (hloc ζ₀ hζ₀K).choose := by
      dsimp [δ_of]; split_ifs; rfl
    have hη_eq : η_of ζ₀ = (hloc ζ₀ hζ₀K).choose_spec.choose := by
      dsimp [η_of]; split_ifs; rfl
    rw [hδ_eq] at ht'
    rw [hη_eq] at hζ_ball
    exact hspec t ht' ζ hζ_ball
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    refine ⟨1, zero_lt_one, fun t _ ζ hζ => ?_⟩
    have hζ_K : ζ ∈ K_ann := ⟨Metric.ball_subset_closedBall hζ.1,
      fun h => hζ.2 (Metric.ball_subset_closedBall h)⟩
    obtain ⟨ζ₀, hζ₀S, _⟩ := Set.mem_iUnion₂.mp (hS_cov hζ_K)
    have hmemF : ζ₀ ∈ F := hS_fin.mem_toFinset.mpr hζ₀S
    simp [hFne] at hmemF

private lemma entire_extension_tube_diff {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    {f : Cn d → ℂ} (hf_diff : DifferentiableOn ℂ f {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0})
    (v : Cn d) (t₀ : Cn d) (r₀ δ₀ : ℝ) (hr₀_pos : 0 < r₀)
    (hgood : ∀ t ∈ Metric.ball t₀ δ₀,
      ∀ ζ ∈ Metric.ball (0 : ℂ) (r₀ + 1 / 2) \ Metric.closedBall 0 (r₀ - 1 / 2),
        MvPolynomial.eval (fun i => (t + ζ • v) i) Q ≠ 0) :
    DifferentiableOn ℂ (cauchyLineParam f v r₀ ∘ fun t : Cn d => ((0 : ℂ), t))
      (Metric.ball t₀ δ₀) := by
  let U : Set (Cn d) := {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (differentiable_mvPolynomial_cn Q).continuous
  let U_ann : Set ℂ := Metric.ball 0 (r₀ + 1 / 2) \ Metric.closedBall 0 (r₀ - 1 / 2)
  have hU_ann_open : IsOpen U_ann := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hsph_ann : Metric.sphere (0 : ℂ) r₀ ⊆ U_ann := fun ζ hζ => by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hζ]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, hζ, not_le]; linarith
  have hg_ann_diff : DifferentiableOn ℂ (lineIntegrand f v)
      (U_ann ×ˢ Metric.ball t₀ δ₀) := by
    intro p hp
    have hf_at : DifferentiableAt ℂ f (p.2 + p.1 • v) :=
      hf_diff.differentiableAt (hU_open.mem_nhds (hgood p.2 hp.2 p.1 hp.1))
    have hmap_at : DifferentiableAt ℂ (fun x : ℂ × Cn d => x.2 + x.1 • v) p :=
      differentiableAt_snd.add (differentiableAt_fst.smul_const v)
    exact (hf_at.comp p hmap_at).differentiableWithinAt
  have hG_param : DifferentiableOn ℂ (cauchyLineParam f v r₀)
      (Metric.ball (0 : ℂ) r₀ ×ˢ Metric.ball t₀ δ₀) :=
    differentiableOn_cauchyCircleIntegral_param hU_ann_open Metric.isOpen_ball
      hr₀_pos hsph_ann hg_ann_diff
  have hsl : DifferentiableOn ℂ (fun t : Cn d => ((0 : ℂ), t)) (Metric.ball t₀ δ₀) := fun _ _ =>
    ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id).differentiableWithinAt
  exact hG_param.comp hsl fun t ht => ⟨Metric.mem_ball_self hr₀_pos, ht⟩

private lemma entire_extension_patch {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    {f : Cn d → ℂ} (hf_diff : DifferentiableOn ℂ f {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0})
    {C : ℝ} (hC : 0 ≤ C) {M : ℕ}
    (hf_bdd : ∀ t : Cn d, MvPolynomial.eval (fun i => t i) Q ≠ 0 → ‖f t‖ ≤ C * (1 + ‖t‖) ^ M)
    (v : Cn d) (hv_line : ∀ t : Cn d, lineSliceAlgHom t v Q ≠ 0) (t₀ : Cn d) :
    ∃ (δ₀ : ℝ) (G : Cn d → ℂ), 0 < δ₀ ∧ DifferentiableOn ℂ G (Metric.ball t₀ δ₀) ∧
      ∀ t ∈ Metric.ball t₀ δ₀ ∩ {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0}, G t = f t := by
  classical
  let U : Set (Cn d) := {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (differentiable_mvPolynomial_cn Q).continuous
  let S₀ : Finset ℂ := (lineSliceAlgHom t₀ v Q).roots.toFinset
  let sup_nn : NNReal := S₀.sup fun ζ => ‖ζ‖₊
  let r₀ : ℝ := (sup_nn : ℝ) + 2
  have hr₀_gt1 : 1 < r₀ := by
    have : (0 : ℝ) ≤ (sup_nn : ℝ) := NNReal.coe_nonneg _
    dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr₀_ge : ∀ ζ : ℂ, r₀ - 1 / 2 ≤ ‖ζ‖ → MvPolynomial.eval (fun i => (t₀ + ζ • v) i) Q ≠ 0 := by
    intro ζ hζ_norm hev
    have hroot : (lineSliceAlgHom t₀ v Q).eval ζ = 0 := by rwa [lineSliceAlgHom_eval]
    have hmem : ζ ∈ S₀ := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hv_line t₀)).mpr hroot)
    have hle_nn : ‖ζ‖₊ ≤ sup_nn := Finset.le_sup hmem
    have hle : ‖ζ‖ ≤ (sup_nn : ℝ) := NNReal.coe_le_coe.mpr hle_nn
    dsimp [r₀] at hζ_norm
    linarith
  obtain ⟨δ₀, hδ₀, hgood⟩ := entire_extension_tube_set v t₀ r₀ hr₀_ge
  have hG_diff := entire_extension_tube_diff hf_diff v t₀ r₀ δ₀ hr₀_pos hgood
  refine ⟨δ₀, cauchyLineParam f v r₀ ∘ fun t : Cn d => ((0 : ℂ), t), hδ₀, hG_diff, fun t ⟨ht_ball, ht_U⟩ => ?_⟩
  let U_t : Set ℂ := Metric.ball (0 : ℂ) (r₀ + 1 / 4)
  let S_t : Finset ℂ := (lineSliceAlgHom t v Q).roots.toFinset
  let g_t : ℂ → ℂ := fun ζ => f (t + ζ • v)
  have hg_t_U : ∀ ζ ∈ U_t \ (S_t : Set ℂ), t + ζ • v ∈ U := fun ζ ⟨_, hζ_S⟩ hev => by
    have hroot : (lineSliceAlgHom t v Q).eval ζ = 0 := by rwa [lineSliceAlgHom_eval]
    exact hζ_S (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hv_line t)).mpr hroot))
  have hg_t_diff : DifferentiableOn ℂ g_t (U_t \ S_t) := fun ζ hζ => by
    have hf_at : DifferentiableAt ℂ f (t + ζ • v) := hf_diff.differentiableAt (hU_open.mem_nhds (hg_t_U ζ hζ))
    have hmap_at : DifferentiableAt ℂ (fun x : ℂ => t + x • v) ζ :=
      (differentiableAt_const t).add (differentiableAt_id.smul_const v)
    exact (hf_at.comp ζ hmap_at).differentiableWithinAt
  have hg_t_bdd : ∀ ζ₀ ∈ U_t, ∃ δ > 0, ∃ C₀ : ℝ,
      ∀ ζ ∈ Metric.ball ζ₀ δ ∩ (U_t \ S_t), ‖g_t ζ‖ ≤ C₀ := fun ζ₀ _ => by
    refine ⟨1, zero_lt_one, C * (1 + ‖t‖ + (r₀ + 1 / 4) * ‖v‖) ^ M, fun ζ ⟨_, hζ_U⟩ => ?_⟩
    have hζ_norm : ‖ζ‖ < r₀ + 1 / 4 := by
      simpa [U_t, Metric.mem_ball, dist_zero_right] using hζ_U.1
    have htri : 1 + ‖t + ζ • v‖ ≤ 1 + ‖t‖ + (r₀ + 1 / 4) * ‖v‖ := by
      have h1 : ‖t + ζ • v‖ ≤ ‖t‖ + ‖ζ • v‖ := norm_add_le _ _
      have h2 : ‖ζ • v‖ = ‖ζ‖ * ‖v‖ := norm_smul _ _
      nlinarith [norm_nonneg v]
    have hpos1 : 0 ≤ 1 + ‖t + ζ • v‖ := by positivity
    calc ‖f (t + ζ • v)‖ ≤ C * (1 + ‖t + ζ • v‖) ^ M := hf_bdd _ (hg_t_U ζ hζ_U)
      _ ≤ C * (1 + ‖t‖ + (r₀ + 1 / 4) * ‖v‖) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos1 htri M) hC
  obtain ⟨g_ext, hg_ext_diff, hg_ext_eq⟩ :=
    holomorphic_remove_finset Metric.isOpen_ball S_t hg_t_diff hg_t_bdd
  have hcl_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ U_t := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hg_diffCont : DiffContOnCl ℂ g_ext (Metric.ball 0 r₀) := by
    have hsub : closure (Metric.ball (0 : ℂ) r₀) ⊆ U_t :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall |>.trans hcl_sub
    exact ⟨hg_ext_diff.mono (Metric.ball_subset_closedBall.trans hcl_sub),
      (hg_ext_diff.continuousOn).mono hsub⟩
  have hcif := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl
    (Metric.mem_ball_self hr₀_pos) hg_diffCont
  have hsph_ann : Metric.sphere (0 : ℂ) r₀ ⊆
      Metric.ball (0 : ℂ) (r₀ + 1 / 2) \ Metric.closedBall 0 (r₀ - 1 / 2) := fun ζ hζ => by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hζ]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, hζ, not_le]; linarith
  have hsph_eq : Set.EqOn (fun ζ : ℂ => (ζ - 0)⁻¹ • g_ext ζ)
      (fun ζ : ℂ => (ζ - 0)⁻¹ • lineIntegrand f v (ζ, t)) (Metric.sphere 0 r₀) := fun ζ hζ => by
    have hgd := hgood t ht_ball ζ (hsph_ann hζ)
    have hζ_mem : ζ ∈ U_t \ (S_t : Set ℂ) := by
      refine ⟨hcl_sub (Metric.sphere_subset_closedBall hζ), fun hroot => hgd ?_⟩
      rw [← lineSliceAlgHom_eval]
      exact (Polynomial.mem_roots (hv_line t)).mp (Multiset.mem_toFinset.mp hroot)
    dsimp only [lineIntegrand]
    rw [hg_ext_eq ζ hζ_mem]
  have h0_mem : (0 : ℂ) ∈ U_t \ (S_t : Set ℂ) := by
    refine ⟨hcl_sub (Metric.mem_closedBall_self hr₀_pos.le), fun hroot => ht_U ?_⟩
    have h0 := (Polynomial.mem_roots (hv_line t)).mp (Multiset.mem_toFinset.mp hroot)
    rw [Polynomial.IsRoot.def, lineSliceAlgHom_eval, zero_smul, add_zero] at h0
    exact h0
  calc (cauchyLineParam f v r₀ ∘ fun t : Cn d => ((0 : ℂ), t)) t
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(0, r₀), (ζ - 0)⁻¹ • g_ext ζ := by
        dsimp only [Function.comp_apply, cauchyLineParam]
        congr 1
        refine circleIntegral.integral_congr hr₀_pos.le fun ζ hζ => ?_
        exact (hsph_eq hζ).symm
    _ = g_ext 0 := hcif
    _ = f t := by rw [hg_ext_eq 0 h0_mem]; simp [g_t]

private lemma entire_extension_of_holomorphic_polyGrowth {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    (hQ : Q ≠ 0) {f : Cn d → ℂ}
    (hf_diff : DifferentiableOn ℂ f {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0})
    {C : ℝ} (hC : 0 ≤ C) {M : ℕ}
    (hf_bdd : ∀ t : Cn d, MvPolynomial.eval (fun i => t i) Q ≠ 0 → ‖f t‖ ≤ C * (1 + ‖t‖) ^ M) :
    ∃ P_poly : MvPolynomial (Fin d) ℂ,
      ∀ t : Cn d, MvPolynomial.eval (fun i => t i) Q ≠ 0 →
        f t = MvPolynomial.eval (fun i => t i) P_poly := by
  classical
  let U : Set (Cn d) := {t : Cn d | MvPolynomial.eval (fun i => t i) Q ≠ 0}
  have hU_dense : Dense U := (mvPolynomial_compl_univ_open_dense_connected hQ).2.1
  obtain ⟨v, hv_line⟩ := mvPolynomial_eval_line_topCoeff hQ
  have hpatch : ∀ t₀ : Cn d, ∃ (δ₀ : ℝ) (G : Cn d → ℂ),
      0 < δ₀ ∧ DifferentiableOn ℂ G (Metric.ball t₀ δ₀) ∧ ∀ t ∈ Metric.ball t₀ δ₀ ∩ U, G t = f t :=
    fun t₀ => entire_extension_patch hf_diff hC hf_bdd v hv_line t₀
  let δ : Cn d → ℝ := fun t => (hpatch t).choose
  let G : Cn d → Cn d → ℂ := fun t => (hpatch t).choose_spec.choose
  have hδ : ∀ t, 0 < δ t := fun t => (hpatch t).choose_spec.choose_spec.1
  have hG_diff : ∀ t, DifferentiableOn ℂ (G t) (Metric.ball t (δ t)) :=
    fun t => (hpatch t).choose_spec.choose_spec.2.1
  have hG_eq : ∀ t₀ t, t ∈ Metric.ball t₀ (δ t₀) ∩ U → G t₀ t = f t :=
    fun t₀ => (hpatch t₀).choose_spec.choose_spec.2.2
  let f_ext : Cn d → ℂ := fun t => G t t
  have h_patch_eq : ∀ t₀ t, t ∈ Metric.ball t₀ (δ t₀) → f_ext t = G t₀ t := by
    intro t₀ t ht
    by_contra hne
    have hcont1 : ContinuousAt (G t) t :=
      ((hG_diff t).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ t)))).continuousAt
    have hcont2 : ContinuousAt (G t₀) t :=
      ((hG_diff t₀).differentiableAt (Metric.isOpen_ball.mem_nhds ht)).continuousAt
    have hdiff_cont : ContinuousAt (fun x => G t x - G t₀ x) t := hcont1.sub hcont2
    let ε := ‖f_ext t - G t₀ t‖ / 2
    have hε : 0 < ε := half_pos (norm_sub_pos_iff.mpr hne)
    obtain ⟨η, hη, hball_η⟩ := Metric.continuousAt_iff.mp hdiff_cont ε hε
    let W := Metric.ball t η ∩ (Metric.ball t (δ t) ∩ Metric.ball t₀ (δ t₀))
    have hW_open : IsOpen W := Metric.isOpen_ball.inter (Metric.isOpen_ball.inter Metric.isOpen_ball)
    have ht_W : t ∈ W := ⟨Metric.mem_ball_self hη, Metric.mem_ball_self (hδ t), ht⟩
    obtain ⟨u, huW, huU⟩ := hU_dense.inter_open_nonempty W hW_open ⟨t, ht_W⟩
    have h0 : G t u - G t₀ u = 0 := by
      rw [hG_eq t u ⟨huW.2.1, huU⟩, hG_eq t₀ u ⟨huW.2.2, huU⟩, sub_self]
    have hlt := hball_η huW.1
    rw [dist_eq_norm, h0, zero_sub, norm_neg] at hlt
    change ‖f_ext t - G t₀ t‖ < ‖f_ext t - G t₀ t‖ / 2 at hlt
    linarith [norm_nonneg (f_ext t - G t₀ t)]
  have hf_ext_diff : Differentiable ℂ f_ext := fun t₀ => by
    have hev : G t₀ =ᶠ[𝓝 t₀] f_ext :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ t₀)))
        fun t ht => (h_patch_eq t₀ t ht).symm
    exact ((hG_diff t₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ t₀)))).congr_of_eventuallyEq hev.symm
  have hf_ext_eq_U : ∀ t ∈ U, f_ext t = f t := fun t ht =>
    hG_eq t t ⟨Metric.mem_ball_self (hδ t), ht⟩
  have hf_ext_bdd : ∀ t : Cn d, ‖f_ext t‖ ≤ C * (1 + ‖t‖) ^ M := fun t => by
    by_contra hlt
    push Not at hlt
    let ε := (‖f_ext t‖ - C * (1 + ‖t‖) ^ M) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    have hcont : ContinuousAt (fun x => ‖f_ext x‖ - C * (1 + ‖x‖) ^ M) t :=
      (hf_ext_diff t).continuousAt.norm.sub
        (continuousAt_const.mul ((continuousAt_const.add continuous_norm.continuousAt).pow M))
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨u, hu_b, hu_U⟩ := hU_dense.inter_open_nonempty (Metric.ball t η) Metric.isOpen_ball
      ⟨t, Metric.mem_ball_self hη⟩
    have hu_le : ‖f_ext u‖ - C * (1 + ‖u‖) ^ M ≤ 0 := by
      rw [hf_ext_eq_U u hu_U]; exact sub_nonpos.mpr (hf_bdd u hu_U)
    have habs : |(‖f_ext u‖ - C * (1 + ‖u‖) ^ M) - (‖f_ext t‖ - C * (1 + ‖t‖) ^ M)| < ε :=
      (Real.dist_eq _ _).symm ▸ hball hu_b
    rcases abs_sub_lt_iff.mp habs with ⟨_, h2⟩
    dsimp [ε] at h2
    linarith
  have hwirt0 : ∀ α : Fin d → ℕ, M < midxAbs α → wirt α 0 f_ext 0 = 0 := by
    intro α hα
    by_contra hne
    let ε := ‖wirt α 0 f_ext 0‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr hne)
    let Kα : ℝ := (midxFact α : ℝ) * C * (Real.sqrt (d : ℝ)) ^ midxAbs α
    have hKα : 0 ≤ Kα := by positivity
    let R : ℝ := max 1 ((Kα * 2 ^ M) / ε + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hR_gt : (Kα * 2 ^ M) / ε < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hA : ∀ y ∈ Metric.ball (0 : Cn d) R, ‖f_ext y‖ ≤ C * (1 + R) ^ M := fun y hy => by
      have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
      exact (hf_ext_bdd y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) M) hC)
    have hnorm := norm_wirt_le_of_ball (hf_ext_diff.differentiableOn) hA α
      (Metric.mem_ball_self hR_pos)
    rw [dist_self, sub_zero] at hnorm
    have h2R : (1 + R) ^ M ≤ 2 ^ M * R ^ M := by
      calc (1 + R) ^ M ≤ (2 * R) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = 2 ^ M * R ^ M := mul_pow 2 R M
    have hzpow : R ^ M * R ^ (-(midxAbs α : ℤ)) ≤ R⁻¹ := by
      have hM_eq : (R ^ M : ℝ) = R ^ (M : ℤ) := (zpow_natCast R M).symm
      rw [hM_eq, ← zpow_add₀ hR_pos.ne', ← zpow_neg_one R]
      exact zpow_le_zpow_right₀ hR1 (by omega)
    have hbound : ‖wirt α 0 f_ext 0‖ ≤ Kα * 2 ^ M * R⁻¹ := by
      calc ‖wirt α 0 f_ext 0‖
          ≤ (midxFact α : ℝ) * (C * (1 + R) ^ M) * (Real.sqrt (d : ℝ)) ^ midxAbs α *
              R ^ (-(midxAbs α : ℤ)) := hnorm
        _ = Kα * ((1 + R) ^ M * R ^ (-(midxAbs α : ℤ))) := by dsimp [Kα]; ring
        _ ≤ Kα * ((2 ^ M * R ^ M) * R ^ (-(midxAbs α : ℤ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2R (by positivity)) hKα
        _ = Kα * 2 ^ M * (R ^ M * R ^ (-(midxAbs α : ℤ))) := by ring
        _ ≤ Kα * 2 ^ M * R⁻¹ := mul_le_mul_of_nonneg_left hzpow (by positivity)
    have hlt_eps : Kα * 2 ^ M * R⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]
      have := (div_lt_iff₀ hε).mp hR_gt
      linarith
    have := hbound.trans_lt hlt_eps
    dsimp [ε] at this
    linarith [norm_nonneg (wirt α 0 f_ext 0)]
  let P_poly : MvPolynomial (Fin d) ℂ :=
    ∑ ℓ ∈ Finset.range (M + 1),
      ∑ α ∈ Standard.Calculus.midxEq (Fin d) ℓ,
        MvPolynomial.C (wirt α 0 f_ext 0 / (midxFact α : ℂ)) * ∏ k : Fin d, MvPolynomial.X k ^ (α k)
  refine ⟨P_poly, fun t ht => ?_⟩
  rw [← hf_ext_eq_U t ht]
  let g_vec : Cn d → Cn 1 := fun x => Cn.mk fun _ => f_ext x
  have hg_vec_diff : Differentiable ℂ g_vec := fun x =>
    differentiableAt_cn_mk fun _ => hf_ext_diff x
  have hsum := hasSum_holoHomogMap_of_ball
    (R := ‖t‖ + 1) hg_vec_diff.differentiableOn
    (x := t) (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hsum0 := congrArg (fun u : Cn 1 => u 0) hsum.tsum_eq
  rw [tsum_eq_sum (s := Finset.range (M + 1))] at hsum0
  swap
  · intro ℓ hℓ
    have hM_lt : M < ℓ := by simp [Finset.mem_range] at hℓ; omega
    apply Cn.ext
    intro _
    change Poly.toFn (holoHomogPoly ℓ (fun y => g_vec y 0) 0) (t - 0) = 0
    rw [toFn_holoHomogPoly]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα_abs : midxAbs α = ℓ := Standard.Calculus.mem_midxEq.mp hα
    rw [show (fun y => g_vec y 0) = f_ext from rfl, hwirt0 α (hM_lt.trans_eq hα_abs.symm),
      zero_div, zero_mul]
  have hcoord0 : g_vec t 0 = f_ext t := rfl
  rw [hcoord0] at hsum0
  rw [← hsum0]
  have hcomp : (∑ ℓ ∈ Finset.range (M + 1), holoHomogMap ℓ g_vec 0 (t - 0)) 0 =
      ∑ ℓ ∈ Finset.range (M + 1), (holoHomogMap ℓ g_vec 0 (t - 0)) 0 := by
    induction (Finset.range (M + 1)) using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hcomp]
  have hterm_eq : ∀ ℓ : ℕ, (holoHomogMap ℓ g_vec 0 (t - 0)) 0 =
      ∑ α ∈ Standard.Calculus.midxEq (Fin d) ℓ,
        (wirt α 0 f_ext 0 / (midxFact α : ℂ)) * ∏ k : Fin d, (t k) ^ (α k) := fun ℓ => by
    change Poly.toFn (holoHomogPoly ℓ (fun y => g_vec y 0) 0) (t - 0) = _
    rw [toFn_holoHomogPoly, sub_zero]
  simp_rw [hterm_eq]
  dsimp [P_poly]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]

private lemma prime_param_root_norm_le {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) :
    ∃ (C_r : ℝ) (M_r : ℕ), 0 ≤ C_r ∧
      ∀ (t : Cn D.d) (τ : ℂ),
        (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 →
          ‖τ‖ ≤ C_r * (1 + ‖t‖) ^ M_r := by
  let k_seq := fun m : ℕ => (mvPolynomial_eval_norm_le (D.F.coeff m))
  let C₀ : ℝ := 1 + ∑ m ∈ Finset.range D.F.natDegree, (k_seq m).choose
  let M_r : ℕ := (Finset.range D.F.natDegree).sup fun m => (D.F.coeff m).totalDegree
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ ∑ m ∈ Finset.range D.F.natDegree, (k_seq m).choose :=
      Finset.sum_nonneg fun m _ => (k_seq m).choose_spec.1
    dsimp [C₀]; linarith
  refine ⟨C₀, M_r, hC₀, fun t τ hroot => ?_⟩
  let Ft : ℂ[X] := D.F.map (MvPolynomial.eval fun i => t i)
  have hFt_monic : Ft.Monic := D.hF_monic.map _
  have hFt_ne0 : Ft ≠ 0 := hFt_monic.ne_zero
  have hcb := Polynomial.IsRoot.norm_lt_cauchyBound hFt_ne0 (a := τ) hroot
  have hcb_real : ‖τ‖ < (Polynomial.cauchyBound Ft : ℝ) := NNReal.coe_lt_coe.mpr hcb
  have hFt_deg : Ft.natDegree = D.F.natDegree := D.hF_monic.natDegree_map _
  have hFt_lc : ‖Ft.leadingCoeff‖₊ = 1 := by simp [hFt_monic.leadingCoeff]
  let sup_ft : NNReal := (Finset.range Ft.natDegree).sup fun m => ‖Ft.coeff m‖₊
  have hsup_le : (sup_ft : ℝ) ≤
      (∑ m ∈ Finset.range D.F.natDegree, (k_seq m).choose) * (1 + ‖t‖) ^ M_r := by
    have hsup_nn : sup_ft ≤ ∑ m ∈ Finset.range D.F.natDegree, ‖Ft.coeff m‖₊ := by
      dsimp [sup_ft]
      rw [hFt_deg]
      exact Finset.sup_le fun m hm =>
        Finset.single_le_sum (f := fun m' => ‖Ft.coeff m'‖₊) (fun _ _ => bot_le) hm
    have hsum_real : (∑ m ∈ Finset.range D.F.natDegree, (‖Ft.coeff m‖₊ : ℝ)) ≤
        (∑ m ∈ Finset.range D.F.natDegree, (k_seq m).choose) * (1 + ‖t‖) ^ M_r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      have h1 := (k_seq m).choose_spec.2 t
      have h2 : (D.F.coeff m).totalDegree ≤ M_r :=
        Finset.le_sup (f := fun m => (D.F.coeff m).totalDegree) hm
      have h3 : (1 + ‖t‖) ^ (D.F.coeff m).totalDegree ≤ (1 + ‖t‖) ^ M_r :=
        pow_le_pow_right₀ (by linarith [norm_nonneg t]) h2
      change ‖Ft.coeff m‖ ≤ _
      dsimp [Ft]
      rw [Polynomial.coeff_map]
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (k_seq m).choose_spec.1)
    calc (sup_ft : ℝ)
        ≤ ((∑ m ∈ Finset.range D.F.natDegree, ‖Ft.coeff m‖₊ : NNReal) : ℝ) :=
          NNReal.coe_le_coe.mpr hsup_nn
      _ = ∑ m ∈ Finset.range D.F.natDegree, (‖Ft.coeff m‖₊ : ℝ) := NNReal.coe_sum _ _
      _ ≤ _ := hsum_real
  have h1_le : (1 : ℝ) ≤ (1 + ‖t‖) ^ M_r := one_le_pow₀ (by linarith [norm_nonneg t])
  have hcb_eq : (Polynomial.cauchyBound Ft : ℝ) = (sup_ft : ℝ) + 1 := by
    dsimp [sup_ft]
    simp [Polynomial.cauchyBound, hFt_lc]
  rw [hcb_eq] at hcb_real
  calc ‖τ‖ ≤ (sup_ft : ℝ) + 1 := hcb_real.le
    _ ≤ (∑ m ∈ Finset.range D.F.natDegree, (k_seq m).choose) * (1 + ‖t‖) ^ M_r + 1 * (1 + ‖t‖) ^ M_r := by
        linarith
    _ = C₀ * (1 + ‖t‖) ^ M_r := by dsimp [C₀]; ring

private lemma prod_X_sub_C_coeff_norm_le (S : Finset ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ τ ∈ S, ‖τ‖ ≤ B) :
    ∀ j : ℕ, ‖(∏ τ ∈ S, (Polynomial.X - Polynomial.C τ)).coeff j‖ ≤ (1 + B) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    rcases j with _ | j
    · simp
    · simp [Polynomial.coeff_one]
  | @insert a S ha ih =>
    have hS' : ∀ τ ∈ S, ‖τ‖ ≤ B := fun τ hτ => hS τ (Finset.mem_insert_of_mem hτ)
    have ha_le : ‖a‖ ≤ B := hS a (Finset.mem_insert_self a S)
    have ih' := ih hS'
    intro j
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    set Q := ∏ τ ∈ S, (Polynomial.X - Polynomial.C τ)
    have heq : (Polynomial.X - Polynomial.C a) * Q = Polynomial.X * Q - Polynomial.C a * Q := by ring
    rw [heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases j with _ | j
    · simp only [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc ‖a‖ * ‖Q.coeff 0‖ ≤ B * (1 + B) ^ S.card :=
            mul_le_mul ha_le (ih' 0) (norm_nonneg _) hB
        _ ≤ (1 + B) ^ S.card * (1 + B) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [Polynomial.coeff_X_mul]
      calc ‖Q.coeff j - a * Q.coeff (j + 1)‖
          ≤ ‖Q.coeff j‖ + ‖a * Q.coeff (j + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff j‖ + ‖a‖ * ‖Q.coeff (j + 1)‖ := by rw [norm_mul]
        _ ≤ (1 + B) ^ S.card + B * (1 + B) ^ S.card :=
            add_le_add (ih' j) (mul_le_mul ha_le (ih' (j + 1)) (norm_nonneg _) hB)
        _ = (1 + B) ^ S.card * (1 + B) := by ring

private lemma differentiableOn_prod_X_sub_C_coeff {d : ℕ} {O : Set (Cn d)}
    {ι : Type*} (S : Finset ι) (b : ι → Cn d → ℂ)
    (hb : ∀ i ∈ S, DifferentiableOn ℂ (b i) O) :
    ∀ j : ℕ, DifferentiableOn ℂ (fun t => (∏ i ∈ S, (Polynomial.X - Polynomial.C (b i t))).coeff j) O := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty]
    rcases j with _ | j <;> simp [differentiableOn_const]
  | @insert a S ha ih =>
    have ih' := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ha_diff : DifferentiableOn ℂ (b a) O := hb a (Finset.mem_insert_self a S)
    intro j
    have heq : (fun t => (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (b i t))).coeff j) =
        fun t =>
          let Q := ∏ i ∈ S, (Polynomial.X - Polynomial.C (b i t))
          (if j = 0 then 0 else Q.coeff (j - 1)) - b a t * Q.coeff j := by
      ext t
      rw [Finset.prod_insert ha]
      set Q := ∏ i ∈ S, (Polynomial.X - Polynomial.C (b i t))
      have hmul : (Polynomial.X - Polynomial.C (b a t)) * Q =
          Polynomial.X * Q - Polynomial.C (b a t) * Q := by ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases j with _ | j
      · simp
      · simp [Polynomial.coeff_X_mul]
    rw [heq]
    rcases j with _ | j
    · simp only [↓reduceIte, zero_sub]
      exact (ha_diff.mul (ih' 0)).neg
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (ih' j).sub (ha_diff.mul (ih' (j + 1)))

private lemma prime_conn_branches_aux {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) (W₁ W₂ : Set (Cn D.d × ℂ))
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hcov : ∀ t ∈ primeGoodBase D, ∀ τ : ℂ,
      (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 → (t, τ) ∈ W₁ ∨ (t, τ) ∈ W₂)
    (hdisj : ∀ t ∈ primeGoodBase D, ∀ τ : ℂ,
      (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 → ¬((t, τ) ∈ W₁ ∧ (t, τ) ∈ W₂))
    {t₀ : Cn D.d} (ht₀ : t₀ ∈ primeGoodBase D) :
    let R := fun t : Cn D.d => (D.F.map (MvPolynomial.eval fun i => t i)).roots.toFinset
    ∃ (σ : ℝ) (branches : ∀ τ ∈ R t₀, Cn D.d → ℂ),
      0 < σ ∧ Metric.ball t₀ σ ⊆ primeGoodBase D ∧
      (∀ (τ : ℂ) (hτ : τ ∈ R t₀), DifferentiableOn ℂ (branches τ hτ) (Metric.ball t₀ σ)) ∧
      (∀ t ∈ Metric.ball t₀ σ, ∀ (τ : ℂ) (hτ : τ ∈ R t₀), branches τ hτ t ∈ R t) ∧
      (∀ t ∈ Metric.ball t₀ σ, Set.InjOn (fun p : R t₀ => branches p.1 p.2 t) (R t₀).attach) ∧
      (∀ t ∈ Metric.ball t₀ σ,
        R t = (R t₀).attach.image fun p => branches p.1 p.2 t) ∧
      (∀ t ∈ Metric.ball t₀ σ, ∀ (τ : ℂ) (hτ : τ ∈ R t₀),
        ((t, branches τ hτ t) ∈ W₁ ↔ (t₀, τ) ∈ W₁) ∧
        ((t, branches τ hτ t) ∈ W₂ ↔ (t₀, τ) ∈ W₂)) := by
  classical
  intro R
  have hFt_card : ∀ t ∈ primeGoodBase D, (R t).card = D.F.natDegree := fun t ht => by
    let Ft := D.F.map (MvPolynomial.eval fun i => t i)
    have hsep := primeParam_separable_of_good D ht
    have hsplit : Ft.Splits := IsAlgClosed.splits Ft
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hsplit.natDegree_eq_card_roots, D.hF_monic.natDegree_map]
  have hbr_loc : ∀ τ : R t₀, ∃ (ε σ : ℝ) (b : Cn D.d → ℂ),
      0 < ε ∧ 0 < σ ∧ Metric.ball t₀ σ ⊆ primeGoodBase D ∧
      DifferentiableOn ℂ b (Metric.ball t₀ σ) ∧
      (∀ u ∈ Metric.ball t₀ σ, b u ∈ Metric.ball τ.1 ε) ∧
      (∀ u ∈ Metric.ball t₀ σ, ∀ w ∈ Metric.ball τ.1 ε,
        (D.F.map (MvPolynomial.eval fun i => u i)).eval w = 0 ↔ w = b u) ∧
      (∀ τ' ∈ R t₀, τ' ≠ τ.1 → ε ≤ dist τ.1 τ' / 2) ∧
      ((t₀, τ.1) ∈ W₁ → Metric.ball t₀ σ ×ˢ Metric.ball τ.1 ε ⊆ W₁) ∧
      ((t₀, τ.1) ∈ W₂ → Metric.ball t₀ σ ×ˢ Metric.ball τ.1 ε ⊆ W₂) := by
    intro ⟨τ, hτ⟩
    have hroot0 : (D.F.map (MvPolynomial.eval fun i => t₀ i)).eval τ = 0 :=
      (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp hτ)
    obtain ⟨ε₀, σ₀, b, hε₀, hσ₀, hsub0, hdiff0, hmaps0, hiff0⟩ :=
      prime_locus_good_branch_exists D ht₀ hroot0
    have hε_sep : ∃ ε_sep > 0, ∀ τ' ∈ R t₀, τ' ≠ τ → ε_sep ≤ dist τ τ' / 2 := by
      let S_oth := (R t₀).erase τ
      by_cases hne : S_oth.Nonempty
      · let m := S_oth.inf' hne fun τ' => dist τ τ' / 2
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun τ' hτ' =>
          half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hτ').symm)
        exact ⟨m, hm, fun τ' hτ' hne' => Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne', hτ'⟩)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun τ' hτ' hne' => by
          have : τ' ∈ S_oth := Finset.mem_erase.mpr ⟨hne', hτ'⟩
          simp [hne] at this⟩
    obtain ⟨ε_sep, hε_sep_pos, hε_sep_le⟩ := hε_sep
    have hW1_ex : ∃ ε₁ σ₁ : ℝ, 0 < ε₁ ∧ 0 < σ₁ ∧
        ((t₀, τ) ∈ W₁ → Metric.ball t₀ σ₁ ×ˢ Metric.ball τ ε₁ ⊆ W₁) := by
      by_cases h1 : (t₀, τ) ∈ W₁
      · obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.isOpen_iff.mp hW₁ (t₀, τ) h1
        refine ⟨δ₁ / 2, δ₁ / 2, half_pos hδ₁, half_pos hδ₁, fun _ ⟨u, w⟩ ⟨hu, hw⟩ => ?_⟩
        apply hball1
        rw [Metric.mem_ball] at hu hw ⊢
        exact max_lt (hu.trans (half_lt_self hδ₁)) (hw.trans (half_lt_self hδ₁))
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h => absurd h h1⟩
    have hW2_ex : ∃ ε₂ σ₂ : ℝ, 0 < ε₂ ∧ 0 < σ₂ ∧
        ((t₀, τ) ∈ W₂ → Metric.ball t₀ σ₂ ×ˢ Metric.ball τ ε₂ ⊆ W₂) := by
      by_cases h2 : (t₀, τ) ∈ W₂
      · obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.isOpen_iff.mp hW₂ (t₀, τ) h2
        refine ⟨δ₂ / 2, δ₂ / 2, half_pos hδ₂, half_pos hδ₂, fun _ ⟨u, w⟩ ⟨hu, hw⟩ => ?_⟩
        apply hball2
        rw [Metric.mem_ball] at hu hw ⊢
        exact max_lt (hu.trans (half_lt_self hδ₂)) (hw.trans (half_lt_self hδ₂))
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h => absurd h h2⟩
    obtain ⟨ε₁, σ₁, hε₁, hσ₁, hW1_sub⟩ := hW1_ex
    obtain ⟨ε₂, σ₂, hε₂, hσ₂, hW2_sub⟩ := hW2_ex
    let ε := min (min ε₀ ε_sep) (min ε₁ ε₂)
    have hε : 0 < ε := lt_min (lt_min hε₀ hε_sep_pos) (lt_min hε₁ hε₂)
    have hε_le0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_sep : ε ≤ ε_sep := (min_le_left _ _).trans (min_le_right _ _)
    have hε_le1 : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
    let σ_all := min (min σ₀ σ₁) σ₂
    have hσ_all : 0 < σ_all := lt_min (lt_min hσ₀ hσ₁) hσ₂
    have h_b_cont : ContinuousAt b t₀ :=
      (hdiff0.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ₀))).continuousAt
    have hb0 : b t₀ = τ := ((hiff0 t₀ (Metric.mem_ball_self hσ₀) τ (Metric.mem_ball_self hε₀)).mp hroot0).symm
    rw [ContinuousAt, hb0] at h_b_cont
    obtain ⟨σ_b, hσ_b, hball_b⟩ :=
      Metric.mem_nhds_iff.mp (h_b_cont (Metric.ball_mem_nhds τ hε))
    let σ := min σ_all σ_b
    have hσ : 0 < σ := lt_min hσ_all hσ_b
    have hσ_le0 : σ ≤ σ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hσ_le1 : σ ≤ σ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hσ_le2 : σ ≤ σ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hσ_leb : σ ≤ σ_b := min_le_right _ _
    refine ⟨ε, σ, b, hε, hσ, (Metric.ball_subset_ball hσ_le0).trans hsub0,
      hdiff0.mono (Metric.ball_subset_ball hσ_le0),
      fun u hu => hball_b (Metric.ball_subset_ball hσ_leb hu),
      fun u hu w hw => hiff0 u (Metric.ball_subset_ball hσ_le0 hu) w (Metric.ball_subset_ball hε_le0 hw),
      fun τ' hτ' hne' => hε_le_sep.trans (hε_sep_le τ' hτ' hne'),
      fun h => (Set.prod_mono (Metric.ball_subset_ball hσ_le1) (Metric.ball_subset_ball hε_le1)).trans (hW1_sub h),
      fun h => (Set.prod_mono (Metric.ball_subset_ball hσ_le2) (Metric.ball_subset_ball hε_le2)).trans (hW2_sub h)⟩
  let ε_of : ∀ τ ∈ R t₀, ℝ := fun τ hτ => (hbr_loc ⟨τ, hτ⟩).choose
  let σ_of : ∀ τ ∈ R t₀, ℝ := fun τ hτ => (hbr_loc ⟨τ, hτ⟩).choose_spec.choose
  let branches : ∀ τ ∈ R t₀, Cn D.d → ℂ := fun τ hτ => (hbr_loc ⟨τ, hτ⟩).choose_spec.choose_spec.choose
  have hbr_spec := fun τ hτ => (hbr_loc ⟨τ, hτ⟩).choose_spec.choose_spec.choose_spec
  have hRt₀_ne : (R t₀).Nonempty := by
    rw [← Finset.card_pos, hFt_card t₀ ht₀]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one D.hF_deg
  let σ_min : ℝ := (R t₀).attach.inf' (Finset.attach_nonempty_iff.mpr hRt₀_ne) fun p => σ_of p.1 p.2
  have hσ_min_pos : 0 < σ_min := (Finset.lt_inf'_iff _).mpr fun p _ => (hbr_spec p.1 p.2).2.1
  have hσ_cover : ∃ σ₀ > 0, σ₀ ≤ σ_min ∧ ∀ t ∈ Metric.ball t₀ σ₀, ∀ w ∈ R t,
      ∃ τ : R t₀, w ∈ Metric.ball τ.1 (ε_of τ.1 τ.2) := by
    by_contra hnone
    push Not at hnone
    have hseq : ∀ m : ℕ, ∃ t ∈ Metric.ball t₀ (min (min σ_min 1) (1 / ((m : ℝ) + 1))),
        ∃ w ∈ R t, ∀ τ : R t₀, w ∉ Metric.ball τ.1 (ε_of τ.1 τ.2) := fun m =>
      hnone (min (min σ_min 1) (1 / ((m : ℝ) + 1)))
        (lt_min (lt_min hσ_min_pos zero_lt_one) (by positivity)) (min_le_left _ _ |>.trans (min_le_left _ _))
    let t_m : ℕ → Cn D.d := fun m => (hseq m).choose
    let w_m : ℕ → ℂ := fun m => (hseq m).choose_spec.2.choose
    have ht_ball : ∀ m : ℕ, t_m m ∈ Metric.ball t₀ (min (min σ_min 1) (1 / ((m : ℝ) + 1))) :=
      fun m => (hseq m).choose_spec.1
    have hw_R : ∀ m, w_m m ∈ R (t_m m) := fun m => (hseq m).choose_spec.2.choose_spec.1
    have hw_out : ∀ m, ∀ τ : R t₀, w_m m ∉ Metric.ball τ.1 (ε_of τ.1 τ.2) :=
      fun m => (hseq m).choose_spec.2.choose_spec.2
    obtain ⟨C_r, M_r, hCr, hroot_le⟩ := prime_param_root_norm_le D
    let B₀ : ℝ := C_r * (1 + (‖t₀‖ + 1)) ^ M_r
    have hw_cb : ∀ m : ℕ, w_m m ∈ Metric.closedBall (0 : ℂ) B₀ := fun m => by
      have hroot_m : (D.F.map (MvPolynomial.eval fun i => t_m m i)).eval (w_m m) = 0 :=
        (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp (hw_R m))
      have htm_norm : ‖t_m m‖ ≤ ‖t₀‖ + 1 := by
        have hlt1 : dist (t_m m) t₀ < 1 :=
          (Metric.mem_ball.mp (ht_ball m)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        rw [dist_eq_norm] at hlt1
        have htri : ‖t_m m‖ ≤ ‖t₀‖ + ‖t_m m - t₀‖ := by
          calc ‖t_m m‖ = ‖t₀ + (t_m m - t₀)‖ := by rw [add_sub_cancel]
            _ ≤ ‖t₀‖ + ‖t_m m - t₀‖ := norm_add_le _ _
        have hrev : ‖t_m m - t₀‖ = ‖t₀ - t_m m‖ := norm_sub_rev (t_m m) t₀
        linarith
      have hle := hroot_le (t_m m) (w_m m) hroot_m
      have hle2 : 1 + ‖t_m m‖ ≤ 1 + (‖t₀‖ + 1) := by linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle2 M_r) hCr)
    obtain ⟨w_lim, _, φ_sub, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) B₀).tendsto_subseq hw_cb
    have ht_lim : Filter.Tendsto t_m Filter.atTop (𝓝 t₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm => ?_⟩
      have hlt : dist (t_m m) t₀ < 1 / ((m : ℝ) + 1) :=
        (Metric.mem_ball.mp (ht_ball m)).trans_le (min_le_right _ _)
      have hm1 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      exact hlt.trans_le ((one_div_le_one_div_of_le (by positivity) hm1).trans hN.le)
    have hev_cont : Continuous (fun p : Cn D.d × ℂ =>
        (D.F.map (MvPolynomial.eval fun i => p.1 i)).eval p.2) := by
      have heq : (fun p : Cn D.d × ℂ =>
          (D.F.map (MvPolynomial.eval fun i => p.1 i)).eval p.2) =
          fun p => ∑ k ∈ Finset.range (D.F.natDegree + 1),
            MvPolynomial.eval (fun i => p.1 i) (D.F.coeff k) * p.2 ^ k := by
        ext p; exact eval_map_mvPolynomial_eq_sum D.F p.1 p.2
      rw [heq]
      exact continuous_finsetSum _ fun k _ =>
        ((differentiable_mvPolynomial_cn (D.F.coeff k)).continuous.comp continuous_fst).mul
          (continuous_snd.pow k)
    have hev_lim : Filter.Tendsto (fun k =>
        (D.F.map (MvPolynomial.eval fun i => t_m (φ_sub k) i)).eval (w_m (φ_sub k)))
        Filter.atTop (𝓝 ((D.F.map (MvPolynomial.eval fun i => t₀ i)).eval w_lim)) := by
      have ht_sub := ht_lim.comp hφ_mono.tendsto_atTop
      exact hev_cont.continuousAt.tendsto.comp (ht_sub.prodMk_nhds hφ_lim)
    have hev_0 : (fun k =>
        (D.F.map (MvPolynomial.eval fun i => t_m (φ_sub k) i)).eval (w_m (φ_sub k))) =
        fun _ => 0 := funext fun k =>
      (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp (hw_R (φ_sub k)))
    rw [hev_0] at hev_lim
    have hroot_lim : (D.F.map (MvPolynomial.eval fun i => t₀ i)).eval w_lim = 0 :=
      tendsto_nhds_unique hev_lim tendsto_const_nhds
    have hw_lim_R : w_lim ∈ R t₀ :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mpr hroot_lim)
    have hnear := (Metric.tendsto_atTop.mp hφ_lim) (ε_of w_lim hw_lim_R) (hbr_spec w_lim hw_lim_R).1
    obtain ⟨k₀, hk₀⟩ := hnear
    exact hw_out (φ_sub k₀) ⟨w_lim, hw_lim_R⟩ (hk₀ k₀ le_rfl)
  obtain ⟨σ, hσ_pos, hσ_le, hcov_roots⟩ := hσ_cover
  have hσ_le_of : ∀ (τ : ℂ) (hτ : τ ∈ R t₀), σ ≤ σ_of τ hτ := fun τ hτ =>
    hσ_le.trans (Finset.inf'_le (fun p : R t₀ => σ_of p.1 p.2) (Finset.mem_attach _ ⟨τ, hτ⟩))
  obtain ⟨τ_any, hτ_any⟩ := hRt₀_ne
  have hinj_on : ∀ t ∈ Metric.ball t₀ σ,
      Set.InjOn (fun p : R t₀ => branches p.1 p.2 t) (R t₀).attach := by
    intro t ht ⟨τ₁, hτ₁⟩ _ ⟨τ₂, hτ₂⟩ _ heq
    by_contra hne
    have hne' : τ₁ ≠ τ₂ := fun h => hne (Subtype.ext h)
    have hb1 : dist (branches τ₁ hτ₁ t) τ₁ < ε_of τ₁ hτ₁ :=
      (hbr_spec τ₁ hτ₁).2.2.2.2.1 t (Metric.ball_subset_ball (hσ_le_of τ₁ hτ₁) ht)
    have hb2 : dist (branches τ₂ hτ₂ t) τ₂ < ε_of τ₂ hτ₂ :=
      (hbr_spec τ₂ hτ₂).2.2.2.2.1 t (Metric.ball_subset_ball (hσ_le_of τ₂ hτ₂) ht)
    have hsep1 : ε_of τ₁ hτ₁ ≤ dist τ₁ τ₂ / 2 := (hbr_spec τ₁ hτ₁).2.2.2.2.2.2.1 τ₂ hτ₂ hne'.symm
    have hsep2 : ε_of τ₂ hτ₂ ≤ dist τ₁ τ₂ / 2 := by
      have h := (hbr_spec τ₂ hτ₂).2.2.2.2.2.2.1 τ₁ hτ₁ hne'
      rwa [dist_comm τ₂ τ₁] at h
    have heq' : branches τ₁ hτ₁ t = branches τ₂ hτ₂ t := heq
    rw [heq'] at hb1
    have hd1 : dist τ₁ (branches τ₂ hτ₂ t) < ε_of τ₁ hτ₁ := by rwa [dist_comm]
    have htri : dist τ₁ τ₂ ≤ dist τ₁ (branches τ₂ hτ₂ t) + dist (branches τ₂ hτ₂ t) τ₂ :=
      dist_triangle _ _ _
    linarith
  refine ⟨σ, branches, hσ_pos, (Metric.ball_subset_ball (hσ_le_of τ_any hτ_any)).trans (hbr_spec τ_any hτ_any).2.2.1,
    fun τ hτ => (hbr_spec τ hτ).2.2.2.1.mono (Metric.ball_subset_ball (hσ_le_of τ hτ)), ?_, hinj_on, ?_, ?_⟩
  · intro t ht τ hτ
    have ht_τ : t ∈ Metric.ball t₀ (σ_of τ hτ) := Metric.ball_subset_ball (hσ_le_of τ hτ) ht
    have hgood : t ∈ primeGoodBase D := (hbr_spec τ hτ).2.2.1 ht_τ
    have hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval (branches τ hτ t) = 0 :=
      ((hbr_spec τ hτ).2.2.2.2.2.1 t ht_τ (branches τ hτ t) ((hbr_spec τ hτ).2.2.2.2.1 t ht_τ)).mpr rfl
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mpr hroot)
  · intro t ht
    have ht_good : t ∈ primeGoodBase D :=
      (Metric.ball_subset_ball (hσ_le_of τ_any hτ_any) |>.trans (hbr_spec τ_any hτ_any).2.2.1) ht
    have hsub_img : (R t₀).attach.image (fun p => branches p.1 p.2 t) ⊆ R t := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨⟨τ, hτ⟩, _, rfl⟩ := hw
      have ht_τ : t ∈ Metric.ball t₀ (σ_of τ hτ) := Metric.ball_subset_ball (hσ_le_of τ hτ) ht
      have hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval (branches τ hτ t) = 0 :=
        ((hbr_spec τ hτ).2.2.2.2.2.1 t ht_τ (branches τ hτ t) ((hbr_spec τ hτ).2.2.2.2.1 t ht_τ)).mpr rfl
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mpr hroot)
    have hcard_eq : ((R t₀).attach.image fun p => branches p.1 p.2 t).card = (R t).card := by
      rw [Finset.card_image_of_injOn (hinj_on t ht), Finset.card_attach, hFt_card t₀ ht₀,
        hFt_card t ht_good]
    exact (Finset.eq_of_subset_of_card_le hsub_img hcard_eq.ge).symm
  · intro t ht τ hτ
    have ht_τ : t ∈ Metric.ball t₀ (σ_of τ hτ) := Metric.ball_subset_ball (hσ_le_of τ hτ) ht
    have hgood : t ∈ primeGoodBase D := (hbr_spec τ hτ).2.2.1 ht_τ
    have hroot0 : (D.F.map (MvPolynomial.eval fun i => t₀ i)).eval τ = 0 :=
      (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp hτ)
    have hroot_t : (D.F.map (MvPolynomial.eval fun i => t i)).eval (branches τ hτ t) = 0 :=
      ((hbr_spec τ hτ).2.2.2.2.2.1 t ht_τ (branches τ hτ t) ((hbr_spec τ hτ).2.2.2.2.1 t ht_τ)).mpr rfl
    have hmem_ball := (hbr_spec τ hτ).2.2.2.2.1 t ht_τ
    constructor
    · constructor
      · intro htW1
        by_contra ht0W1
        have ht0W2 : (t₀, τ) ∈ W₂ := (hcov t₀ ht₀ τ hroot0).resolve_left ht0W1
        have htW2 : (t, branches τ hτ t) ∈ W₂ :=
          (hbr_spec τ hτ).2.2.2.2.2.2.2.2 ht0W2 ⟨ht_τ, hmem_ball⟩
        exact hdisj t hgood (branches τ hτ t) hroot_t ⟨htW1, htW2⟩
      · intro ht0W1
        exact (hbr_spec τ hτ).2.2.2.2.2.2.2.1 ht0W1 ⟨ht_τ, hmem_ball⟩
    · constructor
      · intro htW2
        by_contra ht0W2
        have ht0W1 : (t₀, τ) ∈ W₁ := (hcov t₀ ht₀ τ hroot0).resolve_right ht0W2
        have htW1 : (t, branches τ hτ t) ∈ W₁ :=
          (hbr_spec τ hτ).2.2.2.2.2.2.2.1 ht0W1 ⟨ht_τ, hmem_ball⟩
        exact hdisj t hgood (branches τ hτ t) hroot_t ⟨htW1, htW2⟩
      · intro ht0W2
        exact (hbr_spec τ hτ).2.2.2.2.2.2.2.2 ht0W2 ⟨ht_τ, hmem_ball⟩

private lemma prime_locus_good_connected {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
    (D : PrimeParamData n P) :
    IsConnected (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D) := by
  classical
  let U : Set (Cn D.d) := primeGoodBase D
  have hU_conn := (primeGoodBase_open_dense_connected D).2.2
  have hU_open := (primeGoodBase_open_dense_connected D).1
  have hU_dense := (primeGoodBase_open_dense_connected D).2.1
  let Γ : Set (Cn D.d × ℂ) :=
    {p | p.1 ∈ U ∧ (D.F.map (MvPolynomial.eval fun i => p.1 i)).eval p.2 = 0}
  have hΓ_ne : Γ.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hU_conn.nonempty
    let Ft₀ := D.F.map (MvPolynomial.eval fun i => t₀ i)
    have hdeg_pos : 0 < Ft₀.natDegree := by
      rw [D.hF_monic.natDegree_map]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one D.hF_deg
    have hdeg_ne : Ft₀.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨τ₀, hτ₀⟩ := IsAlgClosed.exists_root Ft₀ hdeg_ne
    exact ⟨(t₀, τ₀), ht₀, hτ₀⟩
  have hΓ_conn : IsConnected Γ := by
    refine ⟨hΓ_ne, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint]
    intro W₁ W₂ hW₁ hW₂ hcov_Γ hdisj_Γ
    by_contra hnot
    rw [not_or] at hnot
    have hne1 : ∃ p ∈ Γ, p ∉ W₂ := by
      rcases Set.not_subset.mp hnot.2 with ⟨p, hpΓ, hpW2⟩
      exact ⟨p, hpΓ, hpW2⟩
    have hne2 : ∃ p ∈ Γ, p ∉ W₁ := by
      rcases Set.not_subset.mp hnot.1 with ⟨p, hpΓ, hpW1⟩
      exact ⟨p, hpΓ, hpW1⟩
    have hcov : ∀ t ∈ U, ∀ τ : ℂ,
        (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 → (t, τ) ∈ W₁ ∨ (t, τ) ∈ W₂ :=
      fun t ht τ hτ => hcov_Γ ⟨ht, hτ⟩
    have hdisj : ∀ t ∈ U, ∀ τ : ℂ,
        (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 → ¬((t, τ) ∈ W₁ ∧ (t, τ) ∈ W₂) :=
      fun t ht τ hτ h => by
        have hm : (t, τ) ∈ Γ ∩ (W₁ ∩ W₂) := ⟨⟨ht, hτ⟩, h⟩
        rw [hdisj_Γ] at hm
        exact hm
    let R : Cn D.d → Finset ℂ := fun t => (D.F.map (MvPolynomial.eval fun i => t i)).roots.toFinset
    let S₁ : Cn D.d → Finset ℂ := fun t => (R t).filter fun τ => (t, τ) ∈ W₁
    let S₂ : Cn D.d → Finset ℂ := fun t => (R t).filter fun τ => (t, τ) ∈ W₂
    have hR_card : ∀ t ∈ U, (R t).card = D.F.natDegree := fun t ht => by
      let Ft := D.F.map (MvPolynomial.eval fun i => t i)
      rw [Multiset.toFinset_card_of_nodup
          (Polynomial.nodup_roots (primeParam_separable_of_good D ht)),
        ← (IsAlgClosed.splits Ft).natDegree_eq_card_roots, D.hF_monic.natDegree_map]
    have hS_part : ∀ t ∈ U, S₁ t ∪ S₂ t = R t ∧ Disjoint (S₁ t) (S₂ t) := fun t ht => by
      refine ⟨Finset.ext fun τ => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · have hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 :=
          (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp h)
        rcases hcov t ht τ hroot with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h2⟩)
      · rw [Finset.disjoint_left]
        intro τ h1 h2
        have hτR := (Finset.mem_filter.mp h1).1
        have hroot : (D.F.map (MvPolynomial.eval fun i => t i)).eval τ = 0 :=
          (Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp hτR)
        exact hdisj t ht τ hroot ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hS1_loc : ∀ t₀ ∈ U, ∃ σ > 0, Metric.ball t₀ σ ⊆ U ∧
        (∀ t ∈ Metric.ball t₀ σ, (S₁ t).card = (S₁ t₀).card) ∧
        (∀ j : ℕ, DifferentiableOn ℂ (fun t => (∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)).coeff j)
          (Metric.ball t₀ σ)) ∧
        (∀ j : ℕ, DifferentiableOn ℂ (fun t => (∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)).coeff j)
          (Metric.ball t₀ σ)) := fun t₀ ht₀ => by
      obtain ⟨σ, br, hσ, hsub, hbr_diff, _, hinj_on, hR_eq, hW_iff⟩ :=
        prime_conn_branches_aux D W₁ W₂ hW₁ hW₂ hcov hdisj ht₀
      let F₁_att : Finset (R t₀) := (R t₀).attach.filter fun p => (t₀, p.1) ∈ W₁
      let F₂_att : Finset (R t₀) := (R t₀).attach.filter fun p => (t₀, p.1) ∈ W₂
      have hS1_img : ∀ t ∈ Metric.ball t₀ σ,
          S₁ t = F₁_att.image (fun p => br p.1 p.2 t) := fun t ht => by
        have hRt := hR_eq t ht
        dsimp only at hRt
        dsimp [S₁, F₁_att, R]
        rw [hRt]
        ext τ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨⟨x, hx⟩, rfl⟩, hW⟩
          exact ⟨⟨x, hx⟩, (hW_iff t ht x hx).1.mp hW, rfl⟩
        · rintro ⟨⟨x, hx⟩, hW, rfl⟩
          exact ⟨⟨⟨x, hx⟩, rfl⟩, (hW_iff t ht x hx).1.mpr hW⟩
      have hS2_img : ∀ t ∈ Metric.ball t₀ σ,
          S₂ t = F₂_att.image (fun p => br p.1 p.2 t) := fun t ht => by
        have hRt := hR_eq t ht
        dsimp only at hRt
        dsimp [S₂, F₂_att, R]
        rw [hRt]
        ext τ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨⟨x, hx⟩, rfl⟩, hW⟩
          exact ⟨⟨x, hx⟩, (hW_iff t ht x hx).2.mp hW, rfl⟩
        · rintro ⟨⟨x, hx⟩, hW, rfl⟩
          exact ⟨⟨⟨x, hx⟩, rfl⟩, (hW_iff t ht x hx).2.mpr hW⟩
      have hcard_eq : ∀ t ∈ Metric.ball t₀ σ, (S₁ t).card = (S₁ t₀).card := fun t ht => by
        rw [hS1_img t ht, Finset.card_image_of_injOn ((hinj_on t ht).mono (Finset.filter_subset _ _))]
        have h0 : F₁_att.card = (S₁ t₀).card := by
          rw [← Finset.card_image_of_injOn (s := F₁_att) (f := fun p : R t₀ => p.1)
            (fun a _ b _ h => Subtype.ext h)]
          congr 1
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, F₁_att, S₁]
          exact ⟨fun ⟨⟨y, hy⟩, hyW, hyx⟩ => hyx ▸ ⟨hy, hyW⟩,
            fun ⟨hx, hxW⟩ => ⟨⟨x, hx⟩, hxW, rfl⟩⟩
        exact h0
      have hdiff1 : ∀ j : ℕ,
          DifferentiableOn ℂ (fun t => (∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)).coeff j)
            (Metric.ball t₀ σ) := fun j => by
        have hbase := differentiableOn_prod_X_sub_C_coeff F₁_att (fun p t => br p.1 p.2 t)
          (fun p _ => hbr_diff p.1 p.2) j
        refine hbase.congr fun t ht => ?_
        rw [hS1_img t ht, Finset.prod_image (fun p hp q hq heq =>
          hinj_on t ht (Finset.filter_subset _ _ hp) (Finset.filter_subset _ _ hq) heq)]
      have hdiff2 : ∀ j : ℕ,
          DifferentiableOn ℂ (fun t => (∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)).coeff j)
            (Metric.ball t₀ σ) := fun j => by
        have hbase := differentiableOn_prod_X_sub_C_coeff F₂_att (fun p t => br p.1 p.2 t)
          (fun p _ => hbr_diff p.1 p.2) j
        refine hbase.congr fun t ht => ?_
        rw [hS2_img t ht, Finset.prod_image (fun p hp q hq heq =>
          hinj_on t ht (Finset.filter_subset _ _ hp) (Finset.filter_subset _ _ hq) heq)]
      exact ⟨σ, hσ, hsub, hcard_eq, hdiff1, hdiff2⟩
    obtain ⟨⟨t₁, τ₁⟩, ⟨ht₁U, hroot1⟩, hp1_nW2⟩ := hne1
    have hp1_W1 : (t₁, τ₁) ∈ W₁ := hcov t₁ ht₁U τ₁ hroot1 |>.resolve_right hp1_nW2
    let k : ℕ := (S₁ t₁).card
    have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨τ₁, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mpr hroot1), hp1_W1⟩⟩
    obtain ⟨⟨t₂, τ₂⟩, ⟨ht₂U, hroot2⟩, hp2_nW1⟩ := hne2
    have hp2_W2 : (t₂, τ₂) ∈ W₂ := hcov t₂ ht₂U τ₂ hroot2 |>.resolve_left hp2_nW1
    have hS2_t2_pos : 1 ≤ (S₂ t₂).card := Finset.card_pos.mpr ⟨τ₂, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mpr hroot2), hp2_W2⟩⟩
    have hS1_const : ∀ t ∈ U, (S₁ t).card = k := by
      let U_eq : Set (Cn D.d) := ⋃₀ {B : Set (Cn D.d) | IsOpen B ∧ B ⊆ U ∧ ∀ t ∈ B, (S₁ t).card = k}
      let U_ne : Set (Cn D.d) := ⋃₀ {B : Set (Cn D.d) | IsOpen B ∧ B ⊆ U ∧ ∀ t ∈ B, (S₁ t).card ≠ k}
      have hU_eq_open : IsOpen U_eq := isOpen_sUnion fun _ h => h.1
      have hU_ne_open : IsOpen U_ne := isOpen_sUnion fun _ h => h.1
      have hcov_U : U ⊆ U_eq ∪ U_ne := fun t ht => by
        obtain ⟨σ, hσ, hsub, hloc, _, _⟩ := hS1_loc t ht
        by_cases htk : (S₁ t).card = k
        · exact Set.mem_union_left _ (Set.mem_sUnion.mpr ⟨Metric.ball t σ,
            ⟨Metric.isOpen_ball, hsub, fun u hu => (hloc u hu).trans htk⟩, Metric.mem_ball_self hσ⟩)
        · exact Set.mem_union_right _ (Set.mem_sUnion.mpr ⟨Metric.ball t σ,
            ⟨Metric.isOpen_ball, hsub, fun u hu => (hloc u hu).symm ▸ htk⟩, Metric.mem_ball_self hσ⟩)
      have hdisj_U : U ∩ (U_eq ∩ U_ne) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h1 h2
        obtain ⟨B₁, ⟨_, _, hB1⟩, ht1⟩ := Set.mem_sUnion.mp h1
        obtain ⟨B₂, ⟨_, _, hB2⟩, ht2⟩ := Set.mem_sUnion.mp h2
        exact hB2 t ht2 (hB1 t ht1)
      have ht1_eq : t₁ ∈ U_eq := by
        obtain ⟨σ, hσ, hsub, hloc, _, _⟩ := hS1_loc t₁ ht₁U
        exact Set.mem_sUnion.mpr ⟨Metric.ball t₁ σ, ⟨Metric.isOpen_ball, hsub, hloc⟩,
          Metric.mem_ball_self hσ⟩
      rcases (isPreconnected_iff_subset_of_disjoint.mp hU_conn.isPreconnected)
          U_eq U_ne hU_eq_open hU_ne_open hcov_U hdisj_U with hsub1 | hsub2
      · intro t ht
        obtain ⟨B, ⟨_, _, hB⟩, htB⟩ := Set.mem_sUnion.mp (hsub1 ht)
        exact hB t htB
      · exact absurd (hsub2 ht₁U) (by
          intro h2
          obtain ⟨B, ⟨_, _, hB⟩, htB⟩ := Set.mem_sUnion.mp h2
          exact hB t₁ htB rfl)
    have hk_lt : k < D.F.natDegree := by
      have hsum_t2 : (S₁ t₂).card + (S₂ t₂).card = (R t₂).card := by
        rw [← Finset.card_union_of_disjoint (hS_part t₂ ht₂U).2, (hS_part t₂ ht₂U).1]
      rw [hS1_const t₂ ht₂U, hR_card t₂ ht₂U] at hsum_t2
      omega
    have hS2_const : ∀ t ∈ U, (S₂ t).card = D.F.natDegree - k := fun t ht => by
      have hsum_t : (S₁ t).card + (S₂ t).card = (R t).card := by
        rw [← Finset.card_union_of_disjoint (hS_part t ht).2, (hS_part t ht).1]
      rw [hS1_const t ht, hR_card t ht] at hsum_t
      omega
    let Q_good : MvPolynomial (Fin D.d) ℂ := D.q * D.D
    have hQ_good0 : Q_good ≠ 0 := mul_ne_zero D.hq0 D.hD0
    have hG_diff : ∀ j : Fin k, DifferentiableOn ℂ
        (fun t => (∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ)) U := fun j t ht => by
      obtain ⟨σ, hσ, hsub, _, hd1, _⟩ := hS1_loc t ht
      exact (hd1 (j : ℕ)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ))
        |>.differentiableWithinAt
    have hH_diff : ∀ j : Fin (D.F.natDegree - k), DifferentiableOn ℂ
        (fun t => (∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ)) U := fun j t ht => by
      obtain ⟨σ, hσ, hsub, _, _, hd2⟩ := hS1_loc t ht
      exact (hd2 (j : ℕ)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ))
        |>.differentiableWithinAt
    obtain ⟨C_r, M_r, hCr, hroot_le⟩ := prime_param_root_norm_le D
    have hG_ext : ∀ j : Fin k, ∃ p : MvPolynomial (Fin D.d) ℂ, ∀ t ∈ U,
        (∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ) =
          MvPolynomial.eval (fun i => t i) p := fun j => by
      refine entire_extension_of_holomorphic_polyGrowth hQ_good0 (hG_diff j)
        (C := (1 + C_r) ^ k) (pow_nonneg (by linarith) k) (M := k * M_r) fun t ht => ?_
      have hS_le : ∀ τ ∈ S₁ t, ‖τ‖ ≤ C_r * (1 + ‖t‖) ^ M_r := fun τ hτ =>
        hroot_le t τ ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hτ).1))
      have hb := prod_X_sub_C_coeff_norm_le (S₁ t) (mul_nonneg hCr (by positivity)) hS_le (j : ℕ)
      rw [hS1_const t ht] at hb
      have h1pow : (1 : ℝ) ≤ (1 + ‖t‖) ^ M_r := one_le_pow₀ (by linarith [norm_nonneg t])
      have hlin : 1 + C_r * (1 + ‖t‖) ^ M_r ≤ (1 + C_r) * (1 + ‖t‖) ^ M_r := by linarith
      calc ‖(∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ)‖
          ≤ (1 + C_r * (1 + ‖t‖) ^ M_r) ^ k := hb
        _ ≤ ((1 + C_r) * (1 + ‖t‖) ^ M_r) ^ k := pow_le_pow_left₀ (by positivity) hlin k
        _ = (1 + C_r) ^ k * (1 + ‖t‖) ^ (k * M_r) := by rw [mul_pow, ← pow_mul, mul_comm M_r k]
    have hH_ext : ∀ j : Fin (D.F.natDegree - k), ∃ p : MvPolynomial (Fin D.d) ℂ, ∀ t ∈ U,
        (∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ) =
          MvPolynomial.eval (fun i => t i) p := fun j => by
      refine entire_extension_of_holomorphic_polyGrowth hQ_good0 (hH_diff j)
        (C := (1 + C_r) ^ (D.F.natDegree - k))
        (pow_nonneg (by linarith) (D.F.natDegree - k)) (M := (D.F.natDegree - k) * M_r) fun t ht => ?_
      have hS_le : ∀ τ ∈ S₂ t, ‖τ‖ ≤ C_r * (1 + ‖t‖) ^ M_r := fun τ hτ =>
        hroot_le t τ ((Polynomial.mem_roots (D.hF_monic.map _).ne_zero).mp
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hτ).1))
      have hb := prod_X_sub_C_coeff_norm_le (S₂ t) (mul_nonneg hCr (by positivity)) hS_le (j : ℕ)
      rw [hS2_const t ht] at hb
      have h1pow : (1 : ℝ) ≤ (1 + ‖t‖) ^ M_r := one_le_pow₀ (by linarith [norm_nonneg t])
      have hlin : 1 + C_r * (1 + ‖t‖) ^ M_r ≤ (1 + C_r) * (1 + ‖t‖) ^ M_r := by linarith
      calc ‖(∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)).coeff (j : ℕ)‖
          ≤ (1 + C_r * (1 + ‖t‖) ^ M_r) ^ (D.F.natDegree - k) := hb
        _ ≤ ((1 + C_r) * (1 + ‖t‖) ^ M_r) ^ (D.F.natDegree - k) :=
            pow_le_pow_left₀ (by positivity) hlin (D.F.natDegree - k)
        _ = (1 + C_r) ^ (D.F.natDegree - k) * (1 + ‖t‖) ^ ((D.F.natDegree - k) * M_r) := by
            rw [mul_pow, ← pow_mul, mul_comm M_r _]
    let g_p : Fin k → MvPolynomial (Fin D.d) ℂ := fun j => (hG_ext j).choose
    let h_p : Fin (D.F.natDegree - k) → MvPolynomial (Fin D.d) ℂ := fun j => (hH_ext j).choose
    let G_poly : (MvPolynomial (Fin D.d) ℂ)[X] :=
      Polynomial.X ^ k + ∑ j : Fin k, Polynomial.C (g_p j) * Polynomial.X ^ (j : ℕ)
    let H_poly : (MvPolynomial (Fin D.d) ℂ)[X] :=
      Polynomial.X ^ (D.F.natDegree - k) +
        ∑ j : Fin (D.F.natDegree - k), Polynomial.C (h_p j) * Polynomial.X ^ (j : ℕ)
    have hlow_deg : ∀ (m : ℕ) (c : Fin m → MvPolynomial (Fin D.d) ℂ),
        (∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).natDegree < m ∨ m = 0 := by
      intro m c
      by_cases hm0 : m = 0
      · exact Or.inr hm0
      · left
        have hsub : ∀ s : Finset (Fin m),
            (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).natDegree < m := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using Nat.pos_of_ne_zero hm0
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj]
            exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
              (max_lt ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt) ih)
        exact hsub Finset.univ
    have hG_deg_low := (hlow_deg k g_p).resolve_right (by omega)
    have hH_deg_low := (hlow_deg (D.F.natDegree - k) h_p).resolve_right (by omega)
    have hG_monic : G_poly.Monic := by
      have hdeg : (∑ j : Fin k, Polynomial.C (g_p j) * Polynomial.X ^ (j : ℕ)).degree < (k : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr hG_deg_low)
      exact Polynomial.monic_X_pow_add hdeg
    have hH_monic : H_poly.Monic := by
      have hdeg : (∑ j : Fin (D.F.natDegree - k), Polynomial.C (h_p j) * Polynomial.X ^ (j : ℕ)).degree <
          ((D.F.natDegree - k : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr hH_deg_low)
      exact Polynomial.monic_X_pow_add hdeg
    have hG_natDeg : G_poly.natDegree = k := by
      dsimp [G_poly]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · exact lt_of_lt_of_eq hG_deg_low (Polynomial.natDegree_X_pow k).symm
    have hH_natDeg : H_poly.natDegree = D.F.natDegree - k := by
      dsimp [H_poly]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · exact lt_of_lt_of_eq hH_deg_low (Polynomial.natDegree_X_pow (D.F.natDegree - k)).symm
    have hmonic_eq : ∀ {A B : ℂ[X]} {m : ℕ}, A.Monic → B.Monic → A.natDegree = m → B.natDegree = m →
        (∀ j < m, A.coeff j = B.coeff j) → A = B := by
      intro A B m hA hB hmA hmB hcoeff
      ext j
      rcases lt_trichotomy j m with hj | rfl | hj
      · exact hcoeff j hj
      · rw [← hmA, Polynomial.coeff_natDegree, hA.leadingCoeff]
        rw [hmA, ← hmB, Polynomial.coeff_natDegree, hB.leadingCoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hmA ▸ hj),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hmB ▸ hj)]
    have hfact_U : ∀ t ∈ U, (G_poly * H_poly).map (MvPolynomial.eval fun i => t i) =
        D.F.map (MvPolynomial.eval fun i => t i) := fun t ht => by
      let ev := MvPolynomial.eval (fun i => t i)
      let P1 : ℂ[X] := ∏ τ ∈ S₁ t, (Polynomial.X - Polynomial.C τ)
      let P2 : ℂ[X] := ∏ τ ∈ S₂ t, (Polynomial.X - Polynomial.C τ)
      have hP1_monic : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hP2_monic : P2.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hP1_deg : P1.natDegree = k := by
        dsimp [P1]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp [hS1_const t ht]
      have hP2_deg : P2.natDegree = D.F.natDegree - k := by
        dsimp [P2]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp [hS2_const t ht]
      have hG_eq : G_poly.map ev = P1 := by
        refine hmonic_eq (hG_monic.map ev) hP1_monic
          ((hG_monic.natDegree_map ev).trans hG_natDeg) hP1_deg fun j hj => ?_
        rw [Polynomial.coeff_map]
        have hc_G : G_poly.coeff j = g_p ⟨j, hj⟩ := by
          dsimp [G_poly]
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
            Finset.sum_eq_single ⟨j, hj⟩]
          · simp only [Polynomial.coeff_C_mul_X_pow, hj.ne, ↓reduceIte, zero_add]
          · intro b _ hb
            have hne : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
            simp only [Polynomial.coeff_C_mul_X_pow, hne.symm, ↓reduceIte]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hc_G]
        exact ((hG_ext ⟨j, hj⟩).choose_spec t ht).symm
      have hH_eq : H_poly.map ev = P2 := by
        refine hmonic_eq (hH_monic.map ev) hP2_monic
          ((hH_monic.natDegree_map ev).trans hH_natDeg) hP2_deg fun j hj => ?_
        rw [Polynomial.coeff_map]
        have hc_H : H_poly.coeff j = h_p ⟨j, hj⟩ := by
          dsimp [H_poly]
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
            Finset.sum_eq_single ⟨j, hj⟩]
          · simp only [Polynomial.coeff_C_mul_X_pow, hj.ne, ↓reduceIte, zero_add]
          · intro b _ hb
            have hne : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
            simp only [Polynomial.coeff_C_mul_X_pow, hne.symm, ↓reduceIte]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hc_H]
        exact ((hH_ext ⟨j, hj⟩).choose_spec t ht).symm
      rw [Polynomial.map_mul, hG_eq, hH_eq]
      change P1 * P2 = D.F.map ev
      have hprod12 : P1 * P2 = ∏ τ ∈ R t, (Polynomial.X - Polynomial.C τ) := by
        dsimp [P1, P2]
        rw [← Finset.prod_union (hS_part t ht).2, (hS_part t ht).1]
      rw [hprod12]
      let Ft := D.F.map ev
      have hFt_split : Ft.Splits := IsAlgClosed.splits Ft
      have hFt_eq : Ft = (Ft.roots.map fun τ => Polynomial.X - Polynomial.C τ).prod :=
        hFt_split.eq_prod_roots_of_monic (D.hF_monic.map ev)
      have hnodup := Polynomial.nodup_roots (primeParam_separable_of_good D ht)
      have hprod_ms : (∏ τ ∈ R t, (Polynomial.X - Polynomial.C τ)) =
          (Ft.roots.map fun τ => Polynomial.X - Polynomial.C τ).prod := by
        dsimp [R]
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      rw [hprod_ms, ← hFt_eq]
    have hF_fact : G_poly * H_poly = D.F := by
      apply Polynomial.ext
      intro m
      by_contra hne
      let p : MvPolynomial (Fin D.d) ℂ := (G_poly * H_poly).coeff m - D.F.coeff m
      have hdiff_ne : p ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨t₁, ht₁⟩ := mvPolynomial_exists_eval_ne_zero_cn hdiff_ne
      have hopen : IsOpen {t : Cn D.d | MvPolynomial.eval (fun i => t i) p ≠ 0} :=
        isOpen_ne.preimage (differentiable_mvPolynomial_cn p).continuous
      obtain ⟨t₂, ht₂_ne, ht₂_U⟩ := hU_dense.inter_open_nonempty _ hopen ⟨t₁, ht₁⟩
      apply ht₂_ne
      have hcoeff_m := congrArg (fun q : ℂ[X] => q.coeff m) (hfact_U t₂ ht₂_U)
      rw [Polynomial.coeff_map, Polynomial.coeff_map] at hcoeff_m
      change MvPolynomial.eval (fun i => t₂ i) ((G_poly * H_poly).coeff m - D.F.coeff m) = 0
      rw [map_sub, sub_eq_zero]
      exact hcoeff_m
    let A₀ := MvPolynomial (Fin D.d) ℂ
    let K := FractionRing A₀
    have hmap_fact : D.F.map (algebraMap A₀ K) =
        G_poly.map (algebraMap A₀ K) * H_poly.map (algebraMap A₀ K) := by
      rw [← hF_fact, Polynomial.map_mul]
    have hnu1 : ¬IsUnit (G_poly.map (algebraMap A₀ K)) := by
      apply Polynomial.not_isUnit_of_natDegree_pos
      rw [hG_monic.natDegree_map, hG_natDeg]
      exact hk_pos
    have hnu2 : ¬IsUnit (H_poly.map (algebraMap A₀ K)) := by
      apply Polynomial.not_isUnit_of_natDegree_pos
      rw [hH_monic.natDegree_map, hH_natDeg]
      omega
    rcases D.hF_irred.isUnit_or_isUnit hmap_fact with hu | hu
    · exact hnu1 hu
    · exact hnu2 hu
  have himg : (fun p : Cn D.d × ℂ => primeLiftFn D p.1 p.2) '' Γ =
      mvZeroLocusCn P ∩ D.π ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨⟨t, τ⟩, ⟨ht, hroot⟩, rfl⟩
      obtain ⟨hz, hpi, _⟩ := primeLiftFn_backward D ht hroot
      exact ⟨hz, by simp [U, hpi, ht]⟩
    · rintro ⟨hz, hpi⟩
      obtain ⟨hroot, hz_lift⟩ := primeLiftFn_forward D hz hpi
      exact ⟨(D.π z, MvPolynomial.eval (fun j => z j) D.α_poly), ⟨hpi, hroot⟩, hz_lift.symm⟩
  rw [← himg]
  have hcont : ContinuousOn (fun p : Cn D.d × ℂ => primeLiftFn D p.1 p.2) Γ :=
    (primeLiftFn_differentiableOn D).continuousOn.mono fun p hp => ⟨hp.1, trivial⟩
  exact hΓ_conn.image _ hcont

private lemma isHomogIdeal_zero_mem {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [hPp : P.IsPrime] (hP : IsHomogIdeal P) :
    (0 : Cn n) ∈ mvZeroLocusCn P := by
  intro f hf
  have hf0 : MvPolynomial.homogeneousComponent 0 f ∈ P := hP f hf 0
  rw [MvPolynomial.homogeneousComponent_zero] at hf0
  have hc0 : f.coeff 0 = 0 := by
    by_contra hc_ne
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ P := by
      have hmul := P.mul_mem_right (MvPolynomial.C (f.coeff 0)⁻¹) hf0
      rwa [← MvPolynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one] at hmul
    exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  rw [show (fun j : Fin n => (0 : Cn n) j) = 0 from rfl, MvPolynomial.eval_zero]
  exact hc0

private lemma isHomogIdeal_smul_mem {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : IsHomogIdeal P) {z : Cn n} (hz : z ∈ mvZeroLocusCn P) (c : ℂ) :
    c • z ∈ mvZeroLocusCn P := by
  intro f hf
  have hsum := MvPolynomial.sum_homogeneousComponent f
  rw [← hsum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hhk : MvPolynomial.homogeneousComponent k f ∈ P := hP f hf k
  have hev := isHomogeneous_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k f) c z
  rw [hev, hz _ hhk, mul_zero]

private lemma isHomogIdeal_of_minimalPrime {n : ℕ} {I P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hI : IsHomogIdeal I) (hP : P ∈ I.minimalPrimes) : IsHomogIdeal P := by
  classical
  have hPp : P.IsPrime := hP.isPrime
  have hIP : I ≤ P := hP.le
  have hcomp_mul : ∀ (k : ℕ) (r x : MvPolynomial (Fin n) ℂ),
      MvPolynomial.homogeneousComponent k (r * x) =
        ∑ i ∈ Finset.range (r.totalDegree + 1),
          ∑ j ∈ Finset.range (x.totalDegree + 1),
            if k = i + j then
              MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent j x
            else 0 := fun k r x => by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r, ← MvPolynomial.sum_homogeneousComponent x,
      Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i r).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j x))
  let P_hom : Ideal (MvPolynomial (Fin n) ℂ) :=
    { carrier := {f : MvPolynomial (Fin n) ℂ | ∀ k : ℕ, MvPolynomial.homogeneousComponent k f ∈ P}
      zero_mem' := fun k => by simp [P.zero_mem]
      add_mem' := fun ha hb k => by rw [map_add]; exact P.add_mem (ha k) (hb k)
      smul_mem' := fun r x hx k => by
        rw [smul_eq_mul, hcomp_mul]
        refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
        split_ifs
        · exact P.mul_mem_left _ (hx j)
        · exact P.zero_mem }
  have hP_hom_prime : P_hom.IsPrime := by
    refine ⟨fun htop => hPp.ne_top ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ P_hom := htop ▸ Submodule.mem_top
      have h0 := h1 0
      rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_one] at h0
      simp only [↓reduceIte, map_one] at h0
      exact Ideal.eq_top_of_isUnit_mem P h0 isUnit_one
    · by_contra hnot
      rw [not_or] at hnot
      have ha : ∃ k, MvPolynomial.homogeneousComponent k a ∉ P := by
        by_contra h; push Not at h; exact hnot.1 h
      have hb : ∃ k, MvPolynomial.homogeneousComponent k b ∉ P := by
        by_contra h; push Not at h; exact hnot.2 h
      let ka := Nat.find ha
      let kb := Nat.find hb
      have hka : MvPolynomial.homogeneousComponent ka a ∉ P := Nat.find_spec ha
      have hkb : MvPolynomial.homogeneousComponent kb b ∉ P := Nat.find_spec hb
      have hka_lt : ∀ i < ka, MvPolynomial.homogeneousComponent i a ∈ P := fun i hi => by
        by_contra hn; exact Nat.find_min ha hi hn
      have hkb_lt : ∀ j < kb, MvPolynomial.homogeneousComponent j b ∈ P := fun j hj => by
        by_contra hn; exact Nat.find_min hb hj hn
      have hka_le : ka ≤ a.totalDegree := by
        by_contra hgt
        apply hka
        rw [MvPolynomial.homogeneousComponent_eq_zero ka a (not_le.mp hgt)]
        exact P.zero_mem
      have hkb_le : kb ≤ b.totalDegree := by
        by_contra hgt
        apply hkb
        rw [MvPolynomial.homogeneousComponent_eq_zero kb b (not_le.mp hgt)]
        exact P.zero_mem
      have hmem := hab (ka + kb)
      rw [hcomp_mul] at hmem
      have hrest : ∀ i ∈ Finset.range (a.totalDegree + 1),
          (∑ j ∈ Finset.range (b.totalDegree + 1),
            if ka + kb = i + j then
              MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b
            else 0) -
          (if i = ka then
            MvPolynomial.homogeneousComponent ka a * MvPolynomial.homogeneousComponent kb b
          else 0) ∈ P := fun i _ => by
        by_cases hi : i = ka
        · subst hi
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single kb]
          · simp
          · intro j _ hj
            have hne : ka + kb ≠ ka + j := fun h => hj (Nat.add_left_cancel h).symm
            simp only [hne, ↓reduceIte]
          · intro hj; exact False.elim (hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb_le)))
        · simp only [hi, ↓reduceIte, sub_zero]
          refine P.sum_mem fun j _ => ?_
          split_ifs with heq
          · rcases lt_trichotomy i ka with hil | h_eq | hig
            · exact P.mul_mem_right _ (hka_lt i hil)
            · exact absurd h_eq hi
            · have hjl : j < kb := by omega
              exact P.mul_mem_left _ (hkb_lt j hjl)
          · exact P.zero_mem
      have hsum_diff := P.sum_mem hrest
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq'] at hsum_diff
      simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hka_le), ↓reduceIte] at hsum_diff
      have hprod_mem : MvPolynomial.homogeneousComponent ka a *
          MvPolynomial.homogeneousComponent kb b ∈ P := by
        have := P.sub_mem hmem hsum_diff
        simpa using this
      rcases hPp.mem_or_mem hprod_mem with h1 | h2
      · exact hka h1
      · exact hkb h2
  have hI_Phom : I ≤ P_hom := fun f hf k => hIP (hI f hf k)
  have hPhom_P : P_hom ≤ P := fun f hf => by
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact P.sum_mem fun k _ => hf k
  have hP_min : Minimal (fun Q => Q.IsPrime ∧ I ≤ Q) P := hP
  have heq : P_hom = P := hP_min.eq_of_le ⟨hP_hom_prime, hI_Phom⟩ hPhom_P
  intro f hf k
  rw [← heq] at hf
  exact hf k

private lemma mvZeroLocusCn_sInf_eq_biUnion {n : ℕ}
    {S : Set (Ideal (MvPolynomial (Fin n) ℂ))} (hS_fin : S.Finite)
    (_hS_prime : ∀ P ∈ S, P.IsPrime) :
    mvZeroLocusCn (sInf S) = ⋃ P ∈ S, mvZeroLocusCn P := by
  classical
  ext z
  constructor
  · intro hz
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hpoly : ∀ P : S, ∃ f ∈ P.1, MvPolynomial.eval (fun j => z j) f ≠ 0 := fun ⟨P, hP⟩ => by
      by_contra hall
      push Not at hall
      exact hnot P hP hall
    let prod_f : MvPolynomial (Fin n) ℂ := ∏ P ∈ hS_fin.toFinset.attach, (hpoly ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩).choose
    have hmem_sInf : prod_f ∈ sInf S := by
      rw [Ideal.mem_sInf]
      intro Q hQ
      let Q' : hS_fin.toFinset := ⟨Q, hS_fin.mem_toFinset.mpr hQ⟩
      have hmem_att : Q' ∈ hS_fin.toFinset.attach := Finset.mem_attach _ _
      dsimp [prod_f]
      rw [← Finset.mul_prod_erase _ _ hmem_att]
      exact Q.mul_mem_right _ (hpoly ⟨Q, hQ⟩).choose_spec.1
    have hev0 : MvPolynomial.eval (fun j => z j) prod_f = 0 := hz prod_f hmem_sInf
    dsimp [prod_f] at hev0
    rw [map_prod, Finset.prod_eq_zero_iff] at hev0
    obtain ⟨P, _, hP0⟩ := hev0
    exact (hpoly ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩).choose_spec.2 hP0
  · intro hz f hf
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨P, _, hzP⟩ := hz
    exact hzP f ((Ideal.mem_sInf.mp hf) ‹_›)

private lemma isAnalyticGerm_mvZeroLocusCn {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    (z₀ : Cn n) :
    (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm n z₀).IsAnalyticGerm := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian P
  let e : S ≃ Fin S.card := S.equivFin
  let g : Fin S.card → MvPolynomial (Fin n) ℂ := fun i => (e.symm i).1
  let f : Fin S.card → Cn n → ℂ := fun i z => MvPolynomial.eval (fun j => z j) (g i)
  have hf_diff : ∀ i, DifferentiableOn ℂ (f i) Set.univ := fun i =>
    (differentiable_mvPolynomial_cn (g i)).differentiableOn
  have hloc : mvZeroLocusCn P ∩ Set.univ = {z ∈ Set.univ | ∀ i, f i z = 0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, true_and]
    change z ∈ mvZeroLocusCn P ↔ ∀ i, f i z = 0
    constructor
    · intro hz i
      exact hz (g i) (hS ▸ Submodule.subset_span (e.symm i).2)
    · intro hz p hp
      have hp' : p ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (S : Set (MvPolynomial (Fin n) ℂ)) := by
        rw [hS]; exact hp
      refine Submodule.span_induction (fun x hx => ?_) (by simp)
        (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hp'
      simpa [f, g, e.symm_apply_apply] using hz (e ⟨x, hx⟩)
  exact ⟨Set.univ, mvZeroLocusCn P, Set.mem_univ z₀,
    ⟨isOpen_univ, Set.subset_univ _, fun p _ =>
      ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, S.card, f, hf_diff, hloc⟩⟩, rfl⟩

private lemma affineVanishingIdeal_mvZeroLocusCn {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    affineVanishingIdeal (mvZeroLocusCn I) = I.radical := by
  have hloc : {x : Fin n → ℂ | Cn.mk x ∈ mvZeroLocusCn I} = MvPolynomial.zeroLocus ℂ I := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    simp only [mvZeroLocusCn, Set.mem_ofPred_eq, MvPolynomial.aeval_def, Algebra.algebraMap_self,
      MvPolynomial.eval₂_id]
  rw [affineVanishingIdeal, hloc, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

private lemma affineVanishingIdeal_mvZeroLocusCn_prime {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℂ)) [hPp : P.IsPrime] :
    affineVanishingIdeal (mvZeroLocusCn P) = P := by
  rw [affineVanishingIdeal_mvZeroLocusCn, hPp.isRadical.radical]

private lemma minimalPrimes_eq_singleton_of_isPrime {R : Type*} [CommSemiring R]
    (P : Ideal R) [hPp : P.IsPrime] :
    P.minimalPrimes = {P} := by
  ext Q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hQ
    exact le_antisymm (hQ.2 ⟨hPp, le_rfl⟩ hQ.1.2) hQ.1.2
  · rintro rfl
    exact ⟨⟨hPp, le_rfl⟩, fun R hR _ => hR.2⟩

private lemma affineAlgDimWithBot_mvZeroLocusCn {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℂ)) [hPp : P.IsPrime]
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)) :
    affineAlgDimWithBot (mvZeroLocusCn P) = (d : WithBot ℕ) := by
  unfold affineAlgDimWithBot
  rw [affineVanishingIdeal_mvZeroLocusCn_prime P, minimalPrimes_eq_singleton_of_isPrime P]
  have hset :
      {k : WithBot ℕ | ∃ Q ∈ ({P} : Set (Ideal (MvPolynomial (Fin n) ℂ))),
        ∃ d' : ℕ, ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Q) = (d' : WithBot ℕ∞) ∧
          k = (d' : WithBot ℕ)} = {(d : WithBot ℕ)} := by
    ext k
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Q, rfl, d', hd', rfl⟩
      have hcast : (d' : WithBot ℕ∞) = (d : WithBot ℕ∞) := hd'.symm.trans hd
      have hd_eq : d' = d := Nat.cast_injective (WithBot.coe_injective hcast)
      simp [hd_eq]
    · rintro rfl
      exact ⟨P, rfl, d, hd, rfl⟩
  rw [hset, csSup_singleton]

private lemma holo_eqOn_zero_of_nhd_on_good {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [hPp : P.IsPrime] (D : PrimeParamData n P) {f : Cn n → ℂ} (hf_diff : Differentiable ℂ f)
    {W : Set (Cn n)} (hWo : IsOpen W)
    (hne : (W ∩ (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D)).Nonempty)
    (hf0 : ∀ z ∈ W ∩ (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D), f z = 0) :
    ∀ z ∈ mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D, f z = 0 := by
  classical
  let X_good : Set (Cn n) := mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D
  have hconn : IsConnected X_good := prime_locus_good_connected D
  have hgood_open : IsOpen (primeGoodBase D) := (primeGoodBase_open_dense_connected D).1
  let U₁ : Set (Cn n) :=
    ⋃ (V : Set (Cn n)) (_ : IsOpen V) (_ : ∀ w ∈ V ∩ X_good, f w = 0), V
  have hU₁_open : IsOpen U₁ :=
    isOpen_iUnion fun _ => isOpen_iUnion fun hV => isOpen_iUnion fun _ => hV
  have hW_sub_U₁ : W ⊆ U₁ := fun z hz =>
    Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨hWo, Set.mem_iUnion.mpr ⟨hf0, hz⟩⟩⟩
  have hU₁_zero : ∀ z ∈ X_good ∩ U₁, f z = 0 := by
    rintro z ⟨hzX, hzU₁⟩
    rcases Set.mem_iUnion.mp hzU₁ with ⟨V, hzV⟩
    rcases Set.mem_iUnion.mp hzV with ⟨_, hzV⟩
    rcases Set.mem_iUnion.mp hzV with ⟨hVf, hzV⟩
    exact hVf z ⟨hzV, hzX⟩
  let U₂ : Set (Cn n) :=
    ⋃ (V : Set (Cn n)) (_ : IsOpen V) (_ : V ∩ X_good ∩ U₁ = ∅), V
  have hU₂_open : IsOpen U₂ :=
    isOpen_iUnion fun _ => isOpen_iUnion fun hV => isOpen_iUnion fun _ => hV
  have hdisj : X_good ∩ (U₁ ∩ U₂) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzX hzU₁ hzU₂
    rcases Set.mem_iUnion.mp hzU₂ with ⟨V, hzV⟩
    rcases Set.mem_iUnion.mp hzV with ⟨_, hzV⟩
    rcases Set.mem_iUnion.mp hzV with ⟨hV_empty, hzV⟩
    have hm : z ∈ V ∩ X_good ∩ U₁ := ⟨⟨hzV, hzX⟩, hzU₁⟩
    rw [hV_empty] at hm
    exact hm
  have hcov : X_good ⊆ U₁ ∪ U₂ := by
    intro z hz
    by_cases hzU₁ : z ∈ U₁
    · exact Or.inl hzU₁
    · right
      obtain ⟨_, W₀, O₀, φ, ψ, hW₀o, hzW₀, hO₀o, hφ, hψ, himg, hleft⟩ :=
        prime_locus_good_open_manifold D hz
      have hzx : z ∈ mvZeroLocusCn P ∩ W₀ := ⟨hz.1, hzW₀⟩
      rw [← himg] at hzx
      obtain ⟨u₁, hu₁O₀, hu₁_eq⟩ := hzx
      let u₀ : Cn D.d := ψ z
      have hu₀_eq : u₀ = u₁ := by dsimp [u₀]; rw [← hu₁_eq, hleft u₁ hu₁O₀]
      have hu₀O₀ : u₀ ∈ O₀ := hu₀_eq ▸ hu₁O₀
      have hφu₀ : φ u₀ = z := hu₀_eq ▸ hu₁_eq
      have hpre_good : (φ ⁻¹' (D.π ⁻¹' primeGoodBase D)) ∈ 𝓝 u₀ :=
        (hφ.differentiableAt (hO₀o.mem_nhds hu₀O₀)).continuousAt.preimage_mem_nhds
          ((hgood_open.preimage D.π.continuous).mem_nhds (by simpa [hφu₀] using hz.2))
      have hO_nhd : O₀ ∩ φ ⁻¹' (D.π ⁻¹' primeGoodBase D) ∈ 𝓝 u₀ :=
        Filter.inter_mem (hO₀o.mem_nhds hu₀O₀) hpre_good
      obtain ⟨σ, hσ_pos, hB₀_sub⟩ := Metric.mem_nhds_iff.mp hO_nhd
      let B₀ : Set (Cn D.d) := Metric.ball u₀ σ
      let W' : Set (Cn n) := W₀ ∩ D.π ⁻¹' primeGoodBase D ∩ ψ ⁻¹' B₀
      have hW'_open : IsOpen W' := by
        refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
        have hψ_pre : ψ ⁻¹' B₀ ∈ 𝓝 y :=
          (hψ.differentiableAt (hW₀o.mem_nhds hy.1.1)).continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds hy.2)
        exact Filter.inter_mem
          (Filter.inter_mem (hW₀o.mem_nhds hy.1.1)
            ((hgood_open.preimage D.π.continuous).mem_nhds hy.1.2))
          hψ_pre
      have hzW' : z ∈ W' := ⟨⟨hzW₀, hz.2⟩, Metric.mem_ball_self hσ_pos⟩
      have hW'_sub : W' ∩ X_good ⊆ φ '' B₀ := by
        intro w hw
        have hwX : w ∈ mvZeroLocusCn P ∩ W₀ := ⟨hw.2.1, hw.1.1.1⟩
        rw [← himg] at hwX
        obtain ⟨u, huO₀, rfl⟩ := hwX
        refine ⟨u, ?_, rfl⟩
        have hu_eq : u = ψ (φ u) := (hleft u huO₀).symm
        rw [hu_eq]
        exact hw.1.2
      have hW'_disj : W' ∩ X_good ∩ U₁ = ∅ := by
        by_contra hne_int
        have hne_int' : (W' ∩ X_good ∩ U₁).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_int
        obtain ⟨y, ⟨hyW', hyX⟩, hyU₁⟩ := hne_int'
        obtain ⟨u_y, hu_y_B₀, hy_eq⟩ := hW'_sub ⟨hyW', hyX⟩
        have hu_y_O₀ : u_y ∈ O₀ := (hB₀_sub hu_y_B₀).1
        rcases Set.mem_iUnion.mp hyU₁ with ⟨V, hyV⟩
        rcases Set.mem_iUnion.mp hyV with ⟨hVo, hyV⟩
        rcases Set.mem_iUnion.mp hyV with ⟨hVf0, hyV⟩
        have hφ_preV : φ ⁻¹' V ∈ 𝓝 u_y :=
          (hφ.differentiableAt (hO₀o.mem_nhds hu_y_O₀)).continuousAt.preimage_mem_nhds
            (hVo.mem_nhds (hy_eq.symm ▸ hyV))
        have hB_preV : B₀ ∩ φ ⁻¹' V ∈ 𝓝 u_y :=
          Filter.inter_mem (Metric.isOpen_ball.mem_nhds hu_y_B₀) hφ_preV
        have hev : (f ∘ φ) =ᶠ[𝓝 u_y] 0 := by
          refine Filter.eventually_of_mem hB_preV fun u hu => ?_
          have hu_sub := hB₀_sub hu.1
          have hφu_mem : φ u ∈ mvZeroLocusCn P ∩ W₀ := himg ▸ ⟨u, hu_sub.1, rfl⟩
          have hφu_good : φ u ∈ X_good := ⟨hφu_mem.1, hu_sub.2⟩
          exact hVf0 (φ u) ⟨hu.2, hφu_good⟩
        have hcomp_diff : DifferentiableOn ℂ (f ∘ φ) B₀ :=
          hf_diff.differentiableOn.comp (hφ.mono fun u hu => (hB₀_sub hu).1) (Set.mapsTo_univ _ _)
        have hzero_B₀ : Set.EqOn (f ∘ φ) 0 B₀ :=
          holo_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball u₀ σ) hcomp_diff hu_y_B₀ hev
        have hW'_zero : ∀ w ∈ W' ∩ X_good, f w = 0 := by
          intro w hw
          obtain ⟨u, huB₀, rfl⟩ := hW'_sub hw
          exact hzero_B₀ huB₀
        exact hzU₁ (Set.mem_iUnion.mpr
          ⟨W', Set.mem_iUnion.mpr ⟨hW'_open, Set.mem_iUnion.mpr ⟨hW'_zero, hzW'⟩⟩⟩)
      exact Set.mem_iUnion.mpr
        ⟨W', Set.mem_iUnion.mpr ⟨hW'_open, Set.mem_iUnion.mpr ⟨hW'_disj, hzW'⟩⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
      hdisj with hsub₁ | hsub₂
  · intro z hz
    exact hU₁_zero z ⟨hz, hsub₁ hz⟩
  · obtain ⟨p, hpW, hpX⟩ := hne
    have hm : p ∈ X_good ∩ (U₁ ∩ U₂) := ⟨hpX, hW_sub_U₁ hpW, hsub₂ hpX⟩
    rw [hdisj] at hm
    exact False.elim hm

private lemma mvPolynomial_mem_of_eqOn_good {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    [hPp : P.IsPrime] (D : PrimeParamData n P) {g : MvPolynomial (Fin n) ℂ}
    {W : Set (Cn n)} (hWo : IsOpen W)
    (hne : (W ∩ (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D)).Nonempty)
    (hg0 : ∀ z ∈ W ∩ (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D),
      MvPolynomial.eval (fun j => z j) g = 0) :
    g ∈ P := by
  have hall_good : ∀ z ∈ mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D,
      MvPolynomial.eval (fun j => z j) g = 0 :=
    holo_eqOn_zero_of_nhd_on_good D (differentiable_mvPolynomial_cn g) hWo hne hg0
  have hall_loc : ∀ z ∈ mvZeroLocusCn P, MvPolynomial.eval (fun j => z j) g = 0 := by
    intro z hz
    have hcl := prime_locus_good_dense D hz
    have hcont : Continuous (fun w : Cn n => MvPolynomial.eval (fun j => w j) g) :=
      (differentiable_mvPolynomial_cn g).continuous
    have hclosed : IsClosed {w : Cn n | MvPolynomial.eval (fun j => w j) g = 0} :=
      isClosed_eq hcont continuous_const
    exact hclosed.closure_subset_iff.mpr hall_good hcl
  rw [← affineVanishingIdeal_mvZeroLocusCn_prime P]
  intro x hx
  exact hall_loc (Cn.mk x) hx

private lemma differentiable_holoHomogPoly {n : ℕ} (ℓ : ℕ) (f : Cn n → ℂ) (z₀ : Cn n) :
    Differentiable ℂ (fun x : Cn n => Poly.toFn (holoHomogPoly ℓ f z₀) x) := by
  have heq : (fun x : Cn n => Poly.toFn (holoHomogPoly ℓ f z₀) x) =
      fun x : Cn n => ∑ α ∈ Standard.Calculus.midxEq (Fin n) ℓ,
        (wirt α 0 f z₀ / (midxFact α : ℂ)) *
          ∏ k : Fin n, ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) x) ^ (α k) := by
    ext x
    exact toFn_holoHomogPoly ℓ f z₀ x
  rw [heq]
  have hprod : ∀ (s : Finset (Fin n)) (α : Fin n → ℕ),
      Differentiable ℂ (fun x : Cn n => ∏ k ∈ s, ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) x) ^ (α k)) := by
    classical
    intro s α
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiable_const 1
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (((EuclideanSpace.proj a : Cn n →L[ℂ] ℂ).differentiable.pow (α a)).mul ih)
  have hsum : ∀ (S : Finset (Fin n → ℕ)),
      Differentiable ℂ (fun x : Cn n => ∑ α ∈ S,
        (wirt α 0 f z₀ / (midxFact α : ℂ)) *
          ∏ k : Fin n, ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) x) ^ (α k)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact differentiable_const 0
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((differentiable_const _).mul (hprod Finset.univ a)).add ih
  exact hsum _

private lemma ray_zero_or_other_of_ball {n : ℕ} {X₁ X₂ : Set (Cn n)} {r : ℝ} (hr : 0 < r)
    {k₁ k₂ : ℕ} {f₁ : Fin k₁ → Cn n → ℂ} {f₂ : Fin k₂ → Cn n → ℂ}
    (hf₁_diff : ∀ i, DifferentiableOn ℂ (f₁ i) (Metric.ball (0 : Cn n) r))
    (hf₂_diff : ∀ j, DifferentiableOn ℂ (f₂ j) (Metric.ball (0 : Cn n) r))
    (hX₁ : X₁ ∩ Metric.ball 0 r = {z ∈ Metric.ball 0 r | ∀ i, f₁ i z = 0})
    (hX₂ : X₂ ∩ Metric.ball 0 r = {z ∈ Metric.ball 0 r | ∀ j, f₂ j z = 0})
    {z : Cn n} (hsub : ∀ ζ ∈ Metric.ball (0 : ℂ) (r / (‖z‖ + 1)),
      ζ • z ∈ X₁ ∩ Metric.ball 0 r ∨ ζ • z ∈ X₂ ∩ Metric.ball 0 r) :
    (∀ (i : Fin k₁) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f₁ i) 0) z = 0) ∨
      (∀ (j : Fin k₂) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f₂ j) 0) z = 0) := by
  by_cases h1 : ∀ (i : Fin k₁) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f₁ i) 0) z = 0
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨i₀, ℓ₀, hi₀⟩ := h1
    let δ : ℝ := r / (‖z‖ + 1)
    have hδ_pos : 0 < δ := div_pos hr (by positivity)
    have hmaps : Set.MapsTo (fun ζ : ℂ => ζ • z) (Metric.ball (0 : ℂ) δ) (Metric.ball (0 : Cn n) r) := by
      intro ζ hζ
      have hζ_lt : ‖ζ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0, hr]
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
        calc ‖ζ‖ * ‖z‖ < δ * ‖z‖ := mul_lt_mul_of_pos_right hζ_lt hz_pos
          _ = r * (‖z‖ / (‖z‖ + 1)) := by dsimp [δ]; ring
          _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hr
          _ = r := mul_one r
    have hnz_dense : ∀ ζ₀ ∈ Metric.ball (0 : ℂ) δ, ∀ ε > 0,
        ∃ ζ ∈ Metric.ball (0 : ℂ) δ, dist ζ ζ₀ < ε ∧ f₁ i₀ (ζ • z) ≠ 0 := by
      intro ζ₀ hζ₀ ε hε
      by_contra hnone
      push Not at hnone
      obtain ⟨σ, hσ_pos, hsub_ball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hζ₀)
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
      let w₀ : Cn 1 := Cn.mk fun _ : Fin 1 => ζ₀
      have hw₀_mem : w₀ ∈ Metric.ball (0 : Cn 1) δ := by
        simpa [Metric.mem_ball, dist_zero_right, cn1_norm_eq, w₀] using hζ₀
      have hev1 : (fun w : Cn 1 => f₁ i₀ (w 0 • z)) =ᶠ[𝓝 w₀] 0 := by
        have hw_nhd : (fun w : Cn 1 => w 0) ⁻¹' Metric.ball ζ₀ σ ∈ 𝓝 w₀ :=
          ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).continuous.continuousAt).preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ_pos))
        refine Filter.eventually_of_mem hw_nhd fun w hw => ?_
        have hmem := hsub_ball hw
        exact hnone (w 0) hmem.1 hmem.2
      have hdiff1 : DifferentiableOn ℂ (fun w : Cn 1 => f₁ i₀ (w 0 • z)) (Metric.ball (0 : Cn 1) δ) :=
        (hf₁_diff i₀).comp
          (((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).differentiable.smul_const z).differentiableOn)
          fun w hw => hmaps (by simpa [Metric.mem_ball, dist_zero_right, cn1_norm_eq] using hw)
      have hall_w := holo_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball (0 : Cn 1) δ)
        hdiff1 hw₀_mem hev1
      have hev0 : (fun ζ : ℂ => f₁ i₀ (ζ • z)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
          fun ζ hζ => ?_
        have hw_mem : (Cn.mk fun _ : Fin 1 => ζ) ∈ Metric.ball (0 : Cn 1) δ := by
          simpa [Metric.mem_ball, dist_zero_right, cn1_norm_eq] using hζ
        exact hall_w hw_mem
      have hiter0 : iteratedDeriv ℓ₀ (fun ζ : ℂ => f₁ i₀ (ζ • z)) 0 = 0 := by
        have := hev0.iteratedDeriv_eq ℓ₀
        simpa using this
      have hpoly := toFn_holoHomogPoly_eq_iteratedDeriv Metric.isOpen_ball (hf₁_diff i₀)
        (Metric.mem_ball_self hr) ℓ₀ z
      simp only [zero_add] at hpoly
      rw [hiter0, mul_zero] at hpoly
      exact hi₀ hpoly
    intro j ℓ
    have hf₂_zero : ∀ ζ ∈ Metric.ball (0 : ℂ) δ, f₂ j (ζ • z) = 0 := by
      intro ζ₀ hζ₀
      have hdiff_line : DifferentiableOn ℂ (fun ζ : ℂ => f₂ j (ζ • z)) (Metric.ball (0 : ℂ) δ) :=
        (hf₂_diff j).comp ((differentiable_id.smul_const z).differentiableOn) hmaps
      have hcont : ContinuousAt (fun ζ : ℂ => f₂ j (ζ • z)) ζ₀ :=
        (hdiff_line.differentiableAt (Metric.isOpen_ball.mem_nhds hζ₀)).continuousAt
      rw [Metric.continuousAt_iff] at hcont
      by_contra hne0
      obtain ⟨η, hη_pos, hη⟩ := hcont (‖f₂ j (ζ₀ • z)‖ / 2) (by positivity)
      obtain ⟨ζ, hζ_ball, hdist, hfnz⟩ := hnz_dense ζ₀ hζ₀ η hη_pos
      have hfz2 : f₂ j (ζ • z) = 0 := by
        rcases hsub ζ hζ_ball with hmem1 | hmem2
        · rw [hX₁] at hmem1
          exact absurd (hmem1.2 i₀) hfnz
        · rw [hX₂] at hmem2
          exact hmem2.2 j
      have hlt := hη hdist
      rw [hfz2, dist_zero_left] at hlt
      linarith [norm_pos_iff.mpr hne0]
    have hev2 : (fun ζ : ℂ => f₂ j (ζ • z)) =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) hf₂_zero
    have hiter0 : iteratedDeriv ℓ (fun ζ : ℂ => f₂ j (ζ • z)) 0 = 0 := by
      have := hev2.iteratedDeriv_eq ℓ
      simpa using this
    have hpoly := toFn_holoHomogPoly_eq_iteratedDeriv Metric.isOpen_ball (hf₂_diff j)
      (Metric.mem_ball_self hr) ℓ z
    simp only [zero_add] at hpoly
    rw [hiter0, mul_zero] at hpoly
    exact hpoly

private lemma mem_analytic_of_holoHomogPoly_zero {n : ℕ} {X : Set (Cn n)} {r : ℝ} (_hr : 0 < r)
    {k : ℕ} {f : Fin k → Cn n → ℂ} (hf_diff : ∀ i, DifferentiableOn ℂ (f i) (Metric.ball 0 r))
    (hX : X ∩ Metric.ball 0 r = {z ∈ Metric.ball 0 r | ∀ i, f i z = 0})
    {z : Cn n} (hz : z ∈ Metric.ball 0 r)
    (hpoly : ∀ (i : Fin k) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f i) 0) z = 0) :
    z ∈ X ∩ Metric.ball 0 r := by
  rw [hX]
  refine ⟨hz, fun i => ?_⟩
  let g : Cn n → Cn 1 := fun y => Cn.mk fun _ : Fin 1 => f i y
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro y hy
    exact (differentiableAt_cn_mk fun _ =>
      ((hf_diff i).differentiableAt (Metric.isOpen_ball.mem_nhds hy))).differentiableWithinAt
  have hsum := hasSum_holoHomogMap_of_ball hg_diff hz
  have hterm : ∀ ℓ : ℕ, holoHomogMap ℓ g 0 (z - 0) = 0 := fun ℓ => by
    apply Cn.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [holoHomogMap, Cn.mk_apply, sub_zero, PiLp.zero_apply]
    exact hpoly i ℓ
  simp_rw [hterm] at hsum
  have hgz0 : g z = 0 := hsum.unique (hasSum_zero)
  have hc := congrArg (fun w : Cn 1 => w 0) hgz0
  simpa [g] using hc

/-- Each homogeneous prime zero locus `mvZeroLocusCn P` defines an irreducible analytic germ at `0`
of dimension equal to `ringKrullDim (ℂ[z₁, …, zₙ] ⧸ P)`. -/
theorem prime_locus_isIrreducibleAnalyticGerm_dim {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℂ)) [P.IsPrime] (hP : IsHomogIdeal P)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)) :
    (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n).IsIrreducibleAnalyticGerm ∧
      (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n).dimWithBot = (d : WithBot ℕ) := by
  classical
  let X : Set (Cn n) := mvZeroLocusCn P
  let V : SetGerm0 n := SetGerm.ofSet X
  have hV_ana : V.IsAnalyticGerm := isAnalyticGerm_mvZeroLocusCn P 0
  have h0X : (0 : Cn n) ∈ X := isHomogIdeal_zero_mem P hP
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    have hm : V.MemBase := by rw [SetGerm.memBase_ofSet]; exact h0X
    rw [hbot] at hm
    exact (SetGerm.memBase_ofSet (∅ : Set (Cn n))).mp hm
  let D : PrimeParamData n P := mkPrimeParamData P
  have hDd : D.d = d := by
    have hcast : (D.d : WithBot ℕ∞) = (d : WithBot ℕ∞) := D.hdim.symm.trans hd
    exact Nat.cast_injective (WithBot.coe_injective hcast)
  let X_good : Set (Cn n) := X ∩ D.π ⁻¹' primeGoodBase D
  have hV_irred : V.IsIrreducibleAnalyticGerm := by
    refine ⟨hV_ana, hV_ne_bot, fun V₁ V₂ hV₁ hV₂ hVeq => ?_⟩
    obtain ⟨U₁, X₁, h0U₁, ha₁, rfl⟩ := hV₁
    obtain ⟨U₂, X₂, h0U₂, ha₂, rfl⟩ := hV₂
    obtain ⟨W₁, hW₁o, h0W₁, _, k₁, f₁, hf₁_diff, hX₁W₁⟩ := ha₁.2.2 0 h0U₁
    obtain ⟨W₂, hW₂o, h0W₂, _, k₂, f₂, hf₂_diff, hX₂W₂⟩ := ha₂.2.2 0 h0U₂
    have heq_germ : (SetGerm.ofSet X : SetGerm0 n) = SetGerm.ofSet (X₁ ∪ X₂) := by
      simpa [SetGerm.ofSet_union] using hVeq
    obtain ⟨W₀, hW₀o, h0W₀, hXW₀⟩ := SetGerm.ofSet_eq_iff_nhd.mp heq_germ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (hW₁o.mem_nhds h0W₁) (hW₂o.mem_nhds h0W₂))
        (hW₀o.mem_nhds h0W₀))
    let B : Set (Cn n) := Metric.ball (0 : Cn n) r
    have hX₁B : X₁ ∩ B = {z ∈ B | ∀ i, f₁ i z = 0} := by
      ext z
      constructor
      · rintro ⟨hzX₁, hzB⟩
        have hzW₁ := (hr_sub hzB).1.1
        have hm := (Set.ext_iff.mp hX₁W₁ z).mp ⟨hzX₁, hzW₁⟩
        exact ⟨hzB, hm.2⟩
      · rintro ⟨hzB, hf0⟩
        have hzW₁ := (hr_sub hzB).1.1
        have hm := (Set.ext_iff.mp hX₁W₁ z).mpr ⟨hzW₁, hf0⟩
        exact ⟨hm.1, hzB⟩
    have hX₂B : X₂ ∩ B = {z ∈ B | ∀ j, f₂ j z = 0} := by
      ext z
      constructor
      · rintro ⟨hzX₂, hzB⟩
        have hzW₂ := (hr_sub hzB).1.2
        have hm := (Set.ext_iff.mp hX₂W₂ z).mp ⟨hzX₂, hzW₂⟩
        exact ⟨hzB, hm.2⟩
      · rintro ⟨hzB, hf0⟩
        have hzW₂ := (hr_sub hzB).1.2
        have hm := (Set.ext_iff.mp hX₂W₂ z).mpr ⟨hzW₂, hf0⟩
        exact ⟨hm.1, hzB⟩
    have hf₁B : ∀ i, DifferentiableOn ℂ (f₁ i) B := fun i =>
      (hf₁_diff i).mono fun z hz => (hr_sub hz).1.1
    have hf₂B : ∀ j, DifferentiableOn ℂ (f₂ j) B := fun j =>
      (hf₂_diff j).mono fun z hz => (hr_sub hz).1.2
    have hXB_union : ∀ z ∈ B, z ∈ X → z ∈ X₁ ∩ B ∨ z ∈ X₂ ∩ B := by
      intro z hzB hzX
      have hzW₀ := (hr_sub hzB).2
      have hm := (Set.ext_iff.mp hXW₀ z).mp ⟨hzX, hzW₀⟩
      rcases hm.1 with hz₁ | hz₂
      · exact Or.inl ⟨hz₁, hzB⟩
      · exact Or.inr ⟨hz₂, hzB⟩
    have hX₁_sub_X : X₁ ∩ B ⊆ X ∩ B := by
      rintro z ⟨hz₁, hzB⟩
      have hzW₀ := (hr_sub hzB).2
      have hm := (Set.ext_iff.mp hXW₀ z).mpr ⟨Or.inl hz₁, hzW₀⟩
      exact ⟨hm.1, hzB⟩
    have hX₂_sub_X : X₂ ∩ B ⊆ X ∩ B := by
      rintro z ⟨hz₂, hzB⟩
      have hzW₀ := (hr_sub hzB).2
      have hm := (Set.ext_iff.mp hXW₀ z).mpr ⟨Or.inr hz₂, hzW₀⟩
      exact ⟨hm.1, hzB⟩
    have hgood_alt : ∀ z ∈ X_good,
        (∀ (i : Fin k₁) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f₁ i) 0) z = 0) ∨
        (∀ (j : Fin k₂) (ℓ : ℕ), Poly.toFn (holoHomogPoly ℓ (f₂ j) 0) z = 0) := by
      intro z hz
      refine ray_zero_or_other_of_ball hr_pos hf₁B hf₂B hX₁B hX₂B fun ζ hζ => ?_
      have hζ_lt : ‖ζ‖ < r / (‖z‖ + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hζzB : ζ • z ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul]
        by_cases hz0 : ‖z‖ = 0
        · simp [hz0, hr_pos]
        · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
          calc ‖ζ‖ * ‖z‖ < (r / (‖z‖ + 1)) * ‖z‖ := mul_lt_mul_of_pos_right hζ_lt hz_pos
            _ = r * (‖z‖ / (‖z‖ + 1)) := by ring
            _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hr_pos
            _ = r := mul_one r
      exact hXB_union (ζ • z) hζzB (isHomogIdeal_smul_mem hP hz.1 ζ)
    by_cases h1 : ∀ z ∈ X_good, ∀ (i : Fin k₁) (ℓ : ℕ),
        Poly.toFn (holoHomogPoly ℓ (f₁ i) 0) z = 0
    · left
      have hgoodB : X_good ∩ B ⊆ X₁ ∩ B := fun z ⟨hz_good, hzB⟩ =>
        mem_analytic_of_holoHomogPoly_zero hr_pos hf₁B hX₁B hzB (h1 z hz_good)
      have hX_sub : X ∩ B ⊆ X₁ ∩ B := by
        intro z ⟨hzX, hzB⟩
        have hcl_good : z ∈ closure (X_good ∩ B) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
            (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzB)
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
          obtain ⟨w, hw_good, hw_ball⟩ := Metric.mem_closure_iff.mp
            (prime_locus_good_dense D hzX) δ hδ_pos
          have hw_int := hδ_sub (by simpa [Metric.mem_ball, dist_comm] using hw_ball)
          exact ⟨w, ⟨hw_good, hw_int.1⟩, by simpa [dist_comm] using hw_int.2⟩
        have hX₁_closed_B : ∀ w ∈ closure (X₁ ∩ B), w ∈ B → w ∈ X₁ ∩ B := by
          intro w hwcl hwB
          rw [hX₁B]
          refine ⟨hwB, fun i => ?_⟩
          have hcont : ContinuousAt (f₁ i) w :=
            ((hf₁B i).differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).continuousAt
          rw [Metric.continuousAt_iff] at hcont
          by_contra hne0
          obtain ⟨η, hη_pos, hη⟩ := hcont (‖f₁ i w‖ / 2) (by positivity)
          obtain ⟨y, hyX₁B, hy_dist⟩ := Metric.mem_closure_iff.mp hwcl η hη_pos
          rw [hX₁B] at hyX₁B
          have hfy0 : f₁ i y = 0 := hyX₁B.2 i
          have hlt := hη (by simpa [dist_comm] using hy_dist)
          rw [hfy0, dist_zero_left] at hlt
          linarith [norm_pos_iff.mpr hne0]
        exact hX₁_closed_B z (closure_mono hgoodB hcl_good) hzB
      rw [SetGerm.ofSet_eq_iff_nhd]
      exact ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, le_antisymm hX_sub hX₁_sub_X⟩
    · right
      push Not at h1
      obtain ⟨p₀, hp₀_good, i₀, ℓ₀, hp₀_nz⟩ := h1
      let g₀ : Cn n → ℂ := fun z => Poly.toFn (holoHomogPoly ℓ₀ (f₁ i₀) 0) z
      have hg₀_cont : Continuous g₀ := (differentiable_holoHomogPoly ℓ₀ (f₁ i₀) 0).continuous
      let W_nz : Set (Cn n) := {z | g₀ z ≠ 0}
      have hW_nz_open : IsOpen W_nz := isOpen_ne.preimage hg₀_cont
      have hW_nz_ne : (W_nz ∩ X_good).Nonempty := ⟨p₀, hp₀_nz, hp₀_good⟩
      have h2_good : ∀ z ∈ X_good, ∀ (j : Fin k₂) (ℓ : ℕ),
          Poly.toFn (holoHomogPoly ℓ (f₂ j) 0) z = 0 := by
        intro z hz j ℓ
        refine holo_eqOn_zero_of_nhd_on_good D (differentiable_holoHomogPoly ℓ (f₂ j) 0)
          hW_nz_open hW_nz_ne (fun w ⟨hw_nz, hw_good⟩ => ?_) z hz
        rcases hgood_alt w hw_good with hw1 | hw2
        · exact absurd (hw1 i₀ ℓ₀) hw_nz
        · exact hw2 j ℓ
      have hgoodB : X_good ∩ B ⊆ X₂ ∩ B := fun z ⟨hz_good, hzB⟩ =>
        mem_analytic_of_holoHomogPoly_zero hr_pos hf₂B hX₂B hzB (h2_good z hz_good)
      have hX_sub : X ∩ B ⊆ X₂ ∩ B := by
        intro z ⟨hzX, hzB⟩
        have hcl_good : z ∈ closure (X_good ∩ B) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
            (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzB)
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
          obtain ⟨w, hw_good, hw_ball⟩ := Metric.mem_closure_iff.mp
            (prime_locus_good_dense D hzX) δ hδ_pos
          have hw_int := hδ_sub (by simpa [Metric.mem_ball, dist_comm] using hw_ball)
          exact ⟨w, ⟨hw_good, hw_int.1⟩, by simpa [dist_comm] using hw_int.2⟩
        have hX₂_closed_B : ∀ w ∈ closure (X₂ ∩ B), w ∈ B → w ∈ X₂ ∩ B := by
          intro w hwcl hwB
          rw [hX₂B]
          refine ⟨hwB, fun j => ?_⟩
          have hcont : ContinuousAt (f₂ j) w :=
            ((hf₂B j).differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).continuousAt
          rw [Metric.continuousAt_iff] at hcont
          by_contra hne0
          obtain ⟨η, hη_pos, hη⟩ := hcont (‖f₂ j w‖ / 2) (by positivity)
          obtain ⟨y, hyX₂B, hy_dist⟩ := Metric.mem_closure_iff.mp hwcl η hη_pos
          rw [hX₂B] at hyX₂B
          have hfy0 : f₂ j y = 0 := hyX₂B.2 j
          have hlt := hη (by simpa [dist_comm] using hy_dist)
          rw [hfy0, dist_zero_left] at hlt
          linarith [norm_pos_iff.mpr hne0]
        exact hX₂_closed_B z (closure_mono hgoodB hcl_good) hzB
      rw [SetGerm.ofSet_eq_iff_nhd]
      exact ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, le_antisymm hX_sub hX₂_sub_X⟩
  refine ⟨hV_irred, le_antisymm ?_ ?_⟩
  · unfold SetGerm.dimWithBot
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : V.HasDimNear r := hr
    rw [SetGerm.hasDimNear_ofSet] at hr'
    obtain ⟨p, _, hman⟩ := hr' Set.univ isOpen_univ (Set.mem_univ 0)
    have hle := affine_isComplexManifoldAt_le_algDim_aux hman
    rwa [affineAlgDimWithBot_mvZeroLocusCn P hd] at hle
  · have hdim_near : V.HasDimNear d := by
      rw [SetGerm.hasDimNear_ofSet]
      intro U hUo h0U
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
      obtain ⟨p, hp_good, hp_dist⟩ := Metric.mem_closure_iff.mp
        (prime_locus_good_dense D h0X) δ hδ_pos
      refine ⟨p, ⟨hp_good.1, hδ_sub (by simpa [Metric.mem_ball, dist_comm] using hp_dist)⟩, ?_⟩
      rw [← hDd]
      exact prime_locus_good_open_manifold D hp_good
    refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨d, hdim_near, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr' : V.HasDimNear r := hr
    exact WithBot.coe_le_coe.mpr hr'.le_ambient

theorem affine_isComplexManifoldAt_le_algDim {N r : ℕ} {V : Set (Cn N)} {z : Cn N}
    (h : IsComplexManifoldAt r V z) :
    (r : WithBot ℕ) ≤ affineAlgDimWithBot V :=
  affine_isComplexManifoldAt_le_algDim_aux h

private lemma eq_zero_of_isComplexManifoldAt_singleton_zero {n d : ℕ} {p : Cn n}
    (h : IsComplexManifoldAt d {(0 : Cn n)} p) : d = 0 := by
  by_contra hd0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨hp0, W, O, φ, ψ, _, hpW, hOo, _, _, himg, hleft⟩ := h
  simp only [Set.mem_singleton_iff] at hp0
  subst hp0
  have h0_mem : (0 : Cn n) ∈ φ '' O := himg ▸ ⟨rfl, hpW⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := h0_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hOo u₀ hu₀O
  let e0 : Cn d := Cn.e ⟨0, hd_pos⟩
  let u₁ : Cn d := u₀ + ((δ / 2 : ℝ) : ℂ) • e0
  have hu₁O : u₁ ∈ O := by
    refine hδ_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : u₁ - u₀ = ((δ / 2 : ℝ) : ℂ) • e0 := by dsimp [u₁]; abel
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0, Cn.e, apply_ite norm]
      nlinarith [norm_nonneg e0]
    rw [he0_norm, mul_one]
    linarith
  have hφu₁_mem : φ u₁ ∈ ({(0 : Cn n)} : Set (Cn n)) ∩ W := himg ▸ ⟨u₁, hu₁O, rfl⟩
  have hφu₁_eq : φ u₁ = 0 := hφu₁_mem.1
  have hu_eq : u₁ = u₀ := by
    calc u₁ = ψ (φ u₁) := (hleft u₁ hu₁O).symm
      _ = ψ (φ u₀) := by rw [hφu₁_eq, hu₀_eq]
      _ = u₀ := hleft u₀ hu₀O
  have hcoord := congrArg (fun w : Cn d => w ⟨0, hd_pos⟩) hu_eq
  simp [u₁, e0, Cn.e] at hcoord
  linarith

private lemma mvZeroLocusCn_radical {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    mvZeroLocusCn I.radical = mvZeroLocusCn I := by
  ext z
  simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
  refine ⟨fun hz f hf => hz f (Ideal.le_radical hf), fun hz f hf => ?_⟩
  obtain ⟨m, hm⟩ := hf
  have hpow0 : MvPolynomial.eval (fun j => z j) f ^ m = 0 := by
    rw [← map_pow]
    exact hz (f ^ m) hm
  have hpow_zero : ∀ k : ℕ, MvPolynomial.eval (fun j => z j) f ^ k = 0 →
      MvPolynomial.eval (fun j => z j) f = 0 := fun k hk => by
    induction k with
    | zero => simp at hk
    | succ k ih =>
      rw [pow_succ] at hk
      rcases mul_eq_zero.mp hk with h | h
      · exact ih h
      · exact h
  exact hpow_zero m hpow0

private lemma mvZeroLocusCn_coneVanishingIdeal {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    mvZeroLocusCn (coneVanishingIdeal Y) = insert (0 : Cn n) (affineCone Y) := by
  obtain ⟨k, P, deg, _, hXeq⟩ := hY.isHomogAlgebraicSet_insert_zero_affineCone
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
  rw [hcone_eq, mvZeroLocusCn_radical]
  ext z
  simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hx : (fun j => z j) ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have hev := hz f hf
      simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hev
    rw [← hloc] at hx
    exact hx
  · intro hz f hf
    have hx : (fun j => z j) ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [← hloc]; exact hz
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hev := hx f hf
    simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hev

private lemma cone_eq_biUnion_minimalPrimes {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    insert (0 : Cn n) (affineCone Y) =
      ⋃ Q ∈ (coneVanishingIdeal Y).minimalPrimes, mvZeroLocusCn Q := by
  let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
  have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hrad : (coneVanishingIdeal Y).radical = sInf S := Ideal.sInf_minimalPrimes.symm
  rw [← mvZeroLocusCn_coneVanishingIdeal hY, ← mvZeroLocusCn_radical (coneVanishingIdeal Y),
    hrad, mvZeroLocusCn_sInf_eq_biUnion hS_fin (fun _ hQ => hQ.1.1)]

private lemma minimalPrimes_nonempty_of_projNonempty {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) (hY_ne : Y.Nonempty) :
    (coneVanishingIdeal Y).minimalPrimes.Nonempty := by
  obtain ⟨y, hy⟩ := hY_ne
  have hy_cone : y.rep ∈ insert (0 : Cn n) (affineCone Y) :=
    Or.inr ⟨y.rep_nonzero, by simpa using hy⟩
  rw [cone_eq_biUnion_minimalPrimes hY, Set.mem_iUnion₂] at hy_cone
  obtain ⟨P, hP, _⟩ := hy_cone
  exact ⟨P, hP⟩

private lemma mvZeroLocusCn_cone_sub_of_germ_le {n : ℕ}
    {P Q : Ideal (MvPolynomial (Fin n) ℂ)} (hP : IsHomogIdeal P) (hQ : IsHomogIdeal Q)
    (hle : (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n) ≤ SetGerm.ofSet (mvZeroLocusCn Q)) :
    mvZeroLocusCn P ⊆ mvZeroLocusCn Q := by
  rw [SetGerm.ofSet_le_iff] at hle
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hle
  intro z hz
  let c : ℂ := ((r / (2 * (‖z‖ + 1)) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcz_ball : c • z ∈ Metric.ball (0 : Cn n) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    by_cases hz0 : ‖z‖ = 0
    · simp [hz0, hr_pos]
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      calc (r / (2 * (‖z‖ + 1))) * ‖z‖ = (r / 2) * (‖z‖ / (‖z‖ + 1)) := by
            field_simp
        _ < (r / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
        _ < r := by linarith
  have hcz_P : c • z ∈ mvZeroLocusCn P := isHomogIdeal_smul_mem hP hz c
  have hcz_Q : c • z ∈ mvZeroLocusCn Q := hr_sub hcz_ball hcz_P
  have hinv := isHomogIdeal_smul_mem hQ hcz_Q c⁻¹
  rwa [inv_smul_smul₀ hc_ne] at hinv

private lemma one_le_dim_of_minimalPrime_nonempty {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) (hY_ne : Y.Nonempty)
    {P : Ideal (MvPolynomial (Fin n) ℂ)} (hP : P ∈ (coneVanishingIdeal Y).minimalPrimes)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)) :
    1 ≤ d := by
  have : P.IsPrime := hP.1.1
  have hPhom : IsHomogIdeal P := (isHomogIdeal_coneVanishingIdeal hY).2 P hP
  by_contra hlt
  have hd0 : d = 0 := by omega
  subst hd0
  let D : PrimeParamData n P := mkPrimeParamData P
  have hDd0 : D.d = 0 := by
    have hcast : (D.d : WithBot ℕ∞) = ((0 : ℕ) : WithBot ℕ∞) := D.hdim.symm.trans hd
    exact Nat.cast_injective (WithBot.coe_injective hcast)
  have hfin_X : (mvZeroLocusCn P).Finite := by
    have hfib := prime_param_fiber_finite D (0 : Cn D.d)
    have hsub : mvZeroLocusCn P ⊆ mvZeroLocusCn P ∩ D.π ⁻¹' {(0 : Cn D.d)} := by
      intro z hz
      refine ⟨hz, ?_⟩
      change D.π z = 0
      apply Cn.ext
      intro i
      exact (Fin.cast hDd0 i).elim0
    exact hfib.subset hsub
  have hX_sub0 : mvZeroLocusCn P ⊆ {(0 : Cn n)} := by
    intro z hz
    by_contra hz_ne
    have hinj : Function.Injective (fun c : ℂ => c • z) := fun c₁ c₂ heq => by
      have hc := sub_eq_zero.mpr heq
      rw [← sub_smul] at hc
      rcases smul_eq_zero.mp hc with hc0 | hz0
      · exact sub_eq_zero.mp hc0
      · exact absurd hz0 hz_ne
    have hinf : (Set.range fun c : ℂ => c • z).Infinite := Set.infinite_range_of_injective hinj
    have hrng : Set.range (fun c : ℂ => c • z) ⊆ mvZeroLocusCn P := by
      rintro _ ⟨c, rfl⟩
      exact isHomogIdeal_smul_mem hPhom hz c
    exact hinf (hfin_X.subset hrng)
  obtain ⟨y, hy⟩ := hY_ne
  have hy_cone : y.rep ∈ insert (0 : Cn n) (affineCone Y) :=
    Or.inr ⟨y.rep_nonzero, by simpa using hy⟩
  rw [cone_eq_biUnion_minimalPrimes hY, Set.mem_iUnion₂] at hy_cone
  obtain ⟨Q, hQ, hyQ⟩ := hy_cone
  have : Q.IsPrime := hQ.1.1
  have hQhom : IsHomogIdeal Q := (isHomogIdeal_coneVanishingIdeal hY).2 Q hQ
  have hsub_PQ : mvZeroLocusCn P ⊆ mvZeroLocusCn Q := fun z hz => by
    have hz0 : z = 0 := Set.mem_singleton_iff.mp (hX_sub0 hz)
    subst hz0
    exact isHomogIdeal_zero_mem Q hQhom
  have hQP : Q ≤ P := by
    rw [← affineVanishingIdeal_mvZeroLocusCn_prime P, ← affineVanishingIdeal_mvZeroLocusCn_prime Q]
    intro f hf x hx
    exact hf x (hsub_PQ hx)
  have hQeqP : Q = P := le_antisymm hQP (hP.2 hQ.1 hQP)
  rw [hQeqP] at hyQ
  exact y.rep_nonzero (hX_sub0 hyQ)

private lemma hasDimNear_cone_of_minimalPrime {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y)
    {P : Ideal (MvPolynomial (Fin n) ℂ)} (hP : P ∈ (coneVanishingIdeal Y).minimalPrimes)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)) :
    (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).HasDimNear d := by
  classical
  have : P.IsPrime := hP.1.1
  have hPhom : IsHomogIdeal P := (isHomogIdeal_coneVanishingIdeal hY).2 P hP
  let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
  have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hX_eq : insert (0 : Cn n) (affineCone Y) = ⋃ Q ∈ S, mvZeroLocusCn Q :=
    cone_eq_biUnion_minimalPrimes hY
  let F_other : Finset (Ideal (MvPolynomial (Fin n) ℂ)) := hS_fin.toFinset.erase P
  have hex_g : ∀ Q : F_other, ∃ g ∈ Q.1, g ∉ P := fun ⟨Q, hQ⟩ => by
    by_contra hle
    push Not at hle
    have hQmin := hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
    have hQ_ne : Q ≠ P := Finset.ne_of_mem_erase hQ
    have hQ_le_P : Q ≤ P := hle
    exact hQ_ne (le_antisymm hQ_le_P (hP.2 hQmin.1 hQ_le_P))
  let G_P : MvPolynomial (Fin n) ℂ := ∏ Q ∈ F_other.attach, (hex_g Q).choose
  have hG_nP : G_P ∉ P := by
    have hprod : ∀ s : Finset F_other,
        (∀ Q ∈ s, (hex_g Q).choose ∉ P) → (∏ Q ∈ s, (hex_g Q).choose) ∉ P := by
      intro s hs hmem
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty] at hmem
        exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one)
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha] at hmem
        rcases ‹P.IsPrime›.mem_or_mem hmem with h1 | h2
        · exact hs a (Finset.mem_insert_self a s) h1
        · exact ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)) h2
    exact hprod F_other.attach fun Q _ => (hex_g Q).choose_spec.2
  let D : PrimeParamData n P := mkPrimeParamData P
  have hDd : D.d = d := by
    have hcast : (D.d : WithBot ℕ∞) = (d : WithBot ℕ∞) := D.hdim.symm.trans hd
    exact Nat.cast_injective (WithBot.coe_injective hcast)
  rw [SetGerm.hasDimNear_ofSet]
  intro U hUo h0U
  have h0P : (0 : Cn n) ∈ mvZeroLocusCn P := isHomogIdeal_zero_mem P hPhom
  let X_good : Set (Cn n) := mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D
  have hU_ne : (U ∩ X_good).Nonempty := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    obtain ⟨p, hp_good, hp_dist⟩ := Metric.mem_closure_iff.mp
      (prime_locus_good_dense D h0P) δ hδ_pos
    exact ⟨p, hδ_sub (by simpa [Metric.mem_ball, dist_comm] using hp_dist), hp_good⟩
  have hex_p : ∃ p ∈ U ∩ X_good, MvPolynomial.eval (fun j => p j) G_P ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hG_nP (mvPolynomial_mem_of_eqOn_good D hUo hU_ne hnone)
  obtain ⟨p, ⟨hpU, hp_good⟩, hpG⟩ := hex_p
  let V_open : Set (Cn n) := {z : Cn n | MvPolynomial.eval (fun j => z j) G_P ≠ 0}
  have hV_open : IsOpen V_open :=
    isOpen_ne.preimage (differentiable_mvPolynomial_cn G_P).continuous
  have hman_P : IsComplexManifoldAt d (mvZeroLocusCn P) p := by
    rw [← hDd]
    exact prime_locus_good_open_manifold D hp_good
  have heq_nhd : mvZeroLocusCn P ∩ V_open = insert (0 : Cn n) (affineCone Y) ∩ V_open := by
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hzP, hzV⟩
      refine ⟨?_, hzV⟩
      rw [hX_eq]
      exact Set.mem_iUnion₂.mpr ⟨P, hP, hzP⟩
    · rintro ⟨hz_cone, hzV⟩
      refine ⟨?_, hzV⟩
      rw [hX_eq, Set.mem_iUnion₂] at hz_cone
      obtain ⟨Q, hQ, hzQ⟩ := hz_cone
      by_cases hQP : Q = P
      · rwa [← hQP]
      · exfalso
        let Q' : F_other := ⟨Q, Finset.mem_erase.mpr ⟨hQP, hS_fin.mem_toFinset.mpr hQ⟩⟩
        have hQ_att : Q' ∈ F_other.attach := Finset.mem_attach _ _
        have hG0 : MvPolynomial.eval (fun j => z j) G_P = 0 := by
          dsimp [G_P]
          rw [map_prod, Finset.prod_eq_zero hQ_att]
          exact hzQ _ (hex_g Q').choose_spec.1
        exact hzV hG0
  exact ⟨p, ⟨by rw [hX_eq]; exact Set.mem_iUnion₂.mpr ⟨P, hP, hp_good.1⟩, hpU⟩,
    hman_P.congr_nhd hV_open hpG heq_nhd⟩

/-- Bridge between projective manifold dimension `projDimWithBot` and algebraic Krull dimension
`projAlgDimWithBot` of the homogeneous vanishing ideal `coneVanishingIdeal Y`. -/
theorem projDimWithBot_eq_algebraic_dim {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    projDimWithBot Y = projAlgDimWithBot Y := by
  classical
  by_cases hY_ne : Y.Nonempty
  · let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
    have hcone_dim : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot =
        sSup {k : WithBot ℕ | ∃ P ∈ S, ∃ d : ℕ,
          ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧ k = (d : WithBot ℕ)} := by
      have h_eq_alg : affineAlgDimWithBot (insert (0 : Cn n) (affineCone Y)) =
          sSup {k : WithBot ℕ | ∃ P ∈ S, ∃ d : ℕ,
            ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧ k = (d : WithBot ℕ)} := rfl
      apply le_antisymm
      · unfold SetGerm.dimWithBot
        refine csSup_le' ?_
        rintro _ ⟨r, hr, rfl⟩
        have hr' : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).HasDimNear r := hr
        rw [SetGerm.hasDimNear_ofSet] at hr'
        obtain ⟨p, _, hman⟩ := hr' Set.univ isOpen_univ (Set.mem_univ 0)
        exact (affine_isComplexManifoldAt_le_algDim_aux hman).trans_eq h_eq_alg
      · refine csSup_le' ?_
        rintro _ ⟨P, hP, d, hd, rfl⟩
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩
          ⟨d, hasDimNear_cone_of_minimalPrime hY hP hd, rfl⟩
        rintro _ ⟨r, hr, rfl⟩
        have hr' : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).HasDimNear r := hr
        exact WithBot.coe_le_coe.mpr hr'.le_ambient
    have hS_ne : S.Nonempty := minimalPrimes_nonempty_of_projNonempty hY hY_ne
    have hcone_pos_k : ∃ k : ℕ, projAlgDimWithBot Y = (k : WithBot ℕ) ∧
        (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot =
          ((k + 1 : ℕ) : WithBot ℕ) := by
      let A_set : Set (WithBot ℕ) := {k : WithBot ℕ | ∃ P ∈ S, ∃ d : ℕ, 1 ≤ d ∧
        ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧ k = ((d - 1 : ℕ) : WithBot ℕ)}
      let B_set : Set (WithBot ℕ) := {k : WithBot ℕ | ∃ P ∈ S, ∃ d : ℕ,
        ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧ k = (d : WithBot ℕ)}
      have hA_ne : A_set.Nonempty := by
        obtain ⟨P, hP⟩ := hS_ne
        have : P.IsPrime := hP.1.1
        obtain ⟨d, hd, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P)
        exact ⟨((d - 1 : ℕ) : WithBot ℕ), P, hP, d,
          one_le_dim_of_minimalPrime_nonempty hY hY_ne hP hd, hd, rfl⟩
      have hA_bdd : BddAbove A_set := ⟨(n : WithBot ℕ), by
        rintro _ ⟨P, hP, d, _, hd, rfl⟩
        have hd_le : d ≤ n := (hasDimNear_cone_of_minimalPrime hY hP hd).le_ambient
        exact_mod_cast (by omega : d - 1 ≤ n)⟩
      have hB_bdd : BddAbove B_set := ⟨(n : WithBot ℕ), by
        rintro _ ⟨P, hP, d, hd, rfl⟩
        exact WithBot.coe_le_coe.mpr (hasDimNear_cone_of_minimalPrime hY hP hd).le_ambient⟩
      have hS_alg : ∃ k : ℕ, projAlgDimWithBot Y = (k : WithBot ℕ) := by
        have h_ne_bot : projAlgDimWithBot Y ≠ ⊥ := by
          intro hbot
          obtain ⟨a, ha⟩ := hA_ne
          have hle := le_csSup hA_bdd ha
          change a ≤ projAlgDimWithBot Y at hle
          rw [hbot] at hle
          rcases ha with ⟨_, _, d, _, _, rfl⟩
          exact absurd hle (by simp)
        rcases WithBot.ne_bot_iff_exists.mp h_ne_bot with ⟨m, hm⟩
        exact ⟨m, hm.symm⟩
      have hB_nat : ∃ m : ℕ, 1 ≤ m ∧ sSup B_set = (m : WithBot ℕ) := by
        have hB_ge1 : ((1 : ℕ) : WithBot ℕ) ≤ sSup B_set := by
          obtain ⟨P, hP⟩ := hS_ne
          have : P.IsPrime := hP.1.1
          obtain ⟨d, hd, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P)
          have hd1 := one_le_dim_of_minimalPrime_nonempty hY hY_ne hP hd
          exact le_trans (WithBot.coe_le_coe.mpr hd1) (le_csSup hB_bdd ⟨P, hP, d, hd, rfl⟩)
        have hne_bot : sSup B_set ≠ ⊥ := ne_bot_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 1) hB_ge1)
        rcases WithBot.ne_bot_iff_exists.mp hne_bot with ⟨m, hm⟩
        rw [← hm] at hB_ge1
        exact ⟨m, WithBot.coe_le_coe.mp hB_ge1, hm.symm⟩
      obtain ⟨k, hk⟩ := hS_alg
      obtain ⟨m, hm1, hm⟩ := hB_nat
      have hk_le : k ≤ m - 1 := by
        have hle : (k : WithBot ℕ) ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
          rw [← hk]
          refine csSup_le' ?_
          rintro _ ⟨P, hP, d, _, hd, rfl⟩
          have hleB : (d : WithBot ℕ) ≤ sSup B_set := le_csSup hB_bdd ⟨P, hP, d, hd, rfl⟩
          rw [hm] at hleB
          have hdm : d ≤ m := by exact_mod_cast hleB
          exact_mod_cast (by omega : d - 1 ≤ m - 1)
        exact_mod_cast hle
      have hm_le : m ≤ k + 1 := by
        have hle : (m : WithBot ℕ) ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
          rw [← hm]
          refine csSup_le' ?_
          rintro _ ⟨P, hP, d, hd, rfl⟩
          have hd1 := one_le_dim_of_minimalPrime_nonempty hY hY_ne hP hd
          have hleA : ((d - 1 : ℕ) : WithBot ℕ) ≤ projAlgDimWithBot Y :=
            le_csSup hA_bdd ⟨P, hP, d, hd1, hd, rfl⟩
          rw [hk] at hleA
          have hdk : d - 1 ≤ k := by exact_mod_cast hleA
          exact_mod_cast (by omega : d ≤ k + 1)
        exact_mod_cast hle
      have hm_eq : m = k + 1 := by omega
      exact ⟨k, hk, by rw [hcone_dim, hm, hm_eq]⟩
    obtain ⟨k, hk_alg, hk_cone⟩ := hcone_pos_k
    have hbridge := dimWithBot_insert_zero_affineCone hY_ne
    rw [hk_cone] at hbridge
    have hproj_ne_bot : projDimWithBot Y ≠ ⊥ := by
      intro hbot
      rw [hbot] at hbridge
      exact absurd hbridge (by simp)
    rcases WithBot.ne_bot_iff_exists.mp hproj_ne_bot with ⟨m, hm⟩
    rw [← hm] at hbridge ⊢
    have hbridge' : ((m + 1 : ℕ) : WithBot ℕ) = ((k + 1 : ℕ) : WithBot ℕ) := by
      have h1 : (m : WithBot ℕ) + 1 = ((m + 1 : ℕ) : WithBot ℕ) := by push_cast; rfl
      exact h1.symm.trans hbridge.symm
    have hsum : m + 1 = k + 1 := by exact_mod_cast hbridge'
    have hmk : m = k := by omega
    rw [hmk, hk_alg]
    rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hY_ne
    subst hY_ne
    rw [projDimWithBot_empty]
    have hA_empty : {k : WithBot ℕ | ∃ P ∈ (coneVanishingIdeal (∅ : Set (ProjCn n))).minimalPrimes,
        ∃ d : ℕ, 1 ≤ d ∧ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧
          k = ((d - 1 : ℕ) : WithBot ℕ)} = ∅ := by
      ext k
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      rintro ⟨P, hP, d, hd1, hd, rfl⟩
      have hdim_near := hasDimNear_cone_of_minimalPrime (isProjectiveAlgebraicSet_empty n) hP hd
      rw [SetGerm.hasDimNear_ofSet] at hdim_near
      obtain ⟨p, _, hman⟩ := hdim_near Set.univ isOpen_univ (Set.mem_univ 0)
      have hcone_emp : insert (0 : Cn n) (affineCone (∅ : Set (ProjCn n))) = {(0 : Cn n)} := by
        ext z; simp [affineCone]
      rw [hcone_emp] at hman
      have hd0 := eq_zero_of_isComplexManifoldAt_singleton_zero hman
      omega
    unfold projAlgDimWithBot
    rw [hA_empty, csSup_empty]

/-! ### 4. Pure dimension characterization and Jacobian singular locus -/

private lemma cone_germ_isAnalytic_and_irredComponents {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).IsAnalyticGerm ∧
      (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).irredComponents =
        (fun Q : Ideal (MvPolynomial (Fin n) ℂ) =>
          (SetGerm.ofSet (mvZeroLocusCn Q) : SetGerm0 n)) '' (coneVanishingIdeal Y).minimalPrimes := by
  classical
  let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
  have hfin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  let S_germ : Finset (SetGerm0 n) :=
    hfin.toFinset.image fun Q => (SetGerm.ofSet (mvZeroLocusCn Q) : SetGerm0 n)
  have hSirr : ∀ W ∈ S_germ, W.IsIrreducibleAnalyticGerm := by
    intro W hW
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hW
    have hQ' := hfin.mem_toFinset.mp hQ
    have : Q.IsPrime := hQ'.1.1
    have hQhom : IsHomogIdeal Q := (isHomogIdeal_coneVanishingIdeal hY).2 Q hQ'
    obtain ⟨dQ, hdQ, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ Q)
    exact (prime_locus_isIrreducibleAnalyticGerm_dim Q hQhom hdQ).1
  have hV_sup : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n) = S_germ.sup id := by
    have hX_eq := cone_eq_biUnion_minimalPrimes hY
    rw [hX_eq, Finset.sup_image]
    have hbi : ⋃ Q ∈ S, mvZeroLocusCn Q = ⋃ Q ∈ hfin.toFinset, mvZeroLocusCn Q := by
      ext z; simp [S]
    rw [hbi]
    clear hbi hX_eq
    induction hfin.toFinset using Finset.induction_on with
    | empty => simp
    | @insert Q F hQF ih =>
      rw [Finset.sup_insert, Finset.set_biUnion_insert, SetGerm.ofSet_union]
      exact congrArg (fun V' => SetGerm.ofSet (mvZeroLocusCn Q) ⊔ V') ih
  have hirred : ∀ W₁ ∈ S_germ, ∀ W₂ ∈ S_germ, W₁ ≤ W₂ → W₁ = W₂ := by
    intro W₁ hW₁ W₂ hW₂ hle
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hW₁
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hW₂
    have hQ₁' := hfin.mem_toFinset.mp hQ₁
    have hQ₂' := hfin.mem_toFinset.mp hQ₂
    have : Q₁.IsPrime := hQ₁'.1.1
    have : Q₂.IsPrime := hQ₂'.1.1
    have hQhom₁ := (isHomogIdeal_coneVanishingIdeal hY).2 Q₁ hQ₁'
    have hQhom₂ := (isHomogIdeal_coneVanishingIdeal hY).2 Q₂ hQ₂'
    have hsub := mvZeroLocusCn_cone_sub_of_germ_le hQhom₁ hQhom₂ hle
    have hQ₂₁ : Q₂ ≤ Q₁ := by
      rw [← affineVanishingIdeal_mvZeroLocusCn_prime Q₁, ← affineVanishingIdeal_mvZeroLocusCn_prime Q₂]
      intro f hf x hx
      exact hf x (hsub hx)
    have heqQ : Q₁ = Q₂ := (le_antisymm hQ₂₁ (hQ₁'.2 hQ₂'.1 hQ₂₁)).symm
    rw [heqQ]
  have hana : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).IsAnalyticGerm := by
    rw [hV_sup]
    exact AnalyticGerms.isAnalyticGerm_finset_sup S_germ id fun W hW => (hSirr W hW).1
  have hirr_eq : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).irredComponents =
      (S_germ : Set (SetGerm0 n)) :=
    AnalyticGerms.irredComponents_eq_of_irredundant_sup S_germ hSirr hV_sup hirred
  have hset_eq : (S_germ : Set (SetGerm0 n)) =
      (fun Q : Ideal (MvPolynomial (Fin n) ℂ) =>
        (SetGerm.ofSet (mvZeroLocusCn Q) : SetGerm0 n)) '' S := by
    ext W
    simp [S_germ, S]
  exact ⟨hana, hirr_eq.trans hset_eq⟩

theorem isPureProjAlgebraicSet_iff_minimalPrimes_dim {n q : ℕ} {Y : Set (ProjCn n)} :
    IsPureProjAlgebraicSet q Y ↔
      IsProjectiveAlgebraicSet Y ∧ Y.Nonempty ∧
        ∀ P ∈ (coneVanishingIdeal Y).minimalPrimes,
          ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = ((q + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  constructor
  · rintro ⟨hY_alg, hV_dim, hV_comp⟩
    have hY_ne : Y.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hcone_emp : insert (0 : Cn n) (affineCone (∅ : Set (ProjCn n))) = {(0 : Cn n)} := by
        ext z; simp [affineCone]
      have hV_dim0 : (SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) : SetGerm0 n).dimWithBot ≤
          ((0 : ℕ) : WithBot ℕ) := by
        unfold SetGerm.dimWithBot
        refine csSup_le' ?_
        rintro _ ⟨d, hd, rfl⟩
        have hd' : (SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) : SetGerm0 n).HasDimNear d := hd
        rw [SetGerm.hasDimNear_ofSet] at hd'
        obtain ⟨p, _, hman⟩ := hd' Set.univ isOpen_univ (Set.mem_univ 0)
        have hd0 := eq_zero_of_isComplexManifoldAt_singleton_zero hman
        subst hd0
        exact le_rfl
      have hdim_eq := hV_dim.2
      rw [hcone_emp] at hdim_eq
      rw [hdim_eq] at hV_dim0
      have hnat : q + 1 ≤ 0 := by exact_mod_cast hV_dim0
      omega
    refine ⟨hY_alg, hY_ne, fun P hP => ?_⟩
    have : P.IsPrime := hP.1.1
    have hPhom : IsHomogIdeal P := (isHomogIdeal_coneVanishingIdeal hY_alg).2 P hP
    obtain ⟨d, hd, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P)
    obtain ⟨_, hP_dim⟩ := prime_locus_isIrreducibleAnalyticGerm_dim P hPhom hd
    obtain ⟨_, hirr_comps⟩ := cone_germ_isAnalytic_and_irredComponents hY_alg
    have hP_comp : (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n) ∈
        (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).irredComponents := by
      rw [hirr_comps]
      exact ⟨P, hP, rfl⟩
    have hWdim := hV_comp _ hP_comp
    rw [hP_dim] at hWdim
    have hdq : d = q + 1 := by exact_mod_cast hWdim
    rwa [hdq] at hd
  · rintro ⟨hY_alg, hY_ne, hP_dim⟩
    let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
    obtain ⟨hV_ana, hirr_comps⟩ := cone_germ_isAnalytic_and_irredComponents hY_alg
    have hS_ne : S.Nonempty := minimalPrimes_nonempty_of_projNonempty hY_alg hY_ne
    have halg_q : projAlgDimWithBot Y = (q : WithBot ℕ) := by
      have hset : {k : WithBot ℕ | ∃ P ∈ S, ∃ d : ℕ, 1 ≤ d ∧
          ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧
            k = ((d - 1 : ℕ) : WithBot ℕ)} = {(q : WithBot ℕ)} := by
        ext k
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨P, hP, d, _, hd, rfl⟩
          have hd_eq : d = q + 1 := Nat.cast_injective (WithBot.coe_injective (hd.symm.trans (hP_dim P hP)))
          subst hd_eq
          rfl
        · rintro rfl
          obtain ⟨P, hP⟩ := hS_ne
          exact ⟨P, hP, q + 1, Nat.succ_pos q, hP_dim P hP, rfl⟩
      unfold projAlgDimWithBot
      rw [hset, csSup_singleton]
    have hV_dim : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot =
        ((q + 1 : ℕ) : WithBot ℕ) := by
      rw [dimWithBot_insert_zero_affineCone hY_ne, projDimWithBot_eq_algebraic_dim hY_alg, halg_q]
      rfl
    refine ⟨hY_alg, ⟨hV_ana, hV_dim⟩, fun W hW => ?_⟩
    rw [hirr_comps] at hW
    obtain ⟨Q, hQ, rfl⟩ := hW
    have : Q.IsPrime := hQ.1.1
    have hQhom : IsHomogIdeal Q := (isHomogIdeal_coneVanishingIdeal hY_alg).2 Q hQ
    exact (prime_locus_isIrreducibleAnalyticGerm_dim Q hQhom (hP_dim Q hQ)).2

private lemma fderiv_mvPolynomial_e {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z : Cn n) (j : Fin n) :
    fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z (Cn.e j) =
      MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (MvPolynomial.C a)) = fun _ => a := by
      funext w; simp
    rw [hc, fderiv_const_apply, MvPolynomial.pderiv_C]
    simp
  | add p q hp hq =>
    have ha : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (p + q)) =
        fun w => MvPolynomial.eval (fun i => w i) p + MvPolynomial.eval (fun i => w i) q := by
      funext w; simp
    have hdp : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z :=
      (differentiable_mvPolynomial_cn p).differentiableAt
    have hdq : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) q) z :=
      (differentiable_mvPolynomial_cn q).differentiableAt
    rw [ha, fderiv_fun_add hdp hdq]
    simp [hp, hq]
  | mul_X q k hq =>
    have hm : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (q * MvPolynomial.X k)) =
        fun w => MvPolynomial.eval (fun i => w i) q * w k := by
      funext w; simp
    have hdq : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) q) z :=
      (differentiable_mvPolynomial_cn q).differentiableAt
    have hdk : DifferentiableAt ℂ (fun w : Cn n => w k) z :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt
    have hfk : fderiv ℂ (fun w : Cn n => w k) z = (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).fderiv
    rw [hm, fderiv_fun_mul hdq hdk]
    simp only [add_apply, smul_apply, hq, hfk, MvPolynomial.pderiv_mul, smul_eq_mul, map_add,
      map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [show (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) (Cn.e j) = (Cn.e j) k from rfl, Cn.e_apply]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj]; ring

private lemma fderiv_mvPolynomial_apply {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z v : Cn n) :
    fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z v =
      ∑ j : Fin n, MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv j p) * v j := by
  have hv : v = ∑ j : Fin n, v j • (Cn.e j : Cn n) := Cn.eq_sum_smul_e v
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, fderiv_mvPolynomial_e, smul_eq_mul, mul_comm]

private lemma fderiv_mvPolynomial_mk_apply {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (z v : Cn n) (a : Fin s) :
    (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s => MvPolynomial.eval (fun j => w j) (f b)) z v) a =
      fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) z v := by
  let F : Cn n → Cn s := fun w => Cn.mk fun b : Fin s => MvPolynomial.eval (fun j => w j) (f b)
  have hF_diff : DifferentiableAt ℂ F z :=
    differentiableAt_cn_mk fun b => (differentiable_mvPolynomial_cn (f b)).differentiableAt
  have hcomp : HasFDerivAt (fun w : Cn n => (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ) (F w))
      ((EuclideanSpace.proj a : Cn s →L[ℂ] ℂ).comp (fderiv ℂ F z)) z :=
    (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ).hasFDerivAt.comp z hF_diff.hasFDerivAt
  have heq : (fun w : Cn n => (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ) (F w)) =
      fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a) := rfl
  rw [heq] at hcomp
  exact (congrArg (fun L : Cn n →L[ℂ] ℂ => L v) hcomp.fderiv).symm

private lemma fderiv_mvPolynomial_mul_zero_mem {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    {s : ℕ} {f : Fin s → MvPolynomial (Fin n) ℂ} (hspan : P = Ideal.span (Set.range f))
    {z : Cn n} (hz : z ∈ mvZeroLocusCn P) {g : MvPolynomial (Fin n) ℂ} (hg : g ∈ P)
    {v : Cn n}
    (hv : ∀ a : Fin s, fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) z v = 0) :
    fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) g) z v = 0 := by
  have hg' : g ∈ Ideal.span (Set.range f) := hspan ▸ hg
  refine Submodule.span_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun c x hx_mem hx => ?_) hg'
  · rcases hx with ⟨a, rfl⟩
    exact hv a
  · have hz0 : (fun w : Cn n => MvPolynomial.eval (fun j => w j) (0 : MvPolynomial (Fin n) ℂ)) =
        fun _ => 0 := by funext w; simp
    rw [hz0, fderiv_const_apply]
    rfl
  · have hadd : (fun w : Cn n => MvPolynomial.eval (fun j => w j) (x + y)) =
        fun w => MvPolynomial.eval (fun j => w j) x + MvPolynomial.eval (fun j => w j) y := by
      funext w; simp
    have hdx := (differentiable_mvPolynomial_cn x).differentiableAt (x := z)
    have hdy := (differentiable_mvPolynomial_cn y).differentiableAt (x := z)
    rw [hadd, fderiv_fun_add hdx hdy]
    simp [hx, hy]
  · have hsm : (fun w : Cn n => MvPolynomial.eval (fun j => w j) (c • x)) =
        fun w => MvPolynomial.eval (fun j => w j) c * MvPolynomial.eval (fun j => w j) x := by
      funext w; simp [smul_eq_mul]
    have hdc := (differentiable_mvPolynomial_cn c).differentiableAt (x := z)
    have hdx := (differentiable_mvPolynomial_cn x).differentiableAt (x := z)
    have hxP : x ∈ P := by
      change x ∈ Ideal.span (Set.range f) at hx_mem
      rwa [← hspan] at hx_mem
    have hxz : MvPolynomial.eval (fun j => z j) x = 0 := hz x hxP
    rw [hsm, fderiv_fun_mul hdc hdx]
    simp [hxz, hx]

private lemma isHomogIdeal_exists_homog_ge_one_span {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℂ)) [hPp : P.IsPrime] (hP : IsHomogIdeal P) :
    ∃ (s : ℕ) (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
      (∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a) ∧
      P = Ideal.span (Set.range f) := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian P
  let F_pairs : Finset (ℕ × MvPolynomial (Fin n) ℂ) :=
    G.biUnion fun g => (Finset.Icc 1 g.totalDegree).image fun k =>
      (k, MvPolynomial.homogeneousComponent k g)
  let e := F_pairs.equivFin
  let f : Fin F_pairs.card → MvPolynomial (Fin n) ℂ := fun a => (e.symm a).1.2
  let d : Fin F_pairs.card → ℕ := fun a => (e.symm a).1.1
  have hhom : ∀ a, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a := fun a => by
    have hmem := (e.symm a).2
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨g, _, hgk⟩ := hmem
    rw [Finset.mem_image] at hgk
    obtain ⟨k, hk, heq⟩ := hgk
    have h1 : k = d a := congrArg Prod.fst heq
    have h2 : MvPolynomial.homogeneousComponent k g = f a := congrArg Prod.snd heq
    rw [← h1, ← h2]
    exact ⟨MvPolynomial.homogeneousComponent_isHomogeneous k g, (Finset.mem_Icc.mp hk).1⟩
  have hf_mem : ∀ a, f a ∈ P := fun a => by
    have hmem := (e.symm a).2
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨g, hgG, hgk⟩ := hmem
    rw [Finset.mem_image] at hgk
    obtain ⟨k, _, heq⟩ := hgk
    have hgP : g ∈ P := by rw [← hG]; exact Submodule.subset_span hgG
    have h2 : MvPolynomial.homogeneousComponent k g = f a := congrArg Prod.snd heq
    rw [← h2]
    exact hP g hgP k
  refine ⟨F_pairs.card, f, d, hhom, le_antisymm ?_ ?_⟩
  · rw [← hG, Ideal.span_le]
    intro g hgG
    have hgP : g ∈ P := by rw [← hG]; exact Submodule.subset_span hgG
    have hcomp0 : MvPolynomial.homogeneousComponent 0 g = 0 := by
      have hm := hP g hgP 0
      rw [MvPolynomial.homogeneousComponent_zero] at hm
      have hc0 : g.coeff 0 = 0 := by
        by_contra hc
        have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ P := by
          have := P.mul_mem_right (MvPolynomial.C (g.coeff 0)⁻¹) hm
          rwa [← MvPolynomial.C_mul, mul_inv_cancel₀ hc, map_one] at this
        exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      rw [MvPolynomial.homogeneousComponent_zero, hc0, map_zero]
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Ideal.sum_mem _ fun k hk => ?_
    by_cases hk0 : k = 0
    · subst hk0
      rw [hcomp0]
      exact Ideal.zero_mem _
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ g.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpair : (k, MvPolynomial.homogeneousComponent k g) ∈ F_pairs :=
        Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩⟩
      refine Ideal.subset_span ⟨e ⟨_, hpair⟩, ?_⟩
      change (e.symm (e ⟨_, hpair⟩)).1.2 = MvPolynomial.homogeneousComponent k g
      rw [e.symm_apply_apply]
  · rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    exact hf_mem a

private noncomputable def jacobianMinor {n s c : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (α : Fin c → Fin s) (β : Fin c → Fin n) : MvPolynomial (Fin n) ℂ :=
  Matrix.det (Matrix.of fun r k : Fin c => MvPolynomial.pderiv (β k) (f (α r)))

private noncomputable def jacobianEvalMatrix {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (z : Cn n) : Matrix (Fin s) (Fin n) ℂ :=
  Matrix.of fun (a : Fin s) (j : Fin n) =>
    MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv j (f a))

private lemma eval_jacobianMinor {n s c : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (α : Fin c → Fin s) (β : Fin c → Fin n) (z : Cn n) :
    MvPolynomial.eval (fun j => z j) (jacobianMinor f α β) =
      ((jacobianEvalMatrix f z).submatrix α β).det := by
  unfold jacobianMinor jacobianEvalMatrix
  rw [RingHom.map_det (MvPolynomial.eval (fun j => z j))]
  rfl

private lemma isHomogeneous_jacobianMinor {n s c : ℕ} {f : Fin s → MvPolynomial (Fin n) ℂ}
    {d : Fin s → ℕ} (hhom : ∀ a, (f a).IsHomogeneous (d a))
    (α : Fin c → Fin s) (β : Fin c → Fin n) :
    (jacobianMinor f α β).IsHomogeneous (∑ r : Fin c, (d (α r) - 1)) := by
  classical
  unfold jacobianMinor
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hz : (Equiv.Perm.sign σ •
      ∏ i : Fin c, (Matrix.of fun r k => MvPolynomial.pderiv (β k) (f (α r))) (σ i) i) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin c, MvPolynomial.pderiv (β i) (f (α (σ i))) := by
    rw [Units.smul_def, zsmul_eq_mul]
    simp [Matrix.of_apply]
  rw [hz]
  have hterm := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin c => MvPolynomial.pderiv (β i) (f (α (σ i))))
    (fun i : Fin c => d (α (σ i)) - 1) fun i _ => (hhom (α (σ i))).pderiv
  have hdeg : (∑ i : Fin c, (d (α (σ i)) - 1)) = ∑ r : Fin c, (d (α r) - 1) :=
    Equiv.sum_comp σ fun r => d (α r) - 1
  rw [hdeg] at hterm
  exact MvPolynomial.IsHomogeneous.C_mul hterm _

private lemma finrank_ker_fderiv_eq_toLin {n s : ℕ}
    (f : Fin s → MvPolynomial (Fin n) ℂ) (z : Cn n) :
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (jacobianEvalMatrix f z))) := by
  let L := (fderiv ℂ (fun w : Cn n =>
    Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap
  let eₙ : Cn n ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  have hker_eq : Submodule.map eₙ.toLinearMap (LinearMap.ker L) =
      LinearMap.ker (Matrix.toLin' (jacobianEvalMatrix f z)) := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hvL, rfl⟩
      ext a
      have ha := congrArg (fun w : Cn s => w a) hvL
      change (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s =>
        MvPolynomial.eval (fun j => w j) (f b)) z v) a = 0 at ha
      rw [fderiv_mvPolynomial_mk_apply, fderiv_mvPolynomial_apply] at ha
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, jacobianEvalMatrix, eₙ] using ha
    · intro hu
      refine ⟨eₙ.symm u, ?_, eₙ.apply_symm_apply u⟩
      apply Cn.ext
      intro a
      change (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s =>
        MvPolynomial.eval (fun j => w j) (f b)) z (eₙ.symm u)) a = 0
      rw [fderiv_mvPolynomial_mk_apply, fderiv_mvPolynomial_apply]
      have ha := congrFun hu a
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, jacobianEvalMatrix, eₙ] using ha
  rw [← hker_eq, LinearEquiv.finrank_map_eq]

private lemma jacobian_det_ne_zero_of_finrank_ker_le {n s q c : ℕ}
    (M : Matrix (Fin s) (Fin n) ℂ) (hcq : c + (q + 1) = n)
    (hker : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) ≤ q + 1) :
    ∃ (α : Fin c → Fin s) (β : Fin c → Fin n), (M.submatrix α β).det ≠ 0 := by
  classical
  have hdim_range : c ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    rw [Module.finrank_pi ℂ, Fintype.card_fin] at hrn
    omega
  let cols : Fin n → (Fin s → ℂ) := fun j a => M a j
  have hrange_eq : LinearMap.range (Matrix.toLin' M) = Submodule.span ℂ (Set.range cols) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : (Matrix.toLin' M) v = ∑ j : Fin n, v j • cols j := by
        ext a
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext a
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols]
      rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
  obtain ⟨κ₁, a₁, ha₁_inj, ha₁_span, ha₁_li⟩ := exists_linearIndependent' ℂ cols
  have : Finite κ₁ := Finite.of_injective a₁ ha₁_inj
  let : Fintype κ₁ := Fintype.ofFinite κ₁
  have hcard₁ : c ≤ Fintype.card κ₁ := by
    rw [← finrank_span_eq_card ha₁_li, ha₁_span, ← hrange_eq]
    exact hdim_range
  let β : Fin c → Fin n := fun k => a₁ ((Fintype.equivFin κ₁).symm (Fin.castLE hcard₁ k))
  have hβ_li : LinearIndependent ℂ (fun k : Fin c => cols (β k)) := by
    have hinj : Function.Injective (fun k : Fin c => (Fintype.equivFin κ₁).symm (Fin.castLE hcard₁ k)) :=
      (Fintype.equivFin κ₁).symm.injective.comp (Fin.castLE_injective hcard₁)
    exact ha₁_li.comp _ hinj
  let M₁ : Matrix (Fin s) (Fin c) ℂ := M.submatrix id β
  have hM₁_inj : Function.Injective (Matrix.toLin' M₁) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    ext k
    have hsum0 : ∑ i : Fin c, u i • cols (β i) = 0 := by
      ext a
      have ha := congrFun hu a
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, cols, mul_comm] using ha
    exact Fintype.linearIndependent_iff.mp hβ_li u hsum0 k
  have hM₁_rank : M₁.rank = c := by
    rw [Matrix.rank_eq_finrank_range_toLin M₁ (Pi.basisFun ℂ (Fin s)) (Pi.basisFun ℂ (Fin c)),
      Matrix.toLin_eq_toLin', LinearMap.finrank_range_of_inj hM₁_inj, Module.finrank_pi ℂ,
      Fintype.card_fin]
  have hM₁T_rank : M₁.transpose.rank = c := by
    rw [Matrix.rank_transpose, hM₁_rank]
  let rows : Fin s → (Fin c → ℂ) := fun a k => M a (β k)
  have hrange_T : LinearMap.range (Matrix.toLin' M₁.transpose) = Submodule.span ℂ (Set.range rows) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : (Matrix.toLin' M₁.transpose) v = ∑ a : Fin s, v a • rows a := by
        ext k
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, rows, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single a 1, ?_⟩
      ext k
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, rows]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp
  have hdim_T : c ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range rows)) := by
    rw [← hrange_T, ← Matrix.toLin_eq_toLin',
      ← Matrix.rank_eq_finrank_range_toLin M₁.transpose (Pi.basisFun ℂ (Fin c)) (Pi.basisFun ℂ (Fin s)),
      hM₁T_rank]
  obtain ⟨κ₂, a₂, ha₂_inj, ha₂_span, ha₂_li⟩ := exists_linearIndependent' ℂ rows
  have : Finite κ₂ := Finite.of_injective a₂ ha₂_inj
  let : Fintype κ₂ := Fintype.ofFinite κ₂
  have hcard₂ : c ≤ Fintype.card κ₂ := by
    rw [← finrank_span_eq_card ha₂_li, ha₂_span]
    exact hdim_T
  let α : Fin c → Fin s := fun r => a₂ ((Fintype.equivFin κ₂).symm (Fin.castLE hcard₂ r))
  have hα_li : LinearIndependent ℂ (fun r : Fin c => rows (α r)) := by
    have hinj : Function.Injective (fun r : Fin c => (Fintype.equivFin κ₂).symm (Fin.castLE hcard₂ r)) :=
      (Fintype.equivFin κ₂).symm.injective.comp (Fin.castLE_injective hcard₂)
    exact ha₂_li.comp _ hinj
  refine ⟨α, β, fun hdet0 => ?_⟩
  obtain ⟨u, hu_ne, hu_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  have hsum0 : ∑ r : Fin c, u r • rows (α r) = 0 := by
    ext k
    have hk := congrFun hu_vec k
    simpa [Matrix.vecMul, dotProduct, rows, Matrix.submatrix_apply] using hk
  exact hu_ne (funext fun r => Fintype.linearIndependent_iff.mp hα_li u hsum0 r)

private lemma surjective_submatrix_fderiv_of_det_ne_zero {n s c : ℕ}
    {f : Fin s → MvPolynomial (Fin n) ℂ} {z : Cn n}
    {α : Fin c → Fin s} {β : Fin c → Fin n}
    (hdet : ((jacobianEvalMatrix f z).submatrix α β).det ≠ 0) :
    Function.Surjective (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => w j) (f (α r))) z) := by
  let N : Matrix (Fin c) (Fin c) ℂ := (jacobianEvalMatrix f z).submatrix α β
  intro y
  let u : Fin c → ℂ := N⁻¹.mulVec fun r => y r
  let v : Cn n := ∑ k : Fin c, u k • (Cn.e (β k) : Cn n)
  refine ⟨v, Cn.ext fun r => ?_⟩
  rw [fderiv_mvPolynomial_mk_apply]
  have hlin : fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f (α r))) z v =
      ∑ k : Fin c, u k * N r k := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, fderiv_mvPolynomial_e, smul_eq_mul]
    rfl
  rw [hlin]
  have hm : (N.mulVec u) r = y r := by
    have hmul : N.mulVec (N⁻¹.mulVec fun r => y r) = fun r => y r := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    exact congrFun hmul r
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hm

private lemma finrank_ker_eq_of_surjective_submatrix {n s q c : ℕ}
    {f : Fin s → MvPolynomial (Fin n) ℂ} {z : Cn n} (idx : Fin c → Fin s)
    (hcq : c + (q + 1) = n)
    (hsurj : Function.Surjective (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => w j) (f (idx r))) z)) :
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => w j) (f (idx r))) z).toLinearMap) = q + 1 := by
  let L := (fderiv ℂ (fun w : Cn n =>
    Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => w j) (f (idx r))) z).toLinearMap
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
  change Module.finrank ℂ (LinearMap.ker L) = q + 1
  omega

private lemma finrank_ker_jacobian_le_of_good {n q : ℕ}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime]
    (D : PrimeParamData n P) (hd_eq : D.d = q + 1)
    {s : ℕ} {f : Fin s → MvPolynomial (Fin n) ℂ} (hspan : P = Ideal.span (Set.range f))
    {p : Cn n} (hp : p ∈ mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D) :
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) p).toLinearMap) ≤ q + 1 := by
  let L := (fderiv ℂ (fun w : Cn n =>
    Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) p).toLinearMap
  let K := LinearMap.ker L
  let Dπ_sub : K →ₗ[ℂ] Cn D.d := D.π.toLinearMap.comp K.subtype
  have hinj : Function.Injective Dπ_sub := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hvK⟩ hvπ
    have hv0 : v = 0 := by
      have hv_all : ∀ g ∈ P, fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) g) p v = 0 :=
        fun g hg => fderiv_mvPolynomial_mul_zero_mem hspan hp.1 hg fun a => by
          have ha := congrArg (fun u : Cn s => u a) hvK
          simpa [L, fderiv_mvPolynomial_mk_apply] using ha
      have hv_pi : D.π v = 0 := hvπ
      have hconst_pi : ∀ t : ℂ, D.π (p + t • v) = D.π p := fun t => by
        rw [map_add, map_smul, hv_pi, smul_zero, add_zero]
      let line : ℂ → Cn n := fun t => p + t • v
      have hline0 : line 0 = p := by simp [line]
      have hline_at : HasDerivAt line v 0 := by
        have h1 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 :=
          (hasDerivAt_id (0 : ℂ)).smul_const v
        have h2 : HasDerivAt (fun t : ℂ => p + t • v) ((1 : ℂ) • v) 0 := h1.const_add p
        simpa [line, one_smul] using h2
      have hc₀_val : HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun j => (line t) j) D.α_poly)
          (fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) D.α_poly) p v) 0 := by
        have hd := (differentiable_mvPolynomial_cn D.α_poly).differentiableAt (x := p)
        rw [← hline0] at hd
        have hc := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline_at
        rwa [hline0] at hc
      let Ft₀ : ℂ[X] := D.F.map (MvPolynomial.eval fun i => (D.π p) i)
      let τ₀ : ℂ := MvPolynomial.eval (fun j => p j) D.α_poly
      have hτ₀_eq : MvPolynomial.eval (fun j => (line 0) j) D.α_poly = τ₀ := by simp [hline0, τ₀]
      have hF_deriv0 : fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j)
          (D.F.eval₂ (MvPolynomial.aeval D.L : MvPolynomial (Fin D.d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom D.α_poly)) p v = 0 :=
        hv_all _ D.F_eval_mem
      have hc₀ : fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) D.α_poly) p v = 0 := by
        have hev_line : (fun t : ℂ => MvPolynomial.eval (fun j => (line t) j)
            (D.F.eval₂ (MvPolynomial.aeval D.L : MvPolynomial (Fin D.d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom D.α_poly)) =
            fun t => Ft₀.eval (MvPolynomial.eval (fun j => (line t) j) D.α_poly) := by
          funext t
          rw [eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) D.F D.α_poly (line t), hconst_pi t]
        have hd_eval := (differentiable_mvPolynomial_cn
          (D.F.eval₂ (MvPolynomial.aeval D.L : MvPolynomial (Fin D.d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom D.α_poly)).differentiableAt (x := p)
        rw [← hline0] at hd_eval
        have hLHS : HasDerivAt (fun t : ℂ => Ft₀.eval (MvPolynomial.eval (fun j => (line t) j) D.α_poly)) 0 0 := by
          have hc := hd_eval.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline_at
          rw [hline0, hF_deriv0] at hc
          exact hev_line ▸ hc
        have hRHS : HasDerivAt (fun t : ℂ => Ft₀.eval (MvPolynomial.eval (fun j => (line t) j) D.α_poly))
            (Ft₀.derivative.eval τ₀ *
              fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) D.α_poly) p v) 0 := by
          have hf := Ft₀.hasDerivAt (MvPolynomial.eval (fun j => (line 0) j) D.α_poly)
          have hcomp := hf.comp (0 : ℂ) hc₀_val
          rwa [hτ₀_eq] at hcomp
        have hmul0 := hRHS.unique hLHS
        rcases mul_eq_zero.mp hmul0 with hderiv0 | hc0
        · exact absurd hderiv0 (primeParam_derivative_ne_zero D hp.2 (primeLiftFn_forward D hp.1 hp.2).1)
        · exact hc0
      apply Cn.ext
      intro j
      let G_j : MvPolynomial (Fin n) ℂ :=
        (MvPolynomial.aeval D.L) D.q * MvPolynomial.X j -
          (D.H j).eval₂ (MvPolynomial.aeval D.L : MvPolynomial (Fin D.d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom D.α_poly
      have hGj_deriv0 : fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) G_j) p v = 0 :=
        hv_all G_j (D.H_eval_mem j)
      let qt₀ : ℂ := MvPolynomial.eval (fun i => (D.π p) i) D.q
      let Hj_t₀ : ℂ[X] := (D.H j).map (MvPolynomial.eval fun i => (D.π p) i)
      have hev_Gj : (fun t : ℂ => MvPolynomial.eval (fun i => (line t) i) G_j) =
          fun t => qt₀ * (p j + t * v j) -
            Hj_t₀.eval (MvPolynomial.eval (fun i => (line t) i) D.α_poly) := by
        funext t
        change MvPolynomial.eval (fun i => (line t) i)
          ((MvPolynomial.aeval D.L) D.q * MvPolynomial.X j -
            (D.H j).eval₂ (MvPolynomial.aeval D.L : MvPolynomial (Fin D.d) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom D.α_poly) = _
        rw [map_sub, map_mul, eval_aeval_L D.L D.π (fun i => (D.hL i).2) D.q (line t),
          eval_poly_aeval_L D.L D.π (fun i => (D.hL i).2) (D.H j) D.α_poly (line t),
          hconst_pi t]
        simp [line, MvPolynomial.eval_X, qt₀, Hj_t₀]
      have hd_Gj := (differentiable_mvPolynomial_cn G_j).differentiableAt (x := p)
      rw [← hline0] at hd_Gj
      have hLHS : HasDerivAt (fun t : ℂ => qt₀ * (p j + t * v j) -
          Hj_t₀.eval (MvPolynomial.eval (fun i => (line t) i) D.α_poly)) 0 0 := by
        have hc := hd_Gj.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline_at
        rw [hline0, hGj_deriv0] at hc
        exact hev_Gj ▸ hc
      have hterm1 : HasDerivAt (fun t : ℂ => qt₀ * (p j + t * v j)) (qt₀ * v j) 0 := by
        have h1 : HasDerivAt (fun t : ℂ => p j + t * v j) (v j) 0 := by
          have ha := ((hasDerivAt_id (0 : ℂ)).mul_const (v j)).const_add (p j)
          simpa using ha
        simpa using h1.const_mul qt₀
      have hterm2 : HasDerivAt (fun t : ℂ => Hj_t₀.eval (MvPolynomial.eval (fun i => (line t) i) D.α_poly)) 0 0 := by
        have hf := Hj_t₀.hasDerivAt τ₀
        rw [← hτ₀_eq] at hf
        have hc := hf.comp (0 : ℂ) hc₀_val
        rwa [hc₀, mul_zero] at hc
      have hRHS := hterm1.sub hterm2
      rw [sub_zero] at hRHS
      have hmul0 := hRHS.unique hLHS
      rcases mul_eq_zero.mp hmul0 with hq0 | hvj0
      · exact absurd hq0 (primeParam_q_ne_zero_of_good D hp.2)
      · exact hvj0
    exact Subtype.ext hv0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace_fin, hd_eq] at hle
  exact hle

private lemma exists_compl_clm_of_surjective {n q c : ℕ}
    (hcq : c + (q + 1) = n) (LG : Cn n →L[ℂ] Cn c)
    (hsurj : Function.Surjective LG) :
    ∃ Lcomp : Cn n →L[ℂ] Cn (q + 1), Function.Bijective (LG.prod Lcomp) := by
  classical
  let K : Submodule ℂ (Cn n) := LinearMap.ker LG.toLinearMap
  have hK_fin : Module.finrank ℂ K = q + 1 := by
    have hrange : LinearMap.range LG.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker LG.toLinearMap
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
    change Module.finrank ℂ (LinearMap.ker LG.toLinearMap) = q + 1
    omega
  obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl K
  have hK_dim_eq : Module.finrank ℂ K = Module.finrank ℂ (Cn (q + 1)) := by
    rw [hK_fin, finrank_euclideanSpace_fin]
  let eK : K ≃ₗ[ℂ] Cn (q + 1) := LinearEquiv.ofFinrankEq K (Cn (q + 1)) hK_dim_eq
  let eKK' := K.prodEquivOfIsCompl K' hcompl
  let Lcomp_lin : Cn n →ₗ[ℂ] Cn (q + 1) :=
    (eK.toLinearMap.comp (LinearMap.fst ℂ K K')).comp eKK'.symm.toLinearMap
  let Lcomp : Cn n →L[ℂ] Cn (q + 1) := Lcomp_lin.toContinuousLinearMap
  have hLtot_inj : Function.Injective (LG.prod Lcomp) := by
    change Function.Injective (LG.prod Lcomp).toLinearMap
    rw [← LinearMap.ker_eq_bot (f := (LG.prod Lcomp).toLinearMap)]
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      have hvG : LG v = 0 := congrArg Prod.fst hv
      have hvL : Lcomp v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ K := hvG
      have h0 : eKK' (⟨v, hvK⟩, 0) = v := by
        change ((⟨v, hvK⟩ : K) : Cn n) + ((0 : K') : Cn n) = v
        simp
      have hsymm : eKK'.symm v = (⟨v, hvK⟩, 0) :=
        (congrArg eKK'.symm h0.symm).trans (eKK'.symm_apply_apply _)
      have heK0 : eK ⟨v, hvK⟩ = 0 := by
        simpa [Lcomp, Lcomp_lin, hsymm] using hvL
      exact congrArg Subtype.val (eK.map_eq_zero_iff.mp heK0)
    · rintro rfl
      simp
  have hdim : Module.finrank ℂ (Cn n) = Module.finrank ℂ (Cn c × Cn (q + 1)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hcq]
  exact ⟨Lcomp, hLtot_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := (LG.prod Lcomp).toLinearMap)).mp
      hLtot_inj⟩

private noncomputable def splitCombineCLM {n c q : ℕ} (hcq : c + (q + 1) = n) :
    (Cn c × Cn (q + 1)) ≃L[ℂ] Cn n :=
  (paramEquiv (n := c) (N := q + 1)).trans
    { toFun := fun x => Cn.mk fun i => x (Fin.cast hcq.symm i)
      invFun := fun x => Cn.mk fun j => x (Fin.cast hcq j)
      left_inv := fun x => Cn.ext fun j => by simp
      right_inv := fun x => Cn.ext fun i => by simp
      map_add' := fun x y => Cn.ext fun i => by simp
      map_smul' := fun r x => Cn.ext fun i => by simp
      continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (differentiableAt_cn_mk fun i =>
        (EuclideanSpace.proj (Fin.cast hcq.symm i) : Cn (c + (q + 1)) →L[ℂ] ℂ).differentiableAt).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (differentiableAt_cn_mk fun j =>
        (EuclideanSpace.proj (Fin.cast hcq j) : Cn n →L[ℂ] ℂ).differentiableAt).continuousAt }

private lemma local_submersion_chart {n c q : ℕ} (hcq : c + (q + 1) = n)
    {G : Cn n → Cn c} (hG_diff : Differentiable ℂ G)
    {z : Cn n} (hGz : G z = 0) (hsurj : Function.Surjective (fderiv ℂ G z)) :
    ∃ (W : Set (Cn n)) (O : Set (Cn (q + 1))) (φ : Cn (q + 1) → Cn n) (ψ : Cn n → Cn (q + 1)),
      IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ Convex ℝ O ∧ DifferentiableOn ℂ φ O ∧ DifferentiableOn ℂ ψ W ∧
      φ '' O = {w : Cn n | G w = 0} ∩ W ∧ (∀ u ∈ O, ψ (φ u) = u) ∧
      (∀ w ∈ W, G w = 0 → ψ w ∈ O ∧ φ (ψ w) = w) := by
  obtain ⟨Lcomp, hLtot_bij⟩ := exists_compl_clm_of_surjective hcq (fderiv ℂ G z) hsurj
  let combineCLM := splitCombineCLM hcq
  let Φ : Cn n → Cn n := fun w => combineCLM (G w, Lcomp (w - z))
  have hsub_at : ∀ w : Cn n, HasFDerivAt (fun x : Cn n => Lcomp (x - z)) Lcomp w := fun w => by
    have hsub : HasFDerivAt (fun x : Cn n => x - z) (ContinuousLinearMap.id ℂ (Cn n)) w :=
      ((hasFDerivAt_id w).sub (hasFDerivAt_const z w)).congr_fderiv (by ext v; simp)
    exact (Lcomp.hasFDerivAt.comp w hsub).congr_fderiv (by ext v; simp)
  have hΦ_diff : DifferentiableOn ℂ Φ Set.univ := fun w _ =>
    (combineCLM.toContinuousLinearMap.hasFDerivAt.comp w
      ((hG_diff w).hasFDerivAt.prodMk (hsub_at w))).differentiableAt.differentiableWithinAt
  have hΦ_fderiv : fderiv ℂ Φ z = combineCLM.toContinuousLinearMap.comp ((fderiv ℂ G z).prod Lcomp) :=
    (combineCLM.toContinuousLinearMap.hasFDerivAt.comp z
      ((hG_diff z).hasFDerivAt.prodMk (hsub_at z))).fderiv
  have hΦ_bij : Function.Bijective (fderiv ℂ Φ z) := by
    rw [hΦ_fderiv]
    exact combineCLM.bijective.comp hLtot_bij
  obtain ⟨V, V', Ψ, hVo, hzV, _, hV'o, hΦzV', _, _, _, hΨ_diff, _, hMapsΨ, hLeft, hRight, _⟩ :=
    holomorphic_inverse_function_of_bijective isOpen_univ (Set.mem_univ z) hΦ_diff hΦ_bij
  have hΦz0 : Φ z = 0 := by
    dsimp [Φ]
    rw [hGz, sub_self, map_zero]
    exact map_zero combineCLM
  rw [hΦz0] at hΦzV'
  have hpre0 : V' ∈ 𝓝 (combineCLM (0 : Cn c × Cn (q + 1))) := by
    rw [map_zero]
    exact hV'o.mem_nhds hΦzV'
  have hpre_V' : combineCLM ⁻¹' V' ∈ 𝓝 (0 : Cn c × Cn (q + 1)) :=
    combineCLM.continuous.continuousAt.preimage_mem_nhds hpre0
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre_V'
  let Bc : Set (Cn c) := Metric.ball (0 : Cn c) δ
  let O : Set (Cn (q + 1)) := Metric.ball (0 : Cn (q + 1)) δ
  have hprod_sub : ∀ u₁ ∈ Bc, ∀ u₂ ∈ O, combineCLM (u₁, u₂) ∈ V' := fun u₁ hu₁ u₂ hu₂ =>
    hδ_sub (by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨by simpa [Bc, Metric.mem_ball, dist_zero_right] using hu₁,
        by simpa [O, Metric.mem_ball, dist_zero_right] using hu₂⟩)
  let W : Set (Cn n) := V ∩ {w : Cn n | G w ∈ Bc ∧ Lcomp (w - z) ∈ O}
  have hWo : IsOpen W := hVo.inter ((Metric.isOpen_ball.preimage hG_diff.continuous).inter
    (Metric.isOpen_ball.preimage (Lcomp.continuous.comp (continuous_id.sub continuous_const))))
  have hzW : z ∈ W := by
    refine ⟨hzV, ?_, ?_⟩
    · rw [hGz]; exact Metric.mem_ball_self hδ_pos
    · rw [sub_self, map_zero]; exact Metric.mem_ball_self hδ_pos
  let φ : Cn (q + 1) → Cn n := fun u => Ψ (combineCLM (0, u))
  let ψ : Cn n → Cn (q + 1) := fun w => Lcomp (w - z)
  have hφ_diff : DifferentiableOn ℂ φ O := fun u hu => by
    have hmemV' : combineCLM (0, u) ∈ V' := hprod_sub 0 (Metric.mem_ball_self hδ_pos) u hu
    have hc1 : DifferentiableAt ℂ (fun x : Cn (q + 1) => combineCLM (0, x)) u :=
      (combineCLM.toContinuousLinearMap.hasFDerivAt.comp u
        ((hasFDerivAt_const (0 : Cn c) u).prodMk (hasFDerivAt_id u))).differentiableAt
    exact ((hΨ_diff.differentiableAt (hV'o.mem_nhds hmemV')).comp u hc1).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ W := fun w _ => (hsub_at w).differentiableAt.differentiableWithinAt
  have hφ_maps : ∀ u ∈ O, φ u ∈ W ∧ G (φ u) = 0 ∧ ψ (φ u) = u := fun u hu => by
    have hmemV' : combineCLM (0, u) ∈ V' := hprod_sub 0 (Metric.mem_ball_self hδ_pos) u hu
    have hφV : φ u ∈ V := hMapsΨ hmemV'
    have hΦφ : Φ (φ u) = combineCLM (0, u) := hRight _ hmemV'
    have hpair : (G (φ u), Lcomp (φ u - z)) = (0, u) := combineCLM.injective hΦφ
    have hG0 : G (φ u) = 0 := congrArg Prod.fst hpair
    have hL : Lcomp (φ u - z) = u := congrArg Prod.snd hpair
    refine ⟨⟨hφV, ?_, ?_⟩, hG0, hL⟩
    · rw [hG0]; exact Metric.mem_ball_self hδ_pos
    · rw [hL]; exact hu
  refine ⟨W, O, φ, ψ, hWo, hzW, Metric.isOpen_ball, convex_ball 0 δ, hφ_diff, hψ_diff, ?_,
    fun u hu => (hφ_maps u hu).2.2, fun w hwW hwG => ⟨hwW.2.2, ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hφ_maps u hu).2.1, (hφ_maps u hu).1⟩
    · rintro ⟨hwG, hwW⟩
      refine ⟨ψ w, hwW.2.2, ?_⟩
      have hΦw : Φ w = combineCLM (0, ψ w) := by dsimp [Φ, ψ]; rw [hwG]
      dsimp [φ]
      rw [← hΦw]
      exact hLeft w hwW.1
  · have hΦw : Φ w = combineCLM (0, ψ w) := by dsimp [Φ, ψ]; rw [hwG]
    dsimp [φ]
    rw [← hΦw]
    exact hLeft w hwW.1

private lemma chart_and_cutOut_of_surjective_fderiv {n q : ℕ}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime]
    (D : PrimeParamData n P) (_hd_eq : D.d = q + 1) (hqn : q + 1 ≤ n)
    {s : ℕ} {f : Fin s → MvPolynomial (Fin n) ℂ}
    {z : Cn n} (hz : z ∈ mvZeroLocusCn P)
    (idx : Fin (n - (q + 1)) → Fin s) (hf_mem : ∀ r, f (idx r) ∈ P)
    (hsurj : Function.Surjective (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun r : Fin (n - (q + 1)) => MvPolynomial.eval (fun j => w j) (f (idx r))) z)) :
    ∃ (W : Set (Cn n)) (O : Set (Cn (q + 1))) (φ : Cn (q + 1) → Cn n) (ψ : Cn n → Cn (q + 1)),
      IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ DifferentiableOn ℂ φ O ∧ DifferentiableOn ℂ ψ W ∧
      φ '' O = mvZeroLocusCn P ∩ W ∧ (∀ u ∈ O, ψ (φ u) = u) ∧
      {w : Cn n | ∀ r : Fin (n - (q + 1)), MvPolynomial.eval (fun j => w j) (f (idx r)) = 0} ∩ W =
        mvZeroLocusCn P ∩ W := by
  classical
  let c : ℕ := n - (q + 1)
  have hcq : c + (q + 1) = n := Nat.sub_add_cancel hqn
  let G : Cn n → Cn c := fun w => Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => w j) (f (idx r))
  have hG_diff : Differentiable ℂ G := fun w =>
    differentiableAt_cn_mk fun r => (differentiable_mvPolynomial_cn (f (idx r))).differentiableAt
  have hGz : G z = 0 := Cn.ext fun r => hz _ (hf_mem r)
  obtain ⟨W, O, φ, ψ, hWo, hzW, hOo, hOconv, hφ_diff, hψ_diff, hG_img, hleft, hright⟩ :=
    local_submersion_chart hcq hG_diff hGz hsurj
  have hG_set_eq : {w : Cn n | G w = 0} =
      {w : Cn n | ∀ r : Fin c, MvPolynomial.eval (fun j => w j) (f (idx r)) = 0} := by
    ext w
    change G w = 0 ↔ ∀ r : Fin c, MvPolynomial.eval (fun j => w j) (f (idx r)) = 0
    exact ⟨fun h0 r => by simpa [G] using congrArg (fun x : Cn c => x r) h0,
      fun hr => Cn.ext fun r => by simpa [G] using hr r⟩
  rw [hG_set_eq] at hG_img
  have hG_sub_P : {w : Cn n | ∀ r : Fin c, MvPolynomial.eval (fun j => w j) (f (idx r)) = 0} ∩ W ⊆
      mvZeroLocusCn P ∩ W := by
    obtain ⟨δ_W, hδ_W_pos, hδ_W_sub⟩ := Metric.isOpen_iff.mp hWo z hzW
    obtain ⟨p₀, hp₀_good, hp₀_dist⟩ := Metric.mem_closure_iff.mp
      (prime_locus_good_dense D hz) δ_W hδ_W_pos
    have hp₀W : p₀ ∈ W := hδ_W_sub (by simpa [Metric.mem_ball, dist_comm] using hp₀_dist)
    obtain ⟨_, W_p, O_p, φ_p, ψ_p, hW_po, hp₀W_p, hO_po, hφ_p, hψ_p, himg_p, hleft_p⟩ :=
      prime_locus_good_open_manifold D hp₀_good
    have hp₀_mem : p₀ ∈ mvZeroLocusCn P ∩ W_p := ⟨hp₀_good.1, hp₀W_p⟩
    rw [← himg_p] at hp₀_mem
    obtain ⟨v₀, hv₀O, hv₀_eq⟩ := hp₀_mem
    have hpre_W : φ_p ⁻¹' W ∈ 𝓝 v₀ :=
      (hφ_p.differentiableAt (hO_po.mem_nhds hv₀O)).continuousAt.preimage_mem_nhds
        (hWo.mem_nhds (hv₀_eq.symm ▸ hp₀W))
    obtain ⟨ρ, hρ_pos, hB_p⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hO_po.mem_nhds hv₀O) hpre_W)
    let B_p : Set (Cn D.d) := Metric.ball v₀ ρ
    let h : Cn D.d → Cn (q + 1) := fun v => ψ (φ_p v)
    have hh_diff : DifferentiableOn ℂ h B_p := fun v hv => by
      have hv_sub := hB_p hv
      exact ((hψ_diff.differentiableAt (hWo.mem_nhds hv_sub.2)).comp v
        (hφ_p.differentiableAt (hO_po.mem_nhds hv_sub.1))).differentiableWithinAt
    have hφ_h_eq : ∀ v ∈ B_p, φ (h v) = φ_p v := fun v hv => by
      have hv_sub := hB_p hv
      have hφp_loc : φ_p v ∈ mvZeroLocusCn P ∩ W_p := himg_p ▸ ⟨v, hv_sub.1, rfl⟩
      have hG0 : G (φ_p v) = 0 := Cn.ext fun r => hφp_loc.1 _ (hf_mem r)
      exact (hright (φ_p v) hv_sub.2 hG0).2
    have hp₀G0 : G p₀ = 0 := Cn.ext fun r => hp₀_good.1 _ (hf_mem r)
    have hu₀_mem : ψ p₀ ∈ O := (hright p₀ hp₀W hp₀G0).1
    have hφu₀ : φ (ψ p₀) = p₀ := (hright p₀ hp₀W hp₀G0).2
    have hhv₀ : h v₀ = ψ p₀ := by dsimp [h]; rw [hv₀_eq]
    have hbij_deriv : Function.Bijective (fderiv ℂ h v₀) := by
      have hid : (fun v : Cn D.d => ψ_p (φ (h v))) =ᶠ[𝓝 v₀] id := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
          fun v hv => ?_
        dsimp only
        rw [hφ_h_eq v hv]
        exact hleft_p v (hB_p hv).1
      have hcomp_at : HasFDerivAt (fun v => ψ_p (φ (h v)))
          ((fderiv ℂ ψ_p p₀).comp ((fderiv ℂ φ (ψ p₀)).comp (fderiv ℂ h v₀))) v₀ := by
        have hd_h := hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
        have hd_φ : DifferentiableAt ℂ φ (h v₀) :=
          hφ_diff.differentiableAt (hOo.mem_nhds (by rw [hhv₀]; exact hu₀_mem))
        have hd_ψp : DifferentiableAt ℂ ψ_p (φ (h v₀)) :=
          hψ_p.differentiableAt (hW_po.mem_nhds (by rw [hhv₀, hφu₀]; exact hp₀W_p))
        have h1 : HasFDerivAt φ (fderiv ℂ φ (ψ p₀)) (h v₀) := by
          rw [hhv₀] at hd_φ ⊢; exact hd_φ.hasFDerivAt
        have h2 : HasFDerivAt ψ_p (fderiv ℂ ψ_p p₀) (φ (h v₀)) := by
          rw [hhv₀, hφu₀] at hd_ψp ⊢; exact hd_ψp.hasFDerivAt
        exact (h2.comp (h v₀) h1).comp v₀ hd_h.hasFDerivAt
      have hfd_eq : ((fderiv ℂ ψ_p p₀).comp ((fderiv ℂ φ (ψ p₀)).comp (fderiv ℂ h v₀))) =
          ContinuousLinearMap.id ℂ (Cn D.d) := by
        rw [← hcomp_at.fderiv, hid.fderiv_eq]
        exact (hasFDerivAt_id v₀).fderiv
      have hinj_h : Function.Injective (fderiv ℂ h v₀) := by
        intro x₁ x₂ hx
        have h1 := congrArg (fun L : Cn D.d →L[ℂ] Cn D.d => L x₁) hfd_eq
        have h2 := congrArg (fun L : Cn D.d →L[ℂ] Cn D.d => L x₂) hfd_eq
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [hx] at h1
        exact h1.symm.trans h2
      have hdim_eq : Module.finrank ℂ (Cn D.d) = Module.finrank ℂ (Cn (q + 1)) := by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, _hd_eq]
      exact ⟨hinj_h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq
        (f := (fderiv ℂ h v₀).toLinearMap)).mp hinj_h⟩
    let cEquiv : Cn (q + 1) ≃L[ℂ] Cn D.d :=
      { toFun := fun v => Cn.mk fun i => v (Fin.cast _hd_eq i)
        invFun := fun v => Cn.mk fun j => v (Fin.cast _hd_eq.symm j)
        left_inv := fun v => Cn.ext fun j => by simp
        right_inv := fun v => Cn.ext fun i => by simp
        map_add' := fun x y => Cn.ext fun i => by simp
        map_smul' := fun r x => Cn.ext fun i => by simp
        continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (differentiableAt_cn_mk fun i =>
          (EuclideanSpace.proj (Fin.cast _hd_eq i) : Cn (q + 1) →L[ℂ] ℂ).differentiableAt).continuousAt
        continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (differentiableAt_cn_mk fun j =>
          (EuclideanSpace.proj (Fin.cast _hd_eq.symm j) : Cn D.d →L[ℂ] ℂ).differentiableAt).continuousAt }
    let h' : Cn (q + 1) → Cn (q + 1) := fun v => h (cEquiv v)
    let v₀' : Cn (q + 1) := cEquiv.symm v₀
    let B_p' : Set (Cn (q + 1)) := cEquiv ⁻¹' B_p
    have hB_p'_open : IsOpen B_p' := Metric.isOpen_ball.preimage cEquiv.continuous
    have hv₀'_mem : v₀' ∈ B_p' := by
      change cEquiv (cEquiv.symm v₀) ∈ B_p
      rw [cEquiv.apply_symm_apply]
      exact Metric.mem_ball_self hρ_pos
    have hh'_diff : DifferentiableOn ℂ h' B_p' := fun v hv =>
      ((hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hv)).comp v
        cEquiv.toContinuousLinearMap.differentiableAt).differentiableWithinAt
    have hh'_bij : Function.Bijective (fderiv ℂ h' v₀') := by
      have heq_f : fderiv ℂ h' v₀' = (fderiv ℂ h v₀).comp cEquiv.toContinuousLinearMap := by
        have hd := hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
        have hc := cEquiv.toContinuousLinearMap.hasFDerivAt (x := v₀')
        have hcv : cEquiv v₀' = v₀ := cEquiv.apply_symm_apply v₀
        rw [← hcv] at hd
        exact (hd.hasFDerivAt.comp v₀' hc).fderiv
      rw [heq_f]
      exact hbij_deriv.comp cEquiv.bijective
    obtain ⟨V_h, V'_h, _, _, _, hV_h_sub, hV'_ho, hh'v₀V'_h, hV'_eq, _, _, _, _, _, _, _, _⟩ :=
      holomorphic_inverse_function_of_bijective hB_p'_open hv₀'_mem hh'_diff hh'_bij
    have hh'v₀_eq : h' v₀' = ψ p₀ := by
      dsimp [h', v₀']
      rw [cEquiv.apply_symm_apply]
      exact hhv₀
    rw [hh'v₀_eq] at hh'v₀V'_h
    intro w ⟨hwG, hwW⟩
    refine ⟨?_, hwW⟩
    have hu_mem_img : w ∈ φ '' O := by rw [hG_img]; exact ⟨hwG, hwW⟩
    obtain ⟨u_w, hu_w, rfl⟩ := hu_mem_img
    intro g hg
    let fn_g : Cn (q + 1) → ℂ := fun u => MvPolynomial.eval (fun j => (φ u) j) g
    have hfn_diff : DifferentiableOn ℂ fn_g O := fun u hu =>
      ((differentiable_mvPolynomial_cn g).differentiableAt.comp u
        (hφ_diff.differentiableAt (hOo.mem_nhds hu))).differentiableWithinAt
    have hev_fn : fn_g =ᶠ[𝓝 (ψ p₀)] 0 := by
      refine Filter.eventually_of_mem (Filter.inter_mem (hOo.mem_nhds hu₀_mem)
        (hV'_ho.mem_nhds hh'v₀V'_h)) fun u hu => ?_
      have huV'_h : u ∈ h' '' V_h := hV'_eq ▸ hu.2
      obtain ⟨v', hv'V_h, rfl⟩ := huV'_h
      have hv_Bp : cEquiv v' ∈ B_p := hV_h_sub hv'V_h
      have hφ_eq : φ (h' v') = φ_p (cEquiv v') := hφ_h_eq (cEquiv v') hv_Bp
      have hφ_in_P : φ (h' v') ∈ mvZeroLocusCn P := by
        rw [hφ_eq]
        have h_in : φ_p (cEquiv v') ∈ mvZeroLocusCn P ∩ W_p := by
          rw [← himg_p]
          exact ⟨cEquiv v', (hB_p hv_Bp).1, rfl⟩
        exact h_in.1
      exact hφ_in_P g hg
    have hall := holo_eqOn_zero_of_convex hOo hOconv hfn_diff hu₀_mem hev_fn
    exact hall hu_w
  have heq_GW : {w : Cn n | ∀ r : Fin c, MvPolynomial.eval (fun j => w j) (f (idx r)) = 0} ∩ W =
      mvZeroLocusCn P ∩ W := by
    refine le_antisymm hG_sub_P ?_
    rintro w ⟨hwP, hwW⟩
    exact ⟨fun r => hwP _ (hf_mem r), hwW⟩
  exact ⟨W, O, φ, ψ, hWo, hzW, hOo, hφ_diff, hψ_diff, heq_GW ▸ hG_img, hleft, heq_GW⟩

private lemma exists_good_avoiding_point {n q : ℕ} {Y : Set (ProjCn n)}
    (hY_alg : IsProjectiveAlgebraicSet Y)
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime]
    (hP : P ∈ (coneVanishingIdeal Y).minimalPrimes)
    (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = ((q + 1 : ℕ) : WithBot ℕ∞))
    (D : PrimeParamData n P) :
    ∃ p : Cn n, p ∈ mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D ∧
      p ≠ 0 ∧ ∀ Q ∈ (coneVanishingIdeal Y).minimalPrimes, Q ≠ P → p ∉ mvZeroLocusCn Q := by
  classical
  have hPhom : IsHomogIdeal P := (isHomogIdeal_coneVanishingIdeal hY_alg).2 P hP
  let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
  have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hex_j : ∃ j₀ : Fin n, MvPolynomial.X j₀ ∉ P := by
    by_contra hnone
    push Not at hnone
    have hX_sub0 : mvZeroLocusCn P ⊆ {(0 : Cn n)} := by
      intro z hz
      rw [Set.mem_singleton_iff]
      apply Cn.ext
      intro j
      simpa using hz (MvPolynomial.X j) (hnone j)
    have hX_eq0 : mvZeroLocusCn P = {(0 : Cn n)} :=
      le_antisymm hX_sub0 (by rintro _ rfl; exact isHomogIdeal_zero_mem P hPhom)
    have hdim := (prime_locus_isIrreducibleAnalyticGerm_dim P hPhom hd).2
    have hnear : (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n).HasDimNear (q + 1) := by
      by_contra hnot
      have hle0 : (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n).dimWithBot ≤ (0 : WithBot ℕ) := by
        unfold SetGerm.dimWithBot
        refine csSup_le' ?_
        rintro _ ⟨r, hr, rfl⟩
        have hr' : (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n).HasDimNear r := hr
        rw [SetGerm.hasDimNear_ofSet] at hr'
        obtain ⟨p, _, hman⟩ := hr' Set.univ isOpen_univ (Set.mem_univ 0)
        rw [hX_eq0] at hman
        have hr0 := eq_zero_of_isComplexManifoldAt_singleton_zero hman
        subst hr0
        exact le_rfl
      rw [hdim] at hle0
      have hq0 : q + 1 ≤ 0 := by exact_mod_cast hle0
      omega
    rw [SetGerm.hasDimNear_ofSet] at hnear
    obtain ⟨p, _, hman⟩ := hnear Set.univ isOpen_univ (Set.mem_univ 0)
    rw [hX_eq0] at hman
    have hq0 := eq_zero_of_isComplexManifoldAt_singleton_zero hman
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j
  let F_other : Finset (Ideal (MvPolynomial (Fin n) ℂ)) := hS_fin.toFinset.erase P
  have hex_g : ∀ Q : F_other, ∃ g ∈ Q.1, g ∉ P := fun ⟨Q, hQ⟩ => by
    by_contra hle
    push Not at hle
    have hQmin := hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
    exact (Finset.ne_of_mem_erase hQ) (le_antisymm hle (hP.2 hQmin.1 hle))
  let G'_P : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.X j₀ * ∏ Q ∈ F_other.attach, (hex_g Q).choose
  have hG'_nP : G'_P ∉ P := by
    have hprod : ∀ s : Finset F_other,
        (∀ Q ∈ s, (hex_g Q).choose ∉ P) → (∏ Q ∈ s, (hex_g Q).choose) ∉ P := by
      intro s hs hmem
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty] at hmem
        exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one)
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha] at hmem
        rcases hPp.mem_or_mem hmem with h1 | h2
        · exact hs a (Finset.mem_insert_self a s) h1
        · exact ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)) h2
    intro hmem
    rcases hPp.mem_or_mem hmem with hX | hP'
    · exact hj₀ hX
    · exact hprod F_other.attach (fun Q _ => (hex_g Q).choose_spec.2) hP'
  obtain ⟨p₀, hp₀⟩ := (prime_locus_good_connected D).nonempty
  have hex_p : ∃ p ∈ Set.univ ∩ (mvZeroLocusCn P ∩ D.π ⁻¹' primeGoodBase D),
      MvPolynomial.eval (fun j => p j) G'_P ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hG'_nP (mvPolynomial_mem_of_eqOn_good D isOpen_univ ⟨p₀, trivial, hp₀⟩ hnone)
  obtain ⟨p, ⟨_, hp_good⟩, hpG⟩ := hex_p
  refine ⟨p, hp_good, ?_, ?_⟩
  · intro hp0
    apply hpG
    have hX0 : MvPolynomial.eval (fun j => p j) (MvPolynomial.X j₀) = 0 := by simp [hp0]
    simp [G'_P, hX0]
  · intro Q hQ hQP hpQ
    apply hpG
    let Q' : F_other := ⟨Q, Finset.mem_erase.mpr ⟨hQP, hS_fin.mem_toFinset.mpr hQ⟩⟩
    have hprod0 : MvPolynomial.eval (fun j => p j)
        (∏ R ∈ F_other.attach, (hex_g R).choose) = 0 := by
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_attach _ Q')]
      exact hpQ _ (hex_g Q').choose_spec.1
    simp [G'_P, hprod0]

private lemma dim_le_of_strict_prime_lt {n q dR : ℕ}
    {P R : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime] [_hRp : R.IsPrime]
    (hPR : P < R)
    (hdP : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = ((q + 1 : ℕ) : WithBot ℕ∞))
    (hdR : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ R) = (dR : WithBot ℕ∞)) :
    dR ≤ q := by
  by_contra hlt
  have hge : q + 1 ≤ dR := by omega
  have hex_l : ∃ l : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) ℂ ⧸ R)), q + 1 ≤ l.length := by
    by_contra hnone
    push Not at hnone
    have hle_krull : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ R) ≤ (q : WithBot ℕ∞) := by
      unfold ringKrullDim Order.krullDim
      refine iSup_le fun l => ?_
      have hlen : l.length ≤ q := Nat.le_of_lt_succ (hnone l)
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hlen)
    rw [hdR] at hle_krull
    have hle_nat : dR ≤ q := WithBot.coe_le_coe.mp hle_krull |> ENat.natCast_le_natCast.mp
    omega
  obtain ⟨l, hl⟩ := hex_l
  let f : (MvPolynomial (Fin n) ℂ ⧸ P) →+* (MvPolynomial (Fin n) ℂ ⧸ R) :=
    Ideal.Quotient.factor hPR.le
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hPR.le
  let p_map : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) ℂ ⧸ P)) :=
    { length := l.length
      toFun := fun i => PrimeSpectrum.comap f (l i)
      step := fun i => lt_of_le_of_ne (Ideal.comap_mono (l.step i).le) fun h_eq =>
        (l.step i).ne ((PrimeSpectrum.comap_injective_of_surjective f hf_surj) (PrimeSpectrum.ext h_eq)) }
  let botP : PrimeSpectrum (MvPolynomial (Fin n) ℂ ⧸ P) := ⟨⊥, inferInstance⟩
  have hhead_lt : botP < p_map.head := by
    refine lt_of_le_of_ne bot_le fun hbot => ?_
    have hex_r : ∃ r ∈ R, r ∉ P := by
      by_contra hRP
      push Not at hRP
      exact hPR.ne (le_antisymm hPR.le hRP)
    obtain ⟨r, hrR, hrP⟩ := hex_r
    have hmem_head : Ideal.Quotient.mk P r ∈ (p_map.head).asIdeal := by
      change f (Ideal.Quotient.mk P r) ∈ (l.head).asIdeal
      have hmk0 : f (Ideal.Quotient.mk P r) = 0 := by
        change Ideal.Quotient.mk R r = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hrR
      rw [hmk0]
      exact (l.head).asIdeal.zero_mem
    have heq_as : (botP).asIdeal = (p_map.head).asIdeal := congrArg PrimeSpectrum.asIdeal hbot
    rw [← heq_as] at hmem_head
    exact hrP (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hmem_head))
  let l' : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) ℂ ⧸ P)) := p_map.cons botP hhead_lt
  have hl'_len : l'.length = l.length + 1 := RelSeries.cons_length p_map botP hhead_lt
  have hle_P := Order.LTSeries.length_le_krullDim l'
  change ((l'.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) at hle_P
  rw [hdP, hl'_len] at hle_P
  have hnat : l.length + 1 ≤ q + 1 := WithBot.coe_le_coe.mp hle_P |> ENat.natCast_le_natCast.mp
  omega

private lemma isHomogAlgebraicSet_mvZeroLocusCn_of_span {n s : ℕ}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} {f : Fin s → MvPolynomial (Fin n) ℂ}
    {d : Fin s → ℕ} (hhom : ∀ a, (f a).IsHomogeneous (d a))
    (hspan : P = Ideal.span (Set.range f)) :
    IsHomogAlgebraicSet (mvZeroLocusCn P) := by
  refine ⟨s, f, d, hhom, ?_⟩
  ext z
  simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
  constructor
  · intro hz a
    exact hz (f a) (hspan ▸ Ideal.subset_span ⟨a, rfl⟩)
  · intro hz g hg
    have hg' : g ∈ Ideal.span (Set.range f) := hspan ▸ hg
    change g ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (Set.range f) at hg' 
    refine Submodule.span_induction (fun x hx => ?_) (by simp)
      (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hg'
    rcases hx with ⟨a, rfl⟩
    exact hz a

private lemma isHomogAlgebraicSet_finset_iUnion {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Set (Cn n)) (hF : ∀ x ∈ S, IsHomogAlgebraicSet (F x)) :
    IsHomogAlgebraicSet (⋃ x ∈ S, F x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact isHomogAlgebraicSet_empty n
  | @insert a S ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hF a (Finset.mem_insert_self a S)).union
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private lemma smooth_branch_of_regular_prime {n q : ℕ} {Y : Set (ProjCn n)}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime]
    (D : PrimeParamData n P) (hD_dim : D.d = q + 1) (hqn : q + 1 ≤ n)
    {y : ProjCn n} (hyP : y.rep ∈ mvZeroLocusCn P)
    (hP_nhd : mvZeroLocusCn P =ᶠ[𝓝 y.rep] affineCone Y)
    {s₀ : ℕ} {f₀ : Fin s₀ → MvPolynomial (Fin n) ℂ}
    (hspan₀ : P = Ideal.span (Set.range f₀))
    {α₀ : Fin (n - (q + 1)) → Fin s₀}
    (hsurj₀ : Function.Surjective (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun r : Fin (n - (q + 1)) => MvPolynomial.eval (fun j => w j) (f₀ (α₀ r))) y.rep))
    {W₀ : Set (Cn n)} {O₀ : Set (Cn (q + 1))} {φ₀ : Cn (q + 1) → Cn n} {ψ₀ : Cn n → Cn (q + 1)}
    (hW₀o : IsOpen W₀) (hyW₀ : y.rep ∈ W₀) (hO₀o : IsOpen O₀)
    (hφ₀ : DifferentiableOn ℂ φ₀ O₀) (hψ₀ : DifferentiableOn ℂ ψ₀ W₀)
    (himg₀ : φ₀ '' O₀ = mvZeroLocusCn P ∩ W₀) (hleft₀ : ∀ u ∈ O₀, ψ₀ (φ₀ u) = u)
    {s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) (hspan : P = Ideal.span (Set.range f)) :
    {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =ᶠ[𝓝 y.rep]
      affineCone Y ∧
    Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
      LinearMap.ker (fderiv ℂ (fun z : Cn n =>
        Cn.mk (fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a))) y.rep).toLinearMap ∧
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk (fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a))) y.rep).toLinearMap) =
      q + 1 ∧
    ∃ idx : Fin (n - (q + 1)) → Fin s,
      Function.Surjective (fderiv ℂ (fun z : Cn n =>
        Cn.mk (fun r : Fin (n - (q + 1)) =>
          MvPolynomial.eval (fun j => z j) (f (idx r)))) y.rep) ∧
      {z : Cn n | ∀ r : Fin (n - (q + 1)),
        MvPolynomial.eval (fun j => z j) (f (idx r)) = 0} =ᶠ[𝓝 y.rep]
        affineCone Y := by
  classical
  let c : ℕ := n - (q + 1)
  have hcq : c + (q + 1) = n := Nat.sub_add_cancel hqn
  have hzero_set_eq : {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =
      mvZeroLocusCn P := by
    ext z
    simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
    constructor
    · intro hz g hg
      have hg' : g ∈ Ideal.span (Set.range f) := hspan ▸ hg
      refine Submodule.span_induction (fun x hx => ?_) (by simp)
        (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hg'
      rcases hx with ⟨a, rfl⟩
      exact hz a
    · intro hz a
      exact hz (f a) (hspan ▸ Ideal.subset_span ⟨a, rfl⟩)
  have heq_f_cone : {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =ᶠ[𝓝 y.rep]
      affineCone Y := by
    rw [hzero_set_eq]
    exact hP_nhd
  let L_f := (fderiv ℂ (fun z : Cn n =>
    Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap
  let L_f₀ := (fderiv ℂ (fun z : Cn n =>
    Cn.mk fun r : Fin c => MvPolynomial.eval (fun j => z j) (f₀ (α₀ r))) y.rep).toLinearMap
  have hker_le_ker₀ : LinearMap.ker L_f ≤ LinearMap.ker L_f₀ := by
    intro v hv
    apply Cn.ext
    intro r
    change (fderiv ℂ (fun z : Cn n => Cn.mk fun r : Fin c =>
      MvPolynomial.eval (fun j => z j) (f₀ (α₀ r))) y.rep v) r = 0
    rw [fderiv_mvPolynomial_mk_apply]
    have hf₀_mem : f₀ (α₀ r) ∈ P := by rw [hspan₀]; exact Ideal.subset_span ⟨α₀ r, rfl⟩
    exact fderiv_mvPolynomial_mul_zero_mem hspan hyP hf₀_mem fun a => by
      have ha := congrArg (fun u : Cn s => u a) hv
      change (fderiv ℂ (fun z : Cn n => Cn.mk fun b : Fin s =>
        MvPolynomial.eval (fun j => z j) (f b)) y.rep v) a = 0 at ha
      rwa [fderiv_mvPolynomial_mk_apply] at ha
  have hker₀_dim : Module.finrank ℂ (LinearMap.ker L_f₀) = q + 1 :=
    finrank_ker_eq_of_surjective_submatrix α₀ hcq hsurj₀
  have htan_sub_ker : Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) ≤ LinearMap.ker L_f := by
    rw [Submodule.span_le]
    rintro v ⟨γ, hγ_diff, hγ0, hγ_ev, rfl⟩
    change L_f (deriv γ 0) = 0
    let F_f : Cn n → Cn s := fun z => Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)
    have hF_diff : DifferentiableAt ℂ F_f y.rep :=
      differentiableAt_cn_mk fun a => (differentiable_mvPolynomial_cn (f a)).differentiableAt
    have hderiv_chain : HasDerivAt (fun t : ℂ => F_f (γ t))
        (fderiv ℂ F_f y.rep (deriv γ 0)) 0 := by
      have hF' : DifferentiableAt ℂ F_f (γ 0) := hγ0.symm ▸ hF_diff
      have hcomp := hF'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hγ_diff.hasDerivAt
      change HasDerivAt (fun t : ℂ => F_f (γ t)) (fderiv ℂ F_f (γ 0) (deriv γ 0)) 0 at hcomp
      rwa [hγ0] at hcomp
    have hF_zero : (fun t : ℂ => F_f (γ t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      obtain ⟨U_f, hU_f_mem, hev_f⟩ := Filter.eventually_iff_exists_mem.mp heq_f_cone
      have hpre := hγ_diff.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hU_f_mem)
      refine Filter.eventually_of_mem (Filter.inter_mem hγ_ev hpre) fun t ⟨ht_ac, ht_U⟩ => ?_
      have ht_zero := (hev_f (γ t) ht_U).mpr ht_ac
      exact Cn.ext fun a => ht_zero a
    have hderiv0 : HasDerivAt (fun t : ℂ => F_f (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : Cn s)).congr_of_eventuallyEq hF_zero
    exact hderiv_chain.unique hderiv0
  have hrange_sub_tan : ∃ u₀ ∈ O₀, LinearMap.range (fderiv ℂ φ₀ u₀).toLinearMap ≤
      Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) ∧
      Function.Injective (fderiv ℂ φ₀ u₀) := by
    have hy_mem : y.rep ∈ mvZeroLocusCn P ∩ W₀ := ⟨hyP, hyW₀⟩
    rw [← himg₀] at hy_mem
    obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hy_mem
    refine ⟨u₀, hu₀O, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      have hu₀0 : u₀ + (0 : ℂ) • w = u₀ := by simp
      have hd1 : HasDerivAt (fun t : ℂ => u₀ + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u₀
      refine Submodule.subset_span ⟨fun t => φ₀ (u₀ + t • w), ?_, ?_, ?_, ?_⟩
      · have hd_φ := hφ₀.differentiableAt (hO₀o.mem_nhds hu₀O)
        rw [← hu₀0] at hd_φ
        exact (hd_φ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd1).differentiableAt
      · simp [hu₀_eq]
      · obtain ⟨U_c, hU_c_mem, hev_c⟩ := Filter.eventually_iff_exists_mem.mp hP_nhd
        have hcont_line : ContinuousAt (fun t : ℂ => u₀ + t • w) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hcont_φ : ContinuousAt φ₀ u₀ := (hφ₀.differentiableAt (hO₀o.mem_nhds hu₀O)).continuousAt
        rw [← hu₀0] at hcont_φ
        have ht_O : (fun t : ℂ => u₀ + t • w) ⁻¹' O₀ ∈ 𝓝 (0 : ℂ) :=
          hcont_line.preimage_mem_nhds (by simpa using hO₀o.mem_nhds hu₀O)
        have ht_Uc : (fun t : ℂ => φ₀ (u₀ + t • w)) ⁻¹' U_c ∈ 𝓝 (0 : ℂ) :=
          (ContinuousAt.comp (g := φ₀) (f := fun t : ℂ => u₀ + t • w) hcont_φ hcont_line).preimage_mem_nhds
            (by simpa [hu₀_eq] using hU_c_mem)
        refine Filter.eventually_of_mem (Filter.inter_mem ht_O ht_Uc) fun t ⟨htO, htU⟩ => ?_
        have hmem_img : φ₀ (u₀ + t • w) ∈ mvZeroLocusCn P ∩ W₀ :=
          himg₀ ▸ Set.mem_image_of_mem φ₀ htO
        exact (hev_c _ htU).mp hmem_img.1
      · have hd_φ := hφ₀.differentiableAt (hO₀o.mem_nhds hu₀O)
        rw [← hu₀0] at hd_φ
        have hcomp := hd_φ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd1
        have hder := hcomp.deriv
        change deriv (fun t : ℂ => φ₀ (u₀ + t • w)) 0 = fderiv ℂ φ₀ (u₀ + (0 : ℂ) • w) w at hder
        rw [hu₀0] at hder
        exact hder
    · have hid : (fun u : Cn (q + 1) => ψ₀ (φ₀ u)) =ᶠ[𝓝 u₀] id :=
        Filter.eventually_of_mem (hO₀o.mem_nhds hu₀O) fun u hu => hleft₀ u hu
      have hd_φ : DifferentiableAt ℂ φ₀ u₀ := hφ₀.differentiableAt (hO₀o.mem_nhds hu₀O)
      have hd_ψ : DifferentiableAt ℂ ψ₀ (φ₀ u₀) :=
        hψ₀.differentiableAt (hW₀o.mem_nhds (by simpa [hu₀_eq] using hyW₀))
      have hcomp_fd : fderiv ℂ (fun u => ψ₀ (φ₀ u)) u₀ =
          (fderiv ℂ ψ₀ (φ₀ u₀)).comp (fderiv ℂ φ₀ u₀) :=
        (hd_ψ.hasFDerivAt.comp u₀ hd_φ.hasFDerivAt).fderiv
      have hfd_comp : (fderiv ℂ ψ₀ (φ₀ u₀)).comp (fderiv ℂ φ₀ u₀) =
          ContinuousLinearMap.id ℂ (Cn (q + 1)) := by
        rw [← hcomp_fd, hid.fderiv_eq]
        exact (hasFDerivAt_id u₀).fderiv
      intro w₁ w₂ hw
      have h1 := congrArg (fun L : Cn (q + 1) →L[ℂ] Cn (q + 1) => L w₁) hfd_comp
      have h2 := congrArg (fun L : Cn (q + 1) →L[ℂ] Cn (q + 1) => L w₂) hfd_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [hw] at h1
      exact h1.symm.trans h2
  obtain ⟨u₀, _, hrange_le, hinj_φ⟩ := hrange_sub_tan
  have hfin_range : Module.finrank ℂ (LinearMap.range (fderiv ℂ φ₀ u₀).toLinearMap) = q + 1 := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (fderiv ℂ φ₀ u₀).toLinearMap from hinj_φ),
      finrank_euclideanSpace_fin]
  have hfin_le1 : q + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep)) := by
    rw [← hfin_range]
    exact Submodule.finrank_mono hrange_le
  have hfin_le2 : Module.finrank ℂ (Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep)) ≤
      Module.finrank ℂ (LinearMap.ker L_f) := Submodule.finrank_mono htan_sub_ker
  have hfin_le3 : Module.finrank ℂ (LinearMap.ker L_f) ≤ q + 1 := by
    rw [← hker₀_dim]
    exact Submodule.finrank_mono hker_le_ker₀
  have hfin_ker : Module.finrank ℂ (LinearMap.ker L_f) = q + 1 := by omega
  have htan_eq_ker : Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) = LinearMap.ker L_f :=
    Submodule.eq_of_le_of_finrank_eq htan_sub_ker (by omega)
  have hker_M : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (jacobianEvalMatrix f y.rep))) ≤ q + 1 := by
    rw [← finrank_ker_fderiv_eq_toLin]
    exact le_of_eq hfin_ker
  obtain ⟨idx, _, hdet_f⟩ := jacobian_det_ne_zero_of_finrank_ker_le
    (M := jacobianEvalMatrix f y.rep) (q := q) (c := c) hcq hker_M
  have hsurj_f := surjective_submatrix_fderiv_of_det_ne_zero hdet_f
  obtain ⟨W_f, _, _, _, hW_fo, hyW_f, _, _, _, _, _, hcut_f⟩ :=
    chart_and_cutOut_of_surjective_fderiv D hD_dim hqn hyP idx
      (fun r => by rw [hspan]; exact Ideal.subset_span ⟨idx r, rfl⟩) hsurj_f
  have hidx_nhd : {z : Cn n | ∀ r : Fin c, MvPolynomial.eval (fun j => z j) (f (idx r)) = 0} =ᶠ[𝓝 y.rep]
      mvZeroLocusCn P :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨W_f, hW_fo.mem_nhds hyW_f, fun z hzW => by
      have hz := Set.ext_iff.mp hcut_f z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hzW, and_true] at hz
      exact propext hz⟩
  exact ⟨heq_f_cone, htan_eq_ker, hfin_ker, idx, hsurj_f, hidx_nhd.trans hP_nhd⟩

theorem exists_singularLocus_of_pure {n q : ℕ} {Y : Set (ProjCn n)}
    (hY : IsPureProjAlgebraicSet q Y) :
    ∃ Y_sing : Set (ProjCn n),
      IsProjectiveAlgebraicSet Y_sing ∧
      projDimWithBot Y_sing < (q : WithBot ℕ) ∧
      (∀ P ∈ (coneVanishingIdeal Y).minimalPrimes,
        ∃ (s : ℕ) (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
          (∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a) ∧
          P = Ideal.span (Set.range f)) ∧
      (∀ y ∈ Y, y ∉ Y_sing →
        IsProjSmoothPoint Y y ∧
        IsComplexManifoldAt (q + 1) (affineCone Y) y.rep ∧
        (∃! P : Ideal (MvPolynomial (Fin n) ℂ),
          P ∈ (coneVanishingIdeal Y).minimalPrimes ∧ y.rep ∈ mvZeroLocusCn P) ∧
        (∀ P ∈ (coneVanishingIdeal Y).minimalPrimes, y.rep ∈ mvZeroLocusCn P →
          ∀ {s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
            (∀ a : Fin s, (f a).IsHomogeneous (d a)) →
            P = Ideal.span (Set.range f) →
            {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =ᶠ[𝓝 y.rep]
              affineCone Y ∧
            Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
              LinearMap.ker (fderiv ℂ (fun z : Cn n =>
                Cn.mk (fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a))) y.rep).toLinearMap ∧
            Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
              Cn.mk (fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a))) y.rep).toLinearMap) =
              q + 1 ∧
            ∃ idx : Fin (n - (q + 1)) → Fin s,
              Function.Surjective (fderiv ℂ (fun z : Cn n =>
                Cn.mk (fun r : Fin (n - (q + 1)) =>
                  MvPolynomial.eval (fun j => z j) (f (idx r)))) y.rep) ∧
              {z : Cn n | ∀ r : Fin (n - (q + 1)),
                MvPolynomial.eval (fun j => z j) (f (idx r)) = 0} =ᶠ[𝓝 y.rep]
                affineCone Y)) := by
  classical
  have hqn : q + 1 ≤ n := hY.2.1.le_ambient
  obtain ⟨hY_alg, hY_ne, hP_dim⟩ := isPureProjAlgebraicSet_iff_minimalPrimes_dim.mp hY
  let S : Set (Ideal (MvPolynomial (Fin n) ℂ)) := (coneVanishingIdeal Y).minimalPrimes
  have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hgen_all : ∀ P ∈ S, ∃ (s : ℕ) (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
      (∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a) ∧
      P = Ideal.span (Set.range f) := fun P hP => by
    have : P.IsPrime := hP.1.1
    exact isHomogIdeal_exists_homog_ge_one_span P ((isHomogIdeal_coneVanishingIdeal hY_alg).2 P hP)
  let c : ℕ := n - (q + 1)
  have hcq : c + (q + 1) = n := Nat.sub_add_cancel hqn
  let s₀ : S → ℕ := fun P => (hgen_all P.1 P.2).choose
  let f₀ : ∀ P : S, Fin (s₀ P) → MvPolynomial (Fin n) ℂ :=
    fun P => (hgen_all P.1 P.2).choose_spec.choose
  let d₀ : ∀ P : S, Fin (s₀ P) → ℕ :=
    fun P => (hgen_all P.1 P.2).choose_spec.choose_spec.choose
  have hf₀_hom : ∀ (P : S) (a : Fin (s₀ P)), (f₀ P a).IsHomogeneous (d₀ P a) ∧ 1 ≤ d₀ P a :=
    fun P => (hgen_all P.1 P.2).choose_spec.choose_spec.choose_spec.1
  have hf₀_span : ∀ P : S, P.1 = Ideal.span (Set.range (f₀ P)) :=
    fun P => (hgen_all P.1 P.2).choose_spec.choose_spec.choose_spec.2
  let Z_sing : S → Set (Cn n) := fun P =>
    mvZeroLocusCn P.1 ∩
      {z : Cn n | ∀ (α : Fin c → Fin (s₀ P)) (β : Fin c → Fin n),
        MvPolynomial.eval (fun j => z j) (jacobianMinor (f₀ P) α β) = 0}
  have hZ_sing_hom : ∀ P : S, IsHomogAlgebraicSet (Z_sing P) := fun P => by
    refine (isHomogAlgebraicSet_mvZeroLocusCn_of_span (fun a => (hf₀_hom P a).1) (hf₀_span P)).inter ?_
    let ι := (Fin c → Fin (s₀ P)) × (Fin c → Fin n)
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι,
      fun k => jacobianMinor (f₀ P) (e.symm k).1 (e.symm k).2,
      fun k => ∑ r : Fin c, (d₀ P ((e.symm k).1 r) - 1),
      fun k => isHomogeneous_jacobianMinor (fun a => (hf₀_hom P a).1) _ _, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz k
      exact hz (e.symm k).1 (e.symm k).2
    · intro hz α β
      simpa using hz (e (α, β))
  let X_sing_loc : Set (Cn n) := ⋃ P ∈ hS_fin.toFinset.attach, Z_sing ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩
  let X_sing_pair : Set (Cn n) :=
    ⋃ P ∈ hS_fin.toFinset.attach,
      ⋃ Q ∈ (hS_fin.toFinset.erase P.1).attach, mvZeroLocusCn P.1 ∩ mvZeroLocusCn Q.1
  let X_sing : Set (Cn n) := X_sing_loc ∪ X_sing_pair
  have hX_sing_loc_hom : IsHomogAlgebraicSet X_sing_loc :=
    isHomogAlgebraicSet_finset_iUnion hS_fin.toFinset.attach
      (fun P => Z_sing ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩) fun P _ => hZ_sing_hom _
  have hX_sing_pair_hom : IsHomogAlgebraicSet X_sing_pair := by
    refine isHomogAlgebraicSet_finset_iUnion hS_fin.toFinset.attach _ fun P _ => ?_
    refine isHomogAlgebraicSet_finset_iUnion (hS_fin.toFinset.erase P.1).attach _ fun Q _ => ?_
    let P' : S := ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩
    let Q' : S := ⟨Q.1, hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase Q.2)⟩
    exact (isHomogAlgebraicSet_mvZeroLocusCn_of_span (fun a => (hf₀_hom P' a).1) (hf₀_span P')).inter
      (isHomogAlgebraicSet_mvZeroLocusCn_of_span (fun a => (hf₀_hom Q' a).1) (hf₀_span Q'))
  have hX_sing_hom : IsHomogAlgebraicSet X_sing := hX_sing_loc_hom.union hX_sing_pair_hom
  let Y_sing : Set (ProjCn n) := projOfSet X_sing
  have hY_sing_alg : IsProjectiveAlgebraicSet Y_sing := ⟨X_sing, hX_sing_hom, rfl⟩
  have hD_ex : ∀ (P : Ideal (MvPolynomial (Fin n) ℂ)) (_ : P ∈ S) [P.IsPrime],
      ∃ D : PrimeParamData n P, D.d = q + 1 := fun P hP _ => by
    let D := mkPrimeParamData P
    have hcast := D.hdim.symm.trans (hP_dim P hP)
    exact ⟨D, Nat.cast_injective (WithBot.coe_injective hcast)⟩
  have hX_sing_sub_cone : X_sing ⊆ insert (0 : Cn n) (affineCone Y) := by
    intro z hz
    rw [cone_eq_biUnion_minimalPrimes hY_alg]
    rcases hz with hz1 | hz2
    · rw [Set.mem_iUnion₂] at hz1
      obtain ⟨P, _, hzP⟩ := hz1
      exact Set.mem_iUnion₂.mpr ⟨P.1, hS_fin.mem_toFinset.mp P.2, hzP.1⟩
    · rw [Set.mem_iUnion₂] at hz2
      obtain ⟨P, _, hz2⟩ := hz2
      rw [Set.mem_iUnion₂] at hz2
      obtain ⟨Q, _, hzPQ⟩ := hz2
      exact Set.mem_iUnion₂.mpr ⟨P.1, hS_fin.mem_toFinset.mp P.2, hzPQ.1⟩
  have hY_sing_dim : projDimWithBot Y_sing < (q : WithBot ℕ) := by
    by_cases hY_sing_ne : Y_sing.Nonempty
    · have hR_le : ∀ R ∈ (coneVanishingIdeal Y_sing).minimalPrimes,
          ∃ dR : ℕ, ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ R) = (dR : WithBot ℕ∞) ∧ dR ≤ q := by
        intro R hR
        have : R.IsPrime := hR.1.1
        have hRhom : IsHomogIdeal R := (isHomogIdeal_coneVanishingIdeal hY_sing_alg).2 R hR
        obtain ⟨dR, hdR, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ R)
        refine ⟨dR, hdR, ?_⟩
        have hR_irred := (prime_locus_isIrreducibleAnalyticGerm_dim R hRhom hdR).1
        have hR_sub_sing : mvZeroLocusCn R ⊆ insert (0 : Cn n) (affineCone Y_sing) := by
          intro z hz
          rw [← mvZeroLocusCn_coneVanishingIdeal hY_sing_alg]
          exact fun g hg => hz g (hR.1.2 hg)
        have hsing_cone_sub : insert (0 : Cn n) (affineCone Y_sing) ⊆ insert (0 : Cn n) (affineCone Y) := by
          intro z hz
          rcases hz with rfl | ⟨hz0, hzY_sing⟩
          · exact Or.inl rfl
          · have hz_in_ac : z ∈ affineCone (projOfSet X_sing) := ⟨hz0, by simpa [Y_sing] using hzY_sing⟩
            rw [affineCone_projOfSet_of_cone (fun _ hc _ hw => hX_sing_hom.smul_mem hc hw)] at hz_in_ac
            exact hX_sing_sub_cone hz_in_ac.1
        have hR_le_sup : (SetGerm.ofSet (mvZeroLocusCn R) : SetGerm0 n) ≤
            hS_fin.toFinset.sup fun P => (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n) := by
          have hsub_germ : (SetGerm.ofSet (mvZeroLocusCn R) : SetGerm0 n) ≤
              SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) := by
            rw [SetGerm.ofSet_le_iff]
            exact Filter.Eventually.of_forall fun z hz => hsing_cone_sub (hR_sub_sing hz)
          refine hsub_germ.trans_eq ?_
          rw [cone_eq_biUnion_minimalPrimes hY_alg]
          have hbi : ⋃ P ∈ S, mvZeroLocusCn P = ⋃ P ∈ hS_fin.toFinset, mvZeroLocusCn P := by
            ext z; simp [S]
          rw [hbi]
          clear hbi
          induction hS_fin.toFinset using Finset.induction_on with
          | empty =>
            simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sup_empty]
            rfl
          | @insert P F hPF ih =>
            rw [Finset.sup_insert, Finset.set_biUnion_insert, SetGerm.ofSet_union, ih]
        obtain ⟨P, hP_fin, hRP_germ⟩ := AnalyticGerms.irred_le_of_le_finset_sup hR_irred hS_fin.toFinset
          (fun P => (SetGerm.ofSet (mvZeroLocusCn P) : SetGerm0 n))
          (fun P hP => isAnalyticGerm_mvZeroLocusCn P 0) hR_le_sup
        have hP : P ∈ S := hS_fin.mem_toFinset.mp hP_fin
        have : P.IsPrime := hP.1.1
        have hPhom : IsHomogIdeal P := (isHomogIdeal_coneVanishingIdeal hY_alg).2 P hP
        have hsub_RP : mvZeroLocusCn R ⊆ mvZeroLocusCn P :=
          mvZeroLocusCn_cone_sub_of_germ_le hRhom hPhom hRP_germ
        have hPR : P ≤ R := by
          rw [← affineVanishingIdeal_mvZeroLocusCn_prime P, ← affineVanishingIdeal_mvZeroLocusCn_prime R]
          intro g hg x hx
          exact hg x (hsub_RP hx)
        have hPR_lt : P < R := by
          refine lt_of_le_of_ne hPR fun hEq => ?_
          subst hEq
          obtain ⟨D_P, hD_P⟩ := hD_ex P hP
          obtain ⟨p, hp_good, hp0, hp_avoid⟩ := exists_good_avoiding_point hY_alg hP (hP_dim P hP) D_P
          have hp_cone := hR_sub_sing hp_good.1
          have hp_in_X : p ∈ X_sing := by
            rcases hp_cone with h0 | ⟨_, hpY_sing⟩
            · exact absurd h0 hp0
            · have hp_ac : p ∈ affineCone (projOfSet X_sing) := ⟨hp0, by simpa [Y_sing] using hpY_sing⟩
              rw [affineCone_projOfSet_of_cone (fun _ hc _ hw => hX_sing_hom.smul_mem hc hw)] at hp_ac
              exact hp_ac.1
          rcases hp_in_X with hp1 | hp2
          · rw [Set.mem_iUnion₂] at hp1
            obtain ⟨P', _, hpZ⟩ := hp1
            by_cases hP'P : P'.1 = P
            · have hP's : (⟨P'.1, hS_fin.mem_toFinset.mp P'.2⟩ : S) = ⟨P, hP⟩ := Subtype.ext hP'P
              rw [hP's] at hpZ
              have hp_ker_le := finrank_ker_jacobian_le_of_good D_P hD_P
                (hf₀_span ⟨P, hP⟩) hp_good
              rw [finrank_ker_fderiv_eq_toLin] at hp_ker_le
              obtain ⟨α, β, hdet_ne⟩ :=
                jacobian_det_ne_zero_of_finrank_ker_le (jacobianEvalMatrix (f₀ ⟨P, hP⟩) p) hcq hp_ker_le
              have hev0 := hpZ.2 α β
              rw [eval_jacobianMinor] at hev0
              exact hdet_ne hev0
            · exact hp_avoid P'.1 (hS_fin.mem_toFinset.mp P'.2) hP'P hpZ.1
          · rw [Set.mem_iUnion₂] at hp2
            obtain ⟨P', _, hp2⟩ := hp2
            rw [Set.mem_iUnion₂] at hp2
            obtain ⟨Q', _, hpPQ⟩ := hp2
            by_cases hP'P : P'.1 = P
            · have hQ'P : Q'.1 ≠ P := by
                intro hEq; rw [← hP'P] at hEq
                exact (Finset.ne_of_mem_erase Q'.2) hEq
              exact hp_avoid Q'.1 (hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase Q'.2)) hQ'P hpPQ.2
            · exact hp_avoid P'.1 (hS_fin.mem_toFinset.mp P'.2) hP'P hpPQ.1
        exact dim_le_of_strict_prime_lt hPR_lt (hP_dim P hP) hdR
      have hq_pos : 1 ≤ q := by
        obtain ⟨R, hR⟩ := minimalPrimes_nonempty_of_projNonempty hY_sing_alg hY_sing_ne
        obtain ⟨dR, hdR, hdR_le⟩ := hR_le R hR
        have h1 := one_le_dim_of_minimalPrime_nonempty hY_sing_alg hY_sing_ne hR hdR
        omega
      rw [projDimWithBot_eq_algebraic_dim hY_sing_alg]
      have hne_set : {k : WithBot ℕ | ∃ R ∈ (coneVanishingIdeal Y_sing).minimalPrimes,
          ∃ d : ℕ, 1 ≤ d ∧ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ R) = (d : WithBot ℕ∞) ∧
            k = ((d - 1 : ℕ) : WithBot ℕ)}.Nonempty := by
        obtain ⟨R, hR⟩ := minimalPrimes_nonempty_of_projNonempty hY_sing_alg hY_sing_ne
        obtain ⟨dR, hdR, _⟩ := hR_le R hR
        have h1 := one_le_dim_of_minimalPrime_nonempty hY_sing_alg hY_sing_ne hR hdR
        exact ⟨((dR - 1 : ℕ) : WithBot ℕ), R, hR, dR, h1, hdR, rfl⟩
      have hle_qm1 : projAlgDimWithBot Y_sing ≤ ((q - 1 : ℕ) : WithBot ℕ) := by
        unfold projAlgDimWithBot
        refine csSup_le hne_set ?_
        rintro _ ⟨R, hR, dR, _, hdR, rfl⟩
        obtain ⟨dR', hdR', hdR_le⟩ := hR_le R hR
        have : R.IsPrime := hR.1.1
        have hd_eq : dR = dR' := Nat.cast_injective (WithBot.coe_injective (hdR.symm.trans hdR'))
        exact_mod_cast (by omega : dR - 1 ≤ q - 1)
      exact lt_of_le_of_lt hle_qm1 (by exact_mod_cast (by omega : q - 1 < q))
    · rw [Set.not_nonempty_iff_eq_empty] at hY_sing_ne
      rw [hY_sing_ne, projDimWithBot_empty]
      exact WithBot.bot_lt_coe q
  refine ⟨Y_sing, hY_sing_alg, hY_sing_dim, hgen_all, fun y hyY hy_nsing => ?_⟩
  have hy_cone : y.rep ∈ insert (0 : Cn n) (affineCone Y) := Or.inr ⟨y.rep_nonzero, by simpa using hyY⟩
  rw [cone_eq_biUnion_minimalPrimes hY_alg, Set.mem_iUnion₂] at hy_cone
  obtain ⟨P₀, hP₀, hyP₀⟩ := hy_cone
  have hy_not_X : y.rep ∉ X_sing := fun hmem =>
    hy_nsing ((mem_projOfSet_of_cone (fun _ hc _ hw => hX_sing_hom.smul_mem hc hw) y).mpr hmem)
  have hy_uniq : ∃! P : Ideal (MvPolynomial (Fin n) ℂ), P ∈ S ∧ y.rep ∈ mvZeroLocusCn P := by
    refine ⟨P₀, ⟨hP₀, hyP₀⟩, fun Q ⟨hQ, hyQ⟩ => ?_⟩
    by_contra hQP₀
    apply hy_not_X
    right
    exact Set.mem_iUnion₂.mpr ⟨⟨P₀, hS_fin.mem_toFinset.mpr hP₀⟩, Finset.mem_univ _,
      Set.mem_iUnion₂.mpr ⟨⟨Q, Finset.mem_erase.mpr ⟨hQP₀, hS_fin.mem_toFinset.mpr hQ⟩⟩,
        Finset.mem_univ _, ⟨hyP₀, hyQ⟩⟩⟩
  have hy_avoid_others : ∀ P ∈ S, y.rep ∈ mvZeroLocusCn P →
      ∀ Q ∈ S, Q ≠ P → y.rep ∉ mvZeroLocusCn Q := fun P hP hyP Q hQ hQP hyQ => by
    apply hy_not_X
    right
    exact Set.mem_iUnion₂.mpr ⟨⟨P, hS_fin.mem_toFinset.mpr hP⟩, Finset.mem_univ _,
      Set.mem_iUnion₂.mpr ⟨⟨Q, Finset.mem_erase.mpr ⟨hQP, hS_fin.mem_toFinset.mpr hQ⟩⟩,
        Finset.mem_univ _, ⟨hyP, hyQ⟩⟩⟩
  have hP_nhd_cone : ∀ P ∈ S, y.rep ∈ mvZeroLocusCn P → mvZeroLocusCn P =ᶠ[𝓝 y.rep] affineCone Y := by
    intro P hP hyP
    let F_other : Finset (Ideal (MvPolynomial (Fin n) ℂ)) := hS_fin.toFinset.erase P
    let V_open : Set (Cn n) :=
      {z : Cn n | z ≠ 0} ∩ ⋂ Q ∈ F_other, (mvZeroLocusCn Q)ᶜ
    have hclosed_loc : ∀ Q : Ideal (MvPolynomial (Fin n) ℂ), IsClosed (mvZeroLocusCn Q) := fun Q => by
      have heq : mvZeroLocusCn Q = ⋂ g ∈ Q, {z : Cn n | MvPolynomial.eval (fun j => z j) g = 0} := by
        ext z; simp [mvZeroLocusCn]
      rw [heq]
      exact isClosed_biInter fun g _ =>
        isClosed_eq (differentiable_mvPolynomial_cn g).continuous continuous_const
    have hV_open : IsOpen V_open :=
      isOpen_ne.inter (isOpen_biInter_finset fun Q _ => (hclosed_loc Q).isOpen_compl)
    have hyV : y.rep ∈ V_open := by
      refine ⟨y.rep_nonzero, Set.mem_iInter₂.mpr fun Q hQ => ?_⟩
      exact hy_avoid_others P hP hyP Q (hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ))
        (Finset.ne_of_mem_erase hQ)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V_open, hV_open.mem_nhds hyV, fun z hzV => ?_⟩
    apply propext
    constructor
    · intro hzP
      have hz_cone : z ∈ insert (0 : Cn n) (affineCone Y) := by
        rw [cone_eq_biUnion_minimalPrimes hY_alg]
        exact Set.mem_iUnion₂.mpr ⟨P, hP, hzP⟩
      rcases hz_cone with h0 | hz_ac
      · exact absurd h0 hzV.1
      · exact hz_ac
    · intro hz_ac
      have hz_cone : z ∈ insert (0 : Cn n) (affineCone Y) := Or.inr hz_ac
      rw [cone_eq_biUnion_minimalPrimes hY_alg, Set.mem_iUnion₂] at hz_cone
      obtain ⟨Q, hQ, hzQ⟩ := hz_cone
      by_cases hQP : Q = P
      · rwa [← hQP]
      · have hmemF : Q ∈ F_other := Finset.mem_erase.mpr ⟨hQP, hS_fin.mem_toFinset.mpr hQ⟩
        exact absurd hzQ (Set.mem_iInter₂.mp hzV.2 Q hmemF)
  have hnot_Z₀ : ∀ P (hP : P ∈ S), y.rep ∈ mvZeroLocusCn P → y.rep ∉ Z_sing ⟨P, hP⟩ := by
    intro P hP _ hmemZ
    apply hy_not_X
    left
    exact Set.mem_iUnion₂.mpr ⟨⟨P, hS_fin.mem_toFinset.mpr hP⟩, Finset.mem_univ _, hmemZ⟩
  have hP₀_det : ∃ (α : Fin c → Fin (s₀ ⟨P₀, hP₀⟩)) (β : Fin c → Fin n),
      ((jacobianEvalMatrix (f₀ ⟨P₀, hP₀⟩) y.rep).submatrix α β).det ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot_Z₀ P₀ hP₀ hyP₀
    refine ⟨hyP₀, fun α β => ?_⟩
    rw [eval_jacobianMinor]
    by_contra hne0
    exact hne0 (hnone α β)
  obtain ⟨α₀, β₀, hdet₀⟩ := hP₀_det
  have hsurj₀ := surjective_submatrix_fderiv_of_det_ne_zero hdet₀
  have : P₀.IsPrime := hP₀.1.1
  obtain ⟨D₀, hD₀⟩ := hD_ex P₀ hP₀
  obtain ⟨W₀, O₀, φ₀, ψ₀, hW₀o, hyW₀, hO₀o, hφ₀, hψ₀, himg₀, hleft₀, _⟩ :=
    chart_and_cutOut_of_surjective_fderiv D₀ hD₀ hqn hyP₀ α₀
      (fun r => by
        have hmem : f₀ ⟨P₀, hP₀⟩ (α₀ r) ∈ Ideal.span (Set.range (f₀ ⟨P₀, hP₀⟩)) :=
          Ideal.subset_span ⟨α₀ r, rfl⟩
        change f₀ ⟨P₀, hP₀⟩ (α₀ r) ∈ (⟨P₀, hP₀⟩ : S).1
        rwa [hf₀_span ⟨P₀, hP₀⟩]) hsurj₀
  have hman_P₀ : IsComplexManifoldAt (q + 1) (mvZeroLocusCn P₀) y.rep :=
    ⟨hyP₀, W₀, O₀, φ₀, ψ₀, hW₀o, hyW₀, hO₀o, hφ₀, hψ₀, himg₀, hleft₀⟩
  have hP₀_nhd := hP_nhd_cone P₀ hP₀ hyP₀
  have hman_cone : IsComplexManifoldAt (q + 1) (affineCone Y) y.rep := by
    obtain ⟨sU, hsU_mem, heqU⟩ := Filter.eventually_iff_exists_mem.mp hP₀_nhd
    obtain ⟨U, hU_sub, hUo, hyU⟩ := mem_nhds_iff.mp hsU_mem
    refine hman_P₀.congr_nhd hUo hyU ?_
    ext z
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hz1, hz2⟩ => ⟨(heqU z (hU_sub hz2)).mp hz1, hz2⟩,
      fun ⟨hz1, hz2⟩ => ⟨(heqU z (hU_sub hz2)).mpr hz1, hz2⟩⟩
  have hsmooth : IsProjSmoothPoint Y y := ⟨hyY, q + 1, Nat.succ_pos q, hman_cone⟩
  refine ⟨hsmooth, hman_cone, hy_uniq, fun P hP hyP {s} f d _ hspan => ?_⟩
  have hPEqP₀ : P = P₀ := (hy_uniq.unique ⟨hP, hyP⟩ ⟨hP₀, hyP₀⟩)
  subst hPEqP₀
  exact smooth_branch_of_regular_prime D₀ hD₀ hqn hyP (hP_nhd_cone P hP hyP)
    (hf₀_span ⟨P, hP⟩) hsurj₀ hW₀o hyW₀ hO₀o hφ₀ hψ₀ himg₀ hleft₀ f hspan

end Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
