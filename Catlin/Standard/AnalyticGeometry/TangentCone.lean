import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.PlaneChart
import Catlin.C87.W6a.TangentCone
import Catlin.C87.W6a.GoodSet
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.TangentCone

Shared foundational definitions and proved lemmas supporting `found:tangent-cone`
(`Catlin.Cited.tangentCone`) in local complex-analytic and projective geometry over `Catlin.C87.W6`:

1. **Affine and homogeneous complex algebraic subsets of `ℂⁿ` (`0 sorry`)**:
   `IsAlgSet`, `IsHomogAlgSet`, equivalence `IsHomogAlgSet X ↔ IsAlgSet X ∧ (ℂ-cone)`,
   analyticity `IsAlgSet → IsAnalyticSet Set.univ` and `IsAnalyticGerm`, closedness, and closure
   under `∅`, `Set.univ`, `{0}`, linear subspaces, intersections, unions, and linear maps.
2. **Projective algebraic sets and projective dimension (`0 sorry`)**:
   `IsProjAlgSet` on `ProjCn n`, equivalence with projectivizations `projOfSet X` of homogeneous
   algebraic sets, closedness in `ProjCn n`, `IsProjManifoldAt`, `projDimWithBot`, `projDim`,
   and `projOfSet` cone intersection identities serving `c87:aux:W6-admissible-exist` and
   `c87:aux:W6-monotone`.
3. **Uniqueness of manifold dimension and cone-to-projective dimension bridge (`0 sorry`)**:
   uniqueness of `IsComplexManifoldAt` dimension (`IsComplexManifoldAt.eq_of_hasDimNear`,
   `dimWithBot_eq`), scaling and `affineCone` invariance, and the exact dimension correspondence
   `(SetGerm.ofSet X : SetGerm0 n).dimWithBot = q ↔ projDimWithBot (projOfSet X) = q - 1`
   (`1 ≤ q`) for arbitrary `ℂˣ`-invariant cones `X ⊆ ℂⁿ`.
4. **Purity of homogeneous algebraic and projective algebraic sets (`0 sorry`)**:
   `IsPureAlgSet`, `IsPureProjAlgSet`, derivation of projective purity and exact manifold dimension
   at projective smooth points (`IsPureProjAlgSet.isProjManifoldAt_of_isProjSmoothPoint`, directly
   serving `c87:aux:W6-local-slice` Step 2), plus `IsPureAlgSet` / `IsPureProjAlgSet` for
   subspaces.
5. **Subspace-union bound and unconditional `tangentCone` theorems (`0 sorry`)**:
   Baire-category dimension bound `≤ 1` for subsets of finite unions of `≤ 1`-dimensional
   subspaces (serving `c87:prop:3.1` Step 7), and full `0 sorry` determination of `tangentCone`
   for `⊥`, `{0}`, and linear subspaces.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.TangentCone

/-! ### 1. Affine and homogeneous complex algebraic subsets of `ℂⁿ` -/

section AlgebraicSets

variable {n : ℕ}

/-- Evaluation of a complex multivariate polynomial `P : MvPolynomial (Fin n) ℂ` on `Cn n`. -/
noncomputable def polyEvalCn (P : MvPolynomial (Fin n) ℂ) (z : Cn n) : ℂ :=
  MvPolynomial.eval (fun j : Fin n => z j) P

theorem differentiable_polyEvalCn (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (polyEvalCn P) :=
  Standard.Holomorphic.differentiable_mvPolynomial_cn P

theorem continuous_polyEvalCn (P : MvPolynomial (Fin n) ℂ) :
    Continuous (polyEvalCn P) :=
  (differentiable_polyEvalCn P).continuous

@[simp] theorem polyEvalCn_zero (z : Cn n) : polyEvalCn (0 : MvPolynomial (Fin n) ℂ) z = 0 := by
  simp [polyEvalCn]

@[simp] theorem polyEvalCn_one (z : Cn n) : polyEvalCn (1 : MvPolynomial (Fin n) ℂ) z = 1 := by
  simp [polyEvalCn]

@[simp] theorem polyEvalCn_C (c : ℂ) (z : Cn n) :
    polyEvalCn (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) z = c := by
  simp [polyEvalCn]

@[simp] theorem polyEvalCn_X (j : Fin n) (z : Cn n) :
    polyEvalCn (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) z = z j := by
  simp [polyEvalCn]

@[simp] theorem polyEvalCn_add (P Q : MvPolynomial (Fin n) ℂ) (z : Cn n) :
    polyEvalCn (P + Q) z = polyEvalCn P z + polyEvalCn Q z := by
  simp [polyEvalCn]

@[simp] theorem polyEvalCn_mul (P Q : MvPolynomial (Fin n) ℂ) (z : Cn n) :
    polyEvalCn (P * Q) z = polyEvalCn P z * polyEvalCn Q z := by
  simp [polyEvalCn]

theorem cn_eq_sum_smul_e (z : Cn n) : z = ∑ j : Fin n, z j • Cn.e j := by
  have h := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr z
  simpa [Cn.e] using h.symm

theorem polyEvalCn_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (z : Cn n) :
    polyEvalCn (∑ i ∈ s, f i) z = ∑ i ∈ s, polyEvalCn (f i) z := by
  simp [polyEvalCn]

/-- A homogeneous polynomial `P` of degree `d` satisfies `P(c • z) = c^d P(z)` for all `c : ℂ`
and `z : ℂⁿ`. -/
theorem polyEvalCn_smul_of_isHomogeneous {P : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : ℂ) (z : Cn n) :
    polyEvalCn P (c • z) = c ^ d * polyEvalCn P z := by
  classical
  simp only [polyEvalCn, MvPolynomial.eval_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hprod : (∏ j ∈ s.support, ((c • z) j) ^ s j) =
      c ^ (∑ j ∈ s.support, s j) * ∏ j ∈ s.support, (z j) ^ s j := by
    have hsm : ∀ j : Fin n, ((c • z) j) ^ s j = c ^ s j * (z j) ^ s j := fun j => by
      simp [PiLp.smul_apply, smul_eq_mul, mul_pow]
    simp_rw [hsm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg : d = ∑ j ∈ s.support, s j := hP.degree_eq_sum_deg_support hs
  rw [hprod, ← hdeg]
  ring

/-- `X ⊆ ℂⁿ` is a complex algebraic subset if it is the common zero locus of finitely many
polynomials in `ℂ[z₁, …, zₙ]`. -/
def IsAlgSet (X : Set (Cn n)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) ℂ),
    X = {z : Cn n | ∀ i : Fin k, polyEvalCn (P i) z = 0}

/-- `X ⊆ ℂⁿ` is a homogeneous complex algebraic subset if it is the common zero locus of finitely
many homogeneous polynomials in `ℂ[z₁, …, zₙ]`. -/
def IsHomogAlgSet (X : Set (Cn n)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) ℂ) (d : Fin k → ℕ),
    (∀ i : Fin k, (P i).IsHomogeneous (d i)) ∧
    X = {z : Cn n | ∀ i : Fin k, polyEvalCn (P i) z = 0}

theorem IsHomogAlgSet.isAlgSet {X : Set (Cn n)} (hX : IsHomogAlgSet X) : IsAlgSet X :=
  let ⟨k, P, _, _, hEq⟩ := hX
  ⟨k, P, hEq⟩

theorem IsHomogAlgSet.smul_mem {X : Set (Cn n)} (hX : IsHomogAlgSet X)
    (c : ℂ) {z : Cn n} (hz : z ∈ X) : c • z ∈ X := by
  obtain ⟨k, P, d, hhom, rfl⟩ := hX
  intro i
  rw [polyEvalCn_smul_of_isHomogeneous (hhom i) c z, hz i, mul_zero]

theorem IsHomogAlgSet.zero_mem_of_nonempty {X : Set (Cn n)} (hX : IsHomogAlgSet X)
    (hne : X.Nonempty) : (0 : Cn n) ∈ X := by
  obtain ⟨z, hz⟩ := hne
  simpa using hX.smul_mem 0 hz

/-- A complex algebraic set `X ⊆ ℂⁿ` is homogeneous algebraic iff it is invariant under
`ℂ`-scaling. -/
theorem isHomogAlgSet_iff_isAlgSet_and_cone {X : Set (Cn n)} :
    IsHomogAlgSet X ↔ IsAlgSet X ∧ ∀ (c : ℂ) (z : Cn n), z ∈ X → c • z ∈ X := by
  constructor
  · intro hX
    exact ⟨hX.isAlgSet, fun c z hz => hX.smul_mem c hz⟩
  · rintro ⟨⟨k, P, rfl⟩, hcone⟩
    let D : ℕ := Finset.sup Finset.univ fun i : Fin k => (P i).totalDegree
    let e : Fin k × Fin (D + 1) ≃ Fin (k * (D + 1)) := finProdFinEquiv
    refine ⟨k * (D + 1),
      fun idx => MvPolynomial.homogeneousComponent (e.symm idx).2.val (P (e.symm idx).1),
      fun idx => (e.symm idx).2.val, ?_, ?_⟩
    · intro idx
      exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    · ext z
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hz idx
        rcases hpair : e.symm idx with ⟨i, ⟨m, hm⟩⟩
        dsimp only
        by_cases hm_gt : (P i).totalDegree < m
        · rw [MvPolynomial.homogeneousComponent_eq_zero (h := hm_gt), polyEvalCn_zero]
        · have hm_le : m ≤ (P i).totalDegree := Nat.le_of_not_lt hm_gt
          let p : Polynomial ℂ :=
            ∑ r ∈ Finset.range ((P i).totalDegree + 1),
              Polynomial.C (polyEvalCn (MvPolynomial.homogeneousComponent r (P i)) z) *
                Polynomial.X ^ r
          have hp_eval : ∀ t : ℂ, Polynomial.eval t p = 0 := by
            intro t
            have htz : t • z ∈ {w : Cn n | ∀ i : Fin k, polyEvalCn (P i) w = 0} :=
              hcone t z hz
            have hsum : P i = ∑ r ∈ Finset.range ((P i).totalDegree + 1),
                MvPolynomial.homogeneousComponent r (P i) :=
              (MvPolynomial.sum_homogeneousComponent (P i)).symm
            have hval : polyEvalCn (P i) (t • z) = 0 := htz i
            conv_lhs at hval => rw [hsum, polyEvalCn_sum]
            have hterm : (∑ r ∈ Finset.range ((P i).totalDegree + 1),
                polyEvalCn (MvPolynomial.homogeneousComponent r (P i)) (t • z)) =
                Polynomial.eval t p := by
              simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [polyEvalCn_smul_of_isHomogeneous
                (MvPolynomial.homogeneousComponent_isHomogeneous r (P i)) t z, mul_comm]
            rw [← hterm]
            exact hval
          have hp_zero : p = 0 := by
            by_contra hpne
            obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset p.roots.toFinset
            apply ht
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
            exact hp_eval t
          have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff m) hp_zero
          simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_zero] at hcoeff
          rw [Finset.sum_eq_single m] at hcoeff
          · simpa using hcoeff
          · intro r _ hrm
            rw [if_neg (Ne.symm hrm)]
          · intro hm_not
            exfalso
            apply hm_not
            rw [Finset.mem_range]
            omega
      · intro hcomp i
        have hsum : P i = ∑ r ∈ Finset.range ((P i).totalDegree + 1),
            MvPolynomial.homogeneousComponent r (P i) :=
          (MvPolynomial.sum_homogeneousComponent (P i)).symm
        rw [hsum, polyEvalCn_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hrD : r < D + 1 := lt_of_lt_of_le hr (Nat.succ_le_succ
          (Finset.le_sup (f := fun j : Fin k => (P j).totalDegree) (Finset.mem_univ i)))
        have hidx := hcomp (e (i, ⟨r, hrD⟩))
        simpa [e] using hidx

theorem IsAlgSet.isAnalyticSet {X : Set (Cn n)} (hX : IsAlgSet X) :
    IsAnalyticSet Set.univ X := by
  obtain ⟨k, P, rfl⟩ := hX
  refine ⟨isOpen_univ, Set.subset_univ _, fun p _ =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, k, fun i z => polyEvalCn (P i) z,
      fun i => (differentiable_polyEvalCn (P i)).differentiableOn, ?_⟩⟩
  ext z
  simp

theorem IsAlgSet.isAnalyticGerm {X : Set (Cn n)} (hX : IsAlgSet X) (z₀ : Cn n) :
    (SetGerm.ofSet X : SetGerm n z₀).IsAnalyticGerm :=
  ⟨Set.univ, X, Set.mem_univ z₀, hX.isAnalyticSet, rfl⟩

theorem IsAlgSet.isClosed {X : Set (Cn n)} (hX : IsAlgSet X) : IsClosed X := by
  obtain ⟨k, P, rfl⟩ := hX
  have heq : {z : Cn n | ∀ i : Fin k, polyEvalCn (P i) z = 0} =
      ⋂ i : Fin k, (polyEvalCn (P i)) ⁻¹' {(0 : ℂ)} := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_polyEvalCn (P i))

theorem isHomogAlgSet_empty (n : ℕ) : IsHomogAlgSet (∅ : Set (Cn n)) := by
  refine ⟨1, fun _ => 1, fun _ => 0, fun _ => MvPolynomial.isHomogeneous_one _ _, ?_⟩
  ext z; simp

theorem isHomogAlgSet_univ (n : ℕ) : IsHomogAlgSet (Set.univ : Set (Cn n)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  ext z; simp

theorem isHomogAlgSet_singleton_zero (n : ℕ) : IsHomogAlgSet ({(0 : Cn n)} : Set (Cn n)) := by
  refine ⟨n, fun i => MvPolynomial.X i, fun _ => 1, fun i => MvPolynomial.isHomogeneous_X _ i, ?_⟩
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, polyEvalCn_X]
  constructor
  · rintro rfl i; simp
  · intro hz; exact Cn.ext hz

theorem isHomogAlgSet_submodule (S : Submodule ℂ (Cn n)) :
    IsHomogAlgSet (S : Set (Cn n)) := by
  obtain ⟨ℓ, hS⟩ := AnalyticGerms.submodule_eq_iInf_ker_linear S rfl
  let s := n - Module.finrank ℂ S
  refine ⟨s, fun i => ∑ j : Fin n, MvPolynomial.C (ℓ i (Cn.e j)) * MvPolynomial.X j,
    fun _ => 1, fun i => ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ => ?_
    exact MvPolynomial.isHomogeneous_C_mul_X _ j
  · have hlin : ∀ (i : Fin s) (z : Cn n),
        polyEvalCn (∑ j : Fin n, MvPolynomial.C (ℓ i (Cn.e j)) * MvPolynomial.X j) z = ℓ i z := by
      intro i z
      have hdecomp : z = ∑ j : Fin n, z j • Cn.e j := cn_eq_sum_smul_e z
      conv_rhs => rw [hdecomp, map_sum]
      simp only [polyEvalCn_sum, polyEvalCn_mul, polyEvalCn_C, polyEvalCn_X, map_smul,
        smul_eq_mul, mul_comm]
    ext z
    have hzS := Set.ext_iff.mp hS z
    change z ∈ (S : Set (Cn n)) ↔ _
    rw [hzS]
    simp only [Set.mem_setOf_eq]
    exact forall_congr' fun i => by rw [hlin i z]

theorem IsAlgSet.inter {X₁ X₂ : Set (Cn n)} (h₁ : IsAlgSet X₁) (h₂ : IsAlgSet X₂) :
    IsAlgSet (X₁ ∩ X₂) := by
  obtain ⟨k₁, P₁, rfl⟩ := h₁
  obtain ⟨k₂, P₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.append P₁ P₂, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h₁z, h₂z⟩ i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using h₁z i₁
    · simpa [Fin.append_right] using h₂z i₂
  · intro hz
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · simpa [Fin.append_left] using hz (Fin.castAdd k₂ i₁)
    · simpa [Fin.append_right] using hz (Fin.natAdd k₁ i₂)

theorem IsHomogAlgSet.inter {X₁ X₂ : Set (Cn n)} (h₁ : IsHomogAlgSet X₁)
    (h₂ : IsHomogAlgSet X₂) : IsHomogAlgSet (X₁ ∩ X₂) := by
  rw [isHomogAlgSet_iff_isAlgSet_and_cone]
  refine ⟨h₁.isAlgSet.inter h₂.isAlgSet, fun c z ⟨hz₁, hz₂⟩ => ?_⟩
  exact ⟨h₁.smul_mem c hz₁, h₂.smul_mem c hz₂⟩

theorem IsAlgSet.union {X₁ X₂ : Set (Cn n)} (h₁ : IsAlgSet X₁) (h₂ : IsAlgSet X₂) :
    IsAlgSet (X₁ ∪ X₂) := by
  obtain ⟨k₁, P₁, rfl⟩ := h₁
  obtain ⟨k₂, P₂, rfl⟩ := h₂
  refine ⟨k₁ * k₂,
    fun idx => P₁ (finProdFinEquiv.symm idx).1 * P₂ (finProdFinEquiv.symm idx).2, ?_⟩
  ext z
  simp only [Set.mem_union, Set.mem_setOf_eq, polyEvalCn_mul, mul_eq_zero]
  constructor
  · rintro (h₁z | h₂z) idx
    · exact Or.inl (h₁z _)
    · exact Or.inr (h₂z _)
  · intro hz
    by_cases h₁z : ∀ i₁, polyEvalCn (P₁ i₁) z = 0
    · exact Or.inl h₁z
    · obtain ⟨i₁, hi₁⟩ := Classical.not_forall.mp h₁z
      right
      intro i₂
      have hm := hz (finProdFinEquiv (i₁, i₂))
      simp only [Equiv.symm_apply_apply] at hm
      exact hm.resolve_left hi₁

theorem IsHomogAlgSet.union {X₁ X₂ : Set (Cn n)} (h₁ : IsHomogAlgSet X₁)
    (h₂ : IsHomogAlgSet X₂) : IsHomogAlgSet (X₁ ∪ X₂) := by
  rw [isHomogAlgSet_iff_isAlgSet_and_cone]
  refine ⟨h₁.isAlgSet.union h₂.isAlgSet, fun c z hz => ?_⟩
  rcases hz with hz₁ | hz₂
  · exact Or.inl (h₁.smul_mem c hz₁)
  · exact Or.inr (h₂.smul_mem c hz₂)

theorem IsHomogAlgSet.preimage_linearMap {m : ℕ} (T : Cn n →ₗ[ℂ] Cn m)
    {X : Set (Cn m)} (hX : IsHomogAlgSet X) : IsHomogAlgSet (T ⁻¹' X) := by
  rw [isHomogAlgSet_iff_isAlgSet_and_cone]
  obtain ⟨k, P, hX_eq⟩ := hX.isAlgSet
  refine ⟨⟨k, fun i => MvPolynomial.aeval
      (fun r : Fin m => ∑ j : Fin n, MvPolynomial.C (T (Cn.e j) r) * MvPolynomial.X j) (P i),
      ?_⟩, fun c z hz => ?_⟩
  · have hcomp : ∀ (Q : MvPolynomial (Fin m) ℂ) (z : Cn n),
        polyEvalCn (MvPolynomial.aeval
          (fun r : Fin m => ∑ j : Fin n, MvPolynomial.C (T (Cn.e j) r) * MvPolynomial.X j) Q) z =
        polyEvalCn Q (T z) := by
      intro Q z
      have hcoord : ∀ r : Fin m,
          (∑ j : Fin n, T (Cn.e j) r * z j) = T z r := by
        intro r
        have hdecomp : z = ∑ j : Fin n, z j • Cn.e j := cn_eq_sum_smul_e z
        conv_rhs => rw [hdecomp, map_sum]
        simp [Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      induction Q using MvPolynomial.induction_on with
      | C a => ?_
      | add p q hp hq => ?_
      | mul_X p r hp => ?_
      · simp [polyEvalCn]
      · simp only [map_add, polyEvalCn_add, hp, hq]
      · simp only [map_mul, polyEvalCn_mul, hp, MvPolynomial.aeval_X, polyEvalCn_X,
          polyEvalCn_sum, polyEvalCn_C]
        rw [hcoord r]
    ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hcomp]
    rw [hX_eq]
    rfl
  · change T (c • z) ∈ X
    rw [map_smul]
    exact hX.smul_mem c hz

theorem IsHomogAlgSet.image_linearEquiv (T : Cn n ≃ₗ[ℂ] Cn n)
    {X : Set (Cn n)} (hX : IsHomogAlgSet X) : IsHomogAlgSet (T '' X) := by
  have heq : (T '' X : Set (Cn n)) = T.symm ⁻¹' X := by
    ext w
    exact ⟨fun ⟨z, hz, hTz⟩ => by simpa [← hTz] using hz,
      fun hw => ⟨T.symm w, hw, T.apply_symm_apply w⟩⟩
  rw [heq]
  exact hX.preimage_linearMap T.symm.toLinearMap

end AlgebraicSets

/-! ### 2. Projective algebraic sets, cone intersections, and projective dimension -/

section ProjectiveSets

variable {n : ℕ}

/-- `Y ⊆ ℙ(ℂⁿ)` is a projective algebraic set if it is the common zero locus of finitely many
homogeneous polynomials in `ℂ[z₁, …, zₙ]`. -/
def IsProjAlgSet (Y : Set (ProjCn n)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) ℂ) (d : Fin k → ℕ),
    (∀ i : Fin k, (P i).IsHomogeneous (d i)) ∧
    Y = {y : ProjCn n | ∀ i : Fin k, polyEvalCn (P i) y.rep = 0}

theorem rep_mem_submodule (y : ProjCn n) : y.rep ∈ y.submodule := by
  let yP : Projectivization ℂ (Cn n) := y
  change Projectivization.rep yP ∈ Projectivization.submodule yP
  rw [Projectivization.submodule_eq]
  exact Submodule.mem_span_singleton_self _

theorem mem_projOfSet_of_isHomogAlgSet {X : Set (Cn n)} (hX : IsHomogAlgSet X) (y : ProjCn n) :
    y ∈ projOfSet X ↔ y.rep ∈ X :=
  mem_projOfSet_of_cone (fun c _ z hz => hX.smul_mem c hz) y

theorem IsHomogAlgSet.projOfSet_isProjAlgSet {X : Set (Cn n)} (hX : IsHomogAlgSet X) :
    IsProjAlgSet (projOfSet X) := by
  obtain ⟨k, P, d, hhom, rfl⟩ := hX
  refine ⟨k, P, d, hhom, ?_⟩
  ext y
  rw [mem_projOfSet_of_isHomogAlgSet ⟨k, P, d, hhom, rfl⟩ y]
  rfl

/-- `Y ⊆ ℙ(ℂⁿ)` is projective algebraic iff `Y = ℙ(X)` for some homogeneous complex algebraic
subset `X ⊆ ℂⁿ`. -/
theorem isProjAlgSet_iff_exists_isHomogAlgSet {Y : Set (ProjCn n)} :
    IsProjAlgSet Y ↔ ∃ X : Set (Cn n), IsHomogAlgSet X ∧ Y = projOfSet X := by
  constructor
  · rintro ⟨k, P, d, hhom, rfl⟩
    let X : Set (Cn n) := {z : Cn n | ∀ i : Fin k, polyEvalCn (P i) z = 0}
    have hX : IsHomogAlgSet X := ⟨k, P, d, hhom, rfl⟩
    refine ⟨X, hX, ?_⟩
    ext y
    rw [mem_projOfSet_of_isHomogAlgSet hX y]
    rfl
  · rintro ⟨X, hX, rfl⟩
    exact hX.projOfSet_isProjAlgSet

theorem isProjAlgSet_empty (n : ℕ) : IsProjAlgSet (∅ : Set (ProjCn n)) := by
  rw [← projOfSet_empty n]
  exact (isHomogAlgSet_empty n).projOfSet_isProjAlgSet

theorem isProjAlgSet_univ (n : ℕ) : IsProjAlgSet (Set.univ : Set (ProjCn n)) := by
  have heq : projOfSet (Set.univ : Set (Cn n)) = Set.univ := by
    ext y
    simp only [projOfSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨y.rep, y.rep_nonzero, trivial, y.mk_rep⟩
  rw [← heq]
  exact (isHomogAlgSet_univ n).projOfSet_isProjAlgSet

theorem isProjAlgSet_submodule (S : Submodule ℂ (Cn n)) :
    IsProjAlgSet (projOfSet (S : Set (Cn n))) :=
  (isHomogAlgSet_submodule S).projOfSet_isProjAlgSet

theorem affineCone_projOfSet_eq_sdiff_zero {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X) :
    affineCone (projOfSet X) = X \ {(0 : Cn n)} := by
  ext z
  simp only [affineCone, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz0, hz⟩
    rw [mem_projOfSet_of_cone hcone] at hz
    have hspan : (ProjCn.mk z hz0).rep ∈ (ProjCn.mk z hz0).submodule :=
      rep_mem_submodule _
    have hz_mem : (ProjCn.mk z hz0).rep ∈ ℂ ∙ z := by
      have : (ProjCn.mk z hz0).submodule = Submodule.span ℂ {z} := by
        simpa [ProjCn.submodule, ProjCn.mk] using Projectivization.submodule_mk ℂ z hz0
      rwa [this] at hspan
    rw [Submodule.mem_span_singleton] at hz_mem
    obtain ⟨c, hc⟩ := hz_mem
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact (ProjCn.mk z hz0).rep_nonzero hc.symm
    have hz_eq : z = c⁻¹ • (ProjCn.mk z hz0).rep := by
      rw [← hc, inv_smul_smul₀ hc0]
    exact ⟨hz_eq ▸ hcone c⁻¹ (inv_ne_zero hc0) _ hz, hz0⟩
  · rintro ⟨hzX, hz0⟩
    exact ⟨hz0, z, hz0, hzX, rfl⟩

theorem projOfSet_inter_of_cone {X₁ X₂ : Set (Cn n)}
    (hcone₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁, c • z ∈ X₁)
    (hcone₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₂, c • z ∈ X₂) :
    projOfSet (X₁ ∩ X₂) = projOfSet X₁ ∩ projOfSet X₂ := by
  have hcone₁₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁ ∩ X₂, c • z ∈ X₁ ∩ X₂ :=
    fun c hc z ⟨hz₁, hz₂⟩ => ⟨hcone₁ c hc z hz₁, hcone₂ c hc z hz₂⟩
  ext y
  rw [Set.mem_inter_iff, mem_projOfSet_of_cone hcone₁₂,
    mem_projOfSet_of_cone hcone₁, mem_projOfSet_of_cone hcone₂]
  rfl

theorem projOfSet_union (X₁ X₂ : Set (Cn n)) :
    projOfSet (X₁ ∪ X₂) = projOfSet X₁ ∪ projOfSet X₂ := by
  ext y
  simp only [projOfSet, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, hv1 | hv2, rfl⟩
    · exact Or.inl ⟨v, hv, hv1, rfl⟩
    · exact Or.inr ⟨v, hv, hv2, rfl⟩
  · rintro (⟨v, hv, hv1, rfl⟩ | ⟨v, hv, hv2, rfl⟩)
    · exact ⟨v, hv, Or.inl hv1, rfl⟩
    · exact ⟨v, hv, Or.inr hv2, rfl⟩

theorem IsProjAlgSet.inter {Y₁ Y₂ : Set (ProjCn n)} (h₁ : IsProjAlgSet Y₁)
    (h₂ : IsProjAlgSet Y₂) : IsProjAlgSet (Y₁ ∩ Y₂) := by
  obtain ⟨X₁, hX₁, rfl⟩ := isProjAlgSet_iff_exists_isHomogAlgSet.mp h₁
  obtain ⟨X₂, hX₂, rfl⟩ := isProjAlgSet_iff_exists_isHomogAlgSet.mp h₂
  rw [← projOfSet_inter_of_cone (fun c _ z hz => hX₁.smul_mem c hz)
    (fun c _ z hz => hX₂.smul_mem c hz)]
  exact (hX₁.inter hX₂).projOfSet_isProjAlgSet

theorem IsProjAlgSet.union {Y₁ Y₂ : Set (ProjCn n)} (h₁ : IsProjAlgSet Y₁)
    (h₂ : IsProjAlgSet Y₂) : IsProjAlgSet (Y₁ ∪ Y₂) := by
  obtain ⟨X₁, hX₁, rfl⟩ := isProjAlgSet_iff_exists_isHomogAlgSet.mp h₁
  obtain ⟨X₂, hX₂, rfl⟩ := isProjAlgSet_iff_exists_isHomogAlgSet.mp h₂
  rw [← projOfSet_union]
  exact (hX₁.union hX₂).projOfSet_isProjAlgSet

/-- Cone property equivalence `ℙ(X₁) ∩ ℙ(X₂) = ∅ ↔ X₁ ∩ X₂ ⊆ {0}` (and `= {0}` when `0 ∈ X₁ ∩ X₂`),
serving `c87:aux:W6-admissible-exist` Step 3 and `c87:aux:W6-good-generic`. -/
theorem projOfSet_inter_eq_empty_iff_of_cone {X₁ X₂ : Set (Cn n)}
    (hcone₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁, c • z ∈ X₁)
    (hcone₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₂, c • z ∈ X₂) :
    projOfSet X₁ ∩ projOfSet X₂ = ∅ ↔ X₁ ∩ X₂ ⊆ {(0 : Cn n)} := by
  rw [← projOfSet_inter_of_cone hcone₁ hcone₂]
  constructor
  · intro hemp z ⟨hz₁, hz₂⟩
    rw [Set.mem_singleton_iff]
    by_contra hz0
    have hmem : ProjCn.mk z hz0 ∈ projOfSet (X₁ ∩ X₂) := ⟨z, hz0, ⟨hz₁, hz₂⟩, rfl⟩
    rw [hemp] at hmem
    exact hmem
  · intro hsub
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hv12, _⟩
    exact hv (Set.mem_singleton_iff.mp (hsub hv12))

theorem projOfSet_inter_eq_empty_iff_eq_zero_of_cone {X₁ X₂ : Set (Cn n)}
    (hcone₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁, c • z ∈ X₁)
    (hcone₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₂, c • z ∈ X₂)
    (h0₁ : (0 : Cn n) ∈ X₁) (h0₂ : (0 : Cn n) ∈ X₂) :
    projOfSet X₁ ∩ projOfSet X₂ = ∅ ↔ X₁ ∩ X₂ = {(0 : Cn n)} := by
  rw [projOfSet_inter_eq_empty_iff_of_cone hcone₁ hcone₂]
  exact ⟨fun h => Set.Subset.antisymm h (Set.singleton_subset_iff.mpr ⟨h0₁, h0₂⟩),
    fun h => h.subset⟩

theorem IsProjAlgSet.isClosed {Y : Set (ProjCn n)} (hY : IsProjAlgSet Y) : IsClosed Y := by
  obtain ⟨X, hX, rfl⟩ := isProjAlgSet_iff_exists_isHomogAlgSet.mp hY
  rw [← isSeqClosed_iff_isClosed]
  intro seq y hseq_mem hseq_lim
  rw [mem_projOfSet_of_isHomogAlgSet hX]
  let toProj : ProjCn n → (Cn n →L[ℂ] Cn n) := fun z => subspaceProj z.submodule
  have hcont : Continuous toProj := continuous_induced_dom
  have hlim_proj : Filter.Tendsto (fun m => toProj (seq m) y.rep) Filter.atTop
      (𝓝 (toProj y y.rep)) :=
    ((ContinuousLinearMap.apply ℂ (Cn n) y.rep).continuous.tendsto _).comp
      (Filter.Tendsto.comp (hcont.tendsto y) hseq_lim)
  have htoProj_y : toProj y y.rep = y.rep :=
    Submodule.starProjection_eq_self_iff.mpr (rep_mem_submodule y)
  rw [htoProj_y] at hlim_proj
  have hmem_X : ∀ m : ℕ, toProj (seq m) y.rep ∈ X := by
    intro m
    have hsm : (seq m).submodule.starProjection y.rep ∈ (seq m).submodule :=
      Submodule.starProjection_apply_mem _ _
    change toProj (seq m) y.rep ∈ (seq m).submodule at hsm
    have hspan : (seq m).submodule = Submodule.span ℂ {(seq m).rep} := by
      have hm := Projectivization.submodule_eq (seq m)
      simpa [ProjCn.submodule, ProjCn.rep] using hm
    rw [hspan, Submodule.mem_span_singleton] at hsm
    obtain ⟨c, hc⟩ := hsm
    rw [← hc]
    exact hX.smul_mem c ((mem_projOfSet_of_isHomogAlgSet hX (seq m)).mp (hseq_mem m))
  exact hX.isAlgSet.isClosed.mem_of_tendsto hlim_proj (Filter.Eventually.of_forall hmem_X)

/-- `y ∈ Y` is a `d`-dimensional complex manifold point of `Y ⊆ ℙ(ℂⁿ)` if `affineCone Y` is a
`(d + 1)`-dimensional embedded complex manifold at `y.rep`. -/
def IsProjManifoldAt (d : ℕ) (Y : Set (ProjCn n)) (y : ProjCn n) : Prop :=
  y ∈ Y ∧ IsComplexManifoldAt (d + 1) (affineCone Y) y.rep

theorem IsProjManifoldAt.isProjSmoothPoint {d : ℕ} {Y : Set (ProjCn n)} {y : ProjCn n}
    (h : IsProjManifoldAt d Y y) : IsProjSmoothPoint Y y :=
  ⟨h.1, d + 1, Nat.succ_pos d, h.2⟩

theorem IsProjManifoldAt.le_ambient {d : ℕ} {Y : Set (ProjCn n)} {y : ProjCn n}
    (h : IsProjManifoldAt d Y y) : d + 1 ≤ n :=
  h.2.le_ambient

/-- Complex dimension of a projective subset `Y ⊆ ℙ(ℂⁿ)` in `WithBot ℕ` (`⊥` when `Y` has no
complex manifold points, in particular `⊥` on `∅`). -/
noncomputable def projDimWithBot (Y : Set (ProjCn n)) : WithBot ℕ :=
  sSup ((fun d : ℕ => (d : WithBot ℕ)) '' {d : ℕ | ∃ y ∈ Y, IsProjManifoldAt d Y y})

/-- `ℕ`-valued dimension of `Y ⊆ ℙ(ℂⁿ)` (`0` when `Y` has no complex manifold points). -/
noncomputable def projDim (Y : Set (ProjCn n)) : ℕ :=
  sSup {d : ℕ | ∃ y ∈ Y, IsProjManifoldAt d Y y}

@[simp] theorem projDimWithBot_empty (n : ℕ) :
    projDimWithBot (∅ : Set (ProjCn n)) = ⊥ := by
  simp [projDimWithBot]

theorem bddAbove_projManifold (Y : Set (ProjCn n)) :
    BddAbove {d : ℕ | ∃ y ∈ Y, IsProjManifoldAt d Y y} :=
  ⟨n, fun d (hd : ∃ y ∈ Y, IsProjManifoldAt d Y y) => by
    obtain ⟨_, _, hy⟩ := hd
    exact Nat.le_of_succ_le hy.le_ambient⟩

/-- For a bounded set `S ⊆ ℕ`, `sSup (↑'' S) = ↑m` in `WithBot ℕ` iff `m` is the greatest element
of `S`. -/
theorem sSup_coe_image_eq_coe_iff {S : Set ℕ} (hS : BddAbove S) (m : ℕ) :
    sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = (m : WithBot ℕ) ↔ IsGreatest S m := by
  have himg : ∀ k : ℕ, IsGreatest S k →
      IsGreatest ((fun d : ℕ => (d : WithBot ℕ)) '' S) (k : WithBot ℕ) := fun k hk =>
    ⟨⟨k, hk.1, rfl⟩, by
      rintro _ ⟨j, hj, rfl⟩
      exact WithBot.coe_le_coe.mpr (hk.2 hj)⟩
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty, csSup_empty] at h
      exact WithBot.bot_ne_coe h
    have hG : IsGreatest S (sSup S) := ⟨Nat.sSup_mem hne hS, fun k hk => le_csSup hS hk⟩
    rw [(himg _ hG).csSup_eq] at h
    have hm : sSup S = m := by exact_mod_cast h
    rw [← hm]
    exact hG
  · intro hG
    exact (himg m hG).csSup_eq

/-- `[p].rep` is a nonzero multiple of `p`. -/
theorem rep_mk_eq_smul (p : Cn n) (hp : p ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (ProjCn.mk p hp).rep = c • p := by
  have h : ProjCn.mk (ProjCn.mk p hp).rep (ProjCn.rep_nonzero _) = ProjCn.mk p hp :=
    ProjCn.mk_rep _
  unfold ProjCn.mk at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  exact ⟨(a : ℂ), a.ne_zero, by rw [← Units.smul_def]; exact ha.symm⟩

theorem affineCone_smul_mem (Y : Set (ProjCn n)) {c : ℂ} (hc : c ≠ 0) {z : Cn n}
    (hz : z ∈ affineCone Y) : c • z ∈ affineCone Y := by
  obtain ⟨hz0, hzY⟩ := hz
  refine ⟨smul_ne_zero hc hz0, ?_⟩
  have hmk : ProjCn.mk (c • z) (smul_ne_zero hc hz0) = ProjCn.mk z hz0 := by
    unfold ProjCn.mk
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc, rfl⟩
  rw [hmk]
  exact hzY

theorem projDimWithBot_eq_coe_projDim_of_ne_bot {Y : Set (ProjCn n)}
    (hne : projDimWithBot Y ≠ ⊥) :
    projDimWithBot Y = (projDim Y : WithBot ℕ) := by
  let S : Set ℕ := {d : ℕ | ∃ y ∈ Y, IsProjManifoldAt d Y y}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have himg : ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]; exact hemp
    have hbot : projDimWithBot Y = ⊥ := by
      unfold projDimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ⊥
      rw [himg, csSup_empty]
    exact hne hbot
  have hS_bdd : BddAbove S := ⟨n, fun _ ⟨_, _, hd⟩ => Nat.le_of_succ_le hd.le_ambient⟩
  have hmax : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hdim_def : projDim Y = sSup S := rfl
  rw [hdim_def]
  apply le_antisymm
  · unfold projDimWithBot
    refine csSup_le' ?_
    rintro _ ⟨d, hd, rfl⟩
    exact WithBot.coe_le_coe.mpr (le_csSup hS_bdd hd)
  · unfold projDimWithBot
    refine le_csSup ?_ ⟨sSup S, hmax, rfl⟩
    refine ⟨(n : WithBot ℕ), ?_⟩
    rintro _ ⟨d, ⟨_, _, hd⟩, rfl⟩
    exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le hd.le_ambient)

end ProjectiveSets

/-! ### 3. Uniqueness of manifold dimension and cone-to-projective dimension bridge -/

section DimensionBridge

variable {n : ℕ}

/-- Every `d`-dimensional complex manifold point `p` of `X` witnesses `HasDimNear d` at `p`. -/
theorem bddAbove_hasDimNear {z₀ : Cn n} (V : SetGerm n z₀) :
    BddAbove {d : ℕ | V.HasDimNear d} :=
  ⟨n, fun d (hd : V.HasDimNear d) => hd.le_ambient⟩

theorem isComplexManifoldAt_hasDimNear {d : ℕ} {X : Set (Cn n)} {p : Cn n}
    (h : IsComplexManifoldAt d X p) :
    (SetGerm.ofSet X : SetGerm n p).HasDimNear d :=
  fun _ _ hpU => ⟨p, ⟨h.1, hpU⟩, h⟩

/-- If `X` is a `d₁`-dimensional complex manifold at `p` (with chart `W₁`) and a `d₂`-dimensional
complex manifold at any `q ∈ X ∩ W₁`, then `d₁ = d₂`. -/
theorem eq_dim_of_isComplexManifoldAt_nhd {d₁ d₂ : ℕ} {X : Set (Cn n)} {p q : Cn n}
    {W₁ : Set (Cn n)} {O₁ : Set (Cn d₁)} {φ₁ : Cn d₁ → Cn n} {ψ₁ : Cn n → Cn d₁}
    (hW₁o : IsOpen W₁) (hpW₁ : p ∈ W₁) (hO₁o : IsOpen O₁)
    (hφ₁ : DifferentiableOn ℂ φ₁ O₁) (hψ₁ : DifferentiableOn ℂ ψ₁ W₁)
    (himg₁ : φ₁ '' O₁ = X ∩ W₁) (hleft₁ : ∀ u ∈ O₁, ψ₁ (φ₁ u) = u)
    (hqX : q ∈ X) (hqW₁ : q ∈ W₁) (h₂ : IsComplexManifoldAt d₂ X q) :
    d₁ = d₂ := by
  obtain ⟨_, W₂, O₂, φ₂, ψ₂, hW₂o, hqW₂, hO₂o, hφ₂, hψ₂, himg₂, hleft₂⟩ := h₂
  have hq₁ : q ∈ φ₁ '' O₁ := by rw [himg₁]; exact ⟨hqX, hqW₁⟩
  have hq₂ : q ∈ φ₂ '' O₂ := by rw [himg₂]; exact ⟨hqX, hqW₂⟩
  obtain ⟨u₁, hu₁O, hu₁_eq⟩ := hq₁
  obtain ⟨u₂, hu₂O, hu₂_eq⟩ := hq₂
  have hψ₁_at : DifferentiableAt ℂ ψ₁ q := hψ₁.differentiableAt (hW₁o.mem_nhds hqW₁)
  have hψ₂_at : DifferentiableAt ℂ ψ₂ q := hψ₂.differentiableAt (hW₂o.mem_nhds hqW₂)
  have hφ₁_at : DifferentiableAt ℂ φ₁ u₁ := hφ₁.differentiableAt (hO₁o.mem_nhds hu₁O)
  have hφ₂_at : DifferentiableAt ℂ φ₂ u₂ := hφ₂.differentiableAt (hO₂o.mem_nhds hu₂O)
  have hψ₁u₁ : ψ₁ q = u₁ := by rw [← hu₁_eq, hleft₁ u₁ hu₁O]
  have hψ₂u₂ : ψ₂ q = u₂ := by rw [← hu₂_eq, hleft₂ u₂ hu₂O]
  have hfderiv_id₁ : (fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₁ u₁) =
      ContinuousLinearMap.id ℂ (Cn d₁) := by
    have hcomp : (ψ₁ ∘ φ₁) =ᶠ[𝓝 u₁] id :=
      Filter.eventually_of_mem (hO₁o.mem_nhds hu₁O) fun u hu => hleft₁ u hu
    have h1 : HasFDerivAt (ψ₁ ∘ φ₁) ((fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₁ u₁)) u₁ := by
      have hψ₁' : HasFDerivAt ψ₁ (fderiv ℂ ψ₁ q) (φ₁ u₁) := by
        rw [hu₁_eq]; exact hψ₁_at.hasFDerivAt
      exact hψ₁'.comp u₁ hφ₁_at.hasFDerivAt
    have h2 : HasFDerivAt (id : Cn d₁ → Cn d₁) (ContinuousLinearMap.id ℂ (Cn d₁)) u₁ :=
      (ContinuousLinearMap.id ℂ (Cn d₁)).hasFDerivAt
    exact (hcomp.hasFDerivAt_iff.mp h1).unique h2
  have hfderiv_id₂ : (fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₂ u₂) =
      ContinuousLinearMap.id ℂ (Cn d₂) := by
    have hcomp : (ψ₂ ∘ φ₂) =ᶠ[𝓝 u₂] id :=
      Filter.eventually_of_mem (hO₂o.mem_nhds hu₂O) fun u hu => hleft₂ u hu
    have h1 : HasFDerivAt (ψ₂ ∘ φ₂) ((fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₂ u₂)) u₂ := by
      have hψ₂' : HasFDerivAt ψ₂ (fderiv ℂ ψ₂ q) (φ₂ u₂) := by
        rw [hu₂_eq]; exact hψ₂_at.hasFDerivAt
      exact hψ₂'.comp u₂ hφ₂_at.hasFDerivAt
    have h2 : HasFDerivAt (id : Cn d₂ → Cn d₂) (ContinuousLinearMap.id ℂ (Cn d₂)) u₂ :=
      (ContinuousLinearMap.id ℂ (Cn d₂)).hasFDerivAt
    exact (hcomp.hasFDerivAt_iff.mp h1).unique h2
  have hinj₁ : Function.Injective (fderiv ℂ φ₁ u₁ : Cn d₁ →ₗ[ℂ] Cn n) := by
    intro v₁ v₂ hv
    have := congrArg (fderiv ℂ ψ₁ q) hv
    simpa [← ContinuousLinearMap.comp_apply, hfderiv_id₁] using this
  have hinj₂ : Function.Injective (fderiv ℂ φ₂ u₂ : Cn d₂ →ₗ[ℂ] Cn n) := by
    intro v₁ v₂ hv
    have := congrArg (fderiv ℂ ψ₂ q) hv
    simpa [← ContinuousLinearMap.comp_apply, hfderiv_id₂] using this
  have hcomp₂₁ : (φ₁ ∘ ψ₁ ∘ φ₂) =ᶠ[𝓝 u₂] φ₂ := by
    have hφ₂_pre : φ₂ ⁻¹' W₁ ∈ 𝓝 u₂ :=
      hφ₂_at.continuousAt.preimage_mem_nhds (by rw [hu₂_eq]; exact hW₁o.mem_nhds hqW₁)
    refine Filter.eventually_of_mem (Filter.inter_mem (hO₂o.mem_nhds hu₂O) hφ₂_pre)
      fun u ⟨huO₂, huW₁⟩ => ?_
    have hmem : φ₂ u ∈ X ∩ W₁ := ⟨(himg₂.subset (Set.mem_image_of_mem φ₂ huO₂)).1, huW₁⟩
    rw [← himg₁] at hmem
    obtain ⟨v, hvO₁, hv_eq⟩ := hmem
    dsimp only [Function.comp]
    rw [← hv_eq, hleft₁ v hvO₁]
  have hfd₂₁ : (fderiv ℂ φ₁ u₁).comp ((fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₂ u₂)) =
      fderiv ℂ φ₂ u₂ := by
    have hA : HasFDerivAt (ψ₁ ∘ φ₂) ((fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₂ u₂)) u₂ := by
      have hψ₁' : HasFDerivAt ψ₁ (fderiv ℂ ψ₁ q) (φ₂ u₂) := by
        rw [hu₂_eq]; exact hψ₁_at.hasFDerivAt
      exact hψ₁'.comp u₂ hφ₂_at.hasFDerivAt
    have hB : HasFDerivAt (φ₁ ∘ (ψ₁ ∘ φ₂))
        ((fderiv ℂ φ₁ u₁).comp ((fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₂ u₂))) u₂ := by
      have hφ₁' : HasFDerivAt φ₁ (fderiv ℂ φ₁ u₁) ((ψ₁ ∘ φ₂) u₂) := by
        dsimp [Function.comp]; rw [hu₂_eq, hψ₁u₁]; exact hφ₁_at.hasFDerivAt
      exact hφ₁'.comp u₂ hA
    exact (hcomp₂₁.hasFDerivAt_iff.mp hB).unique hφ₂_at.hasFDerivAt
  have hle₂₁ : d₂ ≤ d₁ := by
    have hinj : Function.Injective
        (((fderiv ℂ ψ₁ q).comp (fderiv ℂ φ₂ u₂) : Cn d₂ →ₗ[ℂ] Cn d₁)) := by
      intro x y hxy
      apply hinj₂
      have := congrArg (fderiv ℂ φ₁ u₁) hxy
      simpa [← ContinuousLinearMap.comp_apply, hfd₂₁] using this
    simpa [Cn] using LinearMap.finrank_le_finrank_of_injective hinj
  have hcomp₁₂ : (φ₂ ∘ ψ₂ ∘ φ₁) =ᶠ[𝓝 u₁] φ₁ := by
    have hφ₁_pre : φ₁ ⁻¹' W₂ ∈ 𝓝 u₁ :=
      hφ₁_at.continuousAt.preimage_mem_nhds (by rw [hu₁_eq]; exact hW₂o.mem_nhds hqW₂)
    refine Filter.eventually_of_mem (Filter.inter_mem (hO₁o.mem_nhds hu₁O) hφ₁_pre)
      fun u ⟨huO₁, huW₂⟩ => ?_
    have hmem : φ₁ u ∈ X ∩ W₂ := ⟨(himg₁.subset (Set.mem_image_of_mem φ₁ huO₁)).1, huW₂⟩
    rw [← himg₂] at hmem
    obtain ⟨v, hvO₂, hv_eq⟩ := hmem
    dsimp only [Function.comp]
    rw [← hv_eq, hleft₂ v hvO₂]
  have hfd₁₂ : (fderiv ℂ φ₂ u₂).comp ((fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₁ u₁)) =
      fderiv ℂ φ₁ u₁ := by
    have hA : HasFDerivAt (ψ₂ ∘ φ₁) ((fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₁ u₁)) u₁ := by
      have hψ₂' : HasFDerivAt ψ₂ (fderiv ℂ ψ₂ q) (φ₁ u₁) := by
        rw [hu₁_eq]; exact hψ₂_at.hasFDerivAt
      exact hψ₂'.comp u₁ hφ₁_at.hasFDerivAt
    have hB : HasFDerivAt (φ₂ ∘ (ψ₂ ∘ φ₁))
        ((fderiv ℂ φ₂ u₂).comp ((fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₁ u₁))) u₁ := by
      have hφ₂' : HasFDerivAt φ₂ (fderiv ℂ φ₂ u₂) ((ψ₂ ∘ φ₁) u₁) := by
        dsimp [Function.comp]; rw [hu₁_eq, hψ₂u₂]; exact hφ₂_at.hasFDerivAt
      exact hφ₂'.comp u₁ hA
    exact (hcomp₁₂.hasFDerivAt_iff.mp hB).unique hφ₁_at.hasFDerivAt
  have hle₁₂ : d₁ ≤ d₂ := by
    have hinj : Function.Injective
        (((fderiv ℂ ψ₂ q).comp (fderiv ℂ φ₁ u₁) : Cn d₁ →ₗ[ℂ] Cn d₂)) := by
      intro x y hxy
      apply hinj₁
      have := congrArg (fderiv ℂ φ₂ u₂) hxy
      simpa [← ContinuousLinearMap.comp_apply, hfd₁₂] using this
    simpa [Cn] using LinearMap.finrank_le_finrank_of_injective hinj
  omega

theorem IsComplexManifoldAt.unique_dim {d₁ d₂ : ℕ} {X : Set (Cn n)} {p : Cn n}
    (h₁ : IsComplexManifoldAt d₁ X p) (h₂ : IsComplexManifoldAt d₂ X p) : d₁ = d₂ := by
  obtain ⟨hpX, W₁, O₁, φ₁, ψ₁, hW₁o, hpW₁, hO₁o, hφ₁, hψ₁, himg₁, hleft₁⟩ := h₁
  exact eq_dim_of_isComplexManifoldAt_nhd hW₁o hpW₁ hO₁o hφ₁ hψ₁ himg₁ hleft₁ hpX hpW₁ h₂

theorem IsComplexManifoldAt.eq_of_hasDimNear {d₁ d₂ : ℕ} {X : Set (Cn n)} {p : Cn n}
    (h₁ : IsComplexManifoldAt d₁ X p) (h₂ : (SetGerm.ofSet X : SetGerm n p).HasDimNear d₂) :
    d₁ = d₂ := by
  obtain ⟨_, W₁, O₁, φ₁, ψ₁, hW₁o, hpW₁, hO₁o, hφ₁, hψ₁, himg₁, hleft₁⟩ := h₁
  rw [SetGerm.hasDimNear_ofSet] at h₂
  obtain ⟨q, ⟨hqX, hqW₁⟩, hq_man⟩ := h₂ W₁ hW₁o hpW₁
  exact eq_dim_of_isComplexManifoldAt_nhd hW₁o hpW₁ hO₁o hφ₁ hψ₁ himg₁ hleft₁ hqX hqW₁ hq_man

theorem IsComplexManifoldAt.dimWithBot_eq {d : ℕ} {X : Set (Cn n)} {p : Cn n}
    (h : IsComplexManifoldAt d X p) :
    (SetGerm.ofSet X : SetGerm n p).dimWithBot = (d : WithBot ℕ) := by
  have hset : {k : ℕ | (SetGerm.ofSet X : SetGerm n p).HasDimNear k} = {d} := by
    ext k
    exact ⟨fun hk => (IsComplexManifoldAt.eq_of_hasDimNear h hk).symm,
      fun hk => hk ▸ isComplexManifoldAt_hasDimNear h⟩
  unfold SetGerm.dimWithBot
  rw [hset]
  simp

theorem IsComplexManifoldAt.smul_of_cone {d : ℕ} {X : Set (Cn n)} {p : Cn n}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    {c : ℂ} (hc : c ≠ 0) (h : IsComplexManifoldAt d X p) :
    IsComplexManifoldAt d X (c • p) := by
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := h
  let sc : Cn n →L[ℂ] Cn n := c • ContinuousLinearMap.id ℂ (Cn n)
  let scInv : Cn n →L[ℂ] Cn n := c⁻¹ • ContinuousLinearMap.id ℂ (Cn n)
  refine ⟨hcone c hc p hpX, scInv ⁻¹' W, O, fun u => c • φ u, fun z => ψ (c⁻¹ • z),
    hWo.preimage scInv.continuous, by simpa [scInv, hc] using hpW, hOo,
    sc.differentiable.comp_differentiableOn hφ,
    hψ.comp scInv.differentiable.differentiableOn (fun _ hz => hz), ?_, fun u hu => by
      dsimp only; rw [inv_smul_smul₀ hc]; exact hleft u hu⟩
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨u, huO, rfl⟩
    have hφW : φ u ∈ X ∩ W := himg.subset (Set.mem_image_of_mem φ huO)
    exact ⟨hcone c hc _ hφW.1, by simpa [scInv, hc] using hφW.2⟩
  · rintro ⟨hzX, hzW⟩
    have hinvW : scInv z ∈ X ∩ W := ⟨hcone c⁻¹ (inv_ne_zero hc) z hzX, hzW⟩
    rw [← himg] at hinvW
    obtain ⟨u, huO, hu_eq⟩ := hinvW
    refine ⟨u, huO, ?_⟩
    rw [hu_eq]
    change c • (c⁻¹ • z) = z
    rw [smul_inv_smul₀ hc]

theorem isComplexManifoldAt_affineCone_iff {d : ℕ} {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    {p : Cn n} (hp : p ≠ 0) :
    IsComplexManifoldAt d (affineCone (projOfSet X)) p ↔ IsComplexManifoldAt d X p := by
  rw [affineCone_projOfSet_eq_sdiff_zero hcone]
  let U : Set (Cn n) := {(0 : Cn n)}ᶜ
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl
  have hpU : p ∈ U := hp
  have heq : (X \ {(0 : Cn n)}) ∩ U = X ∩ U := by
    ext z; simp [U]
  exact ⟨fun h => h.congr_nhd hUo hpU heq, fun h => h.congr_nhd hUo hpU heq.symm⟩

theorem IsComplexManifoldAt.one_le_of_cone {d : ℕ} {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    {p : Cn n} (hp : p ≠ 0) (h : IsComplexManifoldAt d X p) : 1 ≤ d := by
  by_contra hd0
  have hd : d = 0 := Nat.eq_zero_of_not_pos (by omega)
  subst hd
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, _, _, himg, _⟩ := h
  have hp_im : p ∈ φ '' O := by rw [himg]; exact ⟨hpX, hpW⟩
  obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
  have hO_sub : ∀ u ∈ O, u = u₀ := fun u _ => Subsingleton.elim u u₀
  have hXW_sub : ∀ z ∈ X ∩ W, z = φ u₀ := by
    intro z hz
    rw [← himg] at hz
    obtain ⟨u, huO, rfl⟩ := hz
    rw [hO_sub u huO]
  have hW_nhd : W ∈ 𝓝 (φ u₀) := hWo.mem_nhds hpW
  have ht : Filter.Tendsto (fun t : ℂ => (1 + t) • φ u₀) (𝓝 (0 : ℂ)) (𝓝 (φ u₀)) := by
    have hc : Continuous (fun t : ℂ => (1 + t) • φ u₀) :=
      (continuous_const.add continuous_id).smul continuous_const
    simpa using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
  have ht2 : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), (1 + t) • φ u₀ ∈ W ∧ 1 + t ≠ 0 :=
    (ht.eventually hW_nhd).and
      ((continuous_const.add continuous_id : Continuous fun t : ℂ => (1 : ℂ) + t).continuousAt.eventually_ne
        (by norm_num))
  obtain ⟨U₀, hU₀_mem, hU₀_prop⟩ := Filter.eventually_iff_exists_mem.mp ht2
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp hU₀_mem
  have ht_mem : ((s / 2 : ℝ) : ℂ) ∈ U₀ := hs_sub (by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (half_pos hs_pos)]
    linarith)
  have hprop := hU₀_prop _ ht_mem
  have hzX : ((1 + ((s / 2 : ℝ) : ℂ)) • φ u₀) ∈ X := hcone _ hprop.2 _ hpX
  have heq := hXW_sub _ ⟨hzX, hprop.1⟩
  have hsub : ((s / 2 : ℝ) : ℂ) • φ u₀ = 0 := by
    have : ((1 + ((s / 2 : ℝ) : ℂ)) • φ u₀) - φ u₀ = 0 := sub_eq_zero.mpr heq
    rwa [add_smul, one_smul, add_sub_cancel_left] at this
  rcases smul_eq_zero.mp hsub with hs0 | hp0
  · have : s / 2 = 0 := by exact_mod_cast hs0
    linarith
  · exact hp hp0

/-- For any `ℂˣ`-cone `X ⊆ ℂⁿ` and any `d ≥ 1`, `HasDimNear d` at `0` is equivalent to the
existence of a `(d - 1)`-dimensional complex manifold point of `ℙ(X)`. -/
theorem hasDimNear_iff_exists_isProjManifoldAt_of_cone {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X) {d : ℕ} (hd : 1 ≤ d) :
    (SetGerm.ofSet X : SetGerm0 n).HasDimNear d ↔
      ∃ y ∈ projOfSet X, IsProjManifoldAt (d - 1) (projOfSet X) y := by
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  constructor
  · intro hhas
    rw [SetGerm.hasDimNear_ofSet] at hhas
    obtain ⟨p, ⟨_, _⟩, hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
      hhas Set.univ isOpen_univ (Set.mem_univ 0)
    have hp_im : p ∈ φ '' O := by rw [himg]; exact ⟨hpX, hpW⟩
    obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hOo u₀ hu₀O
    let e₀ : Cn d := Cn.e ⟨0, hd⟩
    let u₁ : Cn d := u₀ + ((δ / 2 : ℝ) : ℂ) • e₀
    have hu₁O : u₁ ∈ O := hball_sub (by
      simp only [Metric.mem_ball, dist_eq_norm, u₁, add_sub_cancel_left, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      have he0 : ‖e₀‖ = 1 := by
        simp [e₀, Cn.e, EuclideanSpace.norm_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      rw [he0, mul_one]
      linarith)
    have hne_u : u₁ ≠ u₀ := by
      intro heq
      have hdiff : ((δ / 2 : ℝ) : ℂ) • e₀ = 0 := by
        simpa [u₁] using congrArg (fun x => x - u₀) heq
      have he0_ne : e₀ ≠ 0 := by
        intro h0
        have := congrArg (fun v : Cn d => v ⟨0, hd⟩) h0
        simp [e₀, Cn.e] at this
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · have : δ / 2 = 0 := by exact_mod_cast h0
        linarith
      · exact he0_ne h0
    have hne_φ : φ u₁ ≠ φ u₀ := by
      intro heq
      apply hne_u
      calc u₁ = ψ (φ u₁) := (hleft u₁ hu₁O).symm
        _ = ψ (φ u₀) := by rw [heq]
        _ = u₀ := hleft u₀ hu₀O
    have hex_nz : ∃ u ∈ O, φ u ≠ 0 := by
      by_cases h0 : φ u₀ = 0
      · exact ⟨u₁, hu₁O, fun h1 => hne_φ (h1.trans h0.symm)⟩
      · exact ⟨u₀, hu₀O, h0⟩
    obtain ⟨u', hu'O, hφu'_ne⟩ := hex_nz
    have hφu'_mem : φ u' ∈ X ∩ W := himg.subset (Set.mem_image_of_mem φ hu'O)
    have hman_u' : IsComplexManifoldAt d X (φ u') :=
      ⟨hφu'_mem.1, W, O, φ, ψ, hWo, hφu'_mem.2, hOo, hφ, hψ, himg, hleft⟩
    let y : ProjCn n := ProjCn.mk (φ u') hφu'_ne
    have hy_mem : y ∈ projOfSet X := ⟨φ u', hφu'_ne, hφu'_mem.1, rfl⟩
    have hrep_span : y.rep ∈ ℂ ∙ φ u' := by
      have hm := rep_mem_submodule y
      have hsub : y.submodule = Submodule.span ℂ {φ u'} := by
        simpa [y, ProjCn.submodule, ProjCn.mk] using
          Projectivization.submodule_mk ℂ (φ u') hφu'_ne
      rwa [← hsub]
    rw [Submodule.mem_span_singleton] at hrep_span
    obtain ⟨c, hc⟩ := hrep_span
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact y.rep_nonzero hc.symm
    have hman_rep : IsComplexManifoldAt d X y.rep :=
      hc ▸ IsComplexManifoldAt.smul_of_cone hcone hc0 hman_u'
    have hman_cone : IsComplexManifoldAt d (affineCone (projOfSet X)) y.rep :=
      (isComplexManifoldAt_affineCone_iff hcone y.rep_nonzero).mpr hman_rep
    exact ⟨y, hy_mem, hy_mem, hd_eq.symm ▸ hman_cone⟩
  · rintro ⟨y, _, _, hman_cone⟩
    have hman_rep : IsComplexManifoldAt d X y.rep :=
      (isComplexManifoldAt_affineCone_iff hcone y.rep_nonzero).mp (hd_eq ▸ hman_cone)
    rw [SetGerm.hasDimNear_ofSet]
    intro U hUo h0U
    have ht : Filter.Tendsto (fun t : ℂ => t • y.rep) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := by
      have hc : Continuous (fun t : ℂ => t • y.rep) := continuous_id.smul continuous_const
      simpa using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp (ht.eventually (hUo.mem_nhds h0U))
    let c : ℂ := ((s / 2 : ℝ) : ℂ)
    have hc0 : c ≠ 0 := by
      intro h0
      have h0' : ((s / 2 : ℝ) : ℂ) = 0 := h0
      have : s / 2 = 0 := by exact_mod_cast h0'
      linarith
    have hc_mem : c • y.rep ∈ U := hs_sub (by
      simp only [Metric.mem_ball, dist_zero_right, c, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (half_pos hs_pos)]
      linarith)
    have hman_c := IsComplexManifoldAt.smul_of_cone hcone hc0 hman_rep
    exact ⟨c • y.rep, ⟨hman_c.1, hc_mem⟩, hman_c⟩

/-- For any `ℂˣ`-cone `X ⊆ ℂⁿ` and `1 ≤ q`, `dim X = q ↔ dim ℙ(X) = q - 1`. -/
theorem dimWithBot_eq_iff_projDimWithBot_eq_of_cone {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X) {q : ℕ} (hq : 1 ≤ q) :
    (SetGerm.ofSet X : SetGerm0 n).dimWithBot = (q : WithBot ℕ) ↔
      projDimWithBot (projOfSet X) = ((q - 1 : ℕ) : WithBot ℕ) := by
  have hbridge : ∀ d : ℕ, 1 ≤ d →
      ((SetGerm.ofSet X : SetGerm0 n).HasDimNear d ↔
        ∃ y ∈ projOfSet X, IsProjManifoldAt (d - 1) (projOfSet X) y) := fun d hd =>
    hasDimNear_iff_exists_isProjManifoldAt_of_cone hcone hd
  unfold SetGerm.dimWithBot projDimWithBot
  rw [sSup_coe_image_eq_coe_iff (bddAbove_hasDimNear _),
    sSup_coe_image_eq_coe_iff (bddAbove_projManifold _)]
  constructor
  · rintro ⟨hqmem, hmax⟩
    refine ⟨(hbridge q hq).mp hqmem, fun k hk => ?_⟩
    have hk1 : (SetGerm.ofSet X : SetGerm0 n).HasDimNear (k + 1) :=
      (hbridge (k + 1) (Nat.succ_pos k)).mpr (by simpa using hk)
    have := hmax hk1
    omega
  · rintro ⟨hqmem, hmax⟩
    refine ⟨(hbridge q hq).mpr hqmem, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · omega
    · have := hmax ((hbridge k hk1).mp hk)
      omega

theorem projDimWithBot_submodule {S : Submodule ℂ (Cn n)}
    (hpos : 1 ≤ Module.finrank ℂ S) :
    projDimWithBot (projOfSet (S : Set (Cn n))) =
      ((Module.finrank ℂ S - 1 : ℕ) : WithBot ℕ) := by
  rw [← dimWithBot_eq_iff_projDimWithBot_eq_of_cone
    (fun c _ z hz => S.smul_mem c hz) hpos]
  exact SetGerm.dimWithBot_submodule S

end DimensionBridge

/-! ### 4. Purity of homogeneous algebraic and projective algebraic sets -/

section Purity

variable {n : ℕ}

/-- `X ⊆ ℂⁿ` is a pure `q`-dimensional homogeneous complex algebraic set if `X` is a nonempty
homogeneous algebraic set whose local analytic germ at every point `w ∈ X` is pure
`q`-dimensional. -/
def IsPureAlgSet (q : ℕ) (X : Set (Cn n)) : Prop :=
  IsHomogAlgSet X ∧ X.Nonempty ∧ ∀ w ∈ X, (SetGerm.ofSet X : SetGerm n w).IsPureVarietyGerm q

/-- `Y ⊆ ℙ(ℂⁿ)` is a pure `d`-dimensional projective algebraic set if `Y` is a nonempty
projective algebraic set whose affine cone has pure `(d + 1)`-dimensional local analytic germ at
`y.rep` for every `y ∈ Y`. -/
def IsPureProjAlgSet (d : ℕ) (Y : Set (ProjCn n)) : Prop :=
  IsProjAlgSet Y ∧ Y.Nonempty ∧
    ∀ y ∈ Y, (SetGerm.ofSet (affineCone Y) : SetGerm n y.rep).IsPureVarietyGerm (d + 1)

theorem IsPureAlgSet.zero_mem {q : ℕ} {X : Set (Cn n)} (hX : IsPureAlgSet q X) :
    (0 : Cn n) ∈ X :=
  hX.1.zero_mem_of_nonempty hX.2.1

theorem IsPureAlgSet.isPureVarietyGerm_zero {q : ℕ} {X : Set (Cn n)} (hX : IsPureAlgSet q X) :
    (SetGerm.ofSet X : SetGerm0 n).IsPureVarietyGerm q :=
  hX.2.2 0 hX.zero_mem

theorem IsPureAlgSet.dimWithBot_zero {q : ℕ} {X : Set (Cn n)} (hX : IsPureAlgSet q X) :
    (SetGerm.ofSet X : SetGerm0 n).dimWithBot = (q : WithBot ℕ) :=
  hX.isPureVarietyGerm_zero.1.2

theorem IsPureAlgSet.projOfSet_nonempty {q : ℕ} {X : Set (Cn n)} (hX : IsPureAlgSet q X)
    (hq : 1 ≤ q) : (projOfSet X).Nonempty := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun c _ z hz => hX.1.smul_mem c hz
  have hdim := hX.dimWithBot_zero
  have hne_bot : (SetGerm.ofSet X : SetGerm0 n).dimWithBot ≠ ⊥ := by
    rw [hdim]; exact WithBot.coe_ne_bot
  let S₀ : Set ℕ := {d : ℕ | (SetGerm.ofSet X : SetGerm0 n).HasDimNear d}
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : (SetGerm.ofSet X : SetGerm0 n).dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S₀) = ⊥
      rw [hemp, Set.image_empty, csSup_empty]
    exact hne_bot hbot
  have hS₀_bdd : BddAbove S₀ := bddAbove_hasDimNear _
  have hq_has : (SetGerm.ofSet X : SetGerm0 n).HasDimNear q := by
    have hcoe : ((sSup S₀ : ℕ) : WithBot ℕ) = (q : WithBot ℕ) := by
      rw [AnalyticGerms.dimWithBot_eq_coe_dim_of_ne_bot hne_bot] at hdim
      exact hdim
    have hcoe' : sSup S₀ = q := by exact_mod_cast hcoe
    rw [← hcoe']
    exact Nat.sSup_mem hS₀_ne hS₀_bdd
  obtain ⟨y, hy, _⟩ := (hasDimNear_iff_exists_isProjManifoldAt_of_cone hcone hq).mp hq_has
  exact ⟨y, hy⟩

theorem IsPureAlgSet.isPureProjAlgSet {q : ℕ} {X : Set (Cn n)} (hX : IsPureAlgSet q X)
    (hq : 1 ≤ q) : IsPureProjAlgSet (q - 1) (projOfSet X) := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun c _ z hz => hX.1.smul_mem c hz
  refine ⟨hX.1.projOfSet_isProjAlgSet, hX.projOfSet_nonempty hq, fun y hy => ?_⟩
  have hy_rep : y.rep ∈ X := (mem_projOfSet_of_isHomogAlgSet hX.1 y).mp hy
  have heq_germ : (SetGerm.ofSet (affineCone (projOfSet X)) : SetGerm n y.rep) =
      SetGerm.ofSet X := by
    rw [affineCone_projOfSet_eq_sdiff_zero hcone, SetGerm.ofSet_eq_iff_nhd]
    refine ⟨{(0 : Cn n)}ᶜ, isClosed_singleton.isOpen_compl, y.rep_nonzero, ?_⟩
    ext z; simp
  rw [heq_germ, Nat.sub_add_cancel hq]
  exact hX.2.2 y.rep hy_rep

theorem IsPureProjAlgSet.projDimWithBot_eq {d : ℕ} {Y : Set (ProjCn n)}
    (hY : IsPureProjAlgSet d Y) : projDimWithBot Y = (d : WithBot ℕ) := by
  unfold projDimWithBot
  rw [sSup_coe_image_eq_coe_iff (bddAbove_projManifold Y)]
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hY.2.1
    have hdim := (hY.2.2 y₀ hy₀).1.2
    unfold SetGerm.dimWithBot at hdim
    rw [sSup_coe_image_eq_coe_iff (bddAbove_hasDimNear _)] at hdim
    have hd_has : HasDimNearSet (d + 1) (affineCone Y) y₀.rep := hdim.1
    obtain ⟨p, ⟨hp_cone, _⟩, hman_p⟩ :=
      hd_has {(0 : Cn n)}ᶜ isClosed_singleton.isOpen_compl y₀.rep_nonzero
    obtain ⟨hp_nz, hpY⟩ := hp_cone
    obtain ⟨c, hc0, hc⟩ := rep_mk_eq_smul p hp_nz
    have hman_rep : IsComplexManifoldAt (d + 1) (affineCone Y) (ProjCn.mk p hp_nz).rep := by
      rw [hc]
      exact IsComplexManifoldAt.smul_of_cone (fun c hc z hz => affineCone_smul_mem Y hc hz)
        hc0 hman_p
    exact ⟨ProjCn.mk p hp_nz, hpY, hpY, hman_rep⟩
  · obtain ⟨y, hy, _, hman⟩ := hk
    have h1 := IsComplexManifoldAt.dimWithBot_eq hman
    have h2 := (hY.2.2 y hy).1.2
    rw [h1] at h2
    have h3 : k + 1 = d + 1 := by exact_mod_cast h2
    omega

theorem IsPureProjAlgSet.projDim_eq {d : ℕ} {Y : Set (ProjCn n)}
    (hY : IsPureProjAlgSet d Y) : projDim Y = d := by
  have hdim := hY.projDimWithBot_eq
  have hne : projDimWithBot Y ≠ ⊥ := by rw [hdim]; exact WithBot.coe_ne_bot
  rw [projDimWithBot_eq_coe_projDim_of_ne_bot hne] at hdim
  exact WithBot.coe_eq_coe.mp hdim

/-- At any projective smooth point `y` of a pure `d`-dimensional projective algebraic set `Y`
(as provided by `(G3)` in `GoodSet.lean`), `affineCone Y` is a complex manifold of exact
dimension `d + 1` at `y.rep` (`IsProjManifoldAt d Y y`), directly serving `c87:aux:W6-local-slice`
Step 2. -/
theorem IsPureProjAlgSet.isProjManifoldAt_of_isProjSmoothPoint {d : ℕ} {Y : Set (ProjCn n)}
    (hY : IsPureProjAlgSet d Y) {y : ProjCn n} (hsmooth : IsProjSmoothPoint Y y) :
    IsProjManifoldAt d Y y := by
  rcases hsmooth with ⟨hyY, d', _, hman⟩
  have hdim_d' := IsComplexManifoldAt.dimWithBot_eq hman
  have hdim_d := (hY.2.2 y hyY).1.2
  rw [hdim_d'] at hdim_d
  have hd_eq : d' = d + 1 := WithBot.coe_eq_coe.mp hdim_d
  exact ⟨hyY, hd_eq ▸ hman⟩

/-- Any complex linear subspace `S ≤ ℂⁿ` is a pure `(finrank ℂ S)`-dimensional homogeneous
algebraic set. -/
theorem isPureAlgSet_submodule (S : Submodule ℂ (Cn n)) :
    IsPureAlgSet (Module.finrank ℂ S) (S : Set (Cn n)) := by
  refine ⟨isHomogAlgSet_submodule S, ⟨0, S.zero_mem⟩, fun w hw => ?_⟩
  let Φ : Cn n → Cn n := fun z => z - w
  let Ψ : Cn n → Cn n := fun u => u + w
  have hbi : AnalyticGerms.IsLocalBiholo n Set.univ Set.univ w 0 Φ Ψ :=
    { isOpen_left := isOpen_univ
      isOpen_right := isOpen_univ
      mem_left := Set.mem_univ w
      mem_right := Set.mem_univ 0
      map_pt := sub_self w
      inv_pt := zero_add w
      holo_fwd := (differentiable_id.sub (differentiable_const w)).differentiableOn
      holo_bwd := (differentiable_id.add (differentiable_const w)).differentiableOn
      left_inv := Filter.Eventually.of_forall fun z => sub_add_cancel z w
      right_inv := Filter.Eventually.of_forall fun u => add_sub_cancel_right u w }
  have heq : AnalyticGerms.comapGerm Ψ hbi.continuousAt_bwd hbi.inv_pt
      (SetGerm.ofSet (S : Set (Cn n))) = SetGerm.ofSet (S : Set (Cn n)) := by
    rw [AnalyticGerms.comapGerm_ofSet, SetGerm.ofSet_eq_iff]
    refine Filter.Eventually.of_forall fun u => propext ?_
    change u + w ∈ S ↔ u ∈ S
    exact S.add_mem_iff_left hw
  have hirr_w : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm n w).IsIrreducibleAnalyticGerm := by
    rw [← (AnalyticGerms.isIrreducibleAnalyticGerm_comapGerm_iff hbi
      (SetGerm.ofSet (S : Set (Cn n)) : SetGerm n w)), heq]
    exact SetGerm.isIrreducibleAnalyticGerm_submodule S
  have hvar_w : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm n w).IsVarietyGerm (Module.finrank ℂ S) := by
    rw [← SetGerm.isVarietyGerm_subBase_iff]
    have hsub_eq : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm n w).subBase =
        SetGerm.ofSet (S : Set (Cn n)) := by
      rw [SetGerm.subBase_ofSet, SetGerm.ofSet_eq_iff]
      refine Filter.Eventually.of_forall fun u => propext ?_
      change w + u ∈ S ↔ u ∈ S
      exact S.add_mem_iff_right hw
    rw [hsub_eq]
    exact ⟨SetGerm.isAnalyticGerm_submodule S, SetGerm.dimWithBot_submodule S⟩
  refine ⟨hvar_w, fun W hW => ?_⟩
  rw [SetGerm.irredComponents_of_irreducible hirr_w, Set.mem_singleton_iff] at hW
  rw [hW, hvar_w.2]

theorem isPureProjAlgSet_submodule (S : Submodule ℂ (Cn n))
    (hpos : 1 ≤ Module.finrank ℂ S) :
    IsPureProjAlgSet (Module.finrank ℂ S - 1) (projOfSet (S : Set (Cn n))) :=
  (isPureAlgSet_submodule S).isPureProjAlgSet hpos

end Purity

/-! ### 5. Subspace-union dimension bound and unconditional `tangentCone` results -/

section Unconditional

variable {n : ℕ}

/-- Any germ `X ⊆ ℂⁿ` contained in a finite union of complex linear subspaces of dimension `≤ 1`
has `(SetGerm.ofSet X : SetGerm0 n).dimWithBot ≤ 1` (proved via Baire Category Theorem,
`0 sorry`, directly serving `c87:prop:3.1` Step 7). -/
theorem dimWithBot_le_one_of_subset_iUnion_finrank_le_one {m : ℕ}
    (S : Fin m → Submodule ℂ (Cn n)) (hdim : ∀ i : Fin m, Module.finrank ℂ (S i) ≤ 1)
    {X : Set (Cn n)} (hsub : X ⊆ ⋃ i : Fin m, (S i : Set (Cn n))) :
    (SetGerm.ofSet X : SetGerm0 n).dimWithBot ≤ (1 : WithBot ℕ) := by
  unfold SetGerm.dimWithBot
  refine csSup_le' ?_
  rintro _ ⟨d, hhas, rfl⟩
  have hhas' : HasDimNearSet d X 0 := hhas
  obtain ⟨p, ⟨_, _⟩, hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
    hhas' Set.univ isOpen_univ (Set.mem_univ 0)
  have hp_im : p ∈ φ '' O := himg.symm.subset ⟨hpX, hpW⟩
  obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hOo u₀ hu₀O
  let B : Set (Cn d) := Metric.ball u₀ r
  have hBo : IsOpen B := Metric.isOpen_ball
  have h0B : u₀ ∈ B := Metric.mem_ball_self hr_pos
  haveI : Nonempty B := ⟨⟨u₀, h0B⟩⟩
  haveI : BaireSpace B := hBo.baireSpace
  let F : Fin m → Set B := fun i => {u : B | φ u.1 ∈ S i}
  have hF_closed : ∀ i : Fin m, IsClosed (F i) := fun i => by
    have hcont : Continuous (fun u : B => φ u.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hφ.continuousOn.mono hball_sub)
    exact (S i).closed_of_finiteDimensional.preimage hcont
  have hF_cov : (⋃ i : Fin m, F i) = Set.univ := by
    ext ⟨u, huB⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_setOf_eq]
    have hφX : φ u ∈ X := (himg.subset (Set.mem_image_of_mem φ (hball_sub huB))).1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hφX)
    exact ⟨i, hi⟩
  obtain ⟨i₀, ⟨⟨u₁, hu₁B⟩, hu₁_int⟩⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
  have hmem_nhds : φ ⁻¹' (S i₀ : Set (Cn n)) ∈ 𝓝 u₁ := by
    have hsub_int : Subtype.val '' interior (F i₀) ⊆ φ ⁻¹' (S i₀ : Set (Cn n)) := by
      rintro u ⟨⟨u', hu'⟩, hu'_int, rfl⟩
      have h := interior_subset hu'_int
      exact h
    have hopen_int : IsOpen (Subtype.val '' interior (F i₀)) :=
      hBo.isOpenMap_subtype_val _ isOpen_interior
    exact Filter.mem_of_superset (hopen_int.mem_nhds ⟨⟨u₁, hu₁B⟩, hu₁_int, rfl⟩) hsub_int
  have hu₁O : u₁ ∈ O := hball_sub hu₁B
  have hφ_at : DifferentiableAt ℂ φ u₁ := hφ.differentiableAt (hOo.mem_nhds hu₁O)
  have hψ_at : DifferentiableAt ℂ ψ (φ u₁) := by
    have hφW : φ u₁ ∈ W := (himg.subset (Set.mem_image_of_mem φ hu₁O)).2
    exact hψ.differentiableAt (hWo.mem_nhds hφW)
  have hcomp_id : (ψ ∘ φ) =ᶠ[𝓝 u₁] id :=
    Filter.eventually_of_mem (hOo.mem_nhds hu₁O) fun u hu => hleft u hu
  have hfd_id : (fderiv ℂ ψ (φ u₁)).comp (fderiv ℂ φ u₁) = ContinuousLinearMap.id ℂ (Cn d) := by
    have h1 := hψ_at.hasFDerivAt.comp u₁ hφ_at.hasFDerivAt
    have h2 := (ContinuousLinearMap.id ℂ (Cn d)).hasFDerivAt (x := u₁)
    exact (hcomp_id.hasFDerivAt_iff.mp h1).unique h2
  have hinj : Function.Injective (fderiv ℂ φ u₁ : Cn d →ₗ[ℂ] Cn n) := by
    intro v₁ v₂ hv
    have := congrArg (fderiv ℂ ψ (φ u₁)) hv
    simpa [← ContinuousLinearMap.comp_apply, hfd_id] using this
  have hrange_le : LinearMap.range (fderiv ℂ φ u₁ : Cn d →ₗ[ℂ] Cn n) ≤ S i₀ := by
    rintro _ ⟨v, rfl⟩
    have hv_mem : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t ≠ 0 → t⁻¹ • (φ (u₁ + t • v) - φ u₁) ∈ S i₀ := by
      have ht_add : Filter.Tendsto (fun t : ℂ => u₁ + t • v) (𝓝 (0 : ℂ)) (𝓝 u₁) := by
        have hc : Continuous (fun t : ℂ => u₁ + t • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
      refine (ht_add.eventually hmem_nhds).mono fun t ht ht0 => ?_
      have h0 : φ u₁ ∈ S i₀ := by
        have h0' := mem_of_mem_nhds hmem_nhds
        exact h0'
      exact (S i₀).smul_mem t⁻¹ ((S i₀).sub_mem ht h0)
    have hderiv : HasDerivAt (fun t : ℂ => φ (u₁ + t • v)) ((fderiv ℂ φ u₁) v) 0 := by
      have hline : HasDerivAt (fun t : ℂ => u₁ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add u₁
      have hφ' : HasFDerivAt φ (fderiv ℂ φ u₁) (u₁ + (0 : ℂ) • v) := by
        simpa using hφ_at.hasFDerivAt
      exact hφ'.comp_hasDerivAt 0 hline
    have hslope := hderiv.tendsto_slope_zero
    have hlim_mem : (fderiv ℂ φ u₁) v ∈ S i₀ := by
      refine (S i₀).closed_of_finiteDimensional.mem_of_tendsto hslope ?_
      rw [eventually_nhdsWithin_iff]
      refine hv_mem.mono fun t ht ht0 => ?_
      have e1 : u₁ + ((0 : ℂ) + t) • v = u₁ + t • v := by rw [zero_add]
      have e2 : u₁ + (0 : ℂ) • v = u₁ := by rw [zero_smul, add_zero]
      show t⁻¹ • (φ (u₁ + ((0 : ℂ) + t) • v) - φ (u₁ + (0 : ℂ) • v)) ∈ S i₀
      rw [e1, e2]
      exact ht ht0
    exact hlim_mem
  have hd_le_S : d ≤ Module.finrank ℂ (S i₀) := by
    have h2 : Module.finrank ℂ (LinearMap.range (fderiv ℂ φ u₁ : Cn d →ₗ[ℂ] Cn n)) ≤
        Module.finrank ℂ (S i₀) := Submodule.finrank_mono hrange_le
    rw [LinearMap.finrank_range_of_inj hinj] at h2
    simpa [Cn] using h2
  exact WithBot.coe_le_coe.mpr (hd_le_S.trans (hdim i₀))

/-- Tailored helper for `c87:prop:3.1` Step 7: if `S ≤ ℂⁿ` is a subspace, `X ⊆ ℂⁿ` is a cone
whose projectivization meets `ℙ(S)` in finitely many points, and `Y ⊆ S ∩ X`, then
`(SetGerm.ofSet Y : SetGerm0 n).dimWithBot ≤ 1`. -/
theorem dimWithBot_le_one_of_subset_submodule_inter_cone_finite_proj
    {S : Submodule ℂ (Cn n)} {X Y : Set (Cn n)}
    (hfin : (projOfSet (S : Set (Cn n)) ∩ projOfSet X).Finite)
    (hY : Y ⊆ (S : Set (Cn n)) ∩ X) :
    (SetGerm.ofSet Y : SetGerm0 n).dimWithBot ≤ (1 : WithBot ℕ) := by
  classical
  let pts := hfin.toFinset
  let m := pts.card
  let e : Fin m ≃ pts := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let L : Fin (m + 1) → Submodule ℂ (Cn n) := Fin.cases ⊥ fun i => (e i).1.submodule
  have hdimL : ∀ i : Fin (m + 1), Module.finrank ℂ (L i) ≤ 1 := by
    intro i
    refine Fin.cases (by
      have hbot : Module.finrank ℂ (⊥ : Submodule ℂ (Cn n)) ≤ 1 := by
        first
          | simp
          | (rw [← Submodule.span_empty]; exact (finrank_span_le_card _).trans (by simp))
      exact hbot) (fun j => ?_) i
    change Module.finrank ℂ (e j).1.submodule ≤ 1
    have hsub : (e j).1.submodule = Submodule.span ℂ {(e j).1.rep} :=
      Projectivization.submodule_eq (e j).1
    rw [hsub]
    exact (finrank_span_le_card _).trans (by simp)
  have hsubL : Y ⊆ ⋃ i : Fin (m + 1), (L i : Set (Cn n)) := by
    intro z hzY
    obtain ⟨hzS, hzX⟩ := hY hzY
    by_cases hz0 : z = 0
    · subst hz0
      exact Set.mem_iUnion.mpr ⟨0, (L 0).zero_mem⟩
    · let y : ProjCn n := ProjCn.mk z hz0
      have hy_mem : y ∈ pts := hfin.mem_toFinset.mpr ⟨⟨z, hz0, hzS, rfl⟩, ⟨z, hz0, hzX, rfl⟩⟩
      let j : Fin m := e.symm ⟨y, hy_mem⟩
      refine Set.mem_iUnion.mpr ⟨j.succ, ?_⟩
      change z ∈ (e j).1.submodule
      have hej : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy_mem⟩)
      rw [hej]
      exact (ProjCn.mem_submodule_iff hz0).mp rfl
  exact dimWithBot_le_one_of_subset_iUnion_finrank_le_one L hdimL hsubL

/-- Unconditional `found:tangent-cone` for `⊥`: `tangentCone ⊥ = ∅`. -/
theorem tangentCone_bot_facts (n : ℕ) :
    IsHomogAlgSet (tangentCone (⊥ : SetGerm0 n)) ∧
    (SetGerm.ofSet (tangentCone (⊥ : SetGerm0 n)) : SetGerm0 n).dimWithBot = (⊥ : SetGerm0 n).dimWithBot ∧
    IsProjAlgSet (projOfSet (tangentCone (⊥ : SetGerm0 n))) ∧
    projOfSet (tangentCone (⊥ : SetGerm0 n)) = ∅ := by
  rw [tangentCone_bot]
  exact ⟨isHomogAlgSet_empty n, rfl, by rw [projOfSet_empty]; exact isProjAlgSet_empty n,
    projOfSet_empty n⟩

/-- Unconditional `found:tangent-cone` for `{0}`: `tangentCone (ofSet {0}) = {0}`. -/
theorem tangentCone_singleton_zero_facts (n : ℕ) :
    IsPureAlgSet 0 (tangentCone (SetGerm.ofSet {(0 : Cn n)})) ∧
    (SetGerm.ofSet (tangentCone (SetGerm.ofSet {(0 : Cn n)})) : SetGerm0 n).dimWithBot =
      (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).dimWithBot ∧
    IsProjAlgSet (projOfSet (tangentCone (SetGerm.ofSet {(0 : Cn n)}))) ∧
    projOfSet (tangentCone (SetGerm.ofSet {(0 : Cn n)})) = ∅ := by
  rw [tangentCone_singleton_zero]
  have heq : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
    ext z; simp
  refine ⟨?_, rfl, ?_, projOfSet_singleton_zero n⟩
  · rw [heq]
    simpa using isPureAlgSet_submodule (⊥ : Submodule ℂ (Cn n))
  · rw [projOfSet_singleton_zero]; exact isProjAlgSet_empty n

/-- Unconditional `found:tangent-cone` for any complex linear subspace `S ≤ ℂⁿ`. -/
theorem tangentCone_submodule_facts (S : Submodule ℂ (Cn n)) :
    IsPureAlgSet (Module.finrank ℂ S) (tangentCone (SetGerm.ofSet (S : Set (Cn n)))) ∧
    (SetGerm.ofSet (tangentCone (SetGerm.ofSet (S : Set (Cn n)))) : SetGerm0 n).dimWithBot =
      (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n).dimWithBot ∧
    IsProjAlgSet (projOfSet (tangentCone (SetGerm.ofSet (S : Set (Cn n))))) ∧
    (1 ≤ Module.finrank ℂ S →
      IsPureProjAlgSet (Module.finrank ℂ S - 1)
        (projOfSet (tangentCone (SetGerm.ofSet (S : Set (Cn n)))))) := by
  rw [tangentCone_submodule]
  exact ⟨isPureAlgSet_submodule S, rfl, isProjAlgSet_submodule S, isPureProjAlgSet_submodule S⟩

end Unconditional

end Catlin.Standard.AnalyticGeometry.TangentCone
