import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.PlaneChart
import Catlin.C87.W6a.GoodSet
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.ProjectiveGeneric

Shared infrastructure for `found:projective-generic` (`Catlin.Cited.projectiveGeneric`):
projective algebraic sets in `ProjCn n = ℙ(ℂⁿ)`, their dimension, and Zariski closed subsets of
the Grassmannian `Gr m n`. Everything here is proved (`0 sorry`).

1. **Homogeneous and projective algebraic sets**: `IsHomogAlgebraicSet`,
   `IsProjectiveAlgebraicSet`; closure under `∅`, `Set.univ`, linear subspaces, finite unions and
   intersections; topological closedness in `ProjCn n`; analyticity of the affine cone; the
   description of linear projection from a point `p₀ ∉ Y` (`mem_projFromPoint_iff`).
2. **Projective dimension**: `projHasDim`, `projDimWithBot`, `projDim`,
   `IsPureProjAlgebraicSet`, defined through complex-manifold points of the affine cone, with the
   exact bridge `(SetGerm.ofSet (insert 0 (affineCone Y))).dimWithBot = projDimWithBot Y + 1`
   to the germ dimension of `Catlin.C87.W6`, `projDimWithBot Y = n - 1 → Y = Set.univ` for
   projective algebraic `Y`, and dimension, purity, smoothness and tangent spaces of linear
   subspaces `ℙ(S)`, `S ∈ Gr m n`.
3. **Zariski closed subsets of `Gr m n`**: `IsZariskiClosed` (the common zero set, in the entries
   of an arbitrary basis of `S`, of finitely many polynomials on `m × n` matrices) and
   `IsProperZariskiClosed`; `∅`, `Set.univ`, finite unions and intersections; the incidence
   sets `{S | S ≤ H}`; and part (e) of `found:projective-generic`
   (`isProperZariskiClosed_le_hyperplane`).
4. **Graph chart `planeChart`**: a Zariski closed `E ⊆ Gr(n + 1 - q, n)` is, in the chart
   `a ↦ planeChart a` (`a ∈ ℂ^{N_q}`), the zero set of finitely many polynomials, and if it misses
   one chart point it lies in the zero set of a nonzero polynomial
   (`IsZariskiClosed.exists_planeChart_poly_ne_zero`).

The frame description of Zariski closed sets is equivalent to the graph-chart description of
`found:grassmannian` (e): a graph chart `A ↦ graph(A)` comes with a frame whose entries are
affine in `A`, and conversely a chart-closed set has a Zariski closed preimage in the open set of
full-rank frames, which is cut out there by polynomials.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.Holomorphic

namespace Catlin.Standard.AnalyticGeometry.ProjectiveGeneric

/-! ### 1. Homogeneous and projective algebraic sets -/

section AlgebraicSets

/-- Scaling law for homogeneous multivariate polynomials on `ℂⁿ`. -/
theorem isHomogeneous_eval_smul {n d : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (z : Cn n) :
    MvPolynomial.eval (fun j => (c • z) j) P =
      c ^ d * MvPolynomial.eval (fun j => z j) P := by
  classical
  have hsum : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s.degree = d := by
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    by_contra hne
    exact hcoeff (hP.coeff_eq_zero hne)
  have hprod : (∏ j : Fin n, (c * z j) ^ s j) =
      (∏ j : Fin n, c ^ s j) * (∏ j : Fin n, z j ^ s j) := by
    simp only [mul_pow, Finset.prod_mul_distrib]
  have hcpow : (∏ j : Fin n, c ^ s j) = c ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, ← hdeg, Finsupp.degree_eq_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, Finsupp.prod]
  rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hi => by
    have h0 : s i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [h0])]
  rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hi => by
    have h0 : s i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [h0])]
  rw [hprod, hcpow]
  ring

/-- `X ⊆ ℂⁿ` is a homogeneous complex algebraic set if it is the common zero locus of finitely
many homogeneous polynomials in `ℂ[z₁, …, zₙ]`. -/
def IsHomogAlgebraicSet {n : ℕ} (X : Set (Cn n)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) ℂ) (d : Fin k → ℕ),
    (∀ i : Fin k, (P i).IsHomogeneous (d i)) ∧
    X = {z : Cn n | ∀ i : Fin k, MvPolynomial.eval (fun j => z j) (P i) = 0}

theorem IsHomogAlgebraicSet.smul_mem {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    {c : ℂ} (hc : c ≠ 0) {z : Cn n} (hz : z ∈ X) : c • z ∈ X := by
  obtain ⟨k, P, d, hhom, rfl⟩ := hX
  intro i
  rw [isHomogeneous_eval_smul (hhom i), hz i, mul_zero]

theorem IsHomogAlgebraicSet.smul_iff {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    {c : ℂ} (hc : c ≠ 0) (z : Cn n) : c • z ∈ X ↔ z ∈ X :=
  ⟨fun h => by
    have := hX.smul_mem (inv_ne_zero hc) h
    rwa [inv_smul_smul₀ hc] at this,
   fun h => hX.smul_mem hc h⟩

theorem IsHomogAlgebraicSet.isClosed {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X) :
    IsClosed X := by
  obtain ⟨k, P, _, _, rfl⟩ := hX
  have heq : {z : Cn n | ∀ i : Fin k, MvPolynomial.eval (fun j => z j) (P i) = 0} =
      ⋂ i : Fin k, {z : Cn n | MvPolynomial.eval (fun j => z j) (P i) = 0} := by
    ext z; simp
  rw [heq]
  refine isClosed_iInter fun i => ?_
  exact isClosed_singleton.preimage (differentiable_mvPolynomial_cn (P i)).continuous

theorem IsHomogAlgebraicSet.isAnalyticSet {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X) :
    IsAnalyticSet Set.univ X := by
  obtain ⟨k, P, _, _, rfl⟩ := hX
  refine ⟨isOpen_univ, Set.subset_univ _, fun p _ => ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, k,
    fun i z => MvPolynomial.eval (fun j => z j) (P i),
    fun i => (differentiable_mvPolynomial_cn (P i)).differentiableOn, ?_⟩
  ext z; simp

theorem isHomogAlgebraicSet_empty (n : ℕ) : IsHomogAlgebraicSet (∅ : Set (Cn n)) := by
  refine ⟨1, fun _ => MvPolynomial.C 1, fun _ => 0,
    fun _ => MvPolynomial.isHomogeneous_C _ _, ?_⟩
  ext z; simp

theorem isHomogAlgebraicSet_univ (n : ℕ) : IsHomogAlgebraicSet (Set.univ : Set (Cn n)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  ext z; simp

theorem isHomogAlgebraicSet_singleton_zero (n : ℕ) :
    IsHomogAlgebraicSet ({(0 : Cn n)} : Set (Cn n)) := by
  refine ⟨n, fun j => MvPolynomial.X j, fun _ => 1,
    fun j => MvPolynomial.isHomogeneous_X (R := ℂ) j, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, Set.mem_singleton_iff]
  exact ⟨fun h j => by simp [h], fun h => Cn.ext fun j => by simpa using h j⟩

/-- Homogeneous linear polynomial representing a linear functional `ℓ : ℂⁿ →ₗ[ℂ] ℂ`. -/
noncomputable def linearFormMvPoly {n : ℕ} (ℓ : Cn n →ₗ[ℂ] ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ j : Fin n, MvPolynomial.C (ℓ (Cn.e j)) * MvPolynomial.X j

theorem isHomogeneous_linearFormMvPoly {n : ℕ} (ℓ : Cn n →ₗ[ℂ] ℂ) :
    (linearFormMvPoly ℓ).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X (R := ℂ) j) _

@[simp] theorem eval_linearFormMvPoly {n : ℕ} (ℓ : Cn n →ₗ[ℂ] ℂ) (z : Cn n) :
    MvPolynomial.eval (fun j => z j) (linearFormMvPoly ℓ) = ℓ z := by
  have hz : z = ∑ j : Fin n, z j • (Cn.e j : Cn n) := by
    apply Cn.ext
    intro k
    simp [Cn.e]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_apply, Ne.symm hb]) (by simp)]
    simp
  conv_rhs => rw [hz, map_sum]
  simp only [linearFormMvPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isHomogAlgebraicSet_ker_linear {n : ℕ} (ℓ : Cn n →ₗ[ℂ] ℂ) :
    IsHomogAlgebraicSet (LinearMap.ker ℓ : Set (Cn n)) := by
  refine ⟨1, fun _ => linearFormMvPoly ℓ, fun _ => 1,
    fun _ => isHomogeneous_linearFormMvPoly ℓ, ?_⟩
  ext z
  simp

theorem isHomogAlgebraicSet_submodule {n : ℕ} (S : Submodule ℂ (Cn n)) :
    IsHomogAlgebraicSet (S : Set (Cn n)) := by
  obtain ⟨ℓ, hS⟩ := AnalyticGerms.submodule_eq_iInf_ker_linear S rfl
  let s : ℕ := n - Module.finrank ℂ S
  refine ⟨s, fun i => linearFormMvPoly (ℓ i), fun _ => 1,
    fun i => isHomogeneous_linearFormMvPoly (ℓ i), ?_⟩
  ext z
  rw [hS]
  simp only [Set.mem_ofPred_eq, eval_linearFormMvPoly]
  exact Iff.rfl

theorem IsHomogAlgebraicSet.inter {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h₁ : IsHomogAlgebraicSet X₁) (h₂ : IsHomogAlgebraicSet X₂) :
    IsHomogAlgebraicSet (X₁ ∩ X₂) := by
  obtain ⟨k₁, P₁, d₁, hh₁, rfl⟩ := h₁
  obtain ⟨k₂, P₂, d₂, hh₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.append P₁ P₂, Fin.append d₁ d₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using hh₁ i₁
    · simpa [Fin.append_right] using hh₂ i₂
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz₁, hz₂⟩ i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [Fin.append_left] using hz₁ i₁
      · simpa [Fin.append_right] using hz₂ i₂
    · intro hz
      exact ⟨fun i₁ => by simpa [Fin.append_left] using hz (Fin.castAdd k₂ i₁),
        fun i₂ => by simpa [Fin.append_right] using hz (Fin.natAdd k₁ i₂)⟩

theorem IsHomogAlgebraicSet.union {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h₁ : IsHomogAlgebraicSet X₁) (h₂ : IsHomogAlgebraicSet X₂) :
    IsHomogAlgebraicSet (X₁ ∪ X₂) := by
  obtain ⟨k₁, P₁, d₁, hh₁, rfl⟩ := h₁
  obtain ⟨k₂, P₂, d₂, hh₂, rfl⟩ := h₂
  refine ⟨k₁ * k₂,
    fun idx => P₁ (finProdFinEquiv.symm idx).1 * P₂ (finProdFinEquiv.symm idx).2,
    fun idx => d₁ (finProdFinEquiv.symm idx).1 + d₂ (finProdFinEquiv.symm idx).2,
    fun idx => (hh₁ _).mul (hh₂ _), ?_⟩
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq, map_mul, mul_eq_zero]
  constructor
  · rintro (hz₁ | hz₂) idx
    · left; exact hz₁ _
    · right; exact hz₂ _
  · intro hz
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨i₁, hi₁⟩ := Classical.not_forall.mp hnot.1
    obtain ⟨i₂, hi₂⟩ := Classical.not_forall.mp hnot.2
    have hidx := hz (finProdFinEquiv (i₁, i₂))
    simp only [Equiv.symm_apply_apply] at hidx
    exact hidx.elim hi₁ hi₂

/-- `Y ⊆ ℙ(ℂⁿ)` is a projective algebraic set if `Y = ℙ(X)` for some homogeneous complex
algebraic set `X ⊆ ℂⁿ`. -/
def IsProjectiveAlgebraicSet {n : ℕ} (Y : Set (ProjCn n)) : Prop :=
  ∃ X : Set (Cn n), IsHomogAlgebraicSet X ∧ Y = projOfSet X

theorem isProjectiveAlgebraicSet_iff_eval_rep_zero {n : ℕ} (Y : Set (ProjCn n)) :
    IsProjectiveAlgebraicSet Y ↔
      ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) ℂ) (d : Fin k → ℕ),
        (∀ i : Fin k, (P i).IsHomogeneous (d i)) ∧
        Y = {y : ProjCn n | ∀ i : Fin k, MvPolynomial.eval (fun j => y.rep j) (P i) = 0} := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨k, P, d, hh, hXeq⟩ := hX
    have hX' : IsHomogAlgebraicSet X := ⟨k, P, d, hh, hXeq⟩
    have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun _ hc _ hz => hX'.smul_mem hc hz
    refine ⟨k, P, d, hh, ?_⟩
    ext y
    rw [mem_projOfSet_of_cone hcone, hXeq]
    rfl
  · rintro ⟨k, P, d, hh, rfl⟩
    let X : Set (Cn n) := {z : Cn n | ∀ i : Fin k, MvPolynomial.eval (fun j => z j) (P i) = 0}
    have hX : IsHomogAlgebraicSet X := ⟨k, P, d, hh, rfl⟩
    refine ⟨X, hX, ?_⟩
    ext y
    exact (mem_projOfSet_of_cone (fun _ hc _ hz => hX.smul_mem hc hz) y).symm

theorem isProjectiveAlgebraicSet_empty (n : ℕ) :
    IsProjectiveAlgebraicSet (∅ : Set (ProjCn n)) :=
  ⟨∅, isHomogAlgebraicSet_empty n, (projOfSet_empty n).symm⟩

theorem isProjectiveAlgebraicSet_univ (n : ℕ) :
    IsProjectiveAlgebraicSet (Set.univ : Set (ProjCn n)) := by
  refine ⟨Set.univ, isHomogAlgebraicSet_univ n, ?_⟩
  ext y
  exact ⟨fun _ => ⟨y.rep, y.rep_nonzero, trivial, y.mk_rep⟩, fun _ => trivial⟩

theorem isProjectiveAlgebraicSet_projOfSet_submodule {n : ℕ} (S : Submodule ℂ (Cn n)) :
    IsProjectiveAlgebraicSet (projOfSet (S : Set (Cn n))) :=
  ⟨S, isHomogAlgebraicSet_submodule S, rfl⟩

theorem isProjectiveAlgebraicSet_projOfSet_gr {m n : ℕ} (S : Gr m n) :
    IsProjectiveAlgebraicSet (projOfSet (S : Set (Cn n))) :=
  isProjectiveAlgebraicSet_projOfSet_submodule S.subspace

theorem projOfSet_inter_of_cone {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁, c • z ∈ X₁)
    (h₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₂, c • z ∈ X₂) :
    projOfSet X₁ ∩ projOfSet X₂ = projOfSet (X₁ ∩ X₂) := by
  ext y
  have h₁₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁ ∩ X₂, c • z ∈ X₁ ∩ X₂ :=
    fun c hc z ⟨hz₁, hz₂⟩ => ⟨h₁ c hc z hz₁, h₂ c hc z hz₂⟩
  simp only [Set.mem_inter_iff, mem_projOfSet_of_cone h₁, mem_projOfSet_of_cone h₂,
    mem_projOfSet_of_cone h₁₂]

theorem projOfSet_union {n : ℕ} (X₁ X₂ : Set (Cn n)) :
    projOfSet X₁ ∪ projOfSet X₂ = projOfSet (X₁ ∪ X₂) := by
  ext y
  simp only [Set.mem_union, projOfSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨v, hv, hv₁, rfl⟩ | ⟨v, hv, hv₂, rfl⟩)
    · exact ⟨v, hv, Or.inl hv₁, rfl⟩
    · exact ⟨v, hv, Or.inr hv₂, rfl⟩
  · rintro ⟨v, hv, (hv₁ | hv₂), rfl⟩
    · exact Or.inl ⟨v, hv, hv₁, rfl⟩
    · exact Or.inr ⟨v, hv, hv₂, rfl⟩

theorem projOfSet_inter_eq_empty_iff {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₁, c • z ∈ X₁)
    (h₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X₂, c • z ∈ X₂) :
    projOfSet X₁ ∩ projOfSet X₂ = ∅ ↔ X₁ ∩ X₂ ⊆ {(0 : Cn n)} := by
  rw [projOfSet_inter_of_cone h₁ h₂]
  constructor
  · intro hemp z ⟨hz₁, hz₂⟩
    by_contra hz0
    have hy : ProjCn.mk z hz0 ∈ projOfSet (X₁ ∩ X₂) := ⟨z, hz0, ⟨hz₁, hz₂⟩, rfl⟩
    rw [hemp] at hy
    exact hy
  · intro hsub
    ext y
    simp only [projOfSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hv₁₂, _⟩
    exact hv (hsub hv₁₂)

theorem affineCone_projOfSet_of_cone {n : ℕ} {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X) :
    affineCone (projOfSet X) = X \ {(0 : Cn n)} := by
  ext v
  constructor
  · rintro ⟨hv, hmem⟩
    rw [mem_projOfSet_of_cone hcone] at hmem
    have hv_sub : v ∈ (ProjCn.mk v hv).submodule := (ProjCn.mem_submodule_iff hv).mp rfl
    let yP : Projectivization ℂ (Cn n) := ProjCn.mk v hv
    have hvP : v ∈ Projectivization.submodule yP := hv_sub
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
    obtain ⟨c, hc⟩ := hvP
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hv hc.symm
    have hveq : v = c • (ProjCn.mk v hv).rep := hc.symm
    exact ⟨hveq ▸ hcone c hc0 _ hmem, hv⟩
  · rintro ⟨hvX, hv0⟩
    exact ⟨hv0, ⟨v, hv0, hvX, rfl⟩⟩

theorem affineCone_smul_iff {n : ℕ} (Y : Set (ProjCn n)) {c : ℂ} (hc : c ≠ 0) (z : Cn n) :
    c • z ∈ affineCone Y ↔ z ∈ affineCone Y := by
  constructor
  · rintro ⟨hcz, hmem⟩
    have hz : z ≠ 0 := fun h0 => hcz (by simp [h0])
    refine ⟨hz, ?_⟩
    have hmk : ProjCn.mk (c • z) hcz = ProjCn.mk z hz := by
      rw [ProjCn.mem_submodule_iff]
      have hzsub : z ∈ (ProjCn.mk z hz).submodule := (ProjCn.mem_submodule_iff hz).mp rfl
      exact Submodule.smul_mem _ c hzsub
    rwa [← hmk]
  · rintro ⟨hz, hmem⟩
    have hcz : c • z ≠ 0 := smul_ne_zero hc hz
    refine ⟨hcz, ?_⟩
    have hmk : ProjCn.mk (c • z) hcz = ProjCn.mk z hz := by
      rw [ProjCn.mem_submodule_iff]
      have hzsub : z ∈ (ProjCn.mk z hz).submodule := (ProjCn.mem_submodule_iff hz).mp rfl
      exact Submodule.smul_mem _ c hzsub
    rwa [hmk]

theorem IsProjectiveAlgebraicSet.inter {n : ℕ} {Y₁ Y₂ : Set (ProjCn n)}
    (h₁ : IsProjectiveAlgebraicSet Y₁) (h₂ : IsProjectiveAlgebraicSet Y₂) :
    IsProjectiveAlgebraicSet (Y₁ ∩ Y₂) := by
  obtain ⟨X₁, hX₁, rfl⟩ := h₁
  obtain ⟨X₂, hX₂, rfl⟩ := h₂
  exact ⟨X₁ ∩ X₂, hX₁.inter hX₂, projOfSet_inter_of_cone (fun _ hc _ hz => hX₁.smul_mem hc hz)
    (fun _ hc _ hz => hX₂.smul_mem hc hz)⟩

theorem IsProjectiveAlgebraicSet.union {n : ℕ} {Y₁ Y₂ : Set (ProjCn n)}
    (h₁ : IsProjectiveAlgebraicSet Y₁) (h₂ : IsProjectiveAlgebraicSet Y₂) :
    IsProjectiveAlgebraicSet (Y₁ ∪ Y₂) := by
  obtain ⟨X₁, hX₁, rfl⟩ := h₁
  obtain ⟨X₂, hX₂, rfl⟩ := h₂
  exact ⟨X₁ ∪ X₂, hX₁.union hX₂, projOfSet_union X₁ X₂⟩

theorem IsProjectiveAlgebraicSet.isClosed {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) : IsClosed Y := by
  obtain ⟨X, hX, rfl⟩ := hY
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun _ hc _ hz => hX.smul_mem hc hz
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hy_not : y.rep ∉ X := fun hmem => hy ((mem_projOfSet_of_cone hcone y).mpr hmem)
  obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp hX.isClosed.isOpen_compl y.rep hy_not
  have hy_norm : 0 < ‖y.rep‖ := norm_pos_iff.mpr y.rep_nonzero
  let r' : ℝ := min r ‖y.rep‖
  have hr'_pos : 0 < r' := lt_min hr_pos hy_norm
  let ε : ℝ := r' / ‖y.rep‖
  have hε_pos : 0 < ε := div_pos hr'_pos hy_norm
  have hproj_cont : Continuous (fun z : ProjCn n => subspaceProj z.submodule) :=
    continuous_induced_dom
  have hball : {z : ProjCn n | ‖subspaceProj z.submodule - subspaceProj y.submodule‖ < ε} ∈ 𝓝 y := by
    have hcont : Continuous (fun z : ProjCn n => ‖subspaceProj z.submodule - subspaceProj y.submodule‖) :=
      continuous_norm.comp (hproj_cont.sub continuous_const)
    have hopen : IsOpen {z : ProjCn n | ‖subspaceProj z.submodule - subspaceProj y.submodule‖ < ε} :=
      isOpen_lt hcont continuous_const
    exact hopen.mem_nhds (by simp [hε_pos])
  refine Filter.mem_of_superset hball ?_
  intro z hz hzin
  let v : Cn n := subspaceProj z.submodule y.rep
  have hv_dist : dist v y.rep < r' := by
    rw [dist_eq_norm]
    have hpy : subspaceProj y.submodule y.rep = y.rep :=
      Submodule.starProjection_eq_self_iff.mpr
        (by rw [← ProjCn.mem_submodule_iff y.rep_nonzero]; exact y.mk_rep)
    have hdiff : v - y.rep = (subspaceProj z.submodule - subspaceProj y.submodule) y.rep := by
      simp only [v, ContinuousLinearMap.coe_sub', Pi.sub_apply, hpy]
    rw [hdiff]
    calc
      ‖(subspaceProj z.submodule - subspaceProj y.submodule) y.rep‖
          ≤ ‖subspaceProj z.submodule - subspaceProj y.submodule‖ * ‖y.rep‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ < ε * ‖y.rep‖ := mul_lt_mul_of_pos_right hz hy_norm
      _ = r' := div_mul_cancel₀ r' hy_norm.ne'
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : dist (0 : Cn n) y.rep < r' := hv0 ▸ hv_dist
    rw [dist_zero_left] at h0
    exact (lt_irrefl (‖y.rep‖)) (h0.trans_le (min_le_right r ‖y.rep‖))
  have hv_in_sub : v ∈ z.submodule := by
    exact Submodule.starProjection_apply_mem _ _
  have hzrep : z.rep ∈ X := (mem_projOfSet_of_cone hcone z).mp hzin
  let zP : Projectivization ℂ (Cn n) := z
  have hvP : v ∈ Projectivization.submodule zP := hv_in_sub
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
  obtain ⟨c, hc⟩ := hvP
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; exact hv_ne hc.symm
  have hv_in_X : v ∈ X := by
    rw [← hc]
    exact hcone c hc0 z.rep hzrep
  have hnotin : v ∈ Xᶜ := hr_disj (hv_dist.trans_le (min_le_left r ‖y.rep‖))
  exact hnotin hv_in_X

theorem IsProjectiveAlgebraicSet.isHomogAlgebraicSet_insert_zero_affineCone {n : ℕ}
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y) :
    IsHomogAlgebraicSet (insert (0 : Cn n) (affineCone Y)) := by
  by_cases hne : Y.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨X, hX, rfl⟩ := hY
    have hX' := hX
    obtain ⟨k, P, d, hhom, hXeq⟩ := hX
    have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun _ hc _ hz => hX'.smul_mem hc hz
    have h0X : (0 : Cn n) ∈ X := by
      rw [hXeq]
      intro i
      by_cases hdi : d i = 0
      · have hPi_eq : P i = MvPolynomial.C ((P i).coeff 0) := by
          apply MvPolynomial.ext
          intro s
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hdeg0 : s.degree ≠ d i := by
              rw [hdi]
              intro hds0
              apply hs0
              ext j
              by_cases hsj : s j = 0
              · exact hsj
              · have hmem : j ∈ s.support := Finsupp.mem_support_iff.mpr hsj
                have hle : s j ≤ s.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
                omega
            rw [(hhom i).coeff_eq_zero hdeg0]
            simp [MvPolynomial.coeff_C, Ne.symm hs0]
        have hy_rep : y₀.rep ∈ X := (mem_projOfSet_of_cone hcone y₀).mp hy₀
        have hy_ev : MvPolynomial.eval (fun j => y₀.rep j) (P i) = 0 :=
          (hXeq ▸ hy_rep) i
        rw [hPi_eq] at hy_ev ⊢
        simpa using hy_ev
      · have h0 := isHomogeneous_eval_smul (hhom i) 0 (0 : Cn n)
        simpa [hdi] using h0
    have heq : insert (0 : Cn n) (affineCone (projOfSet X)) = X := by
      rw [affineCone_projOfSet_of_cone hcone]
      ext z
      by_cases hz : z = 0
      · subst hz; simp [h0X]
      · simp [hz]
    rwa [heq]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have heq : insert (0 : Cn n) (affineCone (∅ : Set (ProjCn n))) = {(0 : Cn n)} := by
      ext z
      simp [affineCone]
    rw [heq]
    exact isHomogAlgebraicSet_singleton_zero n

theorem IsProjectiveAlgebraicSet.isAnalyticGerm_insert_zero_affineCone {n : ℕ}
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y) :
    (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).IsAnalyticGerm :=
  ⟨Set.univ, insert 0 (affineCone Y), Set.mem_univ 0,
    hY.isHomogAlgebraicSet_insert_zero_affineCone.isAnalyticSet, rfl⟩

/-- Characterization of linear projection from `p₀ ∉ Y` via `projOfSet (π '' affineCone Y)`. -/
theorem mem_projFromPoint_iff {n : ℕ} {Y : Set (ProjCn n)} {p₀ : ProjCn n}
    (hp₀ : p₀ ∉ Y) (π : Cn n →ₗ[ℂ] Cn (n - 1)) (hker : LinearMap.ker π = p₀.submodule) :
    (∀ y ∈ Y, π y.rep ≠ 0) ∧
    ∀ z : ProjCn (n - 1),
      z ∈ projOfSet (π '' affineCone Y) ↔
        ∃ (y : ProjCn n) (hy : y ∈ Y),
          ∃ hne : π y.rep ≠ 0, ProjCn.mk (π y.rep) hne = z := by
  have hpi_ne : ∀ y ∈ Y, π y.rep ≠ 0 := by
    intro y hy h0
    have hmem_ker : y.rep ∈ LinearMap.ker π := h0
    rw [hker, ← ProjCn.mem_submodule_iff y.rep_nonzero, y.mk_rep] at hmem_ker
    exact hp₀ (hmem_ker ▸ hy)
  refine ⟨hpi_ne, fun z => ?_⟩
  constructor
  · rintro ⟨w, hw, ⟨v, hv_cone, hv_eq⟩, hmk⟩
    obtain ⟨hv0, hvY⟩ := hv_cone
    refine ⟨ProjCn.mk v hv0, hvY, hpi_ne _ hvY, ?_⟩
    have hv_sub : v ∈ (ProjCn.mk v hv0).submodule := (ProjCn.mem_submodule_iff hv0).mp rfl
    let yP : Projectivization ℂ (Cn n) := ProjCn.mk v hv0
    have hvP : v ∈ Projectivization.submodule yP := hv_sub
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
    obtain ⟨c, hc⟩ := hvP
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hv0 hc.symm
    have hscale : c • π (ProjCn.mk v hv0).rep = w := by
      change c • π yP.rep = w
      rw [← map_smul, hc, hv_eq]
    rw [← hmk]
    symm
    rw [ProjCn.mem_submodule_iff]
    rw [← hscale]
    exact Submodule.smul_mem _ c ((ProjCn.mem_submodule_iff (hpi_ne _ hvY)).mp rfl)
  · rintro ⟨y, hy, hne, rfl⟩
    exact ⟨π y.rep, hne, ⟨y.rep, ⟨y.rep_nonzero, by simpa using hy⟩, rfl⟩, rfl⟩

end AlgebraicSets

/-! ### 2. Projective dimension, pure dimension, and cone-germ bridges -/

section ProjectiveDimension

/-- `Y ⊆ ℙ(ℂⁿ)` has `k`-dimensional complex-manifold points if `affineCone Y` is a
`(k + 1)`-dimensional embedded complex manifold at `y.rep` for some `y ∈ Y`. -/
def projHasDim {n : ℕ} (k : ℕ) (Y : Set (ProjCn n)) : Prop :=
  ∃ y ∈ Y, IsComplexManifoldAt (k + 1) (affineCone Y) y.rep

/-- Projective dimension `dim Y ∈ WithBot ℕ` (`⊥` when `Y = ∅` or has no manifold points). -/
noncomputable def projDimWithBot {n : ℕ} (Y : Set (ProjCn n)) : WithBot ℕ :=
  sSup ((fun k : ℕ => (k : WithBot ℕ)) '' {k : ℕ | projHasDim k Y})

/-- `ℕ`-valued projective dimension (`0` when `Y = ∅` or `0`-dimensional). -/
noncomputable def projDim {n : ℕ} (Y : Set (ProjCn n)) : ℕ :=
  sSup {k : ℕ | projHasDim k Y}

/-- `Y ⊆ ℙ(ℂⁿ)` is a pure `k`-dimensional projective algebraic set if `Y` is projective algebraic
and `insert 0 (affineCone Y)` is a pure `(k + 1)`-dimensional analytic germ at `0 ∈ ℂⁿ`. -/
def IsPureProjAlgebraicSet {n : ℕ} (k : ℕ) (Y : Set (ProjCn n)) : Prop :=
  IsProjectiveAlgebraicSet Y ∧
    (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).IsPureVarietyGerm (k + 1)

@[simp] theorem projDimWithBot_empty (n : ℕ) :
    projDimWithBot (∅ : Set (ProjCn n)) = ⊥ := by
  simp [projDimWithBot, projHasDim]

@[simp] theorem projDim_empty (n : ℕ) :
    projDim (∅ : Set (ProjCn n)) = 0 := by
  simp [projDim, projHasDim]

theorem projHasDim.le_pred {n k : ℕ} {Y : Set (ProjCn n)} (h : projHasDim k Y) :
    1 ≤ n ∧ k ≤ n - 1 := by
  obtain ⟨_, _, hman⟩ := h
  have hle := hman.le_ambient
  exact ⟨by omega, by omega⟩

theorem projDimWithBot_le_pred {n : ℕ} (_hn : 1 ≤ n) (Y : Set (ProjCn n)) :
    projDimWithBot Y ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  unfold projDimWithBot
  refine csSup_le' ?_
  rintro _ ⟨k, hk, rfl⟩
  exact WithBot.coe_le_coe.mpr hk.le_pred.2

theorem projDimWithBot_eq_coe_projDim_of_ne_bot {n : ℕ} {Y : Set (ProjCn n)}
    (hne : projDimWithBot Y ≠ ⊥) :
    projDimWithBot Y = (projDim Y : WithBot ℕ) := by
  let S : Set ℕ := {k : ℕ | projHasDim k Y}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    apply hne
    unfold projDimWithBot
    have himg : ((fun k : ℕ => (k : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]; exact hEmp
    change sSup ((fun k : ℕ => (k : WithBot ℕ)) '' S) = ⊥
    rw [himg, csSup_empty]
  have hS_bdd : BddAbove S := ⟨n - 1, fun _ hk => hk.le_pred.2⟩
  unfold projDimWithBot projDim
  change sSup ((fun k : ℕ => (k : WithBot ℕ)) '' S) = ((sSup S : ℕ) : WithBot ℕ)
  exact le_antisymm
    (csSup_le' fun _ ⟨k, hk, hEq⟩ => hEq ▸ WithBot.coe_le_coe.mpr (le_csSup hS_bdd hk))
    (le_csSup ⟨((n - 1 : ℕ) : WithBot ℕ), fun _ ⟨m, hm, hmEq⟩ =>
        hmEq ▸ WithBot.coe_le_coe.mpr (show projHasDim m Y from hm).le_pred.2⟩
      ⟨sSup S, Nat.sSup_mem hS_ne hS_bdd, rfl⟩)

theorem not_isComplexManifoldAt_zero_affineCone {n : ℕ} {Y : Set (ProjCn n)} {p : Cn n}
    (hp : p ∈ affineCone Y) : ¬ IsComplexManifoldAt 0 (affineCone Y) p := by
  rintro ⟨_, W, O, φ, _, hWo, hpW, _, _, _, himg, _⟩
  have hsub : φ '' O ⊆ {φ 0} := by
    rintro z ⟨u, _, rfl⟩
    have hu0 : u = 0 := Subsingleton.elim u 0
    simp [hu0]
  have hp_mem : p ∈ φ '' O := himg.symm ▸ ⟨hp, hpW⟩
  have hpeq : p = φ 0 := by simpa using hsub hp_mem
  have hAW_sub : affineCone Y ∩ W ⊆ {p} := by
    rw [← himg, hpeq]
    exact hsub
  have hcont : ContinuousAt (fun t : ℂ => (1 + t) • p) 0 :=
    ((continuous_const.add continuous_id).smul continuous_const).continuousAt
  have hW_nhd : ∀ᶠ t : ℂ in 𝓝 0, (1 + t) • p ∈ W :=
    hcont.eventually (by simpa using hWo.mem_nhds hpW)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hW_nhd
  let t : ℂ := ((min δ 1 / 2 : ℝ) : ℂ)
  have ht_pos : 0 < min δ 1 / 2 := by positivity
  have ht_ne : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]
    linarith
  have h1t_ne : 1 + t ≠ 0 := by
    simp only [t, ne_eq]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    have hle : min δ 1 ≤ 1 := min_le_right _ _
    linarith
  have ht_dist : dist t 0 < δ := by
    simp only [t, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    linarith [min_le_left δ 1]
  have htp_W : (1 + t) • p ∈ W := hδ_sub ht_dist
  have htp_cone : (1 + t) • p ∈ affineCone Y := (affineCone_smul_iff Y h1t_ne p).mpr hp
  have htp_eq : (1 + t) • p = p := hAW_sub ⟨htp_cone, htp_W⟩
  have htp_zero : t • p = 0 := by
    have hsub1 : (1 + t) • p - p = 0 := sub_eq_zero.mpr htp_eq
    simpa [add_smul, one_smul] using hsub1
  rcases smul_eq_zero.mp htp_zero with ht0 | hp0
  · exact ht_ne ht0
  · exact hp.1 hp0

theorem not_isComplexManifoldAt_zero_insert_zero_affineCone {n : ℕ} {Y : Set (ProjCn n)}
    (hY : Y.Nonempty) (p : Cn n) :
    ¬ IsComplexManifoldAt 0 (insert (0 : Cn n) (affineCone Y)) p := by
  intro hman
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨y, hy⟩ := hY
    obtain ⟨_, W, O, φ, _, hWo, h0W, _, _, _, himg, _⟩ := hman
    have hsub : φ '' O ⊆ {φ 0} := by
      rintro z ⟨u, _, rfl⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      simp [hu0]
    have h0_mem : (0 : Cn n) ∈ φ '' O := himg.symm ▸ ⟨Or.inl rfl, h0W⟩
    have h0eq : (0 : Cn n) = φ 0 := by simpa using hsub h0_mem
    have hXW_sub : insert (0 : Cn n) (affineCone Y) ∩ W ⊆ {0} := by
      rw [← himg, h0eq]
      exact hsub
    have hcont : ContinuousAt (fun t : ℂ => t • y.rep) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hW_nhd : ∀ᶠ t : ℂ in 𝓝 0, t • y.rep ∈ W :=
      hcont.eventually (by simpa using hWo.mem_nhds h0W)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hW_nhd
    let t : ℂ := ((δ / 2 : ℝ) : ℂ)
    have ht_ne : t ≠ 0 := by
      simp only [t, ne_eq, Complex.ofReal_eq_zero]
      linarith
    have hmemW : t • y.rep ∈ W := hδ_sub (by
      simp only [t, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
      linarith)
    have hmemCone : t • y.rep ∈ insert (0 : Cn n) (affineCone Y) :=
      Or.inr ((affineCone_smul_iff Y ht_ne y.rep).mpr ⟨y.rep_nonzero, by simpa using hy⟩)
    have hteq0 : t • y.rep = 0 := hXW_sub ⟨hmemCone, hmemW⟩
    rcases smul_eq_zero.mp hteq0 with h | h
    · exact ht_ne h
    · exact y.rep_nonzero h
  · have hp_mem : p ∈ affineCone Y := by
      rcases hman.1 with rfl | hp
      · exact False.elim (hp0 rfl)
      · exact hp
    have hU_open : IsOpen ({(0 : Cn n)}ᶜ : Set (Cn n)) := isClosed_singleton.isOpen_compl
    have heq : insert (0 : Cn n) (affineCone Y) ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) =
        affineCone Y ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]; tauto
    exact not_isComplexManifoldAt_zero_affineCone hp_mem
      (hman.congr_nhd hU_open hp0 heq)

/-- Nonzero scalar multiplication `z ↦ c • z` preserves `IsComplexManifoldAt d X` when `X` is a cone. -/
theorem isComplexManifoldAt_smul_iff {n d : ℕ} {X : Set (Cn n)} {c : ℂ} (hc : c ≠ 0)
    (hcone : ∀ z : Cn n, c • z ∈ X ↔ z ∈ X) (p : Cn n) :
    IsComplexManifoldAt d X p ↔ IsComplexManifoldAt d X (c • p) := by
  have helper : ∀ {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀_cone : ∀ z : Cn n, c₀ • z ∈ X ↔ z ∈ X)
      {p₀ : Cn n}, IsComplexManifoldAt d X p₀ → IsComplexManifoldAt d X (c₀ • p₀) := by
    intro c₀ hc₀ hc₀_cone p₀ ⟨hp₀, W, O, φ, ψ, hWo, hp₀W, hOo, hφ, hψ, himg, hleft⟩
    let sc : Cn n →L[ℂ] Cn n := c₀ • ContinuousLinearMap.id ℂ (Cn n)
    let scInv : Cn n →L[ℂ] Cn n := c₀⁻¹ • ContinuousLinearMap.id ℂ (Cn n)
    have hsc_inv : ∀ z : Cn n, scInv (sc z) = z := fun z => by
      dsimp [sc, scInv]; exact inv_smul_smul₀ hc₀ z
    have hsc_inv' : ∀ z : Cn n, sc (scInv z) = z := fun z => by
      dsimp [sc, scInv]; exact smul_inv_smul₀ hc₀ z
    refine ⟨(hc₀_cone p₀).mpr hp₀, scInv ⁻¹' W, O, fun u => sc (φ u), fun z => ψ (scInv z),
      hWo.preimage scInv.continuous, ?_, hOo,
      sc.differentiable.comp_differentiableOn hφ,
      hψ.comp scInv.differentiable.differentiableOn (fun _ hz => hz), ?_, ?_⟩
    · show scInv (c₀ • p₀) ∈ W
      have hsc_p₀ : scInv (c₀ • p₀) = p₀ := by dsimp [scInv]; exact inv_smul_smul₀ hc₀ p₀
      rwa [hsc_p₀]
    · ext z
      constructor
      · rintro ⟨u, huO, rfl⟩
        have hXW : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
        refine ⟨(hc₀_cone (φ u)).mpr hXW.1, ?_⟩
        show scInv (sc (φ u)) ∈ W
        rw [hsc_inv]; exact hXW.2
      · rintro ⟨hzX, hzW⟩
        have hz_inv_W : scInv z ∈ W := hzW
        have hz_inv_X : scInv z ∈ X := by
          have := (hc₀_cone (scInv z)).mp
          rw [show c₀ • scInv z = sc (scInv z) from rfl, hsc_inv'] at this
          exact this hzX
        have hmem : scInv z ∈ φ '' O := himg.symm ▸ ⟨hz_inv_X, hz_inv_W⟩
        obtain ⟨u, huO, hu_eq⟩ := hmem
        refine ⟨u, huO, ?_⟩
        dsimp only
        rw [hu_eq]
        exact hsc_inv' z
    · intro u huO
      dsimp only
      rw [hsc_inv]
      exact hleft u huO
  constructor
  · exact helper hc hcone
  · intro hcp
    have hinv_cone : ∀ z : Cn n, c⁻¹ • z ∈ X ↔ z ∈ X := fun z => by
      have h := (hcone (c⁻¹ • z)).symm
      rwa [smul_inv_smul₀ hc] at h
    have hres := helper (inv_ne_zero hc) hinv_cone hcp
    rwa [inv_smul_smul₀ hc] at hres

theorem hasDimNearSet_affineCone_zero_iff {n k : ℕ} (Y : Set (ProjCn n)) :
    HasDimNearSet (k + 1) (affineCone Y) 0 ↔ projHasDim k Y := by
  constructor
  · intro h
    obtain ⟨p, ⟨hp, _⟩, hman⟩ := h Set.univ isOpen_univ (Set.mem_univ 0)
    obtain ⟨hp0, hpY⟩ := hp
    let y : ProjCn n := ProjCn.mk p hp0
    let yP : Projectivization ℂ (Cn n) := y
    have hpP : p ∈ Projectivization.submodule yP := (ProjCn.mem_submodule_iff hp0).mp rfl
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hpP
    obtain ⟨c, hc⟩ := hpP
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hp0 hc.symm
    have hman_rep : IsComplexManifoldAt (k + 1) (affineCone Y) y.rep := by
      rw [← hc] at hman
      exact (isComplexManifoldAt_smul_iff hc0
        (fun z => affineCone_smul_iff Y hc0 z) y.rep).mpr hman
    exact ⟨y, hpY, hman_rep⟩
  · rintro ⟨y, hy, hman⟩ U hUo h0U
    have hcont : ContinuousAt (fun t : ℂ => t • y.rep) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hU_nhd : ∀ᶠ t : ℂ in 𝓝 0, t • y.rep ∈ U :=
      hcont.eventually (by simpa using hUo.mem_nhds h0U)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hU_nhd
    let c : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hc0 : c ≠ 0 := by
      simp only [c, ne_eq, Complex.ofReal_eq_zero]
      linarith
    have hcU : c • y.rep ∈ U := hδ_sub (by
      simp only [c, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
      linarith)
    have hc_cone : c • y.rep ∈ affineCone Y :=
      (affineCone_smul_iff Y hc0 y.rep).mpr ⟨y.rep_nonzero, by simpa using hy⟩
    have hman_c : IsComplexManifoldAt (k + 1) (affineCone Y) (c • y.rep) :=
      (isComplexManifoldAt_smul_iff hc0
        (fun z => affineCone_smul_iff Y hc0 z) y.rep).mp hman
    exact ⟨c • y.rep, ⟨hc_cone, hcU⟩, hman_c⟩

theorem hasDimNearSet_insert_zero_affineCone_iff {n d : ℕ} {Y : Set (ProjCn n)}
    (hY : Y.Nonempty) :
    HasDimNearSet d (insert (0 : Cn n) (affineCone Y)) 0 ↔
      ∃ k : ℕ, d = k + 1 ∧ projHasDim k Y := by
  cases d with
  | zero =>
    simp only [Nat.zero_ne_add_one, false_and, exists_false, iff_false]
    intro h
    obtain ⟨p, _, hman⟩ := h Set.univ isOpen_univ (Set.mem_univ 0)
    exact not_isComplexManifoldAt_zero_insert_zero_affineCone hY p hman
  | succ k =>
    simp only [Nat.add_right_cancel_iff, exists_eq_left']
    rw [← hasDimNearSet_affineCone_zero_iff]
    have hU_open : IsOpen ({(0 : Cn n)}ᶜ : Set (Cn n)) := isClosed_singleton.isOpen_compl
    have heq : insert (0 : Cn n) (affineCone Y) ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) =
        affineCone Y ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]; tauto
    constructor
    · intro h U hUo h0U
      have hcont : ContinuousAt (fun t : ℂ => t • hY.some.rep) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      obtain ⟨p, ⟨hpX, hpU⟩, hman⟩ := h U hUo h0U
      by_cases hp0 : p = 0
      · subst hp0
        obtain ⟨_, W, O, φ, ψ, hWo, h0W, hOo, hφ, hψ, himg, hleft⟩ := hman
        have hUW_nhd : ∀ᶠ t : ℂ in 𝓝 0, t • hY.some.rep ∈ U ∩ W :=
          hcont.eventually (by simpa using (hUo.inter hWo).mem_nhds ⟨h0U, h0W⟩)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hUW_nhd
        let c : ℂ := ((δ / 2 : ℝ) : ℂ)
        have hc0 : c ≠ 0 := by simp only [c, ne_eq, Complex.ofReal_eq_zero]; linarith
        have hcz_UW : c • hY.some.rep ∈ U ∩ W := hδ_sub (by
          simp only [c, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
          linarith)
        have hcz_ne : c • hY.some.rep ≠ 0 := smul_ne_zero hc0 hY.some.rep_nonzero
        have hcz_cone : c • hY.some.rep ∈ affineCone Y :=
          (affineCone_smul_iff Y hc0 _).mpr ⟨hY.some.rep_nonzero, by simpa using hY.some_mem⟩
        have hman_cz : IsComplexManifoldAt (k + 1) (insert 0 (affineCone Y)) (c • hY.some.rep) :=
          ⟨Or.inr hcz_cone, W, O, φ, ψ, hWo, hcz_UW.2, hOo, hφ, hψ, himg, hleft⟩
        exact ⟨c • hY.some.rep, ⟨hcz_cone, hcz_UW.1⟩,
          hman_cz.congr_nhd hU_open hcz_ne heq⟩
      · have hp_cone : p ∈ affineCone Y := by
          rcases hpX with rfl | hmem
          · exact False.elim (hp0 rfl)
          · exact hmem
        exact ⟨p, ⟨hp_cone, hpU⟩, hman.congr_nhd hU_open hp0 heq⟩
    · intro h U hUo h0U
      obtain ⟨p, ⟨hp_cone, hpU⟩, hman⟩ := h U hUo h0U
      exact ⟨p, ⟨Or.inr hp_cone, hpU⟩, hman.congr_nhd hU_open hp_cone.1 heq.symm⟩

theorem dimWithBot_insert_zero_affineCone {n : ℕ} {Y : Set (ProjCn n)} (hY : Y.Nonempty) :
    (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot =
      projDimWithBot Y + 1 := by
  let S_proj : Set ℕ := {k : ℕ | projHasDim k Y}
  let S_cone : Set ℕ := {d : ℕ | (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).HasDimNear d}
  have hS_eq : S_cone = (fun k : ℕ => k + 1) '' S_proj := by
    ext d
    simp only [S_cone, Set.mem_ofPred_eq, SetGerm.hasDimNear_ofSet,
      hasDimNearSet_insert_zero_affineCone_iff hY, Set.mem_image, S_proj]
    tauto
  by_cases hne : S_proj.Nonempty
  · have hne' : projDimWithBot Y ≠ ⊥ := by
      intro hbot
      obtain ⟨k, hk⟩ := hne
      have hle : (k : WithBot ℕ) ≤ projDimWithBot Y :=
        le_csSup ⟨((n - 1 : ℕ) : WithBot ℕ), fun _ ⟨m, hm, hmEq⟩ =>
          hmEq ▸ WithBot.coe_le_coe.mpr hm.le_pred.2⟩ ⟨k, hk, rfl⟩
      rw [hbot] at hle
      exact absurd hle (by simp)
    have hne_cone : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot ≠ ⊥ := by
      intro hbot
      obtain ⟨k, hk⟩ := hne
      have hk_cone : (k + 1) ∈ S_cone := by rw [hS_eq]; exact ⟨k, hk, rfl⟩
      have hle : ((k + 1 : ℕ) : WithBot ℕ) ≤
          (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot :=
        le_csSup ⟨(n : WithBot ℕ), fun _ ⟨d, hd, hdEq⟩ => by
          change (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).HasDimNear d at hd
          exact hdEq ▸ WithBot.coe_le_coe.mpr hd.le_ambient⟩ ⟨k + 1, hk_cone, rfl⟩
      rw [hbot] at hle
      exact absurd hle (by simp)
    rw [projDimWithBot_eq_coe_projDim_of_ne_bot hne',
      AnalyticGerms.dimWithBot_eq_coe_dim_of_ne_bot hne_cone]
    norm_cast
    change sSup S_cone = projDim Y + 1
    have hS_bdd : BddAbove S_proj := ⟨n - 1, fun _ hm => hm.le_pred.2⟩
    have hS_cone_bdd : BddAbove S_cone := by
      rw [hS_eq]
      exact ⟨n, by
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨h1, h2⟩ := hm.le_pred
        show m + 1 ≤ n
        omega⟩
    have hS_cone_ne : S_cone.Nonempty := by
      rw [hS_eq]; obtain ⟨k, hk⟩ := hne; exact ⟨k + 1, k, hk, rfl⟩
    apply le_antisymm
    · refine csSup_le hS_cone_ne ?_
      rw [hS_eq]
      rintro _ ⟨k, hk, rfl⟩
      exact Nat.succ_le_succ (le_csSup hS_bdd hk)
    · have hle : sSup S_proj ≤ sSup S_cone - 1 := by
        refine csSup_le hne fun k hk => ?_
        have hk1 : k + 1 ≤ sSup S_cone :=
          le_csSup hS_cone_bdd (by rw [hS_eq]; exact ⟨k, hk, rfl⟩)
        omega
      have hge1 : 1 ≤ sSup S_cone := by
        obtain ⟨k, hk⟩ := hne
        exact le_trans (Nat.succ_le_succ (Nat.zero_le k))
          (le_csSup hS_cone_bdd (by rw [hS_eq]; exact ⟨k, hk, rfl⟩))
      change projDim Y + 1 ≤ sSup S_cone
      unfold projDim
      change sSup S_proj + 1 ≤ sSup S_cone
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hS_cone_emp : S_cone = ∅ := by rw [hS_eq, hne, Set.image_empty]
    have hL : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S_cone) = ⊥
      rw [hS_cone_emp, Set.image_empty, csSup_empty]
    have hR : projDimWithBot Y = ⊥ := by
      unfold projDimWithBot
      change sSup ((fun k : ℕ => (k : WithBot ℕ)) '' S_proj) = ⊥
      rw [hne, Set.image_empty, csSup_empty]
    rw [hL, hR]
    rfl

/-- Cone-germ dimension bridge: for any scaling-invariant subset `X ⊆ ℂⁿ` (`0 ∈ X` or not) with
`ℙ(X)` nonempty, `(SetGerm.ofSet X : SetGerm0 n).dimWithBot = projDimWithBot (projOfSet X) + 1`. -/
theorem dimWithBot_cone_eq_projDimWithBot_add_one {n : ℕ} {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    (hne : (projOfSet X).Nonempty) :
    (SetGerm.ofSet X : SetGerm0 n).dimWithBot = projDimWithBot (projOfSet X) + 1 := by
  rw [← dimWithBot_insert_zero_affineCone hne]
  have hhas : ∀ d : ℕ,
      (SetGerm.ofSet X : SetGerm0 n).HasDimNear d ↔
        (SetGerm.ofSet (insert (0 : Cn n) (affineCone (projOfSet X))) : SetGerm0 n).HasDimNear d := by
    intro d
    simp only [SetGerm.hasDimNear_ofSet]
    by_cases h0X : (0 : Cn n) ∈ X
    · have heq : insert (0 : Cn n) (affineCone (projOfSet X)) = X := by
        rw [affineCone_projOfSet_of_cone hcone]
        ext z
        by_cases hz : z = 0
        · subst hz; simp [h0X]
        · simp [hz]
      rw [heq]
    · have heq : affineCone (projOfSet X) = X := by
        rw [affineCone_projOfSet_of_cone hcone]
        ext z
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hz rfl
        exact h0X hz
      cases d with
      | zero =>
        constructor
        · intro h
          obtain ⟨p, ⟨hpX, _⟩, hman⟩ := h Set.univ isOpen_univ (Set.mem_univ 0)
          rw [← heq] at hpX hman
          exact False.elim (not_isComplexManifoldAt_zero_affineCone hpX hman)
        · intro h
          obtain ⟨p, _, hman⟩ := h Set.univ isOpen_univ (Set.mem_univ 0)
          exact False.elim (not_isComplexManifoldAt_zero_insert_zero_affineCone hne p hman)
      | succ k =>
        rw [hasDimNearSet_insert_zero_affineCone_iff hne]
        simp only [Nat.add_right_cancel_iff, exists_eq_left']
        rw [← hasDimNearSet_affineCone_zero_iff, heq]
  have heq_set : {d : ℕ | (SetGerm.ofSet X : SetGerm0 n).HasDimNear d} =
      {d : ℕ | (SetGerm.ofSet (insert (0 : Cn n) (affineCone (projOfSet X))) : SetGerm0 n).HasDimNear d} := by
    ext d; exact hhas d
  unfold SetGerm.dimWithBot
  rw [heq_set]

theorem isPureProjAlgebraicSet_projOfSet_of_cone {n q : ℕ} (hq : 1 ≤ q) {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X)
    (hpure : (SetGerm.ofSet X : SetGerm0 n).IsPureVarietyGerm q) :
    IsPureProjAlgebraicSet (q - 1) (projOfSet X) := by
  have h0X : (0 : Cn n) ∈ X := by
    have hm : (SetGerm.ofSet X : SetGerm0 n).MemBase := hpure.1.memBase
    rwa [SetGerm.memBase_ofSet] at hm
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X := fun _ hc _ hz => hX.smul_mem hc hz
  have heq : insert (0 : Cn n) (affineCone (projOfSet X)) = X := by
    rw [affineCone_projOfSet_of_cone hcone]
    ext z
    by_cases hz : z = 0
    · subst hz; simp [h0X]
    · simp [hz]
  refine ⟨⟨X, hX, rfl⟩, ?_⟩
  rw [heq, show q - 1 + 1 = q by omega]
  exact hpure

theorem dimWithBot_cone_of_projDimWithBot {n q : ℕ} (hq : 1 ≤ q) {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    (hdim : projDimWithBot (projOfSet X) = ((q - 1 : ℕ) : WithBot ℕ)) :
    (SetGerm.ofSet X : SetGerm0 n).dimWithBot = (q : WithBot ℕ) := by
  have hne : (projOfSet X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, projDimWithBot_empty] at hdim
    exact absurd hdim (by simp)
  rw [dimWithBot_cone_eq_projDimWithBot_add_one hcone hne, hdim]
  norm_cast
  omega

theorem isComplexManifoldAt_submodule {n : ℕ} (S : Submodule ℂ (Cn n)) {p : Cn n} (hp : p ∈ S) :
    IsComplexManifoldAt (Module.finrank ℂ S) (S : Set (Cn n)) p := by
  let d : ℕ := Module.finrank ℂ S
  have hfin : Module.finrank ℂ (Cn d) = Module.finrank ℂ S := by simp [Cn, d]
  let e : Cn d ≃ₗ[ℂ] S := LinearEquiv.ofFinrankEq (Cn d) S hfin
  let φ : Cn d →L[ℂ] Cn n := S.subtypeL.comp e.toLinearMap.toContinuousLinearMap
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp e.injective
  obtain ⟨ψ, hψ_left⟩ := AnalyticGerms.exists_leftInv_clm_of_injective φ hφ_inj
  refine ⟨hp, Set.univ, Set.univ, φ, ψ, isOpen_univ, Set.mem_univ p, isOpen_univ,
    φ.differentiable.differentiableOn, ψ.differentiable.differentiableOn, ?_, fun u _ => hψ_left u⟩
  ext z
  simp only [Set.image_univ, Set.mem_range, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_univ,
    and_true]
  constructor
  · rintro ⟨u, rfl⟩
    exact (e u).2
  · intro hz
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    change ((e (e.symm ⟨z, hz⟩) : S) : Cn n) = z
    simp

theorem isComplexManifoldAt_affineCone_gr {m n : ℕ} (S : Gr m n) {p : Cn n}
    (hp : p ∈ affineCone (projOfSet (S : Set (Cn n)))) :
    IsComplexManifoldAt m (affineCone (projOfSet (S : Set (Cn n)))) p := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  have heq_set : affineCone (projOfSet (S : Set (Cn n))) = (S : Set (Cn n)) \ {(0 : Cn n)} :=
    affineCone_projOfSet_of_cone hcone
  rw [heq_set] at hp
  have hman : IsComplexManifoldAt m (S.subspace : Set (Cn n)) p := by
    simpa only [← S.finrank_eq] using isComplexManifoldAt_submodule S.subspace hp.1
  have hU_open : IsOpen ({(0 : Cn n)}ᶜ : Set (Cn n)) := isClosed_singleton.isOpen_compl
  have heq : (S : Set (Cn n)) ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) =
      affineCone (projOfSet (S : Set (Cn n))) ∩ ({(0 : Cn n)}ᶜ : Set (Cn n)) := by
    rw [heq_set]
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_sdiff]; tauto
  exact hman.congr_nhd hU_open hp.2 heq

theorem projDimWithBot_projOfSet_gr {m n : ℕ} (hm : 1 ≤ m) (S : Gr m n) :
    projDimWithBot (projOfSet (S : Set (Cn n))) = ((m - 1 : ℕ) : WithBot ℕ) := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  have hpos : 0 < Module.finrank ℂ S.subspace := by rw [S.finrank_eq]; omega
  obtain ⟨⟨v, hvS⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hne : (projOfSet (S : Set (Cn n))).Nonempty :=
    ⟨ProjCn.mk v hv0', v, hv0', hvS, rfl⟩
  have hS_germ := dimWithBot_cone_eq_projDimWithBot_add_one hcone hne
  have hdim_S : (SetGerm.ofSet (S.subspace : Set (Cn n)) : SetGerm0 n).dimWithBot = (m : WithBot ℕ) := by
    rw [SetGerm.dimWithBot_submodule, S.finrank_eq]
  change (SetGerm.ofSet (S.subspace : Set (Cn n)) : SetGerm0 n).dimWithBot = _ at hS_germ
  rw [hdim_S] at hS_germ
  have hne_bot : projDimWithBot (projOfSet (S : Set (Cn n))) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hS_germ
    exact absurd hS_germ (by simp)
  rw [projDimWithBot_eq_coe_projDim_of_ne_bot hne_bot] at hS_germ ⊢
  norm_cast at hS_germ ⊢
  omega

theorem isPureProjAlgebraicSet_projOfSet_gr {m n : ℕ} (hm : 1 ≤ m) (S : Gr m n) :
    IsPureProjAlgebraicSet (m - 1) (projOfSet (S : Set (Cn n))) := by
  refine isPureProjAlgebraicSet_projOfSet_of_cone hm (isHomogAlgebraicSet_submodule S.subspace) ?_
  refine ⟨SetGerm.isVarietyGerm_gr S, fun W hW => ?_⟩
  have hW' : W ∈ ({(SetGerm.ofSet (S.subspace : Set (Cn n)) : SetGerm0 n)} : Set (SetGerm0 n)) := by
    rw [← SetGerm.irredComponents_of_irreducible
      (SetGerm.isIrreducibleAnalyticGerm_submodule S.subspace)]
    exact hW
  rw [Set.mem_singleton_iff.mp hW', SetGerm.dimWithBot_submodule, S.finrank_eq]

theorem projDimWithBot_univ {n : ℕ} (hn : 1 ≤ n) :
    projDimWithBot (Set.univ : Set (ProjCn n)) = ((n - 1 : ℕ) : WithBot ℕ) := by
  have htop : projOfSet ((Gr.top n : Gr n n) : Set (Cn n)) = Set.univ := by
    ext y
    exact ⟨fun _ => trivial, fun _ => ⟨y.rep, y.rep_nonzero, trivial, y.mk_rep⟩⟩
  rw [← htop]
  exact projDimWithBot_projOfSet_gr hn (Gr.top n)

theorem eq_univ_of_isProjectiveAlgebraicSet_projDimWithBot_eq_pred {n : ℕ} (hn : 1 ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (hdim : projDimWithBot Y = ((n - 1 : ℕ) : WithBot ℕ)) : Y = Set.univ := by
  have hne : Y.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, projDimWithBot_empty] at hdim
    exact absurd hdim (by simp)
  have hcone_dim :
      (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot = (n : WithBot ℕ) := by
    rw [dimWithBot_insert_zero_affineCone hne, hdim]
    norm_cast
    omega
  have htop : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n) = ⊤ :=
    AnalyticGerms.eq_top_of_isAnalyticGerm_dimWithBot_eq_ambient
      hY.isAnalyticGerm_insert_zero_affineCone hcone_dim
  change (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n) = SetGerm.ofSet Set.univ at htop
  rw [SetGerm.ofSet_eq_iff] at htop
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp htop
  ext y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let c : ℂ := ((r / (2 * ‖y.rep‖) : ℝ) : ℂ)
  have hy_norm : 0 < ‖y.rep‖ := norm_pos_iff.mpr y.rep_nonzero
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hc_dist : dist (c • y.rep) 0 < r := by
    rw [dist_zero_right, norm_smul]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖y.rep‖))]
    calc
      (r / (2 * ‖y.rep‖)) * ‖y.rep‖ = r / 2 := by field_simp
      _ < r := half_lt_self hr_pos
  have hmem : c • y.rep ∈ insert (0 : Cn n) (affineCone Y) := (hr_sub hc_dist).mpr trivial
  rcases hmem with h0 | hcone
  · exact False.elim (smul_ne_zero hc0 y.rep_nonzero h0)
  · have hy_cone : y.rep ∈ affineCone Y := (affineCone_smul_iff Y hc0 y.rep).mp hcone
    simpa using hy_cone.2

theorem isProjSmoothPoint_projOfSet_gr {m n : ℕ} (hm : 1 ≤ m) (S : Gr m n) {y : ProjCn n}
    (hy : y ∈ projOfSet (S : Set (Cn n))) :
    IsProjSmoothPoint (projOfSet (S : Set (Cn n))) y :=
  ⟨hy, m, hm, isComplexManifoldAt_affineCone_gr S ⟨y.rep_nonzero, by simpa using hy⟩⟩

theorem holCurveTangentSet_affineCone_gr {m n : ℕ} (S : Gr m n) {y : ProjCn n}
    (hy : y ∈ projOfSet (S : Set (Cn n))) :
    holCurveTangentSet (affineCone (projOfSet (S : Set (Cn n)))) y.rep = (S : Set (Cn n)) := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  have heq : affineCone (projOfSet (S : Set (Cn n))) = (S : Set (Cn n)) \ {(0 : Cn n)} :=
    affineCone_projOfSet_of_cone hcone
  have hyS : y.rep ∈ S.subspace := (mem_projOfSet_of_cone hcone y).mp hy
  ext v
  constructor
  · rintro ⟨γ, hγ_diff, hγ0, hγ_ev, rfl⟩
    have hclosed : IsClosed (S.subspace : Set (Cn n)) := S.subspace.closed_of_finiteDimensional
    have htend : Filter.Tendsto (fun t : ℂ => t⁻¹ • (γ t - γ 0)) (𝓝[≠] (0 : ℂ))
        (𝓝 (deriv γ 0)) := by
      have hd : HasDerivAt γ (deriv γ 0) 0 := hγ_diff.hasDerivAt
      simpa [slope_def_module] using hd.tendsto_slope_zero
    have hmem_ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (γ t - γ 0) ∈ (S.subspace : Set (Cn n)) := by
      have hnhd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), γ t ∈ affineCone (projOfSet (S : Set (Cn n))) :=
        nhdsWithin_le_nhds hγ_ev
      refine hnhd.mono fun t ht => ?_
      have htS : γ t ∈ S.subspace := (heq ▸ ht).1
      exact S.subspace.smul_mem t⁻¹ (S.subspace.sub_mem htS (hγ0.symm ▸ hyS))
    exact hclosed.mem_of_tendsto htend hmem_ev
  · intro hvS
    refine ⟨fun t : ℂ => y.rep + t • v, ?_, by simp, ?_, ?_⟩
    · fun_prop
    · have hcont : ContinuousAt (fun t : ℂ => y.rep + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hne_ev : ∀ᶠ t : ℂ in 𝓝 0, y.rep + t • v ≠ 0 :=
        hcont.eventually_ne (by simpa using y.rep_nonzero)
      refine hne_ev.mono fun t hne => ?_
      rw [heq]
      exact ⟨S.subspace.add_mem hyS (S.subspace.smul_mem t hvS), hne⟩
    · have hd0 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      have hd : HasDerivAt (fun t : ℂ => y.rep + t • v) v 0 := hd0.const_add y.rep
      exact hd.deriv

theorem projTangentSpace_projOfSet_gr {m n : ℕ} (S : Gr m n) {y : ProjCn n}
    (hy : y ∈ projOfSet (S : Set (Cn n))) :
    projTangentSpace (projOfSet (S : Set (Cn n))) y = Submodule.map y.submodule.mkQ S.subspace := by
  unfold projTangentSpace
  rw [holCurveTangentSet_affineCone_gr S hy]
  change Submodule.map y.submodule.mkQ (Submodule.span ℂ (S.subspace : Set (Cn n))) =
    Submodule.map y.submodule.mkQ S.subspace
  rw [Submodule.span_coe_eq_restrictScalars]
  rfl

theorem projTangentSpace_projOfSet_gr_one {n : ℕ} (S : Gr 1 n) {y : ProjCn n}
    (hy : y ∈ projOfSet (S : Set (Cn n))) :
    projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
  rw [projTangentSpace_projOfSet_gr S hy]
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  have hyS : y.rep ∈ S.subspace := (mem_projOfSet_of_cone hcone y).mp hy
  have hle : y.submodule ≤ S.subspace := by
    let yP : Projectivization ℂ (Cn n) := y
    change Projectivization.submodule yP ≤ S.subspace
    rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    exact hyS
  have hfin_y : Module.finrank ℂ y.submodule = 1 := by
    let yP : Projectivization ℂ (Cn n) := y
    change Module.finrank ℂ (Projectivization.submodule yP) = 1
    rw [Projectivization.submodule_eq]
    exact finrank_span_singleton yP.rep_nonzero
  have heq : y.submodule = S.subspace :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_y, S.finrank_eq])
  rw [← heq]
  simp

end ProjectiveDimension

/-! ### 3. Zariski closed subsets of `Gr m n` -/

section Zariski

/-- Value of a polynomial in the frame entries `X (j, k)` (`j`-th vector, `k`-th coordinate) at
a frame `v : Fin m → ℂⁿ`. -/
noncomputable def frameEval {m n : ℕ} (v : Fin m → Cn n) (F : MvPolynomial (Fin m × Fin n) ℂ) :
    ℂ :=
  MvPolynomial.eval (fun p : Fin m × Fin n => v p.1 p.2) F

theorem frameEval_mul {m n : ℕ} (v : Fin m → Cn n) (F G : MvPolynomial (Fin m × Fin n) ℂ) :
    frameEval v (F * G) = frameEval v F * frameEval v G :=
  map_mul _ _ _

/-- `E ⊆ Gr(m, n)` is Zariski closed if there are finitely many polynomials `F` in the entries of
an `m × n` matrix such that, for every `S ∈ Gr(m, n)` and every basis `v` of `S`,
`S ∈ E ↔ F(v) = 0` for all `F` (`found:grassmannian` (e), frame form). -/
def IsZariskiClosed {m n : ℕ} (E : Set (Gr m n)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin m × Fin n) ℂ), T.Finite ∧
    ∀ (S : Gr m n) (v : Fin m → Cn n), LinearIndependent ℂ v → (∀ j, v j ∈ S) →
      (S ∈ E ↔ ∀ F ∈ T, frameEval v F = 0)

/-- A proper Zariski closed subset of `Gr(m, n)`. -/
def IsProperZariskiClosed {m n : ℕ} (E : Set (Gr m n)) : Prop :=
  IsZariskiClosed E ∧ E ≠ Set.univ

theorem span_range_frame_eq {m n : ℕ} (S : Gr m n) {v : Fin m → Cn n}
    (hv : LinearIndependent ℂ v) (hvS : ∀ j, v j ∈ S) :
    Submodule.span ℂ (Set.range v) = S.subspace := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hvS j
  · rw [finrank_span_eq_card hv, Fintype.card_fin, S.finrank_eq]

theorem exists_frame {m n : ℕ} (S : Gr m n) :
    ∃ v : Fin m → Cn n, LinearIndependent ℂ v ∧ ∀ j, v j ∈ S := by
  let b := Module.finBasisOfFinrankEq ℂ S.subspace S.finrank_eq
  exact ⟨fun j => (b j : Cn n),
    b.linearIndependent.map' S.subspace.subtype S.subspace.ker_subtype, fun j => (b j).2⟩

theorem isZariskiClosed_empty (m n : ℕ) : IsZariskiClosed (∅ : Set (Gr m n)) :=
  ⟨{1}, Set.finite_singleton 1, fun _ _ _ _ => by simp [frameEval]⟩

theorem isZariskiClosed_univ (m n : ℕ) : IsZariskiClosed (Set.univ : Set (Gr m n)) :=
  ⟨∅, Set.finite_empty, fun _ _ _ _ => by simp⟩

theorem IsZariskiClosed.inter {m n : ℕ} {E₁ E₂ : Set (Gr m n)} (h₁ : IsZariskiClosed E₁)
    (h₂ : IsZariskiClosed E₂) : IsZariskiClosed (E₁ ∩ E₂) := by
  obtain ⟨T₁, hT₁, h₁⟩ := h₁
  obtain ⟨T₂, hT₂, h₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun S v hv hvS => ?_⟩
  rw [Set.mem_inter_iff, h₁ S v hv hvS, h₂ S v hv hvS]
  constructor
  · rintro ⟨ha, hb⟩ F (hF | hF)
    exacts [ha F hF, hb F hF]
  · intro h
    exact ⟨fun F hF => h F (Or.inl hF), fun F hF => h F (Or.inr hF)⟩

theorem IsZariskiClosed.union {m n : ℕ} {E₁ E₂ : Set (Gr m n)} (h₁ : IsZariskiClosed E₁)
    (h₂ : IsZariskiClosed E₂) : IsZariskiClosed (E₁ ∪ E₂) := by
  obtain ⟨T₁, hT₁, h₁⟩ := h₁
  obtain ⟨T₂, hT₂, h₂⟩ := h₂
  refine ⟨Set.image2 (· * ·) T₁ T₂, hT₁.image2 (· * ·) hT₂, fun S v hv hvS => ?_⟩
  rw [Set.mem_union, h₁ S v hv hvS, h₂ S v hv hvS]
  constructor
  · rintro (ha | hb) _ ⟨F, hF, G, hG, rfl⟩
    · rw [frameEval_mul, ha F hF, zero_mul]
    · rw [frameEval_mul, hb G hG, mul_zero]
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨F, hF, hF0⟩, ⟨G, hG, hG0⟩⟩ := hcon
    have hFG := h _ ⟨F, hF, G, hG, rfl⟩
    rw [frameEval_mul] at hFG
    exact (mul_eq_zero.mp hFG).elim hF0 hG0

theorem isProperZariskiClosed_empty {m n : ℕ} (hmn : m ≤ n) :
    IsProperZariskiClosed (∅ : Set (Gr m n)) := by
  refine ⟨isZariskiClosed_empty m n, fun h => ?_⟩
  obtain ⟨S⟩ := Gr.nonempty_of_le hmn
  have hS : S ∈ (Set.univ : Set (Gr m n)) := Set.mem_univ S
  rw [← h] at hS
  exact hS

/-- The linear polynomial `ℓ(X (j, ·))` in the `j`-th frame vector. -/
noncomputable def frameLinearPoly {m n : ℕ} (j : Fin m) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin m × Fin n) ℂ :=
  MvPolynomial.rename (fun k : Fin n => (j, k)) (linearFormMvPoly ℓ)

@[simp] theorem frameEval_frameLinearPoly {m n : ℕ} (v : Fin m → Cn n) (j : Fin m)
    (ℓ : Cn n →ₗ[ℂ] ℂ) : frameEval v (frameLinearPoly j ℓ) = ℓ (v j) := by
  unfold frameEval frameLinearPoly
  rw [MvPolynomial.eval_rename]
  exact eval_linearFormMvPoly ℓ (v j)

/-- For any subspace `H ≤ ℂⁿ`, `{S ∈ Gr(m, n) : S ≤ H}` is Zariski closed. -/
theorem isZariskiClosed_le_submodule {m n : ℕ} (H : Submodule ℂ (Cn n)) :
    IsZariskiClosed {S : Gr m n | S.subspace ≤ H} := by
  obtain ⟨ℓ, hH⟩ := AnalyticGerms.submodule_eq_iInf_ker_linear H rfl
  refine ⟨Set.range (fun p : Fin m × Fin (n - Module.finrank ℂ H) => frameLinearPoly p.1 (ℓ p.2)),
    Set.finite_range _, fun S v hv hvS => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, frameEval_frameLinearPoly, Prod.forall]
  constructor
  · intro hle j i
    have hmem : v j ∈ (H : Set (Cn n)) := hle (hvS j)
    rw [hH] at hmem
    exact hmem i
  · intro h
    rw [← span_range_frame_eq S hv hvS, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [hH]
    exact fun i => h j i

theorem exists_basisVector_not_mem {n : ℕ} (hn : 1 ≤ n) (H : Submodule ℂ (Cn n))
    (hH : Module.finrank ℂ H = n - 1) : ∃ k : Fin n, Cn.e k ∉ H := by
  by_contra hall
  push Not at hall
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simpa [EuclideanSpace.basisFun_apply] using hall k
  have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [htop, finrank_top, hfin] at hH
  omega

theorem exists_gr_mem_basisVector {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (k : Fin n) :
    ∃ S : Gr m n, Cn.e k ∈ S := by
  classical
  obtain ⟨I, hkI, -, hI⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({k} : Finset (Fin n))) (by simp; omega) (by simp; omega)
  let g : Fin m ≃ I := (finCongr hI.symm).trans I.equivFin.symm
  let f : Fin m → Fin n := fun j => (g j : Fin n)
  have hf : Function.Injective f := Subtype.val_injective.comp g.injective
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have hli : LinearIndependent ℂ (b ∘ f) := b.linearIndependent.comp f hf
  let S : Gr m n := ⟨Submodule.span ℂ (Set.range (b ∘ f)), by
    rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
  refine ⟨S, ?_⟩
  have hk : k ∈ I := hkI (Finset.mem_singleton_self k)
  have hfk : f (g.symm ⟨k, hk⟩) = k := by simp [f]
  have hmem : (b ∘ f) (g.symm ⟨k, hk⟩) ∈ S.subspace := Submodule.subset_span ⟨_, rfl⟩
  rw [Function.comp_apply, hfk] at hmem
  simpa [b, EuclideanSpace.basisFun_apply] using hmem

/-- Part (e) of `found:projective-generic`: for a hyperplane `H ≤ ℂⁿ` and `1 ≤ m ≤ n`,
`{S ∈ Gr(m, n) : S ≤ H}` is a proper Zariski closed subset. -/
theorem isProperZariskiClosed_le_hyperplane {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (H : Submodule ℂ (Cn n)) (hH : Module.finrank ℂ H = n - 1) :
    IsProperZariskiClosed {S : Gr m n | S.subspace ≤ H} := by
  refine ⟨isZariskiClosed_le_submodule H, fun h => ?_⟩
  obtain ⟨k, hk⟩ := exists_basisVector_not_mem (by omega) H hH
  obtain ⟨S, hS⟩ := exists_gr_mem_basisVector hm1 hmn k
  have hmem : S ∈ {S : Gr m n | S.subspace ≤ H} := h ▸ Set.mem_univ S
  exact hk (hmem hS)

end Zariski

/-! ### 4. Zariski closed sets in the graph chart `planeChart` -/

section PlaneChart

theorem eval_bind₁_eq {σ τ : Type*} (x : τ → ℂ) (h : σ → MvPolynomial τ ℂ)
    (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

/-- Polynomial entries of the chart frame `j ↦ planeEmbed a (e_j)` of `planeChart a`. -/
noncomputable def planeFramePoly {n q : ℕ} (p : Fin (n + 1 - q) × Fin n) :
    MvPolynomial (Fin (Nq n q)) ℂ :=
  if hk : p.2.val < q - 1 then MvPolynomial.X (finProdFinEquiv (⟨p.2.val, hk⟩, p.1))
  else MvPolynomial.C (if p.2.val - (q - 1) = p.1.val then 1 else 0)

theorem eval_planeFramePoly {n q : ℕ} (hqn : q ≤ n) (a : Cn (Nq n q))
    (p : Fin (n + 1 - q) × Fin n) :
    MvPolynomial.eval (fun k => a k) (planeFramePoly p) = planeEmbed a (Cn.e p.1) p.2 := by
  obtain ⟨j, k⟩ := p
  simp only [planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply,
    planeFramePoly]
  split_ifs with hk hjk hjk
  · simp only [MvPolynomial.eval_X]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Cn.e, Pi.single_apply, hb]) (by simp)]
    simp [Cn.e, planeCoeff]
  · simp only [MvPolynomial.eval_C]
    have : (⟨k.val - (q - 1), by omega⟩ : Fin (n + 1 - q)) = j := Fin.ext hjk
    simp [Cn.e, this]
  · simp only [MvPolynomial.eval_C]
    have : (⟨k.val - (q - 1), by omega⟩ : Fin (n + 1 - q)) ≠ j := fun h => hjk (congrArg Fin.val h)
    simp [Cn.e, Pi.single_apply, this]

theorem planeChart_subspace {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q)) :
    (planeChart hq a).subspace = LinearMap.range (planeEmbed a) := by
  unfold planeChart
  rw [dif_pos hqn]
  simp [planeSubspace, hq, hqn]

/-- A Zariski closed subset of `Gr(n + 1 - q, n)` is, in the graph chart `planeChart`, the common
zero set of finitely many polynomials on `ℂ^{N_q}`. -/
theorem IsZariskiClosed.exists_planeChart_polys {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    {E : Set (Gr (n + 1 - q) n)} (hE : IsZariskiClosed E) :
    ∃ T : Set (MvPolynomial (Fin (Nq n q)) ℂ), T.Finite ∧
      ∀ a : Cn (Nq n q), planeChart hq a ∈ E ↔ ∀ G ∈ T, MvPolynomial.eval (fun k => a k) G = 0 := by
  obtain ⟨T, hT, hE⟩ := hE
  refine ⟨MvPolynomial.bind₁ planeFramePoly '' T, hT.image _, fun a => ?_⟩
  let b := (EuclideanSpace.basisFun (Fin (n + 1 - q)) ℂ).toBasis
  have hb : ∀ j, b j = Cn.e j := fun j => by simp [b, EuclideanSpace.basisFun_apply]
  let v : Fin (n + 1 - q) → Cn n := fun j => planeEmbed a (Cn.e j)
  have hv : LinearIndependent ℂ v := by
    have h := b.linearIndependent.map' (planeEmbed a)
      (LinearMap.ker_eq_bot.mpr (planeEmbed_injective hq hqn a))
    have hfun : (planeEmbed a) ∘ b = v := funext fun j => by simp [v, hb]
    rwa [hfun] at h
  have hvS : ∀ j, v j ∈ planeChart hq a := fun j => by
    change v j ∈ (planeChart hq a).subspace
    rw [planeChart_subspace hq hqn a]
    exact LinearMap.mem_range.mpr ⟨Cn.e j, rfl⟩
  rw [hE _ v hv hvS, Set.forall_mem_image]
  refine forall₂_congr fun F _ => ?_
  rw [eval_bind₁_eq]
  unfold frameEval
  simp only [eval_planeFramePoly hqn a]
  exact Iff.rfl

/-- If a Zariski closed `E ⊆ Gr(n + 1 - q, n)` misses some chart point `planeChart a₀`, there is a
nonzero polynomial `P` on `ℂ^{N_q}` vanishing at every `a` with `planeChart a ∈ E`. -/
theorem IsZariskiClosed.exists_planeChart_poly_ne_zero {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    {E : Set (Gr (n + 1 - q) n)} (hE : IsZariskiClosed E) {a₀ : Cn (Nq n q)}
    (ha₀ : planeChart hq a₀ ∉ E) :
    ∃ P : MvPolynomial (Fin (Nq n q)) ℂ, P ≠ 0 ∧
      ∀ a : Cn (Nq n q), planeChart hq a ∈ E → MvPolynomial.eval (fun k => a k) P = 0 := by
  obtain ⟨T, -, hT⟩ := hE.exists_planeChart_polys hq hqn
  have h₀ : ¬ ∀ G ∈ T, MvPolynomial.eval (fun k => a₀ k) G = 0 := fun h => ha₀ ((hT a₀).mpr h)
  push Not at h₀
  obtain ⟨G, hGT, hG⟩ := h₀
  refine ⟨G, fun h0 => hG (by rw [h0, map_zero]), fun a ha => (hT a).mp ha G hGT⟩

end PlaneChart

end Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
