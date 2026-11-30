import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.PlaneChart
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.FiniteMapImage

Elementary infrastructure (`0 sorry`) for the finite proper mapping theorem
(`Catlin.Cited.finiteMapImage`), built on the analytic-set and germ API of
`Catlin.C87.W6a.Setting` (`IsAnalyticSet`, `SetGerm.ofSet`, `SetGerm.dimWithBot`) and the
coordinate projections `projFirst q`, `projRest q`, `coordKernelLq n q` of
`Catlin.C87.W6a.PlaneChart`:

1. **Dimension of a set** (`setDimWithBot`) as the supremum of the germ dimensions
   `dim_z A` over `z ∈ A`, and **pure dimension** (`IsPureDimSet p A`: `dim_z A = p` at every
   `z ∈ A`), with basic bounds.
2. **Relative closedness of analytic sets**: `U \ X` is open, and `X ∩ K` is compact for every
   compact `K ⊆ U`; hence properness (compact preimages) and finiteness of fibres of a projection
   restricted to `X` pass to every analytic subset `A ⊆ X`.
3. **Homogeneous algebraic sets** (`IsHomogAlgebraicSet`): common zero loci of finitely many
   homogeneous polynomials; they are closed complex cones and analytic subsets of `ℂⁿ`.
4. **Properness for cones**: if `X` is a closed complex cone with `X ∩ ker π ⊆ {0}` for a linear
   map `π`, then `‖z‖ ≤ C ‖π z‖` on `X` and `X ∩ π⁻¹(K)` is compact for every compact `K`
   (the "algebraic case" properness of `found:finite-map-image`, used with `π = projFirst q`,
   `ker π = L_q = coordKernelLq n q`).
-/

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.FiniteMapImage

/-! ### 1. Dimension of a set and pure dimension -/

section SetDimension

/-- Dimension (in `WithBot ℕ`, `⊥` for `∅`) of a set `A ⊆ ℂⁿ`: the supremum over `z ∈ A` of the
dimension `dim_z A` of the germ of `A` at `z`. -/
noncomputable def setDimWithBot {n : ℕ} (A : Set (Cn n)) : WithBot ℕ :=
  sSup ((fun z : Cn n => (SetGerm.ofSet A : SetGerm n z).dimWithBot) '' A)

/-- `A ⊆ ℂⁿ` is pure `p`-dimensional: `dim_z A = p` at every point `z ∈ A`. -/
def IsPureDimSet {n : ℕ} (p : ℕ) (A : Set (Cn n)) : Prop :=
  ∀ z ∈ A, (SetGerm.ofSet A : SetGerm n z).dimWithBot = (p : WithBot ℕ)

/-- The dimension of any germ in `ℂⁿ` is at most `n`. -/
theorem dimWithBot_le_ambient {n : ℕ} {z₀ : Cn n} (V : SetGerm n z₀) :
    V.dimWithBot ≤ (n : WithBot ℕ) := by
  unfold SetGerm.dimWithBot
  refine csSup_le' ?_
  rintro _ ⟨d, hd, rfl⟩
  exact WithBot.coe_le_coe.mpr hd.le_ambient

private theorem bddAbove_germDims {n : ℕ} (A : Set (Cn n)) :
    BddAbove ((fun z : Cn n => (SetGerm.ofSet A : SetGerm n z).dimWithBot) '' A) :=
  ⟨(n : WithBot ℕ), by rintro _ ⟨z, _, rfl⟩; exact dimWithBot_le_ambient _⟩

@[simp] theorem setDimWithBot_empty (n : ℕ) : setDimWithBot (∅ : Set (Cn n)) = ⊥ := by
  simp [setDimWithBot]

theorem setDimWithBot_le_ambient {n : ℕ} (A : Set (Cn n)) :
    setDimWithBot A ≤ (n : WithBot ℕ) := by
  unfold setDimWithBot
  refine csSup_le' ?_
  rintro _ ⟨z, _, rfl⟩
  exact dimWithBot_le_ambient _

/-- `dim_z A ≤ dim A` for every `z ∈ A`. -/
theorem dimWithBot_le_setDimWithBot {n : ℕ} {A : Set (Cn n)} {z : Cn n} (hz : z ∈ A) :
    (SetGerm.ofSet A : SetGerm n z).dimWithBot ≤ setDimWithBot A :=
  le_csSup (bddAbove_germDims A) ⟨z, hz, rfl⟩

/-- `dim A ≤ d` as soon as `dim_z A ≤ d` at every `z ∈ A`. -/
theorem setDimWithBot_le_of_forall {n : ℕ} {A : Set (Cn n)} {d : WithBot ℕ}
    (h : ∀ z ∈ A, (SetGerm.ofSet A : SetGerm n z).dimWithBot ≤ d) : setDimWithBot A ≤ d := by
  unfold setDimWithBot
  refine csSup_le' ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

theorem isPureDimSet_empty {n : ℕ} (p : ℕ) : IsPureDimSet p (∅ : Set (Cn n)) :=
  fun _ hz => absurd hz (Set.notMem_empty _)

/-- A nonempty pure `p`-dimensional set has dimension `p`. -/
theorem IsPureDimSet.setDimWithBot_eq {n p : ℕ} {A : Set (Cn n)} (h : IsPureDimSet p A)
    (hne : A.Nonempty) : setDimWithBot A = (p : WithBot ℕ) := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine le_antisymm (setDimWithBot_le_of_forall fun z hz => (h z hz).le) ?_
  rw [← h z₀ hz₀]
  exact dimWithBot_le_setDimWithBot hz₀

end SetDimension

/-! ### 2. Relative closedness of analytic sets and inherited properness -/

section RelativeClosedness

/-- The complement `U \ X` of an analytic subset `X` of `U` is open: `X` is closed in `U`. -/
theorem isOpen_diff_of_isAnalyticSet {n : ℕ} {U X : Set (Cn n)} (hX : IsAnalyticSet U X) :
    IsOpen (U \ X) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨hpU, hpX⟩
  obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := hX.2.2 p hpU
  have hzero : ∀ z ∈ W, (∀ i, f i z = 0) → z ∈ X := fun z hzW hz => by
    have hmem : z ∈ {z ∈ W | ∀ i, f i z = 0} := ⟨hzW, hz⟩
    rw [← hXW] at hmem
    exact hmem.1
  have hex : ∃ i, f i p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpX (hzero p hpW hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨W ∩ f i ⁻¹' {0}ᶜ, ?_, ?_, ⟨hpW, hi⟩⟩
  · rintro z ⟨hzW, hzi⟩
    refine ⟨hWU hzW, fun hzX => hzi ?_⟩
    have hmem : z ∈ X ∩ W := ⟨hzX, hzW⟩
    rw [hXW] at hmem
    exact hmem.2 i
  · exact (hf i).continuousOn.isOpen_inter_preimage hWo isOpen_compl_singleton

/-- An analytic subset `X` of `U` meets every compact `K ⊆ U` in a compact set. -/
theorem isCompact_inter_of_isAnalyticSet {n : ℕ} {U X K : Set (Cn n)} (hX : IsAnalyticSet U X)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (X ∩ K) := by
  have heq : X ∩ K = K \ (U \ X) := by
    ext z
    constructor
    · rintro ⟨hzX, hzK⟩
      exact ⟨hzK, fun h => h.2 hzX⟩
    · rintro ⟨hzK, hz⟩
      refine ⟨?_, hzK⟩
      by_contra hzX
      exact hz ⟨hKU hzK, hzX⟩
  rw [heq]
  exact hK.diff (isOpen_diff_of_isAnalyticSet hX)

/-- Properness passes to analytic subsets: if `X ∩ π⁻¹(K)` is compact for every compact
`K ⊆ U'`, the same holds for every analytic subset `A ⊆ X` of `U` (with `X ⊆ U`). -/
theorem isCompact_inter_preimage_of_subset {n m : ℕ} {U A X : Set (Cn n)} {U' : Set (Cn m)}
    {π : Cn n → Cn m} (hA : IsAnalyticSet U A) (hAX : A ⊆ X) (hXU : X ⊆ U)
    (hprop : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ π ⁻¹' K)) :
    ∀ K ⊆ U', IsCompact K → IsCompact (A ∩ π ⁻¹' K) := by
  intro K hKU' hK
  have hcpt := isCompact_inter_of_isAnalyticSet hA (hprop K hKU' hK)
    (Set.inter_subset_left.trans hXU)
  have heq : A ∩ (X ∩ π ⁻¹' K) = A ∩ π ⁻¹' K := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hAX h.1, h.2⟩⟩
  rwa [heq] at hcpt

/-- Finiteness of fibres passes to subsets. -/
theorem finite_fibre_of_subset {n m : ℕ} {A X : Set (Cn n)} {π : Cn n → Cn m} (hAX : A ⊆ X)
    (hfin : ∀ w, (X ∩ π ⁻¹' {w}).Finite) : ∀ w, (A ∩ π ⁻¹' {w}).Finite :=
  fun w => (hfin w).subset (Set.inter_subset_inter_left _ hAX)

/-- The product set `{z | projFirst q z ∈ univ ∧ projRest q z ∈ univ}` is all of `ℂⁿ`. -/
@[simp] theorem cylinder_univ_univ (n q : ℕ) :
    {z : Cn n | projFirst q z ∈ (Set.univ : Set (Cn q)) ∧
      projRest q z ∈ (Set.univ : Set (Cn (n - q)))} = Set.univ := by
  ext z; simp

end RelativeClosedness

/-! ### 3. Homogeneous algebraic sets -/

section HomogAlgebraicSets

/-- A homogeneous complex algebraic subset `X ⊆ ℂⁿ`: the common zero locus of finitely many
homogeneous complex polynomials `P i` (of degrees `deg i`). -/
def IsHomogAlgebraicSet {n : ℕ} (X : Set (Cn n)) : Prop :=
  ∃ (r : ℕ) (P : Fin r → MvPolynomial (Fin n) ℂ) (deg : Fin r → ℕ),
    (∀ i : Fin r, (P i).IsHomogeneous (deg i)) ∧
    X = {z : Cn n | ∀ i : Fin r, MvPolynomial.eval (fun j => z j) (P i) = 0}

/-- `P(c z) = c^d P(z)` for a homogeneous polynomial `P` of degree `d`. -/
theorem eval_smul_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (z : Cn n) :
    MvPolynomial.eval (fun j => (c • z) j) P = c ^ d * MvPolynomial.eval (fun j => z j) P := by
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ j ∈ e.support, e j = d := by
    have hw := hP (MvPolynomial.mem_support_iff.mp he)
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem isHomogAlgebraicSet_empty (n : ℕ) : IsHomogAlgebraicSet (∅ : Set (Cn n)) :=
  ⟨1, fun _ => 1, fun _ => 0, fun _ => MvPolynomial.isHomogeneous_one _ _, by ext z; simp⟩

theorem isHomogAlgebraicSet_univ (n : ℕ) : IsHomogAlgebraicSet (Set.univ : Set (Cn n)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by ext z; simp⟩

theorem IsHomogAlgebraicSet.inter {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h₁ : IsHomogAlgebraicSet X₁) (h₂ : IsHomogAlgebraicSet X₂) :
    IsHomogAlgebraicSet (X₁ ∩ X₂) := by
  obtain ⟨r₁, P₁, deg₁, hP₁, rfl⟩ := h₁
  obtain ⟨r₂, P₂, deg₂, hP₂, rfl⟩ := h₂
  refine ⟨r₁ + r₂, Fin.append P₁ P₂, Fin.append deg₁ deg₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using hP₁ i₁
    · simpa [Fin.append_right] using hP₂ i₂
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [Fin.append_left] using h1 i₁
      · simpa [Fin.append_right] using h2 i₂
    · intro h
      exact ⟨fun i₁ => by simpa [Fin.append_left] using h (Fin.castAdd r₂ i₁),
        fun i₂ => by simpa [Fin.append_right] using h (Fin.natAdd r₁ i₂)⟩

/-- Homogeneous algebraic sets are complex cones. -/
theorem IsHomogAlgebraicSet.smul_mem {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (c : ℂ) {z : Cn n} (hz : z ∈ X) : c • z ∈ X := by
  obtain ⟨r, P, deg, hP, rfl⟩ := hX
  intro i
  rw [eval_smul_of_isHomogeneous (hP i) c z, hz i, mul_zero]

theorem IsHomogAlgebraicSet.zero_mem {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (hne : X.Nonempty) : (0 : Cn n) ∈ X := by
  obtain ⟨z, hz⟩ := hne
  simpa using hX.smul_mem 0 hz

/-- A homogeneous algebraic set is an analytic subset of `ℂⁿ`. -/
theorem IsHomogAlgebraicSet.isAnalyticSet {n : ℕ} {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) : IsAnalyticSet Set.univ X := by
  obtain ⟨r, P, _, _, rfl⟩ := hX
  refine ⟨isOpen_univ, Set.subset_univ _, fun p _ => ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, r,
    fun i z => MvPolynomial.eval (fun j => z j) (P i),
    fun i => (Standard.Holomorphic.differentiable_mvPolynomial_cn (P i)).differentiableOn, ?_⟩
  ext z; simp

theorem IsHomogAlgebraicSet.isClosed {n : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X) :
    IsClosed X := by
  have h := isOpen_diff_of_isAnalyticSet hX.isAnalyticSet
  rw [← Set.compl_eq_univ_sdiff] at h
  exact isOpen_compl_iff.mp h

end HomogAlgebraicSets

/-! ### 4. Properness of linear projections on cones -/

section ConeProperness

/-- Uniform cone estimate: if `X` is a closed complex cone and `π` is a continuous linear map
with `X ∩ ker π ⊆ {0}`, then `‖z‖ ≤ C ‖π z‖` on `X` for some `C > 0`. -/
theorem cone_bound {n m : ℕ} (π : Cn n →L[ℂ] Cn m) {X : Set (Cn n)} (hXc : IsClosed X)
    (hcone : ∀ c : ℂ, ∀ z ∈ X, c • z ∈ X) (hker : ∀ z ∈ X, π z = 0 → z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ X, ‖z‖ ≤ C * ‖π z‖ := by
  let S : Set (Cn n) := X ∩ Metric.sphere 0 1
  have hS : IsCompact S :=
    (isCompact_sphere (0 : Cn n) 1).of_isClosed_subset (hXc.inter Metric.isClosed_sphere)
      Set.inter_subset_right
  -- normalization `z / ‖z‖ ∈ S` for `0 ≠ z ∈ X`
  have hnormalize : ∀ z ∈ X, z ≠ 0 → ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ S := by
    intro z hzX hz0
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨hcone _ z hzX, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hzn.le)]
    exact inv_mul_cancel₀ hzn.ne'
  by_cases hSne : S.Nonempty
  · obtain ⟨z₀, hz₀S, hmin⟩ :=
      hS.exists_isMinOn hSne (continuous_norm.comp π.continuous).continuousOn
    have hz₀ne : z₀ ≠ 0 := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp hz₀S.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hc : 0 < ‖π z₀‖ := norm_pos_iff.mpr fun h => hz₀ne (hker z₀ hz₀S.1 h)
    refine ⟨‖π z₀‖⁻¹, inv_pos.mpr hc, fun z hzX => ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h1 : ‖π z₀‖ ≤ ‖π (((‖z‖⁻¹ : ℝ) : ℂ) • z)‖ := hmin (hnormalize z hzX hz0)
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hzn.le)] at h1
      have h2 : ‖π z₀‖ * ‖z‖ ≤ ‖π z‖ := by
        have := mul_le_mul_of_nonneg_right h1 hzn.le
        rwa [mul_comm ‖z‖⁻¹, mul_assoc, inv_mul_cancel₀ hzn.ne', mul_one] at this
      rw [le_inv_mul_iff₀ hc]
      exact h2
  · refine ⟨1, one_pos, fun z hzX => ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · exact absurd ⟨_, hnormalize z hzX hz0⟩ hSne

/-- Properness of a linear projection on a closed cone meeting its kernel only at `0`:
`X ∩ π⁻¹(K)` is compact for every compact `K`. -/
theorem isCompact_inter_preimage_of_cone {n m : ℕ} (π : Cn n →L[ℂ] Cn m) {X : Set (Cn n)}
    (hXc : IsClosed X) (hcone : ∀ c : ℂ, ∀ z ∈ X, c • z ∈ X)
    (hker : ∀ z ∈ X, π z = 0 → z = 0) {K : Set (Cn m)} (hK : IsCompact K) :
    IsCompact (X ∩ π ⁻¹' K) := by
  obtain ⟨C, hC, hbound⟩ := cone_bound π hXc hcone hker
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : Cn n) (C * R)).of_isClosed_subset
    (hXc.inter (hK.isClosed.preimage π.continuous)) ?_
  rintro z ⟨hzX, hzK⟩
  rw [mem_closedBall_zero_iff]
  exact (hbound z hzX).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hzK)) hC.le)

/-- The algebraic-case properness of `found:finite-map-image` with `π = projFirst q`: a
homogeneous algebraic `X ⊆ ℂⁿ` with `X ∩ L_q ⊆ {0}` has compact `X ∩ π⁻¹(K)` for all compact
`K ⊆ ℂ^q`. -/
theorem IsHomogAlgebraicSet.isCompact_inter_preimage_projFirst {n q : ℕ} {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0})
    {K : Set (Cn q)} (hK : IsCompact K) : IsCompact (X ∩ projFirst q ⁻¹' K) := by
  refine isCompact_inter_preimage_of_cone (projFirst q) hX.isClosed
    (fun c z hz => hX.smul_mem c hz) (fun z hzX hz => ?_) hK
  have hmem : z ∈ X ∩ (coordKernelLq n q : Set (Cn n)) := by
    refine ⟨hzX, ?_⟩
    simp only [coordKernelLq, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hz
  exact hL hmem

end ConeProperness

end Catlin.Standard.AnalyticGeometry.FiniteMapImage
