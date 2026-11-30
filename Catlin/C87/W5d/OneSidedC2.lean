import Catlin.C87.W5a.SmoothUpToBoundary
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.ChartIdentify
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.C87.W5d.OneSidedC2

One-sided `C^2` functions `C^2_os(U ∩ Ω̄)`, boundary complex Hessians, and local Hestenes `C^2`
extension across `bΩ` (Definition 18.1, `pde:def:W5-one-sided`, Catlin 1987, §2, pp. 136–137):
* `oneSidedC2 Ω U` (`[pde:def:W5-one-sided]`): real-valued functions `λ ∈ C^2(U ∩ Ω; ℝ)` (`U` open)
  such that `λ` and its first and second real derivatives on `U ∩ Ω` extend continuously to
  `U ∩ closure Ω`.
* Equivalence with real coordinate partial derivatives `∂^β λ` (`|β| ≤ 2`)
  (`mem_oneSidedC2_iff_realPartials`), `ℝ`-vector-space structure (`oneSidedC2Submodule`),
  locality on `U ∩ closure Ω` (`oneSidedC2_congr`), monotonicity in `U` (`oneSidedC2.mono`), and
  inclusion `C^2(U ∩ Ω̄) ⊆ C^2_os(U ∩ Ω̄)` (`CkUpToBoundary.mem_oneSidedC2`).
* Boundary complex Hessian and `H_q(λ)` evaluated via the unique interior continuous extensions
  (`oneSidedDzDzbar`, `oneSidedLeviAt`, `oneSidedLeviMatrixAt`, `oneSidedHq`, `Setting.oneSidedHq`),
  with unconditional agreement with `Hq` on `Ω`, agreement with `HqClosure` and `C^2` extensions on
  `U ∩ closure Ω`, unconditional locality on `U ∩ Ω` (`oneSidedHq_congr`), continuity on
  `U ∩ closure Ω`, and Hermitian symmetry up to `bΩ`.
* Constructive Hestenes `(6, -8, 3)` reflection helper (`BoundaryChart.shrinkForOneSidedC2`)
  shrinking any admissible boundary chart `𝒱` to `𝒱^♭` on which every `λ ∈ C^2_os(W ∩ Ω̄)` restricts
  to `C^2(W^♭ ∩ Ω̄)`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder Topology

namespace Catlin.C87

/-! ## 1. Definition of `oneSidedC2` (`pde:def:W5-one-sided`) and basic API -/

section OneSidedDefinition

variable {n : ℕ}

/-- [pde:def:W5-one-sided] One-sided `C^2` real-valued functions `C^2_os(U ∩ Ω̄)` for an open set
`U ⊆ ℂⁿ`: `U` is open, `λ ∈ C^2(U ∩ Ω; ℝ)`, `λ` is continuous on `U ∩ closure Ω`, and the first
and second real Fréchet derivatives of `λ` on `U ∩ Ω` extend continuously to `U ∩ closure Ω`
(equivalently, every partial derivative `∂^β λ`, `|β| ≤ 2`, extends continuously to
`U ∩ closure Ω`). -/
def oneSidedC2 (Ω U : Set (Cn n)) : Set (Cn n → ℝ) :=
  {lam |
    IsOpen U ∧
    ContDiffOn ℝ 2 lam (U ∩ Ω) ∧
    ContinuousOn lam (U ∩ closure Ω) ∧
    (∃ d₁ : Cn n → (Cn n →L[ℝ] ℝ),
      ContinuousOn d₁ (U ∩ closure Ω) ∧
      Set.EqOn d₁ (fderiv ℝ lam) (U ∩ Ω)) ∧
    (∃ d₂ : Cn n → (Cn n →L[ℝ] Cn n →L[ℝ] ℝ),
      ContinuousOn d₂ (U ∩ closure Ω) ∧
      Set.EqOn d₂ (fderiv ℝ (fderiv ℝ lam)) (U ∩ Ω))}

/-- `Setting`-scoped abbreviation `S.oneSidedC2 U = oneSidedC2 S.Ω U`. -/
abbrev Setting.oneSidedC2 (S : Setting n) (U : Set (Cn n)) : Set (Cn n → ℝ) :=
  C87.oneSidedC2 S.Ω U

/-- Boundary strip `S_δ = {z ∈ S.Ω | -δ < S.r z ∧ S.r z < 0}` (`c87:thm:2.2`, `c87:cor:W5-strip`). -/
def Setting.strip (S : Setting n) (δ : ℝ) : Set (Cn n) :=
  {z ∈ S.Ω | -δ < S.r z ∧ S.r z < 0}

@[simp] theorem Setting.mem_strip_iff (S : Setting n) (δ : ℝ) (z : Cn n) :
    z ∈ S.strip δ ↔ -δ < S.r z ∧ S.r z < 0 := by
  simp only [Setting.strip, S.isDef.mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩

theorem Setting.strip_subset_Ω (S : Setting n) (δ : ℝ) : S.strip δ ⊆ S.Ω :=
  fun _ hz => hz.1

theorem Setting.strip_eq_empty_of_nonpos (S : Setting n) {δ : ℝ} (hδ : δ ≤ 0) :
    S.strip δ = ∅ := by
  ext z
  simp only [Setting.mem_strip_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  linarith

theorem Setting.isOpen_strip (S : Setting n) (δ : ℝ) : IsOpen (S.strip δ) := by
  have heq : S.strip δ = {z | -δ < S.r z} ∩ {z | S.r z < 0} := by
    ext z; simp [Setting.mem_strip_iff]
  rw [heq]
  exact (isOpen_lt continuous_const S.isDef.smooth.continuous).inter
    (isOpen_lt S.isDef.smooth.continuous continuous_const)

theorem oneSidedC2_of_not_isOpen {Ω U : Set (Cn n)} (hU : ¬ IsOpen U) :
    oneSidedC2 Ω U = ∅ := by
  ext lam
  exact iff_of_false (fun h => hU h.1) not_false

@[simp] theorem oneSidedC2_empty_right (Ω : Set (Cn n)) :
    oneSidedC2 Ω (∅ : Set (Cn n)) = Set.univ := by
  ext lam
  refine iff_of_true ⟨isOpen_empty, ?_, ?_, ⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩ trivial
  · rw [Set.empty_inter]; exact contDiffOn_empty
  · rw [Set.empty_inter]; exact continuousOn_empty _
  · rw [Set.empty_inter]; exact continuousOn_empty _
  · rw [Set.empty_inter]; exact Set.eqOn_empty _ _
  · rw [Set.empty_inter]; exact continuousOn_empty _
  · rw [Set.empty_inter]; exact Set.eqOn_empty _ _

theorem oneSidedC2_empty_left {U : Set (Cn n)} (hU : IsOpen U) :
    oneSidedC2 (∅ : Set (Cn n)) U = Set.univ := by
  ext lam
  refine iff_of_true ⟨hU, ?_, ?_, ⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩ trivial
  · rw [Set.inter_empty]; exact contDiffOn_empty
  · rw [closure_empty, Set.inter_empty]; exact continuousOn_empty _
  · rw [closure_empty, Set.inter_empty]; exact continuousOn_empty _
  · rw [Set.inter_empty]; exact Set.eqOn_empty _ _
  · rw [closure_empty, Set.inter_empty]; exact continuousOn_empty _
  · rw [Set.inter_empty]; exact Set.eqOn_empty _ _

theorem oneSidedC2.isOpen_U {Ω U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) : IsOpen U := h.1

theorem oneSidedC2.contDiffOn {Ω U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) : ContDiffOn ℝ 2 lam (U ∩ Ω) := h.2.1

theorem oneSidedC2.continuousOn {Ω U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) : ContinuousOn lam (U ∩ closure Ω) := h.2.2.1

theorem oneSidedC2.exists_fderiv_ext {Ω U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) :
    ∃ d₁ : Cn n → (Cn n →L[ℝ] ℝ),
      ContinuousOn d₁ (U ∩ closure Ω) ∧ Set.EqOn d₁ (fderiv ℝ lam) (U ∩ Ω) :=
  h.2.2.2.1

theorem oneSidedC2.exists_fderiv2_ext {Ω U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) :
    ∃ d₂ : Cn n → (Cn n →L[ℝ] Cn n →L[ℝ] ℝ),
      ContinuousOn d₂ (U ∩ closure Ω) ∧ Set.EqOn d₂ (fderiv ℝ (fderiv ℝ lam)) (U ∩ Ω) :=
  h.2.2.2.2

/-- Density of `U ∩ Ω` in `U ∩ closure Ω` whenever `IsOpen U`. -/
theorem inter_closure_subset_closure_inter {X : Type*} [TopologicalSpace X]
    {Ω U : Set X} (hU : IsOpen U) :
    U ∩ closure Ω ⊆ closure (U ∩ Ω) := by
  rintro z ⟨hzU, hzcl⟩
  rw [mem_closure_iff]
  intro W hW hzW
  obtain ⟨w, hwWU, hwΩ⟩ := mem_closure_iff.mp hzcl (W ∩ U) (hW.inter hU) ⟨hzW, hzU⟩
  exact ⟨w, hwWU.1, hwWU.2, hwΩ⟩

/-- Uniqueness of continuous extensions from `U ∩ Ω` to `U ∩ closure Ω` when `IsOpen U`. -/
theorem eqOn_of_continuousOn_inter_closure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {Ω U : Set X} (hU : IsOpen U) {g₁ g₂ : X → Y}
    (hg₁ : ContinuousOn g₁ (U ∩ closure Ω)) (hg₂ : ContinuousOn g₂ (U ∩ closure Ω))
    (heq : Set.EqOn g₁ g₂ (U ∩ Ω)) :
    Set.EqOn g₁ g₂ (U ∩ closure Ω) := by
  intro z hz
  have hzcl : z ∈ closure (U ∩ Ω) := inter_closure_subset_closure_inter hU hz
  have : Filter.NeBot (nhdsWithin z (U ∩ Ω)) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
  have hsub : U ∩ Ω ⊆ U ∩ closure Ω := Set.inter_subset_inter_right U subset_closure
  have ht₁ : Filter.Tendsto g₁ (nhdsWithin z (U ∩ Ω)) (nhds (g₁ z)) :=
    (hg₁ z hz).mono hsub
  have ht₂ : Filter.Tendsto g₁ (nhdsWithin z (U ∩ Ω)) (nhds (g₂ z)) :=
    ((hg₂ z hz).mono hsub).congr'
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, self_mem_nhdsWithin, fun w hw => (heq hw).symm⟩)
  exact tendsto_nhds_unique ht₁ ht₂

/-- Restriction monotonicity: if `U₁ ⊆ U₂` with `U₁` open, then
`C^2_os(U₂ ∩ Ω̄) ⊆ C^2_os(U₁ ∩ Ω̄)`. -/
theorem oneSidedC2.mono {Ω U₁ U₂ : Set (Cn n)} (hU₁ : IsOpen U₁) (hsub : U₁ ⊆ U₂) :
    oneSidedC2 Ω U₂ ⊆ oneSidedC2 Ω U₁ := by
  rintro lam ⟨_, hc2, hcont, ⟨d₁, hd₁c, hd₁eq⟩, ⟨d₂, hd₂c, hd₂eq⟩⟩
  have hsubΩ : U₁ ∩ Ω ⊆ U₂ ∩ Ω := Set.inter_subset_inter_left Ω hsub
  have hsubCl : U₁ ∩ closure Ω ⊆ U₂ ∩ closure Ω := Set.inter_subset_inter_left (closure Ω) hsub
  exact ⟨hU₁, hc2.mono hsubΩ, hcont.mono hsubCl,
    ⟨d₁, hd₁c.mono hsubCl, hd₁eq.mono hsubΩ⟩,
    ⟨d₂, hd₂c.mono hsubCl, hd₂eq.mono hsubΩ⟩⟩

/-- Locality on `U ∩ closure Ω`: when `IsOpen Ω`, membership in `oneSidedC2 Ω U` depends only on
the values of `λ` on `U ∩ closure Ω` (ignoring any junk values outside `U ∩ closure Ω`). -/
theorem oneSidedC2_congr {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) {lam₁ lam₂ : Cn n → ℝ}
    (h : lam₁ ∈ oneSidedC2 Ω U) (heq : Set.EqOn lam₁ lam₂ (U ∩ closure Ω)) :
    lam₂ ∈ oneSidedC2 Ω U := by
  obtain ⟨hU, hc2, hcont, ⟨d₁, hd₁c, hd₁eq⟩, ⟨d₂, hd₂c, hd₂eq⟩⟩ := h
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have heqO : Set.EqOn lam₁ lam₂ (U ∩ Ω) :=
    heq.mono (Set.inter_subset_inter_right U subset_closure)
  have hf1 : Set.EqOn (fderiv ℝ lam₁) (fderiv ℝ lam₂) (U ∩ Ω) := by
    intro z hz
    have hev : lam₁ =ᶠ[nhds z] lam₂ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, fun w hw => heqO hw⟩
    exact hev.fderiv_eq
  have hf2 : Set.EqOn (fderiv ℝ (fderiv ℝ lam₁)) (fderiv ℝ (fderiv ℝ lam₂)) (U ∩ Ω) := by
    intro z hz
    have hev : fderiv ℝ lam₁ =ᶠ[nhds z] fderiv ℝ lam₂ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, fun w hw => hf1 hw⟩
    exact hev.fderiv_eq
  exact ⟨hU, hc2.congr heqO.symm, hcont.congr heq.symm,
    ⟨d₁, hd₁c, hd₁eq.trans hf1⟩,
    ⟨d₂, hd₂c, hd₂eq.trans hf2⟩⟩

theorem const_mem_oneSidedC2 (Ω : Set (Cn n)) {U : Set (Cn n)} (hU : IsOpen U) (c : ℝ) :
    (fun _ : Cn n => c) ∈ oneSidedC2 Ω U := by
  refine ⟨hU, contDiffOn_const, continuousOn_const,
    ⟨0, continuousOn_const, fun z _ => ?_⟩,
    ⟨0, continuousOn_const, fun z _ => ?_⟩⟩
  · simp
  · have h0 : fderiv ℝ (fun _ : Cn n => c) = 0 := by ext w v; simp
    simp [h0]

theorem zero_mem_oneSidedC2 (Ω : Set (Cn n)) {U : Set (Cn n)} (hU : IsOpen U) :
    (0 : Cn n → ℝ) ∈ oneSidedC2 Ω U :=
  const_mem_oneSidedC2 Ω hU 0

private lemma continuousOn_clm2_add {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → (Cn n →L[ℝ] Cn n →L[ℝ] ℝ)} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (f + g) s := by
  have h1 : IsTopologicalAddGroup (Cn n →L[ℝ] ℝ) :=
    @ContinuousLinearMap.isTopologicalAddGroup ℝ ℝ _ _ (RingHom.id ℝ)
      (Cn n) ℝ _ _ _ _ _ _ inferInstance
  have h2 : IsTopologicalAddGroup (Cn n →L[ℝ] Cn n →L[ℝ] ℝ) :=
    @ContinuousLinearMap.isTopologicalAddGroup ℝ ℝ _ _ (RingHom.id ℝ)
      (Cn n) (Cn n →L[ℝ] ℝ) _ _ _ _ _ _ h1
  exact @ContinuousOn.add (Cn n →L[ℝ] Cn n →L[ℝ] ℝ) _ _ h2.toContinuousAdd X _ f g s hf hg

private lemma continuousOn_clm2_finsetSum {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset ι) {f : ι → X → (Cn n →L[ℝ] Cn n →L[ℝ] ℝ)}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const :
      ContinuousOn (fun _ : X => (0 : Cn n →L[ℝ] Cn n →L[ℝ] ℝ)) s)
  | insert a t ha ih =>
    have hadd := continuousOn_clm2_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ => Finset.sum_insert ha

theorem add_mem_oneSidedC2 {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)}
    {lam₁ lam₂ : Cn n → ℝ} (h₁ : lam₁ ∈ oneSidedC2 Ω U) (h₂ : lam₂ ∈ oneSidedC2 Ω U) :
    lam₁ + lam₂ ∈ oneSidedC2 Ω U := by
  obtain ⟨hU, hc₁, hcont₁, ⟨d₁, hd₁c, hd₁eq⟩, ⟨e₁, he₁c, he₁eq⟩⟩ := h₁
  obtain ⟨_, hc₂, hcont₂, ⟨d₂, hd₂c, hd₂eq⟩, ⟨e₂, he₂c, he₂eq⟩⟩ := h₂
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hf1_eq : ∀ z ∈ U ∩ Ω, fderiv ℝ (lam₁ + lam₂) z = fderiv ℝ lam₁ z + fderiv ℝ lam₂ z := by
    intro z hz
    have hd1 : DifferentiableAt ℝ lam₁ z :=
      (hc₁.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ lam₂ z :=
      (hc₂.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
    exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  have hf2_eq : ∀ z ∈ U ∩ Ω,
      fderiv ℝ (fderiv ℝ (lam₁ + lam₂)) z =
        fderiv ℝ (fderiv ℝ lam₁) z + fderiv ℝ (fderiv ℝ lam₂) z := by
    intro z hz
    have hev : fderiv ℝ (lam₁ + lam₂) =ᶠ[nhds z] (fderiv ℝ lam₁ + fderiv ℝ lam₂) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, hf1_eq⟩
    rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fderiv ℝ lam₁) z :=
      ((hc₁.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ lam₂) z :=
      ((hc₂.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hz)
    exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  refine ⟨hU, hc₁.add hc₂, hcont₁.add hcont₂,
    ⟨d₁ + d₂, hd₁c.add hd₂c, fun z hz => by simp [Pi.add_apply, hd₁eq hz, hd₂eq hz, hf1_eq z hz]⟩,
    ⟨e₁ + e₂, continuousOn_clm2_add he₁c he₂c,
      fun z hz => by simp [Pi.add_apply, he₁eq hz, he₂eq hz, hf2_eq z hz]⟩⟩

theorem smul_mem_oneSidedC2 {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)} (c : ℝ)
    {lam : Cn n → ℝ} (h : lam ∈ oneSidedC2 Ω U) :
    c • lam ∈ oneSidedC2 Ω U := by
  obtain ⟨hU, hc2, hcont, ⟨d₁, hd₁c, hd₁eq⟩, ⟨d₂, hd₂c, hd₂eq⟩⟩ := h
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hf1_eq : ∀ z ∈ U ∩ Ω, fderiv ℝ (c • lam) z = c • fderiv ℝ lam z := by
    intro z hz
    have hd : DifferentiableAt ℝ lam z :=
      (hc2.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
    exact (hd.hasFDerivAt.const_smul c).fderiv
  have hf2_eq : ∀ z ∈ U ∩ Ω,
      fderiv ℝ (fderiv ℝ (c • lam)) z = c • fderiv ℝ (fderiv ℝ lam) z := by
    intro z hz
    have hev : fderiv ℝ (c • lam) =ᶠ[nhds z] (c • fderiv ℝ lam) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, hf1_eq⟩
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ lam) z :=
      ((hc2.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hz)
    exact (hd.hasFDerivAt.const_smul c).fderiv
  refine ⟨hU, hc2.const_smul c, hcont.const_smul c,
    ⟨c • d₁, hd₁c.const_smul c, fun z hz => by simp [Pi.smul_apply, hd₁eq hz, hf1_eq z hz]⟩,
    ⟨c • d₂, hd₂c.const_smul c, fun z hz => by simp [Pi.smul_apply, hd₂eq hz, hf2_eq z hz]⟩⟩

theorem neg_mem_oneSidedC2 {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)} {lam : Cn n → ℝ}
    (h : lam ∈ oneSidedC2 Ω U) :
    -lam ∈ oneSidedC2 Ω U := by
  simpa using smul_mem_oneSidedC2 hΩ (-1 : ℝ) h

theorem sub_mem_oneSidedC2 {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)}
    {lam₁ lam₂ : Cn n → ℝ} (h₁ : lam₁ ∈ oneSidedC2 Ω U) (h₂ : lam₂ ∈ oneSidedC2 Ω U) :
    lam₁ - lam₂ ∈ oneSidedC2 Ω U := by
  rw [sub_eq_add_neg]
  exact add_mem_oneSidedC2 hΩ h₁ (neg_mem_oneSidedC2 hΩ h₂)

/-- `C^2_os(U ∩ Ω̄)` as an `ℝ`-submodule of `Cn n → ℝ` when `IsOpen Ω` and `IsOpen U`. -/
def oneSidedC2Submodule {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)} (hU : IsOpen U) :
    Submodule ℝ (Cn n → ℝ) where
  carrier := oneSidedC2 Ω U
  zero_mem' := zero_mem_oneSidedC2 Ω hU
  add_mem' := add_mem_oneSidedC2 hΩ
  smul_mem' c _ h := smul_mem_oneSidedC2 hΩ c h

/-- Blueprint inclusion `C^2(U ∩ Ω̄) ⊆ C^2_os(U ∩ Ω̄)` (`pde:def:W5-one-sided`): restricting any
`C^2` extension across `bΩ` yields a one-sided `C^2` function. -/
theorem CkUpToBoundary.mem_oneSidedC2 {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam : Cn n → ℝ} (h : CkUpToBoundary 2 Ω U lam) :
    lam ∈ oneSidedC2 Ω U := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := h
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hO_sub_cl : U ∩ Ω ⊆ U ∩ closure Ω := Set.inter_subset_inter_right U subset_closure
  have hO_sub_U' : U ∩ Ω ⊆ U' := hO_sub_cl.trans hsub
  have heqO : Set.EqOn g lam (U ∩ Ω) := heq.mono hO_sub_cl
  have hc2_lam : ContDiffOn ℝ 2 lam (U ∩ Ω) := (hg.mono hO_sub_U').congr heqO.symm
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) U' :=
    hg.fderiv_of_isOpen hU' (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hg2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) U' :=
    hg1.fderiv_of_isOpen hU' (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hf1_eq : Set.EqOn (fderiv ℝ g) (fderiv ℝ lam) (U ∩ Ω) := by
    intro z hz
    have hev : g =ᶠ[nhds z] lam :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, fun w hw => heqO hw⟩
    exact hev.fderiv_eq
  have hf2_eq : Set.EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ lam)) (U ∩ Ω) := by
    intro z hz
    have hev : fderiv ℝ g =ᶠ[nhds z] fderiv ℝ lam :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ Ω, hO.mem_nhds hz, fun w hw => hf1_eq hw⟩
    exact hev.fderiv_eq
  exact ⟨hU, hc2_lam, (hg.continuousOn.mono hsub).congr heq.symm,
    ⟨fderiv ℝ g, hg1.continuousOn.mono hsub, hf1_eq⟩,
    ⟨fderiv ℝ (fderiv ℝ g), hg2.continuousOn.mono hsub, hf2_eq⟩⟩

theorem ckUpToBoundary_two_subset_oneSidedC2 {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U) :
    {lam : Cn n → ℝ | CkUpToBoundary 2 Ω U lam} ⊆ oneSidedC2 Ω U :=
  fun _ h => h.mem_oneSidedC2 hΩ hU

theorem SmoothUpToBoundary.mem_oneSidedC2 {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam : Cn n → ℝ} (h : SmoothUpToBoundary Ω U lam) :
    lam ∈ oneSidedC2 Ω U :=
  (h.ckUpToBoundary 2).mem_oneSidedC2 hΩ hU

theorem ContDiffOn.mem_oneSidedC2 {Ω U U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hU' : IsOpen U') (hsub : U ∩ closure Ω ⊆ U') {lam : Cn n → ℝ}
    (h : ContDiffOn ℝ 2 lam U') :
    lam ∈ oneSidedC2 Ω U :=
  (CkUpToBoundary.of_contDiffOn hU' hsub h).mem_oneSidedC2 hΩ hU

theorem ContDiff.mem_oneSidedC2 {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam : Cn n → ℝ} (h : ContDiff ℝ 2 lam) :
    lam ∈ oneSidedC2 Ω U :=
  (CkUpToBoundary.of_contDiff Ω U h).mem_oneSidedC2 hΩ hU

end OneSidedDefinition

/-! ## 2. Equivalence with real coordinate partial derivatives (`∂^β λ`, `|β| ≤ 2`) -/

section RealPartialsEquivalence

variable {n : ℕ}

/-- Standard `2n`-element real basis vectors of `Cn n` (`x_k` for `μ = 2k`, `y_k` for `μ = 2k + 1`). -/
noncomputable def cnRealBasisVec (n : ℕ) (μ : Fin (2 * n)) : Cn n :=
  let k : Fin n := ⟨μ.val / 2, by omega⟩
  if μ.val % 2 = 0 then Cn.e k else Complex.I • Cn.e k

/-- Continuous `ℝ`-linear `μ`-th real coordinate functional on `Cn n`. -/
noncomputable def cnRealCoordCLM (n : ℕ) (μ : Fin (2 * n)) : Cn n →L[ℝ] ℝ :=
  let k : Fin n := ⟨μ.val / 2, by omega⟩
  let pk : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
  if μ.val % 2 = 0 then Complex.reCLM.comp pk else Complex.imCLM.comp pk

/-- First-order real partial derivative `∂_{x_μ} f(z)` on `Cn n`. -/
noncomputable def cnRealPartial1 (μ : Fin (2 * n)) (f : Cn n → ℝ) (z : Cn n) : ℝ :=
  fderiv ℝ f z (cnRealBasisVec n μ)

/-- Second-order real partial derivative `∂_{x_μ} ∂_{x_ν} f(z)` on `Cn n`. -/
noncomputable def cnRealPartial2 (μ ν : Fin (2 * n)) (f : Cn n → ℝ) (z : Cn n) : ℝ :=
  fderiv ℝ (cnRealPartial1 ν f) z (cnRealBasisVec n μ)

theorem cnRealBasis_sum_coord (z : Cn n) :
    z = ∑ μ : Fin (2 * n), (cnRealCoordCLM n μ z) • cnRealBasisVec n μ := by
  apply Cn.ext
  intro k
  have hk := k.isLt
  let μ0 : Fin (2 * n) := ⟨2 * k.val, by omega⟩
  let μ1 : Fin (2 * n) := ⟨2 * k.val + 1, by omega⟩
  have hne : μ0 ≠ μ1 := fun h => by
    have hv := congrArg Fin.val h
    dsimp [μ0, μ1] at hv
    omega
  have hsum_apply : ∀ s : Finset (Fin (2 * n)),
      (∑ μ ∈ s, (cnRealCoordCLM n μ z) • cnRealBasisVec n μ) k =
        ∑ μ ∈ s, ((cnRealCoordCLM n μ z) • cnRealBasisVec n μ) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_apply Finset.univ]
  have hsub : (∑ μ : Fin (2 * n), ((cnRealCoordCLM n μ z) • cnRealBasisVec n μ) k) =
      ∑ μ ∈ ({μ0, μ1} : Finset (Fin (2 * n))),
        ((cnRealCoordCLM n μ z) • cnRealBasisVec n μ) k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun μ _ hnot => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hk_ne : (⟨μ.val / 2, by omega⟩ : Fin n) ≠ k := by
      intro heq
      have hv : μ.val / 2 = k.val := congrArg Fin.val heq
      have hμ := μ.isLt
      by_cases hm : μ.val % 2 = 0
      · exact hnot.1 (Fin.ext (by dsimp [μ0]; omega))
      · exact hnot.2 (Fin.ext (by dsimp [μ1]; omega))
    by_cases hm : μ.val % 2 = 0
    · simp [cnRealBasisVec, hm, Cn.e, hk_ne.symm]
    · simp [cnRealBasisVec, hm, Cn.e, hk_ne.symm]
  rw [hsub, Finset.sum_pair hne]
  have hm0 : (2 * k.val) % 2 = 0 := by omega
  have hm1 : (2 * k.val + 1) % 2 = 1 := by omega
  have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  apply Complex.ext
  · simp [μ0, μ1, cnRealCoordCLM, cnRealBasisVec, hm0, hm1, hd1, Cn.e, Complex.real_smul]
  · simp [μ0, μ1, cnRealCoordCLM, cnRealBasisVec, hm0, hm1, hd1, Cn.e, Complex.real_smul]

/-- Equivalence of `oneSidedC2 Ω U` with continuous extension of all real partial derivatives
`∂^β λ`, `|β| ≤ 2`, from `U ∩ Ω` to `U ∩ closure Ω` (`pde:def:W5-one-sided`). -/
theorem mem_oneSidedC2_iff_realPartials {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (lam : Cn n → ℝ) :
    lam ∈ oneSidedC2 Ω U ↔
      ContDiffOn ℝ 2 lam (U ∩ Ω) ∧
      ContinuousOn lam (U ∩ closure Ω) ∧
      (∀ μ : Fin (2 * n), ∃ g₁ : Cn n → ℝ,
        ContinuousOn g₁ (U ∩ closure Ω) ∧ Set.EqOn g₁ (cnRealPartial1 μ lam) (U ∩ Ω)) ∧
      (∀ μ ν : Fin (2 * n), ∃ g₂ : Cn n → ℝ,
        ContinuousOn g₂ (U ∩ closure Ω) ∧ Set.EqOn g₂ (cnRealPartial2 μ ν lam) (U ∩ Ω)) := by
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hp2_eq : ∀ {f : Cn n → ℝ}, ContDiffOn ℝ 2 f (U ∩ Ω) →
      ∀ (μ ν : Fin (2 * n)) {z : Cn n}, z ∈ U ∩ Ω →
        cnRealPartial2 μ ν f z =
          fderiv ℝ (fderiv ℝ f) z (cnRealBasisVec n μ) (cnRealBasisVec n ν) := by
    intro f hf μ ν z hz
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
      ((hf.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hz)
    let ev : (Cn n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (cnRealBasisVec n ν)
    have hcomp : HasFDerivAt (cnRealPartial1 ν f) (ev.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      ev.hasFDerivAt.comp z hdiff1.hasFDerivAt
    change fderiv ℝ (cnRealPartial1 ν f) z (cnRealBasisVec n μ) = _
    rw [hcomp.fderiv]
    rfl
  constructor
  · rintro ⟨_, hc2, hcont, ⟨d₁, hd₁c, hd₁eq⟩, ⟨d₂, hd₂c, hd₂eq⟩⟩
    refine ⟨hc2, hcont, fun μ => ?_, fun μ ν => ?_⟩
    · refine ⟨fun z => d₁ z (cnRealBasisVec n μ),
        hd₁c.clm_apply continuousOn_const,
        fun z hz => ?_⟩
      change d₁ z (cnRealBasisVec n μ) = fderiv ℝ lam z (cnRealBasisVec n μ)
      rw [hd₁eq hz]
    · refine ⟨fun z => d₂ z (cnRealBasisVec n μ) (cnRealBasisVec n ν),
        (hd₂c.clm_apply continuousOn_const).clm_apply continuousOn_const,
        fun z hz => ?_⟩
      dsimp only
      rw [hp2_eq hc2 μ ν hz, hd₂eq hz]
  · rintro ⟨hc2, hcont, hp1, hp2⟩
    choose g₁ hg₁c hg₁eq using hp1
    choose g₂ hg₂c hg₂eq using fun p : Fin (2 * n) × Fin (2 * n) => hp2 p.1 p.2
    let d₁ : Cn n → (Cn n →L[ℝ] ℝ) :=
      fun z => ∑ μ : Fin (2 * n), (g₁ μ z) • cnRealCoordCLM n μ
    let d₂ : Cn n → (Cn n →L[ℝ] Cn n →L[ℝ] ℝ) :=
      fun z => ∑ μ : Fin (2 * n),
        (cnRealCoordCLM n μ).smulRight (∑ ν : Fin (2 * n), (g₂ (μ, ν) z) • cnRealCoordCLM n ν)
    have hd₁_cont : ContinuousOn d₁ (U ∩ closure Ω) :=
      continuousOn_finsetSum _ fun μ _ => (hg₁c μ).smul continuousOn_const
    have hd₂_cont : ContinuousOn d₂ (U ∩ closure Ω) := by
      refine continuousOn_clm2_finsetSum Finset.univ fun μ _ => ?_
      have hinner : ContinuousOn
          (fun z => ∑ ν : Fin (2 * n), (g₂ (μ, ν) z) • cnRealCoordCLM n ν) (U ∩ closure Ω) :=
        continuousOn_finsetSum _ fun ν _ => (hg₂c (μ, ν)).smul continuousOn_const
      exact (ContinuousLinearMap.smulRightL ℝ (Cn n) (Cn n →L[ℝ] ℝ)
        (cnRealCoordCLM n μ)).continuous.comp_continuousOn hinner
    refine ⟨hU, hc2, hcont, ⟨d₁, hd₁_cont, fun z hz => ?_⟩, ⟨d₂, hd₂_cont, fun z hz => ?_⟩⟩
    · ext v
      conv_rhs => rw [cnRealBasis_sum_coord v]
      rw [map_sum]
      simp only [d₁, sum_apply, smul_apply, smul_eq_mul, map_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hg₁eq μ hz]
      unfold cnRealPartial1
      ring
    · ext u v
      conv_rhs => rw [cnRealBasis_sum_coord u]
      rw [map_sum]
      simp only [d₂, sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      conv_rhs => rw [cnRealBasis_sum_coord v]
      rw [map_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, smul_eq_mul, hg₂eq (μ, ν) hz, hp2_eq hc2 μ ν hz]
      ring

end RealPartialsEquivalence

/-! ## 3. Boundary complex Hessian `λ_{a b̄}` and `H_q(λ)` for `oneSidedC2` (`pde:def:W5-one-sided`) -/

section OneSidedHessian

variable {n p q : ℕ}

/-- Pointwise `(a, b)` complex Hessian entry `λ_{a b̄}(z)` on `closure Ω`: evaluates
`dz a (dzbar b (cplx lam)) z` on `Ω`, the unique interior limit
`lim_{w → z, w ∈ Ω} ∂_a ∂̄_b λ(w)` on `closure Ω \ Ω` when that limit exists (`0` if no interior
limit exists at `z ∈ closure Ω \ Ω`), and `dz a (dzbar b (cplx lam)) z` outside `closure Ω`
(`pde:def:W5-one-sided`). -/
noncomputable def oneSidedDzDzbar (Ω : Set (Cn n)) (a b : Fin n) (lam : Cn n → ℝ)
    (z : Cn n) : ℂ :=
  open Classical in
  if z ∈ Ω then
    dz a (dzbar b (cplx lam)) z
  else if h : z ∈ closure Ω ∧
      ∃ c : ℂ, Filter.Tendsto (dz a (dzbar b (cplx lam))) (nhdsWithin z Ω) (nhds c) then
    h.2.choose
  else if z ∈ closure Ω then
    0
  else
    dz a (dzbar b (cplx lam)) z

/-- One-sided Levi sesquilinear form `∂∂̄λ(z)(ξ, η̄)` on `closure Ω` (`pde:def:W5-one-sided`). -/
noncomputable def oneSidedLeviAt (Ω : Set (Cn n)) (lam : Cn n → ℝ) (z : Cn n)
    (ξ η : Cn n) : ℂ :=
  ∑ a : Fin n, ∑ b : Fin n, oneSidedDzDzbar Ω a b lam z * ξ a * conj (η b)

/-- One-sided `n × n` Levi–Hessian matrix `λ_{j k̄}(z)` wrt vectors `L : Fin n → Cn n`. -/
noncomputable def oneSidedLeviMatrixAt (Ω : Set (Cn n)) (lam : Cn n → ℝ)
    (L : Fin n → Cn n) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => oneSidedLeviAt Ω lam z (L j) (L k)

/-- One-sided degree-`q` Hessian quadratic form `H_q(λ)(z, f)` on `closure Ω` wrt a pointwise
frame `L : Fin n → Cn n` (`pde:def:W5-one-sided`, `c87:def:Hq`, `c87:thm:2.2`). -/
noncomputable def oneSidedHq (Ω : Set (Cn n)) (lam : Cn n → ℝ) (L : Fin n → Cn n)
    (z : Cn n) (f : FormFiber n p q) : ℝ :=
  HqOfMatrix (oneSidedLeviMatrixAt Ω lam L z) (frameCoeff L f)

/-- Frame-field version `z ↦ oneSidedHq Ω lam (L · z) z f`. -/
noncomputable def oneSidedHqInFrame (Ω : Set (Cn n)) (lam : Cn n → ℝ) (L : Fin n → VField n)
    (z : Cn n) (f : FormFiber n p q) : ℝ :=
  oneSidedHq Ω lam (fun j => L j z) z f

/-- Metric-intrinsic `oneSidedHqMetric` computed in `canonicalFrame G`. -/
noncomputable def oneSidedHqMetric (Ω : Set (Cn n)) (G : Matrix (Fin n) (Fin n) ℂ)
    (lam : Cn n → ℝ) (z : Cn n) (f : FormFiber n p q) : ℝ :=
  oneSidedHq Ω lam (canonicalFrame G) z f

/-- Metric-intrinsic one-sided `H_q(λ)(z, f)` on `S : Setting n` (`c87:thm:2.2`). -/
noncomputable def Setting.oneSidedHq (S : Setting n) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p q) : ℝ :=
  oneSidedHqMetric S.Ω (S.G z) lam z f

/-- Form-level one-sided `H_q(λ)(u) : Cn n → ℝ` on `S : Setting n`. -/
noncomputable def Setting.oneSidedHqForm (S : Setting n) (lam : Cn n → ℝ)
    (u : PQForm n p q) : Cn n → ℝ :=
  fun z => S.oneSidedHq lam z (u z)

@[simp] theorem oneSidedHq_zero_deg (Ω : Set (Cn n)) (lam : Cn n → ℝ) (L : Fin n → Cn n)
    (z : Cn n) (f : FormFiber n p 0) :
    oneSidedHq Ω lam L z f = 0 := by
  simp [oneSidedHq]

@[simp] theorem oneSidedHq_zero_right (Ω : Set (Cn n)) (lam : Cn n → ℝ) (L : Fin n → Cn n)
    (z : Cn n) :
    oneSidedHq Ω lam L z (0 : FormFiber n p q) = 0 := by
  cases q with
  | zero => exact oneSidedHq_zero_deg Ω lam L z 0
  | succ r =>
    have hp0 : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
        FormFiber.prependBar (0 : FormFiber n p (r + 1)) I j K = 0 := by
      intro I j K
      by_cases hj : j ∈ K.1
      · simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
      · simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
    simp [oneSidedHq, HqOfMatrix, hp0]

@[simp] theorem Setting.oneSidedHq_zero_deg (S : Setting n) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p 0) :
    S.oneSidedHq lam z f = 0 :=
  C87.oneSidedHq_zero_deg S.Ω lam (canonicalFrame (S.G z)) z f

@[simp] theorem Setting.oneSidedHq_zero_right (S : Setting n) (lam : Cn n → ℝ) (z : Cn n) :
    S.oneSidedHq lam z (0 : FormFiber n p q) = 0 :=
  C87.oneSidedHq_zero_right S.Ω lam (canonicalFrame (S.G z)) z

/-- At every interior point `z ∈ Ω`, `oneSidedDzDzbar` equals `dz a (dzbar b (cplx lam))`
unconditionally for all `lam`. -/
theorem oneSidedDzDzbar_eq_of_mem_open {Ω : Set (Cn n)} (a b : Fin n)
    (lam : Cn n → ℝ) {z : Cn n} (hz : z ∈ Ω) :
    oneSidedDzDzbar Ω a b lam z = dz a (dzbar b (cplx lam)) z := by
  simp [oneSidedDzDzbar, hz]

theorem oneSidedLeviAt_eq_of_mem_open {Ω : Set (Cn n)} (lam : Cn n → ℝ)
    {z : Cn n} (hz : z ∈ Ω) (ξ η : Cn n) :
    oneSidedLeviAt Ω lam z ξ η = leviAt (cplx lam) z ξ η := by
  simp [oneSidedLeviAt, leviAt_def, oneSidedDzDzbar_eq_of_mem_open _ _ lam hz]

theorem oneSidedLeviMatrixAt_eq_of_mem_open {Ω : Set (Cn n)} (lam : Cn n → ℝ)
    (L : Fin n → Cn n) {z : Cn n} (hz : z ∈ Ω) :
    oneSidedLeviMatrixAt Ω lam L z = leviMatrixAt lam L z := by
  ext j k
  simp [oneSidedLeviMatrixAt, leviMatrixAt, oneSidedLeviAt_eq_of_mem_open lam hz]

/-- Unconditional interior equality `oneSidedHq Ω lam L z f = Hq lam L z f` for `z ∈ Ω`. -/
theorem oneSidedHq_eq_Hq_of_mem_open {Ω : Set (Cn n)} (lam : Cn n → ℝ)
    (L : Fin n → Cn n) {z : Cn n} (hz : z ∈ Ω) (f : FormFiber n p q) :
    oneSidedHq Ω lam L z f = Hq lam L z f := by
  simp [oneSidedHq, Hq, oneSidedLeviMatrixAt_eq_of_mem_open lam L hz]

theorem Setting.oneSidedHq_eq_Hq_of_mem_open (S : Setting n) (lam : Cn n → ℝ)
    {z : Cn n} (hz : z ∈ S.Ω) (f : FormFiber n p q) :
    S.oneSidedHq lam z f = S.Hq lam z f :=
  C87.oneSidedHq_eq_Hq_of_mem_open lam (canonicalFrame (S.G z)) hz f

/-- Unique evaluation of `oneSidedDzDzbar` whenever an interior limit along `nhdsWithin z Ω`
exists at `z ∈ closure Ω` (`IsOpen Ω`). -/
theorem oneSidedDzDzbar_eq_of_tendsto {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {a b : Fin n}
    {lam : Cn n → ℝ} {z : Cn n} (hzcl : z ∈ closure Ω) {c : ℂ}
    (ht : Filter.Tendsto (dz a (dzbar b (cplx lam))) (nhdsWithin z Ω) (nhds c)) :
    oneSidedDzDzbar Ω a b lam z = c := by
  classical
  by_cases hz : z ∈ Ω
  · rw [oneSidedDzDzbar_eq_of_mem_open a b lam hz]
    have hnhds : nhdsWithin z Ω = nhds z := nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)
    have hpure : Filter.Tendsto (dz a (dzbar b (cplx lam))) (pure z) (nhds c) :=
      (hnhds ▸ ht).mono_left (pure_le_nhds z)
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) hpure
  · have hex : z ∈ closure Ω ∧
        ∃ c' : ℂ, Filter.Tendsto (dz a (dzbar b (cplx lam))) (nhdsWithin z Ω) (nhds c') :=
      ⟨hzcl, c, ht⟩
    simp only [oneSidedDzDzbar, hz, ↓reduceIte, hex]
    have : Filter.NeBot (nhdsWithin z Ω) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
    exact tendsto_nhds_unique hex.2.choose_spec ht

/-- Outside `closure Ω`, `oneSidedDzDzbar` falls back to `dz a (dzbar b (cplx lam))`. -/
theorem oneSidedDzDzbar_eq_of_notMem_closure {Ω : Set (Cn n)} (a b : Fin n) (lam : Cn n → ℝ)
    {z : Cn n} (hz : z ∉ closure Ω) :
    oneSidedDzDzbar Ω a b lam z = dz a (dzbar b (cplx lam)) z := by
  classical
  have hzΩ : z ∉ Ω := fun h => hz (subset_closure h)
  simp [oneSidedDzDzbar, hzΩ, hz]

/-- Express `dzbar b (cplx lam)` on an open set where `lam` is `C^1` in terms of `fderiv ℝ lam`. -/
theorem dzbar_cplx_eq_fderiv1 {O : Set (Cn n)} (hO : IsOpen O) {lam : Cn n → ℝ}
    (hlam : ContDiffOn ℝ 1 lam O) (b : Fin n) {w : Cn n} (hw : w ∈ O) :
    dzbar b (cplx lam) w =
      (1 / 2 : ℂ) * ((fderiv ℝ lam w (Cn.e b) : ℂ) +
        Complex.I * (fderiv ℝ lam w (Complex.I • Cn.e b) : ℂ)) := by
  have hfc : ∀ u : Cn n, fderiv ℝ (cplx lam) w u = (fderiv ℝ lam w u : ℂ) := by
    intro u
    have hdw : DifferentiableAt ℝ lam w :=
      (hlam.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hw)
    have hc := fderiv_comp w Complex.ofRealCLM.differentiableAt hdw
    rw [Complex.ofRealCLM.fderiv] at hc
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hc
  simp [dzbar, dzbarDir, hfc]

/-- Express `dz a (dzbar b (cplx lam)) w` on an open set where `lam` is `C^2` in terms of
`fderiv ℝ (fderiv ℝ lam) w`. -/
theorem dz_dzbar_cplx_eq_fderiv2 {O : Set (Cn n)} (hO : IsOpen O) {lam : Cn n → ℝ}
    (hlam : ContDiffOn ℝ 2 lam O) (a b : Fin n) {w : Cn n} (hw : w ∈ O) :
    dz a (dzbar b (cplx lam)) w =
      (1 / 4 : ℂ) *
        (((fderiv ℝ (fderiv ℝ lam) w (Cn.e a) (Cn.e b) +
            fderiv ℝ (fderiv ℝ lam) w (Complex.I • Cn.e a) (Complex.I • Cn.e b) : ℝ) : ℂ) +
          Complex.I *
            ((fderiv ℝ (fderiv ℝ lam) w (Cn.e a) (Complex.I • Cn.e b) -
              fderiv ℝ (fderiv ℝ lam) w (Complex.I • Cn.e a) (Cn.e b) : ℝ) : ℂ)) := by
  have hbar_O : ∀ y ∈ O, dzbar b (cplx lam) y =
      (1 / 2 : ℂ) * ((fderiv ℝ lam y (Cn.e b) : ℂ) +
        Complex.I * (fderiv ℝ lam y (Complex.I • Cn.e b) : ℂ)) :=
    fun _ hy => dzbar_cplx_eq_fderiv1 hO (hlam.of_le (by norm_num)) b hy
  have hev : dzbar b (cplx lam) =ᶠ[nhds w]
      fun y => (1 / 2 : ℂ) * ((fderiv ℝ lam y (Cn.e b) : ℂ) +
        Complex.I * (fderiv ℝ lam y (Complex.I • Cn.e b) : ℂ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hO.mem_nhds hw, hbar_O⟩
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ lam) w :=
    ((hlam.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      (by simp)).differentiableAt (hO.mem_nhds hw)
  have hdir : ∀ v : Cn n,
      HasFDerivAt (fun y => (fderiv ℝ lam y v : ℂ))
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ lam) w))) w := fun v =>
    Complex.ofRealCLM.hasFDerivAt.comp w
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w hdf1.hasFDerivAt)
  have hcomb : HasFDerivAt
      (fun y => (1 / 2 : ℂ) * ((fderiv ℝ lam y (Cn.e b) : ℂ) +
        Complex.I * (fderiv ℝ lam y (Complex.I • Cn.e b) : ℂ)))
      ((1 / 2 : ℂ) •
        ((Complex.ofRealCLM.comp
            ((ContinuousLinearMap.apply ℝ ℝ (Cn.e b)).comp (fderiv ℝ (fderiv ℝ lam) w))) +
          Complex.I •
            (Complex.ofRealCLM.comp
              ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • Cn.e b)).comp
                (fderiv ℝ (fderiv ℝ lam) w))))) w :=
    ((hdir (Cn.e b)).add ((hdir (Complex.I • Cn.e b)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hf_bar : fderiv ℝ (dzbar b (cplx lam)) w =
      (1 / 2 : ℂ) •
        ((Complex.ofRealCLM.comp
            ((ContinuousLinearMap.apply ℝ ℝ (Cn.e b)).comp (fderiv ℝ (fderiv ℝ lam) w))) +
          Complex.I •
            (Complex.ofRealCLM.comp
              ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • Cn.e b)).comp
                (fderiv ℝ (fderiv ℝ lam) w)))) := by
    rw [hev.fderiv_eq, hcomb.fderiv]
  simp only [dz, dzDir, hf_bar, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Whenever `g ∈ C^2(U')` (`IsOpen U'`) agrees with `lam` on `U' ∩ closure Ω`, `oneSidedDzDzbar`
equals `dz a (dzbar b (cplx g)) z` at every `z ∈ U' ∩ closure Ω`. -/
theorem oneSidedDzDzbar_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {lam g : Cn n → ℝ} (hg : ContDiffOn ℝ 2 g U') (heq : Set.EqOn g lam (U' ∩ closure Ω))
    (a b : Fin n) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    oneSidedDzDzbar Ω a b lam z = dz a (dzbar b (cplx g)) z := by
  have hO : IsOpen (U' ∩ Ω) := hU'.inter hΩ
  have heq_hess : ∀ w ∈ U' ∩ Ω,
      dz a (dzbar b (cplx lam)) w = dz a (dzbar b (cplx g)) w := by
    intro w hw
    have hev2 : dzbar b (cplx lam) =ᶠ[nhds w] dzbar b (cplx g) := by
      filter_upwards [hO.mem_nhds hw] with y hy
      have hy_eq : cplx lam =ᶠ[nhds y] cplx g := by
        filter_upwards [hO.mem_nhds hy] with x hx
        exact congrArg (fun r : ℝ => (r : ℂ)) (heq ⟨hx.1, subset_closure hx.2⟩).symm
      simp only [dzbar, dzbarDir, hy_eq.fderiv_eq]
    simp only [dz, dzDir, hev2.fderiv_eq]
  have hcont_g : ContinuousOn (dz a (dzbar b (cplx g))) U' := by
    have heq_f2 : Set.EqOn (dz a (dzbar b (cplx g)))
        (fun w => (1 / 4 : ℂ) *
          (((fderiv ℝ (fderiv ℝ g) w (Cn.e a) (Cn.e b) +
              fderiv ℝ (fderiv ℝ g) w (Complex.I • Cn.e a) (Complex.I • Cn.e b) : ℝ) : ℂ) +
            Complex.I *
              ((fderiv ℝ (fderiv ℝ g) w (Cn.e a) (Complex.I • Cn.e b) -
                fderiv ℝ (fderiv ℝ g) w (Complex.I • Cn.e a) (Cn.e b) : ℝ) : ℂ))) U' :=
      fun w hw => dz_dzbar_cplx_eq_fderiv2 hU' hg a b hw
    refine ContinuousOn.congr ?_ heq_f2
    have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) U' :=
      hg.fderiv_of_isOpen hU' (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hg2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U' :=
      (hg1.fderiv_of_isOpen hU' (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have happ : ∀ u v : Cn n, ContinuousOn (fun w => fderiv ℝ (fderiv ℝ g) w u v) U' := fun u v =>
      (hg2.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn
          ((happ _ _).add (happ _ _))).add
        (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn ((happ _ _).sub (happ _ _)))))
  have hca : ContinuousAt (dz a (dzbar b (cplx g))) z :=
    hcont_g.continuousAt (hU'.mem_nhds hzU')
  have ht_g : Filter.Tendsto (dz a (dzbar b (cplx g))) (nhdsWithin z Ω)
      (nhds (dz a (dzbar b (cplx g)) z)) :=
    hca.tendsto.mono_left inf_le_left
  have hev_nhds : dz a (dzbar b (cplx g)) =ᶠ[nhdsWithin z Ω] dz a (dzbar b (cplx lam)) := by
    filter_upwards [nhdsWithin_le_nhds (hU'.mem_nhds hzU'), self_mem_nhdsWithin] with w hwU' hwΩ
    exact (heq_hess w ⟨hwU', hwΩ⟩).symm
  exact oneSidedDzDzbar_eq_of_tendsto hΩ hzcl (ht_g.congr' hev_nhds)

theorem oneSidedHq_eq_Hq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {lam g : Cn n → ℝ} (hg : ContDiffOn ℝ 2 g U') (heq : Set.EqOn g lam (U' ∩ closure Ω))
    (L : Fin n → Cn n) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω)
    (f : FormFiber n p q) :
    oneSidedHq Ω lam L z f = Hq g L z f := by
  have hmat : oneSidedLeviMatrixAt Ω lam L z = leviMatrixAt g L z := by
    ext j k
    simp [oneSidedLeviMatrixAt, oneSidedLeviAt, leviMatrixAt, leviAt_def,
      oneSidedDzDzbar_eq_of_ext hΩ hU' hg heq _ _ hzU' hzcl]
  simp [oneSidedHq, Hq, hmat]

/-- Whenever `lam` itself is `C^2` on an open set `U'` (`IsOpen Ω`),
`oneSidedHq Ω lam L z f = Hq lam L z f` for every `z ∈ U'`. -/
theorem oneSidedHq_eq_Hq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {lam : Cn n → ℝ} (hlam : ContDiffOn ℝ 2 lam U') (L : Fin n → Cn n)
    {z : Cn n} (hz : z ∈ U') (f : FormFiber n p q) :
    oneSidedHq Ω lam L z f = Hq lam L z f := by
  by_cases hzcl : z ∈ closure Ω
  · exact oneSidedHq_eq_Hq_of_ext hΩ hU' hlam (fun _ _ => rfl) L hz hzcl f
  · have hmat : oneSidedLeviMatrixAt Ω lam L z = leviMatrixAt lam L z := by
      ext j k
      simp [oneSidedLeviMatrixAt, oneSidedLeviAt, leviMatrixAt, leviAt_def,
        oneSidedDzDzbar_eq_of_notMem_closure _ _ lam hzcl]
    simp [oneSidedHq, Hq, hmat]

theorem Setting.oneSidedHq_eq_Hq_of_contDiffOn (S : Setting n) {U' : Set (Cn n)}
    (hU' : IsOpen U') {lam : Cn n → ℝ} (hlam : ContDiffOn ℝ 2 lam U')
    {z : Cn n} (hz : z ∈ U') (f : FormFiber n p q) :
    S.oneSidedHq lam z f = S.Hq lam z f :=
  C87.oneSidedHq_eq_Hq_of_contDiffOn S.isOpen_Ω hU' hlam (canonicalFrame (S.G z)) hz f

/-- Agreement of `oneSidedDzDzbar` with `dzClosure Ω a (dzbarClosure Ω b (cplx lam))` whenever
`IsOpen U` and `lam ∈ C^2(U ∩ Ω̄)` (`CkUpToBoundary 2 Ω U lam`). -/
theorem oneSidedDzDzbar_eq_dzClosure_of_ckUpToBoundary {Ω U : Set (Cn n)} (hΩ : IsOpen Ω)
    (hU : IsOpen U) {lam : Cn n → ℝ} (h : CkUpToBoundary 2 Ω U lam) (a b : Fin n)
    {z : Cn n} (hz : z ∈ U ∩ closure Ω) :
    oneSidedDzDzbar Ω a b lam z = dzClosure Ω a (dzbarClosure Ω b (cplx lam)) z := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := h
  let U'' := U ∩ U'
  have hU'' : IsOpen U'' := hU.inter hU'
  have hzU'' : z ∈ U'' := ⟨hz.1, hsub hz⟩
  have hg'' : ContDiffOn ℝ 2 g U'' := hg.mono Set.inter_subset_right
  have heq'' : Set.EqOn g lam (U'' ∩ closure Ω) := fun w hw => heq ⟨hw.1.1, hw.2⟩
  rw [oneSidedDzDzbar_eq_of_ext hΩ hU'' hg'' heq'' a b hzU'' hz.2]
  have hg1_c : ContDiffOn ℝ 1 (cplx g) U'' :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg''.of_le (by norm_num))
  have heq_c : Set.EqOn (cplx g) (cplx lam) (U'' ∩ closure Ω) :=
    fun w hw => congrArg (fun r : ℝ => (r : ℂ)) (heq'' hw)
  have hbar_eq : Set.EqOn (dzbar b (cplx g)) (dzbarClosure Ω b (cplx lam)) (U'' ∩ closure Ω) :=
    fun w hw => (dzbarClosure_eq_of_ext hΩ hU'' hg1_c heq_c b hw.1 hw.2).symm
  have hbar_c1 : ContDiffOn ℝ 1 (dzbar b (cplx g)) U'' := by
    have heq_f1 : Set.EqOn
        (fun w => (1 / 2 : ℂ) * ((fderiv ℝ g w (Cn.e b) : ℂ) +
          Complex.I * (fderiv ℝ g w (Complex.I • Cn.e b) : ℂ)))
        (dzbar b (cplx g)) U'' :=
      fun w hw => (dzbar_cplx_eq_fderiv1 hU'' (hg''.of_le (by norm_num)) b hw).symm
    have hg_f1 : ContDiffOn ℝ 1 (fderiv ℝ g) U'' :=
      hg''.fderiv_of_isOpen hU'' (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hdir : ∀ v : Cn n, ContDiffOn ℝ 1 (fun w => (fderiv ℝ g w v : ℂ)) U'' := fun v =>
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hg_f1)
    exact (contDiffOn_const.mul ((hdir _).add (contDiffOn_const.mul (hdir _)))).congr heq_f1.symm
  exact (dzClosure_eq_of_ext hΩ hU'' hbar_c1 hbar_eq a hzU'' hz.2).symm

/-- Agreement of `oneSidedHq` with `W5a`'s `HqClosure` whenever `IsOpen U` and
`CkUpToBoundary 2 S.Ω U lam`. -/
theorem oneSidedHq_eq_HqClosure_of_ckUpToBoundary (S : Setting n) {U : Set (Cn n)}
    (hU : IsOpen U) {lam : Cn n → ℝ} (h : CkUpToBoundary 2 S.Ω U lam)
    (L : Fin n → Cn n) {z : Cn n} (hz : z ∈ U ∩ closure S.Ω) (f : FormFiber n p q) :
    oneSidedHq S.Ω lam L z f = HqClosure S lam L z f := by
  have hmat : oneSidedLeviMatrixAt S.Ω lam L z = leviMatrixClosureAt S.Ω lam L z := by
    ext j k
    simp [oneSidedLeviMatrixAt, oneSidedLeviAt, leviMatrixClosureAt,
      oneSidedDzDzbar_eq_dzClosure_of_ckUpToBoundary S.isOpen_Ω hU h _ _ hz]
  simp [oneSidedHq, HqClosure, hmat]

/-- Unconditional locality of `oneSidedDzDzbar` on `U ∩ closure Ω`: depends only on `lam` on
`U ∩ Ω` (`IsOpen Ω`, `IsOpen U`). -/
theorem oneSidedDzDzbar_congr {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam₁ lam₂ : Cn n → ℝ} (heq : Set.EqOn lam₁ lam₂ (U ∩ Ω))
    (a b : Fin n) {z : Cn n} (hz : z ∈ U ∩ closure Ω) :
    oneSidedDzDzbar Ω a b lam₁ z = oneSidedDzDzbar Ω a b lam₂ z := by
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hpt : ∀ w ∈ U ∩ Ω,
      dz a (dzbar b (cplx lam₁)) w = dz a (dzbar b (cplx lam₂)) w := by
    intro w hw
    have hev2 : dzbar b (cplx lam₁) =ᶠ[nhds w] dzbar b (cplx lam₂) := by
      filter_upwards [hO.mem_nhds hw] with y hy
      have hy_eq : cplx lam₁ =ᶠ[nhds y] cplx lam₂ := by
        filter_upwards [hO.mem_nhds hy] with x hx
        exact congrArg (fun r : ℝ => (r : ℂ)) (heq hx)
      simp only [dzbar, dzbarDir, hy_eq.fderiv_eq]
    simp only [dz, dzDir, hev2.fderiv_eq]
  by_cases hzΩ : z ∈ Ω
  · rw [oneSidedDzDzbar_eq_of_mem_open a b lam₁ hzΩ,
      oneSidedDzDzbar_eq_of_mem_open a b lam₂ hzΩ]
    exact hpt z ⟨hz.1, hzΩ⟩
  · have hev : dz a (dzbar b (cplx lam₁)) =ᶠ[nhdsWithin z Ω] dz a (dzbar b (cplx lam₂)) := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz.1), self_mem_nhdsWithin] with w hwU hwΩ
      exact hpt w ⟨hwU, hwΩ⟩
    classical
    by_cases h1 : z ∈ closure Ω ∧
        ∃ c : ℂ, Filter.Tendsto (dz a (dzbar b (cplx lam₁))) (nhdsWithin z Ω) (nhds c)
    · have ht2 : Filter.Tendsto (dz a (dzbar b (cplx lam₂))) (nhdsWithin z Ω)
          (nhds h1.2.choose) := h1.2.choose_spec.congr' hev
      rw [oneSidedDzDzbar_eq_of_tendsto hΩ hz.2 h1.2.choose_spec,
        oneSidedDzDzbar_eq_of_tendsto hΩ hz.2 ht2]
    · have h1' : ¬ ∃ c : ℂ, Filter.Tendsto (dz a (dzbar b (cplx lam₁))) (nhdsWithin z Ω) (nhds c) :=
        fun hc => h1 ⟨hz.2, hc⟩
      have h2' : ¬ ∃ c : ℂ, Filter.Tendsto (dz a (dzbar b (cplx lam₂))) (nhdsWithin z Ω) (nhds c) :=
        fun ⟨c, htc⟩ => h1 ⟨hz.2, c, htc.congr' hev.symm⟩
      simp [oneSidedDzDzbar, hzΩ, hz.2, h1', h2']

theorem oneSidedHq_congr {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam₁ lam₂ : Cn n → ℝ} (heq : Set.EqOn lam₁ lam₂ (U ∩ Ω))
    (L : Fin n → Cn n) {z : Cn n} (hz : z ∈ U ∩ closure Ω) (f : FormFiber n p q) :
    oneSidedHq Ω lam₁ L z f = oneSidedHq Ω lam₂ L z f := by
  have hmat : oneSidedLeviMatrixAt Ω lam₁ L z = oneSidedLeviMatrixAt Ω lam₂ L z := by
    ext j k
    simp [oneSidedLeviMatrixAt, oneSidedLeviAt, oneSidedDzDzbar_congr hΩ hU heq _ _ hz]
  simp [oneSidedHq, hmat]

/-- For `lam ∈ oneSidedC2 Ω U` (`IsOpen Ω`), `oneSidedDzDzbar Ω a b lam` is continuous on
`U ∩ closure Ω` (hence computes the unique continuous extension of `∂_a ∂̄_b λ` at `U ∩ bΩ`). -/
theorem continuousOn_oneSidedDzDzbar {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)}
    {lam : Cn n → ℝ} (h : lam ∈ oneSidedC2 Ω U) (a b : Fin n) :
    ContinuousOn (oneSidedDzDzbar Ω a b lam) (U ∩ closure Ω) := by
  obtain ⟨hU, hc2, _, _, ⟨d₂, hd₂c, hd₂eq⟩⟩ := h
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  let G : Cn n → ℂ := fun w =>
    (1 / 4 : ℂ) *
      (((d₂ w (Cn.e a) (Cn.e b) +
          d₂ w (Complex.I • Cn.e a) (Complex.I • Cn.e b) : ℝ) : ℂ) +
        Complex.I *
          ((d₂ w (Cn.e a) (Complex.I • Cn.e b) -
            d₂ w (Complex.I • Cn.e a) (Cn.e b) : ℝ) : ℂ))
  have hG_cont : ContinuousOn G (U ∩ closure Ω) := by
    have happ : ∀ u v : Cn n, ContinuousOn (fun w => d₂ w u v) (U ∩ closure Ω) := fun u v =>
      (hd₂c.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn ((happ _ _).add (happ _ _))).add
        (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn ((happ _ _).sub (happ _ _)))))
  have hG_eq_O : ∀ w ∈ U ∩ Ω, dz a (dzbar b (cplx lam)) w = G w := by
    intro w hw
    rw [dz_dzbar_cplx_eq_fderiv2 hO hc2 a b hw]
    simp only [G, hd₂eq hw]
  have heq_cl : Set.EqOn G (oneSidedDzDzbar Ω a b lam) (U ∩ closure Ω) := by
    intro z hz
    have hmem : U ∩ closure Ω ∈ nhdsWithin z Ω :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hz.1))
        (nhdsWithin_mono z subset_closure self_mem_nhdsWithin)
    have htG : Filter.Tendsto G (nhdsWithin z Ω) (nhds (G z)) :=
      (hG_cont z hz).mono_of_mem_nhdsWithin hmem
    have hev : G =ᶠ[nhdsWithin z Ω] dz a (dzbar b (cplx lam)) := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz.1), self_mem_nhdsWithin] with w hwU hwΩ
      exact (hG_eq_O w ⟨hwU, hwΩ⟩).symm
    exact (oneSidedDzDzbar_eq_of_tendsto hΩ hz.2 (htG.congr' hev)).symm
  exact hG_cont.congr heq_cl.symm

/-- Hermitian symmetry of `oneSidedLeviMatrixAt` up to `bΩ` for `lam ∈ oneSidedC2 Ω U`. -/
theorem isHermitian_oneSidedLeviMatrixAt {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {U : Set (Cn n)}
    {lam : Cn n → ℝ} (h : lam ∈ oneSidedC2 Ω U) (L : Fin n → Cn n)
    {z : Cn n} (hz : z ∈ U ∩ closure Ω) :
    (oneSidedLeviMatrixAt Ω lam L z).IsHermitian := by
  have hU : IsOpen U := oneSidedC2.isOpen_U h
  have hO : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hc_cplx : ContDiffOn ℝ 2 (cplx lam) (U ∩ Ω) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (oneSidedC2.contDiffOn h)
  ext j k
  simp only [Matrix.conjTranspose_apply, oneSidedLeviMatrixAt, Matrix.of_apply, oneSidedLeviAt,
    RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hsym_O : Set.EqOn
      (fun w => conj (oneSidedDzDzbar Ω b a lam w))
      (oneSidedDzDzbar Ω a b lam) (U ∩ Ω) := by
    intro w hw
    dsimp only
    rw [oneSidedDzDzbar_eq_of_mem_open b a lam hw.2,
      oneSidedDzDzbar_eq_of_mem_open a b lam hw.2]
    have hcd : ContDiffAt ℝ 2 (cplx lam) w := hc_cplx.contDiffAt (hO.mem_nhds hw)
    have hcplx_conj : (fun y => conj (cplx lam y)) = cplx lam := by funext y; simp [cplx]
    rw [dz_dzbar_comm hcd b a, conj_dzbar]
    have hdz_conj : (fun x => conj (dz b (cplx lam) x)) = dzbar b (cplx lam) := by
      funext y; rw [conj_dz, hcplx_conj]
    rw [hdz_conj]
  have hsym_cl := eqOn_of_continuousOn_inter_closure hU
    (Complex.continuous_conj.comp_continuousOn (continuousOn_oneSidedDzDzbar hΩ h b a))
    (continuousOn_oneSidedDzDzbar hΩ h a b) hsym_O hz
  dsimp only [Function.comp_apply] at hsym_cl
  rw [hsym_cl]
  ring

end OneSidedHessian

/-! ## 4. Constructive Hestenes `(6, -8, 3)` reflection across `bΩ` in boundary charts -/

section HestenesReflection

variable {n : ℕ}

/-- Scalar hyperplane `C^1` gluing lemma across `{y.2 = 0}`: if `H : ChartSpace n → ℝ` is
continuous on an open set `O` and has Fréchet derivative `L y` at every `y ∈ O` with `y.2 ≠ 0`
for a map `L` continuous on `O`, then `HasFDerivAt H (L y₀) y₀` holds at every `y₀ ∈ O`. -/
theorem hasFDerivAt_of_continuousOn_of_compl_snd_zero {O : Set (ChartSpace n)} (hO : IsOpen O)
    {H : ChartSpace n → ℝ} (hcontH : ContinuousOn H O)
    {L : ChartSpace n → (ChartSpace n →L[ℝ] ℝ)} (hcontL : ContinuousOn L O)
    (hdiff : ∀ y ∈ O, y.2 ≠ 0 → HasFDerivAt H (L y) y) :
    ∀ y₀ ∈ O, HasFDerivAt H (L y₀) y₀ := by
  intro y₀ hy₀
  by_cases hy₀2 : y₀.2 = 0
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    obtain ⟨δ₁, hδ₁, hballO⟩ := Metric.isOpen_iff.mp hO y₀ hy₀
    have hcaL : ContinuousAt L y₀ := hcontL.continuousAt (hO.mem_nhds hy₀)
    obtain ⟨δ₂, hδ₂, hballL⟩ := Metric.continuousAt_iff.mp hcaL ε' hε'
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hclaim : ∀ u : ChartSpace n, ‖u‖ < δ → u.2 ≠ 0 →
        ‖H (y₀ + u) - H y₀ - L y₀ u‖ ≤ ε' * ‖u‖ := by
      intro u hu_lt hu2
      let g : ChartSpace n → ℝ := fun w => H w - L y₀ w
      let φ : ℝ → ℝ := fun t => g (y₀ + t • u)
      have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ + t • u ∈ Metric.ball y₀ δ := by
        intro t ht
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        calc t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
          _ = ‖u‖ := one_mul _
          _ < δ := hu_lt
      have hcont_g : ContinuousOn g O := hcontH.sub (L y₀).continuous.continuousOn
      have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
        hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
          fun t ht => hballO (Metric.ball_subset_ball (min_le_left _ _) (hseg_mem t ht))
      have hderiv_φ : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          HasDerivAt φ ((L (y₀ + t • u) - L y₀) u) t := by
        intro t ht
        have hw_mem : y₀ + t • u ∈ O :=
          hballO (Metric.ball_subset_ball (min_le_left _ _) (hseg_mem t ⟨ht.1.le, ht.2⟩))
        have hw2 : (y₀ + t • u).2 ≠ 0 := by
          change y₀.2 + t * u.2 ≠ 0
          rw [hy₀2, zero_add]
          exact mul_ne_zero ht.1.ne' hu2
        have hdf_g : HasFDerivAt g (L (y₀ + t • u) - L y₀) (y₀ + t • u) :=
          (hdiff _ hw_mem hw2).sub (L y₀).hasFDerivAt
        have hdf_line : HasDerivAt (fun s : ℝ => y₀ + s • u) u t := by
          simpa using ((hasDerivAt_id t).smul_const u).const_add y₀
        exact hdf_g.comp_hasDerivAt t hdf_line
      have hbound_φ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖(L (y₀ + t • u) - L y₀) u‖ ≤ ε' * ‖u‖ := by
        intro t ht
        have hw_L : ‖L (y₀ + t • u) - L y₀‖ < ε' := by
          simpa [dist_eq_norm] using
            hballL (Metric.ball_subset_ball (min_le_right _ _) (hseg_mem t ⟨ht.1.le, ht.2⟩))
        calc ‖(L (y₀ + t • u) - L y₀) u‖
            ≤ ‖L (y₀ + t • u) - L y₀‖ * ‖u‖ := (L (y₀ + t • u) - L y₀).le_opNorm u
          _ ≤ ε' * ‖u‖ := mul_le_mul_of_nonneg_right hw_L.le (norm_nonneg u)
      have hstep : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ‖φ 1 - φ a‖ ≤ ε' * ‖u‖ := by
        intro a ha
        have hd_on : ∀ t ∈ Set.Icc a 1,
            HasDerivWithinAt φ ((L (y₀ + t • u) - L y₀) u) (Set.Icc a 1) t := fun t ht =>
          (hderiv_φ t ⟨ha.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt
        have hb_on : ∀ t ∈ Set.Ico a 1, ‖(L (y₀ + t • u) - L y₀) u‖ ≤ ε' * ‖u‖ := fun t ht =>
          hbound_φ t ⟨ha.1.trans_le ht.1, ht.2.le⟩
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd_on hb_on 1
          ⟨ha.2.le, le_rfl⟩
        calc ‖φ 1 - φ a‖ ≤ (ε' * ‖u‖) * (1 - a) := hmv
          _ ≤ (ε' * ‖u‖) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [ha.1]) (by positivity)
          _ = ε' * ‖u‖ := mul_one _
      let aSeq : ℕ → ℝ := fun m => 1 / (((m + 1 : ℕ) : ℝ) + 1)
      have ha_mem : ∀ m : ℕ, aSeq m ∈ Set.Ioo (0 : ℝ) 1 := by
        intro m
        have hden : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact ⟨by positivity, (div_lt_one (by linarith)).mpr hden⟩
      have ha_tendsto : Filter.Tendsto aSeq Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have ha_nhdsWithin : Filter.Tendsto aSeq Filter.atTop (nhdsWithin 0 (Set.Icc 0 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within aSeq ha_tendsto
          (Filter.Eventually.of_forall fun m => ⟨(ha_mem m).1.le, (ha_mem m).2.le⟩)
      have hφ_lim : Filter.Tendsto (fun m => ‖φ 1 - φ (aSeq m)‖) Filter.atTop
          (nhds ‖φ 1 - φ 0‖) :=
        ((continuous_const.sub continuous_id).norm.continuousAt.tendsto).comp
          ((hcont_φ 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ha_nhdsWithin)
      have hle_lim : ‖φ 1 - φ 0‖ ≤ ε' * ‖u‖ :=
        le_of_tendsto' hφ_lim fun m => hstep (aSeq m) (ha_mem m)
      have hφ_diff : φ 1 - φ 0 = H (y₀ + u) - H y₀ - L y₀ u := by
        simp only [φ, g, one_smul, zero_smul, add_zero, map_add, map_zero]
        ring
      rwa [← hφ_diff]
    filter_upwards [Metric.ball_mem_nhds (0 : ChartSpace n) (half_pos hδ)] with v hv
    have hv_lt : ‖v‖ < δ / 2 := by simpa using hv
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      by_cases hv2 : v.2 = 0
      · let e : ChartSpace n := ((0 : TangentialSpace (2 * n - 1)), (1 : ℝ))
        have he_norm : ‖e‖ = 1 := by simp [e, Prod.norm_def]
        let r0 : ℝ := min (δ / 4) ‖v‖
        have hr0_pos : 0 < r0 := lt_min (by positivity) hv_pos
        let sSeq : ℕ → ℝ := fun m => r0 / (((m + 1 : ℕ) : ℝ) + 1)
        let uSeq : ℕ → ChartSpace n := fun m => v + sSeq m • e
        have hs_pos : ∀ m : ℕ, 0 < sSeq m := fun m => by
          have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; positivity
          exact div_pos hr0_pos hden
        have hs_lt : ∀ m : ℕ, sSeq m < r0 := fun m => by
          have hden : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          exact div_lt_self hr0_pos hden
        have hu_lt : ∀ m : ℕ, ‖uSeq m‖ < δ := fun m => by
          have hs_le : sSeq m ≤ δ / 4 := (hs_lt m).le.trans (min_le_left _ _)
          calc ‖uSeq m‖ ≤ ‖v‖ + ‖sSeq m • e‖ := norm_add_le _ _
            _ = ‖v‖ + sSeq m := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos m), he_norm, mul_one]
            _ < δ / 2 + δ / 4 := by linarith
            _ < δ := by linarith
        have hu2 : ∀ m : ℕ, (uSeq m).2 ≠ 0 := fun m => by
          change v.2 + sSeq m * 1 ≠ 0
          rw [hv2, zero_add, mul_one]
          exact (hs_pos m).ne'
        have hs_lim : Filter.Tendsto sSeq Filter.atTop (nhds (0 : ℝ)) := by
          have hinv : Filter.Tendsto (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) + 1))
              Filter.atTop (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
          have hmul := tendsto_const_nhds (x := r0).mul hinv
          simpa [sSeq, div_eq_mul_inv] using hmul
        have hu_lim : Filter.Tendsto uSeq Filter.atTop (nhds v) := by
          simpa [uSeq] using tendsto_const_nhds.add (hs_lim.smul_const e)
        have hy₀v_O : y₀ + v ∈ O := by
          apply hballO
          rw [Metric.mem_ball, dist_self_add_left]
          linarith [min_le_left δ₁ δ₂]
        have hH_at : ContinuousAt H (y₀ + v) := hcontH.continuousAt (hO.mem_nhds hy₀v_O)
        have hLHS_lim : Filter.Tendsto
            (fun m => ‖H (y₀ + uSeq m) - H y₀ - L y₀ (uSeq m)‖) Filter.atTop
            (nhds ‖H (y₀ + v) - H y₀ - L y₀ v‖) := by
          have h1 : Filter.Tendsto (fun m => H (y₀ + uSeq m)) Filter.atTop (nhds (H (y₀ + v))) :=
            hH_at.tendsto.comp (tendsto_const_nhds.add hu_lim)
          have h2 : Filter.Tendsto (fun m => L y₀ (uSeq m)) Filter.atTop (nhds (L y₀ v)) :=
            (L y₀).continuous.continuousAt.tendsto.comp hu_lim
          exact ((h1.sub tendsto_const_nhds).sub h2).norm
        have hRHS_lim : Filter.Tendsto (fun m => ε' * ‖uSeq m‖) Filter.atTop (nhds (ε' * ‖v‖)) :=
          tendsto_const_nhds.mul hu_lim.norm
        have hle_v : ‖H (y₀ + v) - H y₀ - L y₀ v‖ ≤ ε' * ‖v‖ :=
          le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun m => hclaim (uSeq m) (hu_lt m) (hu2 m)
        calc ‖H (y₀ + v) - H y₀ - L y₀ v‖
            ≤ ε' * ‖v‖ := hle_v
          _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [ε']; linarith) hv_pos.le
      · calc ‖H (y₀ + v) - H y₀ - L y₀ v‖
            ≤ ε' * ‖v‖ := hclaim v (by linarith) hv2
          _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [ε']; linarith) hv_pos.le
  · exact hdiff y₀ hy₀ hy₀2

theorem contDiffOn_one_of_continuousOn_of_compl_snd_zero {O : Set (ChartSpace n)} (hO : IsOpen O)
    {H : ChartSpace n → ℝ} (hcontH : ContinuousOn H O)
    {L : ChartSpace n → (ChartSpace n →L[ℝ] ℝ)} (hcontL : ContinuousOn L O)
    (hdiff : ∀ y ∈ O, y.2 ≠ 0 → HasFDerivAt H (L y) y) :
    ContDiffOn ℝ 1 H O ∧ Set.EqOn (fderiv ℝ H) L O := by
  have hall := hasFDerivAt_of_continuousOn_of_compl_snd_zero hO hcontH hcontL hdiff
  have heq : Set.EqOn (fderiv ℝ H) L O := fun y hy => (hall y hy).fderiv
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hO]
  refine ⟨⟨fun y hy => (hall y hy).differentiableAt.differentiableWithinAt,
    fun h => by simp at h, ?_⟩, heq⟩
  exact contDiffOn_zero.mpr (hcontL.congr heq)

/-- Normal-coordinate linear scaling `(x, r) ↦ (x, s * r)` on `ChartSpace n`. -/
noncomputable def hestenesScale (n : ℕ) (s : ℝ) : ChartSpace n →L[ℝ] ChartSpace n :=
  (ContinuousLinearMap.fst ℝ (TangentialSpace (2 * n - 1)) ℝ).prod
    (s • ContinuousLinearMap.snd ℝ (TangentialSpace (2 * n - 1)) ℝ)

@[simp] theorem hestenesScale_apply (n : ℕ) (s : ℝ) (y : ChartSpace n) :
    hestenesScale n s y = (y.1, s * y.2) := rfl

@[simp] theorem hestenesScale_bdry (n : ℕ) (s : ℝ) {y : ChartSpace n} (hy : y.2 = 0) :
    hestenesScale n s y = y := by
  rcases y with ⟨x, r⟩
  dsimp at hy
  subst hy
  simp [hestenesScale]

/-- Eigenvalue of `hestenesScale n s` on `chartBasisVec n μ` (`1` tangential, `s` normal). -/
def hestenesWeight (n : ℕ) (s : ℝ) (μ : Fin (2 * n)) : ℝ :=
  if μ.val < 2 * n - 1 then 1 else s

theorem hestenesScale_chartBasisVec (s : ℝ) (μ : Fin (2 * n)) :
    hestenesScale n s (chartBasisVec n μ) =
      (hestenesWeight n s μ) • chartBasisVec n μ := by
  by_cases h : μ.val < 2 * n - 1
  · simp [chartBasisVec, hestenesWeight, h, hestenesScale]
  · simp [chartBasisVec, hestenesWeight, h, hestenesScale]

/-- General linear Hestenes reflection `(c₁, -c₂, c₃)` across `{y.2 = 0}`. -/
noncomputable def hestenesLinearPaste (n : ℕ) (c₁ c₂ c₃ : ℝ) (u : ChartSpace n → ℝ)
    (y : ChartSpace n) : ℝ :=
  if y.2 ≤ 0 then
    u y
  else
    c₁ * u (hestenesScale n (-1) y) -
      c₂ * u (hestenesScale n (-2) y) +
      c₃ * u (hestenesScale n (-3) y)

/-- Hestenes `(6, -8, 3)` reflection of `F⁻` across `{y.2 = 0}` (`pde:lem:W5-one-sided-extension`). -/
noncomputable def hestenesReflect (F : ChartSpace n → ℝ) : ChartSpace n → ℝ :=
  hestenesLinearPaste n 6 8 3 F

theorem hestenesReflect_eq_of_nonpos (F : ChartSpace n → ℝ) {y : ChartSpace n} (hy : y.2 ≤ 0) :
    hestenesReflect F y = F y := by
  simp [hestenesReflect, hestenesLinearPaste, hy]

theorem hestenes_weights_sum_one (μ : Fin (2 * n)) :
    6 * hestenesWeight n (-1) μ - 8 * hestenesWeight n (-2) μ + 3 * hestenesWeight n (-3) μ = 1 := by
  by_cases h : μ.val < 2 * n - 1 <;> simp [hestenesWeight, h] <;> norm_num

theorem hestenes_weights_prod_sum_one (μ ν : Fin (2 * n)) :
    6 * hestenesWeight n (-1) μ * hestenesWeight n (-1) ν -
      8 * hestenesWeight n (-2) μ * hestenesWeight n (-2) ν +
      3 * hestenesWeight n (-3) μ * hestenesWeight n (-3) ν = 1 := by
  by_cases hμ : μ.val < 2 * n - 1 <;> by_cases hν : ν.val < 2 * n - 1 <;>
    simp [hestenesWeight, hμ, hν] <;> norm_num

/-- Pasting lemma on `O` across `{y.2 ≤ 0}` and `{0 ≤ y.2}`. -/
private lemma continuousOn_paste_snd {O : Set (ChartSpace n)} {fNeg fPos : ChartSpace n → ℝ}
    (hNeg : ContinuousOn fNeg (O ∩ {y | y.2 ≤ 0}))
    (hPos : ContinuousOn fPos (O ∩ {y | 0 ≤ y.2}))
    (heq : ∀ y ∈ O, y.2 = 0 → fNeg y = fPos y) :
    ContinuousOn (fun y => if y.2 ≤ 0 then fNeg y else fPos y) O := by
  intro y hyO
  rcases lt_trichotomy y.2 0 with hlt | hzero | hgt
  · have hopen : IsOpen {w : ChartSpace n | w.2 < 0} := isOpen_lt continuous_snd continuous_const
    have hev : (fun w : ChartSpace n => if w.2 ≤ 0 then fNeg w else fPos w) =ᶠ[nhdsWithin y O] fNeg := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt)] with w (hw : w.2 < 0)
      simp [hw.le]
    have hmem : O ∩ {w | w.2 ≤ 0} ∈ nhdsWithin y O :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hlt)
          fun _ (hw : _ < (0 : ℝ)) => hw.le))
    exact ((hNeg y ⟨hyO, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (by simp [hlt.le])
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hNeg y ⟨hyO, hzero.le⟩) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hPos y ⟨hyO, hzero.ge⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hwO hdist => ?_⟩
    simp only [hzero, le_refl, ↓reduceIte]
    by_cases hw2 : w.2 ≤ 0
    · simp only [hw2, ↓reduceIte]
      exact hb₁ ⟨hwO, hw2⟩ (hdist.trans_le (min_le_left _ _))
    · simp only [hw2, ↓reduceIte]
      rw [heq y hyO hzero]
      exact hb₂ ⟨hwO, le_of_not_ge hw2⟩ (hdist.trans_le (min_le_right _ _))
  · have hopen : IsOpen {w : ChartSpace n | 0 < w.2} := isOpen_lt continuous_const continuous_snd
    have hev : (fun w : ChartSpace n => if w.2 ≤ 0 then fNeg w else fPos w) =ᶠ[nhdsWithin y O] fPos := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hgt)] with w (hw : 0 < w.2)
      simp [not_le.mpr hw]
    have hmem : O ∩ {w | 0 ≤ w.2} ∈ nhdsWithin y O :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hgt)
          fun _ (hw : (0 : ℝ) < _) => hw.le))
    exact ((hPos y ⟨hyO, hgt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (by simp [not_le.mpr hgt])

private lemma chartBasisVec_sum_coord (hn : 0 < n) (v : ChartSpace n) :
    v = ∑ μ : Fin (2 * n), (chartCoordCLM n μ v) • chartBasisVec n μ := by
  rcases v with ⟨vx, vr⟩
  have hfst_sum : ∀ (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → ChartSpace n),
      (∑ μ ∈ s, f μ).1 = ∑ μ ∈ s, (f μ).1 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  have hsnd_sum : ∀ (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → ChartSpace n),
      (∑ μ ∈ s, f μ).2 = ∑ μ ∈ s, (f μ).2 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  apply Prod.ext
  · apply PiLp.ext; intro α
    have hα := α.isLt
    let μ₀ : Fin (2 * n) := ⟨α.val, by omega⟩
    have hsum : (∑ μ : Fin (2 * n), (chartCoordCLM n μ (vx, vr) • chartBasisVec n μ).1) α =
        ∑ μ : Fin (2 * n), ((chartCoordCLM n μ (vx, vr) • chartBasisVec n μ).1 α) := by
      have : ∀ s : Finset (Fin (2 * n)),
          (∑ μ ∈ s, (chartCoordCLM n μ (vx, vr) • chartBasisVec n μ).1) α =
            ∑ μ ∈ s, ((chartCoordCLM n μ (vx, vr) • chartBasisVec n μ).1 α) := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact this Finset.univ
    change vx α = (∑ μ : Fin (2 * n), (chartCoordCLM n μ (vx, vr) • chartBasisVec n μ)).1 α
    rw [hfst_sum Finset.univ, hsum, Fintype.sum_eq_single μ₀]
    · simp [μ₀, chartCoordCLM, chartBasisVec, hα]
    · intro μ hμ
      by_cases hlt : μ.val < 2 * n - 1
      · have hne : (⟨μ.val, hlt⟩ : Fin (2 * n - 1)) ≠ α := fun heq => by
          have hv : μ.val = α.val := congrArg Fin.val heq
          exact hμ (Fin.ext (by dsimp [μ₀]; exact hv))
        simp [chartCoordCLM, chartBasisVec, hlt, Ne.symm hne]
      · simp [chartBasisVec, hlt]
  · change vr = (∑ μ : Fin (2 * n), (chartCoordCLM n μ (vx, vr) • chartBasisVec n μ)).2
    rw [hsnd_sum Finset.univ, Fintype.sum_eq_single (chartNormalIdx hn)]
    · simp [chartNormalIdx, chartCoordCLM, chartBasisVec]
    · intro μ hμ
      have hlt : μ.val < 2 * n - 1 := by
        have := μ.isLt
        have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ (Fin.ext hv)
        omega
      simp [chartBasisVec, hlt]

private lemma continuousOn_hestenesLinearPaste {x₀ : TangentialSpace (2 * n - 1)} {ρ : ℝ}
    (_ : 0 < ρ) {c₁ c₂ c₃ : ℝ} (hc : c₁ - c₂ + c₃ = 1) {u : ChartSpace n → ℝ}
    (hu : ContinuousOn u (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0)) :
    ContinuousOn (hestenesLinearPaste n c₁ c₂ c₃ u) (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) := by
  have hneg : (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) ∩ {y | y.2 ≤ 0} ⊆
      Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0 :=
    fun _ ⟨⟨hx, hr⟩, hy0⟩ => ⟨hx, by linarith [hr.1], hy0⟩
  have hmaps : ∀ s ∈ ({-1, -2, -3} : Set ℝ),
      Set.MapsTo (hestenesScale n s)
        ((Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) ∩ {y | 0 ≤ y.2})
        (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0) := by
    intro s hs y ⟨⟨hx, hr⟩, (hy0 : 0 ≤ y.2)⟩
    refine ⟨hx, ?_, ?_⟩
    · rcases hs with rfl | rfl | rfl <;> simp only [hestenesScale_apply] <;> linarith [hr.2]
    · rcases hs with rfl | rfl | rfl <;> simp only [hestenesScale_apply] <;> linarith
  refine continuousOn_paste_snd (hu.mono hneg) ?_ (fun y _ hy0 => ?_)
  · have hcs : ∀ s ∈ ({-1, -2, -3} : Set ℝ),
        ContinuousOn (fun y => u (hestenesScale n s y))
          ((Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) ∩ {y | 0 ≤ y.2}) := fun s hs =>
      hu.comp (hestenesScale n s).continuous.continuousOn (hmaps s hs)
    exact (((continuousOn_const.mul (hcs (-1) (by simp))).sub
      (continuousOn_const.mul (hcs (-2) (by simp)))).add
      (continuousOn_const.mul (hcs (-3) (by simp))))
  · simp only [hestenesScale_bdry n _ hy0]
    linear_combination -(u y) * hc

private lemma chartCoordCLM_chartBasisVec (ν μ : Fin (2 * n)) :
    chartCoordCLM n ν (chartBasisVec n μ) = if ν = μ then 1 else 0 := by
  by_cases hν : ν.val < 2 * n - 1 <;> by_cases hμ : μ.val < 2 * n - 1
  · by_cases h : ν = μ
    · subst h
      simp [chartCoordCLM, chartBasisVec, hν]
    · have hne : (⟨ν.val, hν⟩ : Fin (2 * n - 1)) ≠ ⟨μ.val, hμ⟩ := fun heq => by
        have hv := congrArg (@Fin.val (2 * n - 1)) heq
        exact h (Fin.ext hv)
      simp [chartCoordCLM, chartBasisVec, hν, hμ, h, hne]
  · have hne : ν ≠ μ := fun heq => hμ (heq ▸ hν)
    simp [chartCoordCLM, chartBasisVec, hν, hμ, hne]
  · have hne : ν ≠ μ := fun heq => hν (heq ▸ hμ)
    simp [chartCoordCLM, chartBasisVec, hν, hμ, hne]
  · have heq : ν = μ := Fin.ext (by have := ν.isLt; have := μ.isLt; omega)
    subst heq
    simp [chartCoordCLM, chartBasisVec, hν]

private lemma contDiffOn_one_hestenesLinearPaste (hn : 0 < n)
    {x₀ : TangentialSpace (2 * n - 1)} {ρ : ℝ} (hρ : 0 < ρ)
    {c₁ c₂ c₃ : ℝ} (hc : c₁ - c₂ + c₃ = 1)
    {u : ChartSpace n → ℝ} {du : Fin (2 * n) → ChartSpace n → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0))
    (hdu_cont : ∀ μ, ContinuousOn (du μ) (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0))
    (hu_fderiv : ∀ y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0,
      HasFDerivAt u (∑ μ : Fin (2 * n), (du μ y) • chartCoordCLM n μ) y)
    (hc_wt : ∀ μ : Fin (2 * n),
      c₁ * hestenesWeight n (-1) μ -
        c₂ * hestenesWeight n (-2) μ +
        c₃ * hestenesWeight n (-3) μ = 1) :
    ContDiffOn ℝ 1 (hestenesLinearPaste n c₁ c₂ c₃ u) (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) ∧
      Set.EqOn (fderiv ℝ (hestenesLinearPaste n c₁ c₂ c₃ u))
        (fun y => ∑ μ : Fin (2 * n),
          (hestenesLinearPaste n
            (c₁ * hestenesWeight n (-1) μ)
            (c₂ * hestenesWeight n (-2) μ)
            (c₃ * hestenesWeight n (-3) μ) (du μ) y) • chartCoordCLM n μ)
        (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) := by
  have hCyl_open : IsOpen (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hU_cont : ContinuousOn (hestenesLinearPaste n c₁ c₂ c₃ u)
      (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    continuousOn_hestenesLinearPaste hρ hc hu_cont
  have hdu_ext_cont : ∀ μ : Fin (2 * n),
      ContinuousOn
        (hestenesLinearPaste n
          (c₁ * hestenesWeight n (-1) μ)
          (c₂ * hestenesWeight n (-2) μ)
          (c₃ * hestenesWeight n (-3) μ) (du μ))
        (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    fun μ => continuousOn_hestenesLinearPaste hρ (hc_wt μ) (hdu_cont μ)
  have hL_cont : ContinuousOn
      (fun y => ∑ μ : Fin (2 * n),
        (hestenesLinearPaste n
          (c₁ * hestenesWeight n (-1) μ)
          (c₂ * hestenesWeight n (-2) μ)
          (c₃ * hestenesWeight n (-3) μ) (du μ) y) • chartCoordCLM n μ)
      (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    continuousOn_finsetSum _ fun μ _ => (hdu_ext_cont μ).smul continuousOn_const
  have hmaps_open : ∀ s ∈ ({-1, -2, -3} : Set ℝ),
      ∀ y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ, 0 < y.2 →
        hestenesScale n s y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0 := by
    intro s hs y ⟨hx, hr⟩ hy0
    refine ⟨hx, ?_, ?_⟩
    · rcases hs with rfl | rfl | rfl <;> simp only [hestenesScale_apply] <;> linarith [hr.2]
    · rcases hs with rfl | rfl | rfl <;> simp only [hestenesScale_apply] <;> linarith
  refine contDiffOn_one_of_continuousOn_of_compl_snd_zero hCyl_open hU_cont hL_cont ?_
  intro y hy hy2
  rcases lt_or_gt_of_ne hy2 with hlt | hgt
  · have hy_open : y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0 :=
      ⟨hy.1, by linarith [hy.2.1], hlt⟩
    have hev : u =ᶠ[nhds y] hestenesLinearPaste n c₁ c₂ c₃ u := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with w (hw : w.2 < 0)
      simp [hestenesLinearPaste, hw.le]
    refine ((hu_fderiv y hy_open).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hestenesLinearPaste, hlt.le]
  · have hsc : ∀ s ∈ ({-1, -2, -3} : Set ℝ),
        HasFDerivAt (fun w => u (hestenesScale n s w))
          (∑ μ : Fin (2 * n),
            (hestenesWeight n s μ * du μ (hestenesScale n s y)) • chartCoordCLM n μ) y := by
      intro s hs
      have hys := hmaps_open s hs y hy hgt
      have hc_s := (hu_fderiv _ hys).comp y (hestenesScale n s).hasFDerivAt
      refine hc_s.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      conv_lhs => rw [chartBasisVec_sum_coord hn v]
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, hestenesScale_chartBasisVec,
        sum_apply, smul_apply, smul_eq_mul, chartCoordCLM_chartBasisVec, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hcomb := (((hsc (-1) (by simp)).const_smul c₁).sub
      ((hsc (-2) (by simp)).const_smul c₂)).add ((hsc (-3) (by simp)).const_smul c₃)
    have hev : (fun w => c₁ • u (hestenesScale n (-1) w) -
        c₂ • u (hestenesScale n (-2) w) +
        c₃ • u (hestenesScale n (-3) w)) =ᶠ[nhds y] hestenesLinearPaste n c₁ c₂ c₃ u := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with w (hw : 0 < w.2)
      simp [hestenesLinearPaste, not_le.mpr hw, smul_eq_mul]
    refine (hcomb.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul,
      hestenesLinearPaste, not_le.mpr hgt, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pure half-space Hestenes `C^2` reflection lemma across `{y.2 = 0}`. -/
private lemma contDiffOn_two_hestenesReflect (hn : 0 < n)
    {x₀ : TangentialSpace (2 * n - 1)} {ρ : ℝ} (hρ : 0 < ρ)
    {u : ChartSpace n → ℝ}
    {g₁ : Fin (2 * n) → ChartSpace n → ℝ}
    {g₂ : Fin (2 * n) → Fin (2 * n) → ChartSpace n → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0))
    (hg₁_cont : ∀ μ, ContinuousOn (g₁ μ) (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0))
    (hg₂_cont : ∀ ν μ, ContinuousOn (g₂ ν μ) (Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0))
    (hu_fderiv : ∀ y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0,
      HasFDerivAt u (∑ μ : Fin (2 * n), (g₁ μ y) • chartCoordCLM n μ) y)
    (hg₁_fderiv : ∀ (μ : Fin (2 * n)), ∀ y ∈ Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0,
      HasFDerivAt (g₁ μ) (∑ ν : Fin (2 * n), (g₂ ν μ y) • chartCoordCLM n ν) y) :
    ContDiffOn ℝ 2 (hestenesReflect u) (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) := by
  have hCyl_open : IsOpen (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  obtain ⟨hu_c1, hfderiv_eq⟩ := contDiffOn_one_hestenesLinearPaste hn hρ
    (by norm_num : (6 : ℝ) - 8 + 3 = 1) hu_cont hg₁_cont hu_fderiv hestenes_weights_sum_one
  have hh₁_c1 : ∀ μ : Fin (2 * n), ContDiffOn ℝ 1
      (hestenesLinearPaste n
        (6 * hestenesWeight n (-1) μ)
        (8 * hestenesWeight n (-2) μ)
        (3 * hestenesWeight n (-3) μ) (g₁ μ))
      (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) := fun μ =>
    (contDiffOn_one_hestenesLinearPaste hn hρ (hestenes_weights_sum_one μ)
      (hg₁_cont μ) (fun ν => hg₂_cont ν μ) (hg₁_fderiv μ)
      (fun ν => hestenes_weights_prod_sum_one μ ν)).1
  have hH₁_c1 : ContDiffOn ℝ 1
      (fun y => ∑ μ : Fin (2 * n),
        (hestenesLinearPaste n
          (6 * hestenesWeight n (-1) μ)
          (8 * hestenesWeight n (-2) μ)
          (3 * hestenesWeight n (-3) μ) (g₁ μ) y) • chartCoordCLM n μ)
      (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    ContDiffOn.sum fun μ _ => (hh₁_c1 μ).smul contDiffOn_const
  change ContDiffOn ℝ 2 (hestenesLinearPaste n 6 8 3 u) (Metric.ball x₀ ρ ×ˢ Set.Ioo (-ρ) ρ)
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hCyl_open]
  exact ⟨hu_c1.differentiableOn (by simp), fun h => by simp at h, hH₁_c1.congr hfderiv_eq⟩

theorem BoundaryChart.isOpen_image_of_subset {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {U : Set (Cn n)} (hU : IsOpen U) (hsub : U ⊆ chart.W) :
    IsOpen (chart.Φ '' U) := by
  have himg_eq : chart.Φ '' U = chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hzU, rfl⟩
      refine ⟨⟨z, hsub hzU, rfl⟩, ?_⟩
      change chart.Φinv (chart.Φ z) ∈ U
      rwa [chart.left_inv z (hsub hzU)]
    · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change chart.Φinv (chart.Φ z) ∈ U at hy
      rwa [chart.left_inv z hzW] at hy
  rw [himg_eq]
  exact chart.smooth_Φinv.continuousOn.isOpen_inter_preimage chart.isOpen_image hU

private lemma BoundaryChart.exists_oneSidedOuterRadius {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball ((chart.Φ z₀).1, (0 : ℝ)) R ⊆ chart.Φ '' chart.V := by
  have hz₀_img : ((chart.Φ z₀).1, (0 : ℝ)) ∈ chart.Φ '' chart.V := by
    have hp : ((chart.Φ z₀).1, (0 : ℝ)) = chart.Φ z₀ := Prod.ext rfl chart.snd_Φ_z₀.symm
    rw [hp]
    exact Set.mem_image_of_mem chart.Φ chart.z₀_mem_V
  exact Metric.isOpen_iff.mp
    (chart.isOpen_image_of_subset chart.isOpen_V chart.V_sub_W) _ hz₀_img

/-- Outer chart-ball radius `R > 0` with `ball ((Φ z₀).1, 0) R ⊆ Φ(V)`. -/
noncomputable def BoundaryChart.oneSidedOuterRadius {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : ℝ :=
  Classical.choose chart.exists_oneSidedOuterRadius

theorem BoundaryChart.oneSidedOuterRadius_pos {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    0 < chart.oneSidedOuterRadius :=
  (Classical.choose_spec chart.exists_oneSidedOuterRadius).1

theorem BoundaryChart.oneSidedOuterRadius_sub {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    Metric.ball ((chart.Φ z₀).1, (0 : ℝ)) chart.oneSidedOuterRadius ⊆ chart.Φ '' chart.V :=
  (Classical.choose_spec chart.exists_oneSidedOuterRadius).2

/-- Cylinder `ball (Φ z₀).1 (R/4) × (-R/4, R/4)` used for Hestenes reflection. -/
noncomputable def BoundaryChart.oneSidedCyl {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : Set (ChartSpace n) :=
  Metric.ball (chart.Φ z₀).1 (chart.oneSidedOuterRadius / 4) ×ˢ
    Set.Ioo (-(chart.oneSidedOuterRadius / 4)) (chart.oneSidedOuterRadius / 4)

/-- Shrunk outer open set `W^♭ = W ∩ Φ⁻¹(oneSidedCyl)` of `BoundaryChart.shrinkForOneSidedC2`. -/
noncomputable def BoundaryChart.oneSidedW {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : Set (Cn n) :=
  chart.W ∩ chart.Φ ⁻¹' chart.oneSidedCyl

theorem BoundaryChart.isOpen_oneSidedW {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    IsOpen chart.oneSidedW :=
  chart.smooth_Φ.continuousOn.isOpen_inter_preimage chart.isOpen_W
    (Metric.isOpen_ball.prod isOpen_Ioo)

theorem BoundaryChart.oneSidedW_sub_V {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.oneSidedW ⊆ chart.V := by
  rintro z ⟨hzW, hx, hr⟩
  have hR_pos := chart.oneSidedOuterRadius_pos
  have h_in_ball : chart.Φ z ∈ Metric.ball ((chart.Φ z₀).1, (0 : ℝ)) chart.oneSidedOuterRadius := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (lt_trans hx (by linarith)) ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨w, hwV, hw_eq⟩ := chart.oneSidedOuterRadius_sub h_in_ball
  rwa [← chart.injOn_Φ (chart.V_sub_W hwV) hzW hw_eq]

theorem BoundaryChart.z₀_mem_oneSidedW {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    z₀ ∈ chart.oneSidedW := by
  have hR_pos := chart.oneSidedOuterRadius_pos
  have hρ_pos : 0 < chart.oneSidedOuterRadius / 4 := by linarith
  refine ⟨chart.z₀_mem_W, Metric.mem_ball_self hρ_pos, ?_⟩
  change -(chart.oneSidedOuterRadius / 4) < (chart.Φ z₀).2 ∧
    (chart.Φ z₀).2 < chart.oneSidedOuterRadius / 4
  rw [chart.snd_Φ_z₀]
  exact ⟨by linarith, hρ_pos⟩

private lemma BoundaryChart.exists_oneSidedInnerRadius {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ∃ rV : ℝ, 0 < rV ∧ Metric.closedBall z₀ rV ⊆ chart.oneSidedW :=
  Metric.nhds_basis_closedBall.mem_iff.mp
    (chart.isOpen_oneSidedW.mem_nhds chart.z₀_mem_oneSidedW)

noncomputable def BoundaryChart.oneSidedInnerRadius {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : ℝ :=
  Classical.choose chart.exists_oneSidedInnerRadius

/-- Constructive shrunk chart `𝒱^♭` of `pde:lem:W5-one-sided-extension` depending only on `chart`
(sharing `Φ, Φinv, L` and shrinking `W^♭ ⊆ chart.V ⊆ chart.W`, `V^♭ ⊆ W^♭`). -/
noncomputable def BoundaryChart.shrinkForOneSidedC2 {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : BoundaryChart S z₀ :=
  have hrV_pos : 0 < chart.oneSidedInnerRadius :=
    (Classical.choose_spec chart.exists_oneSidedInnerRadius).1
  have hcl_Wflat : closure (Metric.ball z₀ chart.oneSidedInnerRadius) ⊆ chart.oneSidedW :=
    Metric.closure_ball_subset_closedBall.trans
      (Classical.choose_spec chart.exists_oneSidedInnerRadius).2
  (chart.shrink_V Metric.isOpen_ball (Metric.mem_ball_self hrV_pos)
    (hcl_Wflat.trans chart.oneSidedW_sub_V)).restrict_W
      chart.isOpen_oneSidedW (chart.oneSidedW_sub_V.trans chart.V_sub_W) hcl_Wflat

@[simp] theorem BoundaryChart.shrinkForOneSidedC2_W {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.W = chart.oneSidedW := rfl

theorem BoundaryChart.shrinkForOneSidedC2_W_sub_V {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.W ⊆ chart.V :=
  chart.oneSidedW_sub_V

theorem BoundaryChart.shrinkForOneSidedC2_W_sub_W {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.W ⊆ chart.W :=
  chart.shrinkForOneSidedC2_W_sub_V.trans chart.V_sub_W

@[simp] theorem BoundaryChart.shrinkForOneSidedC2_Φ {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.Φ = chart.Φ := rfl

@[simp] theorem BoundaryChart.shrinkForOneSidedC2_Φinv {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.Φinv = chart.Φinv := rfl

@[simp] theorem BoundaryChart.shrinkForOneSidedC2_L {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.shrinkForOneSidedC2.L = chart.L := rfl

/-- Local `C^2` extension across `bΩ` in `chart.shrinkForOneSidedC2`
(`pde:lem:W5-one-sided-extension`): every `λ ∈ C^2_os(W ∩ Ω̄)` restricts to `C^2(W^♭ ∩ Ω̄)`. -/
theorem BoundaryChart.ckUpToBoundary_shrinkForOneSidedC2 {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {lam : Cn n → ℝ}
    (hlam : lam ∈ oneSidedC2 S.Ω chart.W) :
    CkUpToBoundary 2 S.Ω chart.shrinkForOneSidedC2.W lam := by
  obtain ⟨_, hc2_lam, hcont_lam, ⟨d₁, hd₁c, hd₁eq⟩, ⟨d₂, hd₂c, hd₂eq⟩⟩ := hlam
  let x₀ : TangentialSpace (2 * n - 1) := (chart.Φ z₀).1
  let R : ℝ := chart.oneSidedOuterRadius
  have hR_pos : 0 < R := chart.oneSidedOuterRadius_pos
  have hR_sub : Metric.ball (x₀, (0 : ℝ)) R ⊆ chart.Φ '' chart.V := chart.oneSidedOuterRadius_sub
  let ρ : ℝ := R / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let Cyl3Open : Set (ChartSpace n) := Metric.ball x₀ ρ ×ˢ Set.Ioo (-3 * ρ) 0
  let Cyl3Closed : Set (ChartSpace n) := Metric.ball x₀ ρ ×ˢ Set.Ioc (-3 * ρ) 0
  have hCyl3_open : IsOpen Cyl3Open := Metric.isOpen_ball.prod isOpen_Ioo
  have hCyl3Closed_sub : Cyl3Closed ⊆ chart.Φ '' chart.W := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    refine Set.image_mono chart.V_sub_W (hR_sub ?_)
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (lt_trans hx (by dsimp [ρ]; linarith)) ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by dsimp [ρ] at hr; linarith [hr.1], by dsimp [ρ] at hr; linarith [hr.2]⟩
  have hCyl3Open_sub : Cyl3Open ⊆ Cyl3Closed :=
    fun _ ⟨hx, hr⟩ => ⟨hx, hr.1, hr.2.le⟩
  have hmaps_open : Set.MapsTo chart.Φinv Cyl3Open (chart.W ∩ S.Ω) := by
    intro y hy
    have hyW : y ∈ chart.Φ '' chart.W := hCyl3Closed_sub (hCyl3Open_sub hy)
    refine ⟨chart.mapsTo_Φinv hyW, (S.isDef.mem_iff _).mpr ?_⟩
    rw [chart.r_Φinv hyW]
    exact hy.2.2
  have hmaps_closed : Set.MapsTo chart.Φinv Cyl3Closed (chart.W ∩ closure S.Ω) := by
    intro y hy
    have hyW : y ∈ chart.Φ '' chart.W := hCyl3Closed_sub hy
    refine ⟨chart.mapsTo_Φinv hyW, (S.mem_closure_iff _).mpr ?_⟩
    rw [chart.r_Φinv hyW]
    exact hy.2.2
  let Fneg : ChartSpace n → ℝ := fun y => lam (chart.Φinv y)
  let Vvec : Fin (2 * n) → ChartSpace n → Cn n :=
    fun μ y => fderiv ℝ chart.Φinv y (chartBasisVec n μ)
  have hVvec_sm : ∀ μ : Fin (2 * n), ContDiffOn ℝ ∞ (Vvec μ) (chart.Φ '' chart.W) := fun μ =>
    (chart.smooth_Φinv.fderiv_of_isOpen chart.isOpen_image le_rfl).clm_apply contDiffOn_const
  let g₁ : Fin (2 * n) → ChartSpace n → ℝ :=
    fun μ y => d₁ (chart.Φinv y) (Vvec μ y)
  let g₂ : Fin (2 * n) → Fin (2 * n) → ChartSpace n → ℝ :=
    fun ν μ y =>
      d₂ (chart.Φinv y) (Vvec ν y) (Vvec μ y) +
        d₁ (chart.Φinv y) (partialChart ν (Vvec μ) y)
  have hFneg_cont : ContinuousOn Fneg Cyl3Closed :=
    hcont_lam.comp (chart.smooth_Φinv.continuousOn.mono hCyl3Closed_sub) hmaps_closed
  have hg₁_cont : ∀ μ, ContinuousOn (g₁ μ) Cyl3Closed := fun μ =>
    (hd₁c.comp (chart.smooth_Φinv.continuousOn.mono hCyl3Closed_sub) hmaps_closed).clm_apply
      ((hVvec_sm μ).continuousOn.mono hCyl3Closed_sub)
  have hg₂_cont : ∀ ν μ, ContinuousOn (g₂ ν μ) Cyl3Closed := by
    intro ν μ
    have hd₂_comp : ContinuousOn (fun y => d₂ (chart.Φinv y)) Cyl3Closed :=
      hd₂c.comp (chart.smooth_Φinv.continuousOn.mono hCyl3Closed_sub) hmaps_closed
    have hd₁_comp : ContinuousOn (fun y => d₁ (chart.Φinv y)) Cyl3Closed :=
      hd₁c.comp (chart.smooth_Φinv.continuousOn.mono hCyl3Closed_sub) hmaps_closed
    have hpV : ContinuousOn (partialChart ν (Vvec μ)) Cyl3Closed :=
      (((hVvec_sm μ).fderiv_of_isOpen (m := ∞) chart.isOpen_image le_rfl).clm_apply
        contDiffOn_const).continuousOn.mono hCyl3Closed_sub
    exact ((hd₂_comp.clm_apply ((hVvec_sm ν).continuousOn.mono hCyl3Closed_sub)).clm_apply
      ((hVvec_sm μ).continuousOn.mono hCyl3Closed_sub)).add (hd₁_comp.clm_apply hpV)
  have hWO : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
  have hFneg_fderiv : ∀ y ∈ Cyl3Open,
      HasFDerivAt Fneg (∑ μ : Fin (2 * n), (g₁ μ y) • chartCoordCLM n μ) y := by
    intro y hy
    have hzO : chart.Φinv y ∈ chart.W ∩ S.Ω := hmaps_open hy
    have hdl : HasFDerivAt lam (d₁ (chart.Φinv y)) (chart.Φinv y) := by
      rw [hd₁eq hzO]
      exact ((hc2_lam.differentiableOn (by simp)).differentiableAt
        (hWO.mem_nhds hzO)).hasFDerivAt
    have hdΦ : HasFDerivAt chart.Φinv (fderiv ℝ chart.Φinv y) y :=
      ((chart.smooth_Φinv.differentiableOn (by simp)).differentiableAt
        (chart.isOpen_image.mem_nhds (hCyl3Closed_sub (hCyl3Open_sub hy)))).hasFDerivAt
    refine (hdl.comp y hdΦ).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [chartBasisVec_sum_coord S.hn v]
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      smul_eq_mul, g₁, Vvec]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hg₁_fderiv : ∀ (μ : Fin (2 * n)), ∀ y ∈ Cyl3Open,
      HasFDerivAt (g₁ μ)
        (∑ ν : Fin (2 * n), (g₂ ν μ y) • chartCoordCLM n ν) y := by
    intro μ y hy
    have hzO : chart.Φinv y ∈ chart.W ∩ S.Ω := hmaps_open hy
    have hyW : y ∈ chart.Φ '' chart.W := hCyl3Closed_sub (hCyl3Open_sub hy)
    have hd1_z : HasFDerivAt (fderiv ℝ lam) (d₂ (chart.Φinv y)) (chart.Φinv y) := by
      rw [hd₂eq hzO]
      exact (((hc2_lam.fderiv_of_isOpen hWO
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by simp)).differentiableAt
        (hWO.mem_nhds hzO)).hasFDerivAt
    have hdΦ : HasFDerivAt chart.Φinv (fderiv ℝ chart.Φinv y) y :=
      ((chart.smooth_Φinv.differentiableOn (by simp)).differentiableAt
        (chart.isOpen_image.mem_nhds hyW)).hasFDerivAt
    have hdA : HasFDerivAt (fun y' => fderiv ℝ lam (chart.Φinv y'))
        ((d₂ (chart.Φinv y)).comp (fderiv ℝ chart.Φinv y)) y :=
      hd1_z.comp y hdΦ
    have hdV : HasFDerivAt (Vvec μ) (fderiv ℝ (Vvec μ) y) y :=
      (((hVvec_sm μ).differentiableOn (by simp)).differentiableAt
        (chart.isOpen_image.mem_nhds hyW)).hasFDerivAt
    have hprod := hdA.clm_apply hdV
    have hev : (fun y' => fderiv ℝ lam (chart.Φinv y') (Vvec μ y')) =ᶠ[nhds y] g₁ μ := by
      filter_upwards [hCyl3_open.mem_nhds hy] with y' hy'
      simp [g₁, hd₁eq (hmaps_open hy')]
    have hprod' := hprod.congr_of_eventuallyEq hev.symm
    refine hprod'.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [chartBasisVec_sum_coord S.hn v]
    simp only [map_sum, sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      smul_apply, map_smul, smul_eq_mul, hd₁eq hzO, g₂, Vvec, partialChart]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hF_c2 : ContDiffOn ℝ 2 (hestenesReflect Fneg) chart.oneSidedCyl :=
    contDiffOn_two_hestenesReflect S.hn hρ_pos hFneg_cont hg₁_cont hg₂_cont
      hFneg_fderiv hg₁_fderiv
  have hmaps_Wflat : Set.MapsTo chart.Φ chart.oneSidedW chart.oneSidedCyl := fun _ hz => hz.2
  have hg_c2 : ContDiffOn ℝ 2 (fun z => hestenesReflect Fneg (chart.Φ z)) chart.oneSidedW :=
    hF_c2.comp ((chart.smooth_Φ.mono Set.inter_subset_left).of_le (by simp)) hmaps_Wflat
  rw [chart.shrinkForOneSidedC2_W]
  refine ⟨chart.oneSidedW, fun z => hestenesReflect Fneg (chart.Φ z), chart.isOpen_oneSidedW,
    Set.inter_subset_left, hg_c2, fun z ⟨hzWflat, hzcl⟩ => ?_⟩
  have hzW : z ∈ chart.W := hzWflat.1
  have hr_le : (chart.Φ z).2 ≤ 0 := by
    rw [chart.last_eq_r z hzW]
    exact (S.mem_closure_iff z).mp hzcl
  dsimp only
  rw [hestenesReflect_eq_of_nonpos Fneg hr_le]
  exact congrArg lam (chart.left_inv z hzW)

end HestenesReflection

end Catlin.C87
