import Mathlib
import Catlin.C87.W5a.Setting

/-!
# Catlin.C87.W5a.SmoothUpToBoundary

Smoothness up to the boundary (`C^k(U ∩ Ω̄)`) and supports in `Ω̄` (Definition 15.3):
* `CkUpToBoundary k Ω U f`: existence of an open `U' ⊇ U ∩ closure Ω` and `g ∈ C^k(U')`
  agreeing with `f` on `U ∩ closure Ω`.
* `SmoothUpToBoundary Ω U f`: the `k = ∞` specialization (`[c87:def:W5-smooth]`), plus global
  (`U = Set.univ`) abbreviations `CkOnClosure` and `SmoothOnClosure`.
* `supportInClosure Ω f = closure {z ∈ closure Ω | f z ≠ 0}` and `SupportedInClosure Ω V f`.
* Boundary-aware Fréchet and Wirtinger derivatives `fderivClosure`, `dzClosure`, `dzbarClosure`,
  which evaluate derivatives at boundary points via local `C^1` extensions (independent of the
  chosen extension when `IsOpen Ω`) while agreeing identically with `fderiv`, `dz`, `dzbar` at
  interior points of `Ω` and wherever `f` itself is `C^1`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section Smoothness

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f ∈ C^k(U ∩ Ω̄; F)`: there exist an open set `U' ⊇ U ∩ closure Ω` and a `C^k` map
`g : Cn n → F` on `U'` agreeing with `f` on `U ∩ closure Ω`. -/
def CkUpToBoundary (k : WithTop ℕ∞) (Ω U : Set (Cn n)) (f : Cn n → F) : Prop :=
  ∃ (U' : Set (Cn n)) (g : Cn n → F),
    IsOpen U' ∧ U ∩ closure Ω ⊆ U' ∧ ContDiffOn ℝ k g U' ∧ Set.EqOn g f (U ∩ closure Ω)

/-- [c87:def:W5-smooth] Smoothness (`C^∞`) up to the boundary on `U ∩ Ω̄`: existence of an open
set `U' ⊇ U ∩ closure Ω` and `g ∈ C^∞(U')` agreeing with `f` on `U ∩ closure Ω`. -/
def SmoothUpToBoundary (Ω U : Set (Cn n)) (f : Cn n → F) : Prop :=
  CkUpToBoundary ∞ Ω U f

/-- Global (`U = ℂⁿ`) `C^k` smoothness up to the boundary `C^k(Ω̄; F)`. -/
def CkOnClosure (k : WithTop ℕ∞) (Ω : Set (Cn n)) (f : Cn n → F) : Prop :=
  CkUpToBoundary k Ω Set.univ f

/-- Global (`U = ℂⁿ`) `C^∞` smoothness up to the boundary `C^∞(Ω̄; F)`. -/
def SmoothOnClosure (Ω : Set (Cn n)) (f : Cn n → F) : Prop :=
  SmoothUpToBoundary Ω Set.univ f

theorem ckOnClosure_iff {k : WithTop ℕ∞} {Ω : Set (Cn n)} {f : Cn n → F} :
    CkOnClosure k Ω f ↔
      ∃ (U' : Set (Cn n)) (g : Cn n → F),
        IsOpen U' ∧ closure Ω ⊆ U' ∧ ContDiffOn ℝ k g U' ∧ Set.EqOn g f (closure Ω) := by
  simp [CkOnClosure, CkUpToBoundary]

theorem smoothOnClosure_iff {Ω : Set (Cn n)} {f : Cn n → F} :
    SmoothOnClosure Ω f ↔
      ∃ (U' : Set (Cn n)) (g : Cn n → F),
        IsOpen U' ∧ closure Ω ⊆ U' ∧ ContDiffOn ℝ ∞ g U' ∧ Set.EqOn g f (closure Ω) :=
  ckOnClosure_iff

theorem CkUpToBoundary.of_contDiffOn {k : WithTop ℕ∞} {Ω U U' : Set (Cn n)} {f : Cn n → F}
    (hU' : IsOpen U') (hsub : U ∩ closure Ω ⊆ U') (hf : ContDiffOn ℝ k f U') :
    CkUpToBoundary k Ω U f :=
  ⟨U', f, hU', hsub, hf, fun _ _ => rfl⟩

theorem CkUpToBoundary.of_contDiff {k : WithTop ℕ∞} (Ω U : Set (Cn n)) {f : Cn n → F}
    (hf : ContDiff ℝ k f) : CkUpToBoundary k Ω U f :=
  ⟨Set.univ, f, isOpen_univ, Set.subset_univ _, hf.contDiffOn, fun _ _ => rfl⟩

theorem SmoothUpToBoundary.of_contDiffOn {Ω U U' : Set (Cn n)} {f : Cn n → F}
    (hU' : IsOpen U') (hsub : U ∩ closure Ω ⊆ U') (hf : ContDiffOn ℝ ∞ f U') :
    SmoothUpToBoundary Ω U f :=
  CkUpToBoundary.of_contDiffOn hU' hsub hf

theorem SmoothUpToBoundary.of_contDiff (Ω U : Set (Cn n)) {f : Cn n → F}
    (hf : ContDiff ℝ ∞ f) : SmoothUpToBoundary Ω U f :=
  CkUpToBoundary.of_contDiff Ω U hf

theorem SmoothOnClosure.of_contDiff (Ω : Set (Cn n)) {f : Cn n → F}
    (hf : ContDiff ℝ ∞ f) : SmoothOnClosure Ω f :=
  SmoothUpToBoundary.of_contDiff Ω Set.univ hf

theorem CkUpToBoundary.congr {k : WithTop ℕ∞} {Ω U : Set (Cn n)} {f₁ f₂ : Cn n → F}
    (h : CkUpToBoundary k Ω U f₁) (heq : Set.EqOn f₁ f₂ (U ∩ closure Ω)) :
    CkUpToBoundary k Ω U f₂ := by
  obtain ⟨U', g, hU', hsub, hg, hgf⟩ := h
  exact ⟨U', g, hU', hsub, hg, hgf.trans heq⟩

theorem CkUpToBoundary.mono_set {k : WithTop ℕ∞} {Ω U V : Set (Cn n)} {f : Cn n → F}
    (h : CkUpToBoundary k Ω U f) (hVU : V ⊆ U) : CkUpToBoundary k Ω V f := by
  obtain ⟨U', g, hU', hsub, hg, hgf⟩ := h
  have hsub' : V ∩ closure Ω ⊆ U ∩ closure Ω := fun _ hz => ⟨hVU hz.1, hz.2⟩
  exact ⟨U', g, hU', hsub'.trans hsub, hg, hgf.mono hsub'⟩

theorem CkUpToBoundary.of_le {k l : WithTop ℕ∞} {Ω U : Set (Cn n)} {f : Cn n → F}
    (h : CkUpToBoundary l Ω U f) (hkl : k ≤ l) : CkUpToBoundary k Ω U f := by
  obtain ⟨U', g, hU', hsub, hg, hgf⟩ := h
  exact ⟨U', g, hU', hsub, hg.of_le hkl, hgf⟩

theorem SmoothUpToBoundary.ckUpToBoundary {Ω U : Set (Cn n)} {f : Cn n → F}
    (h : SmoothUpToBoundary Ω U f) (k : ℕ∞) : CkUpToBoundary (k : WithTop ℕ∞) Ω U f :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

theorem SmoothOnClosure.ckOnClosure {Ω : Set (Cn n)} {f : Cn n → F}
    (h : SmoothOnClosure Ω f) (k : ℕ∞) : CkOnClosure (k : WithTop ℕ∞) Ω f :=
  h.ckUpToBoundary k

theorem CkUpToBoundary.continuousOn {k : WithTop ℕ∞} {Ω U : Set (Cn n)} {f : Cn n → F}
    (h : CkUpToBoundary k Ω U f) : ContinuousOn f (U ∩ closure Ω) := by
  obtain ⟨U', g, _, hsub, hg, hgf⟩ := h
  exact (hg.continuousOn.mono hsub).congr hgf.symm

theorem CkOnClosure.continuousOn {k : WithTop ℕ∞} {Ω : Set (Cn n)} {f : Cn n → F}
    (h : CkOnClosure k Ω f) : ContinuousOn f (closure Ω) := by
  simpa using CkUpToBoundary.continuousOn h

@[simp] theorem CkUpToBoundary.zero (k : WithTop ℕ∞) (Ω U : Set (Cn n)) :
    CkUpToBoundary k Ω U (0 : Cn n → F) :=
  CkUpToBoundary.of_contDiff Ω U contDiff_const

@[simp] theorem SmoothOnClosure.zero (Ω : Set (Cn n)) :
    SmoothOnClosure Ω (0 : Cn n → F) :=
  CkUpToBoundary.zero ∞ Ω Set.univ

theorem CkUpToBoundary.add {k : WithTop ℕ∞} {Ω U : Set (Cn n)} {f₁ f₂ : Cn n → F}
    (h₁ : CkUpToBoundary k Ω U f₁) (h₂ : CkUpToBoundary k Ω U f₂) :
    CkUpToBoundary k Ω U (f₁ + f₂) := by
  obtain ⟨U₁, g₁, hU₁, hsub₁, hg₁, heq₁⟩ := h₁
  obtain ⟨U₂, g₂, hU₂, hsub₂, hg₂, heq₂⟩ := h₂
  refine ⟨U₁ ∩ U₂, g₁ + g₂, hU₁.inter hU₂, Set.subset_inter hsub₁ hsub₂,
    (hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right), ?_⟩
  intro z hz
  simp [Pi.add_apply, heq₁ hz, heq₂ hz]

theorem CkUpToBoundary.neg {k : WithTop ℕ∞} {Ω U : Set (Cn n)} {f : Cn n → F}
    (h : CkUpToBoundary k Ω U f) : CkUpToBoundary k Ω U (-f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := h
  refine ⟨U', -g, hU', hsub, hg.neg, fun z hz => ?_⟩
  simp [Pi.neg_apply, heq hz]

theorem CkUpToBoundary.sub {k : WithTop ℕ∞} {Ω U : Set (Cn n)} {f₁ f₂ : Cn n → F}
    (h₁ : CkUpToBoundary k Ω U f₁) (h₂ : CkUpToBoundary k Ω U f₂) :
    CkUpToBoundary k Ω U (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem CkUpToBoundary.const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {k : WithTop ℕ∞} {Ω U : Set (Cn n)}
    (c : 𝕜) {f : Cn n → F} (h : CkUpToBoundary k Ω U f) :
    CkUpToBoundary k Ω U (c • f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := h
  refine ⟨U', c • g, hU', hsub, hg.const_smul c, fun z hz => ?_⟩
  simp [Pi.smul_apply, heq hz]

end Smoothness

/-! ## Supports in `Ω̄` -/

section Support

variable {n : ℕ} {F : Type*} [Zero F]

/-- Support of `f` in `Ω̄`: the closure in `ℂⁿ` (equivalently in the closed set `closure Ω`) of
`{z ∈ closure Ω | f z ≠ 0}`. -/
def supportInClosure (Ω : Set (Cn n)) (f : Cn n → F) : Set (Cn n) :=
  closure {z ∈ closure Ω | f z ≠ 0}

/-- "`f` is supported in `V`" (for `f` on `Ω̄`): `supportInClosure Ω f ⊆ V`. -/
def SupportedInClosure (Ω V : Set (Cn n)) (f : Cn n → F) : Prop :=
  supportInClosure Ω f ⊆ V

theorem supportInClosure_subset_closure (Ω : Set (Cn n)) (f : Cn n → F) :
    supportInClosure Ω f ⊆ closure Ω :=
  closure_minimal (fun _ hz => hz.1) isClosed_closure

theorem isClosed_supportInClosure (Ω : Set (Cn n)) (f : Cn n → F) :
    IsClosed (supportInClosure Ω f) :=
  isClosed_closure

theorem isCompact_supportInClosure {Ω : Set (Cn n)} (hΩ : Bornology.IsBounded Ω) (f : Cn n → F) :
    IsCompact (supportInClosure Ω f) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_closure (supportInClosure_subset_closure Ω f)

theorem supportInClosure_congr {Ω : Set (Cn n)} {f₁ f₂ : Cn n → F}
    (heq : Set.EqOn f₁ f₂ (closure Ω)) :
    supportInClosure Ω f₁ = supportInClosure Ω f₂ := by
  unfold supportInClosure
  congr 1
  ext z
  exact and_congr_right fun hz => not_congr (by rw [heq hz])

@[simp] theorem supportInClosure_zero (Ω : Set (Cn n)) :
    supportInClosure Ω (0 : Cn n → F) = ∅ := by
  simp [supportInClosure]

@[simp] theorem SupportedInClosure.zero (Ω V : Set (Cn n)) :
    SupportedInClosure Ω V (0 : Cn n → F) := by
  simp [SupportedInClosure]

theorem SupportedInClosure.mono {Ω V₁ V₂ : Set (Cn n)} {f : Cn n → F}
    (h : SupportedInClosure Ω V₁ f) (hV : V₁ ⊆ V₂) : SupportedInClosure Ω V₂ f :=
  h.trans hV

theorem SupportedInClosure.subset_inter_closure {Ω V : Set (Cn n)} {f : Cn n → F}
    (h : SupportedInClosure Ω V f) : supportInClosure Ω f ⊆ V ∩ closure Ω :=
  Set.subset_inter h (supportInClosure_subset_closure Ω f)

theorem eq_zero_of_notMem_supportInClosure {Ω : Set (Cn n)} {f : Cn n → F} {z : Cn n}
    (hz : z ∈ closure Ω) (hnot : z ∉ supportInClosure Ω f) : f z = 0 := by
  by_contra hne
  exact hnot (subset_closure ⟨hz, hne⟩)

theorem SupportedInClosure.eq_zero_outside {Ω V : Set (Cn n)} {f : Cn n → F}
    (h : SupportedInClosure Ω V f) {z : Cn n} (hz : z ∈ closure Ω) (hzV : z ∉ V) :
    f z = 0 :=
  eq_zero_of_notMem_supportInClosure hz fun hm => hzV (h hm)

/-- On `Ω \ supportInClosure Ω f`, `f` vanishes on an open neighbourhood when `IsOpen Ω`. -/
theorem eventually_eq_zero_of_notMem_supportInClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {f : Cn n → F} {z : Cn n} (hz : z ∈ Ω) (hnot : z ∉ supportInClosure Ω f) :
    f =ᶠ[nhds z] 0 := by
  have hopen : IsOpen (Ω \ supportInClosure Ω f) := hΩ.sdiff (isClosed_supportInClosure Ω f)
  filter_upwards [hopen.mem_nhds ⟨hz, hnot⟩] with w hw
  exact eq_zero_of_notMem_supportInClosure (subset_closure hw.1) hw.2

theorem supportInClosure_add_subset {G : Type*} [AddGroup G] (Ω : Set (Cn n)) (f₁ f₂ : Cn n → G) :
    supportInClosure Ω (f₁ + f₂) ⊆ supportInClosure Ω f₁ ∪ supportInClosure Ω f₂ := by
  refine closure_minimal (fun z hz => ?_)
    ((isClosed_supportInClosure Ω f₁).union (isClosed_supportInClosure Ω f₂))
  by_cases h1 : f₁ z = 0
  · refine Or.inr (subset_closure ⟨hz.1, ?_⟩)
    intro h2
    apply hz.2
    simp [Pi.add_apply, h1, h2]
  · exact Or.inl (subset_closure ⟨hz.1, h1⟩)

theorem SupportedInClosure.add {G : Type*} [AddGroup G] {Ω V : Set (Cn n)} {f₁ f₂ : Cn n → G}
    (h₁ : SupportedInClosure Ω V f₁) (h₂ : SupportedInClosure Ω V f₂) :
    SupportedInClosure Ω V (f₁ + f₂) :=
  (supportInClosure_add_subset Ω f₁ f₂).trans (Set.union_subset h₁ h₂)

theorem SupportedInClosure.smul {𝕜 G : Type*} [Semiring 𝕜] [AddCommMonoid G] [Module 𝕜 G]
    {Ω V : Set (Cn n)} (c : 𝕜) {f : Cn n → G} (h : SupportedInClosure Ω V f) :
    SupportedInClosure Ω V (c • f) := by
  refine (closure_mono ?_).trans h
  intro z hz
  exact ⟨hz.1, fun hf0 => hz.2 (by simp [Pi.smul_apply, hf0])⟩

end Support

/-! ## Boundary-aware derivatives on `Ω̄` and extension independence -/

section BoundaryDerivatives

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two `C^1` extensions on open sets `U₁, U₂` that agree on `U₁ ∩ U₂ ∩ closure Ω` have the
exact same Fréchet derivative at every point of `U₁ ∩ U₂ ∩ closure Ω` whenever `IsOpen Ω`. -/
theorem fderiv_ext_unique_on_closure {Ω U₁ U₂ : Set (Cn n)} (hΩ : IsOpen Ω)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {g₁ g₂ : Cn n → F}
    (hg₁ : ContDiffOn ℝ 1 g₁ U₁) (hg₂ : ContDiffOn ℝ 1 g₂ U₂)
    (heq : Set.EqOn g₁ g₂ ((U₁ ∩ U₂) ∩ closure Ω))
    {z : Cn n} (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) (hzcl : z ∈ closure Ω) :
    fderiv ℝ g₁ z = fderiv ℝ g₂ z := by
  let O := (U₁ ∩ U₂) ∩ Ω
  have hO : IsOpen O := (hU₁.inter hU₂).inter hΩ
  have hO_eq : ∀ w ∈ O, fderiv ℝ g₁ w = fderiv ℝ g₂ w := by
    intro w hw
    have hfg : g₁ =ᶠ[nhds w] g₂ := by
      filter_upwards [hO.mem_nhds hw] with y hy
      exact heq ⟨hy.1, subset_closure hy.2⟩
    exact hfg.fderiv_eq
  have hzO : z ∈ closure O := by
    rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨w, hwW, hwΩ⟩ := mem_closure_iff.mp hzcl
      (W ∩ (U₁ ∩ U₂)) (hW.inter (hU₁.inter hU₂)) ⟨hzW, hz₁, hz₂⟩
    exact ⟨w, hwW.1, hwW.2, hwΩ⟩
  have : Filter.NeBot (nhdsWithin z O) := mem_closure_iff_nhdsWithin_neBot.mp hzO
  have hc₁ : ContinuousAt (fun y => fderiv ℝ g₁ y) z :=
    (hg₁.continuousOn_fderiv_of_isOpen hU₁ le_rfl).continuousAt (hU₁.mem_nhds hz₁)
  have hc₂ : ContinuousAt (fun y => fderiv ℝ g₂ y) z :=
    (hg₂.continuousOn_fderiv_of_isOpen hU₂ le_rfl).continuousAt (hU₂.mem_nhds hz₂)
  have ht₁ : Filter.Tendsto (fun y => fderiv ℝ g₁ y) (nhdsWithin z O) (nhds (fderiv ℝ g₁ z)) :=
    hc₁.tendsto.mono_left inf_le_left
  have ht₂ : Filter.Tendsto (fun y => fderiv ℝ g₁ y) (nhdsWithin z O) (nhds (fderiv ℝ g₂ z)) :=
    (hc₂.tendsto.mono_left inf_le_left).congr'
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, self_mem_nhdsWithin, fun y hy => (hO_eq y hy).symm⟩)
  exact tendsto_nhds_unique ht₁ ht₂

/-- Existence of a local `C^1` extension of `f|_{closure Ω}` near `z ∈ closure Ω`. -/
def HasC1ExtAt (Ω : Set (Cn n)) (f : Cn n → F) (z : Cn n) : Prop :=
  z ∈ closure Ω ∧
    ∃ (U' : Set (Cn n)) (g : Cn n → F),
      IsOpen U' ∧ z ∈ U' ∧ ContDiffOn ℝ 1 g U' ∧ Set.EqOn g f (U' ∩ closure Ω)

/-- Fréchet derivative of `f` on `Ω̄` evaluated via any local `C^1` extension at `z ∈ closure Ω`
(falling back to `fderiv ℝ f z` otherwise). -/
noncomputable def fderivClosure (Ω : Set (Cn n)) (f : Cn n → F) (z : Cn n) : Cn n →L[ℝ] F :=
  open Classical in
  if h : HasC1ExtAt Ω f z then
    fderiv ℝ h.2.choose_spec.choose z
  else
    fderiv ℝ f z

theorem fderivClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f g : Cn n → F} (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    fderivClosure Ω f z = fderiv ℝ g z := by
  classical
  have h : HasC1ExtAt Ω f z := ⟨hzcl, U', g, hU', hzU', hg, heq⟩
  simp only [fderivClosure, h, ↓reduceDIte]
  let U₀ := h.2.choose
  let g₀ := h.2.choose_spec.choose
  obtain ⟨hU₀, hzU₀, hg₀, heq₀⟩ := h.2.choose_spec.choose_spec
  refine fderiv_ext_unique_on_closure hΩ hU₀ hU' hg₀ hg ?_ hzU₀ hzU' hzcl
  intro w hw
  exact (heq₀ ⟨hw.1.1, hw.2⟩).trans (heq ⟨hw.1.2, hw.2⟩).symm

/-- At every interior point `z ∈ Ω` (`IsOpen Ω`), `fderivClosure Ω f z = fderiv ℝ f z`
unconditionally for all `f`. -/
theorem fderivClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (f : Cn n → F)
    {z : Cn n} (hz : z ∈ Ω) :
    fderivClosure Ω f z = fderiv ℝ f z := by
  classical
  by_cases h : HasC1ExtAt Ω f z
  · simp only [fderivClosure, h, ↓reduceDIte]
    obtain ⟨hU₀, hzU₀, _, heq₀⟩ := h.2.choose_spec.choose_spec
    have hfg : h.2.choose_spec.choose =ᶠ[nhds z] f := by
      filter_upwards [(hU₀.inter hΩ).mem_nhds ⟨hzU₀, hz⟩] with w hw
      exact heq₀ ⟨hw.1, subset_closure hw.2⟩
    exact hfg.fderiv_eq
  · simp [fderivClosure, h]

/-- Whenever `f` itself is `C^1` on an open set `U'` (`IsOpen Ω`), `fderivClosure Ω f z = fderiv ℝ f z`
for every `z ∈ U'` (both inside `closure Ω` and outside `closure Ω`). -/
theorem fderivClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f : Cn n → F} (hf : ContDiffOn ℝ 1 f U') {z : Cn n} (hz : z ∈ U') :
    fderivClosure Ω f z = fderiv ℝ f z := by
  classical
  by_cases hzcl : z ∈ closure Ω
  · exact fderivClosure_eq_of_ext hΩ hU' hf (fun _ _ => rfl) hz hzcl
  · have hnot : ¬ HasC1ExtAt Ω f z := fun h => hzcl h.1
    simp [fderivClosure, hnot]

end BoundaryDerivatives

section BoundaryWirtinger

variable {n : ℕ}

/-- Holomorphic Wirtinger derivative `∂_j` on `Ω̄`, agreeing with any `C^1` extension across `bΩ`. -/
noncomputable def dzClosure (Ω : Set (Cn n)) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderivClosure Ω f z (Cn.e j) - Complex.I * fderivClosure Ω f z (Complex.I • Cn.e j))

/-- Antiholomorphic Wirtinger derivative `∂̄_j` on `Ω̄`, agreeing with any `C^1` extension across `bΩ`. -/
noncomputable def dzbarClosure (Ω : Set (Cn n)) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderivClosure Ω f z (Cn.e j) + Complex.I * fderivClosure Ω f z (Complex.I • Cn.e j))

theorem dzClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    (j : Fin n) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    dzClosure Ω j f z = dz j g z := by
  simp only [dzClosure, dz, dzDir, fderivClosure_eq_of_ext hΩ hU' hg heq hzU' hzcl]

theorem dzbarClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    (j : Fin n) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    dzbarClosure Ω j f z = dzbar j g z := by
  simp only [dzbarClosure, dzbar, dzbarDir, fderivClosure_eq_of_ext hΩ hU' hg heq hzU' hzcl]

theorem dzClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (f : Cn n → ℂ)
    {z : Cn n} (hz : z ∈ Ω) : dzClosure Ω j f z = dz j f z := by
  simp only [dzClosure, dz, dzDir, fderivClosure_eq_of_mem_open hΩ f hz]

theorem dzbarClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (f : Cn n → ℂ)
    {z : Cn n} (hz : z ∈ Ω) : dzbarClosure Ω j f z = dzbar j f z := by
  simp only [dzbarClosure, dzbar, dzbarDir, fderivClosure_eq_of_mem_open hΩ f hz]

theorem dzClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U') (j : Fin n) {z : Cn n} (hz : z ∈ U') :
    dzClosure Ω j f z = dz j f z := by
  simp only [dzClosure, dz, dzDir, fderivClosure_eq_of_contDiffOn hΩ hU' hf hz]

theorem dzbarClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U') (j : Fin n) {z : Cn n} (hz : z ∈ U') :
    dzbarClosure Ω j f z = dzbar j f z := by
  simp only [dzbarClosure, dzbar, dzbarDir, fderivClosure_eq_of_contDiffOn hΩ hU' hf hz]

theorem dzClosure_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (z : Cn n) :
    dzClosure Ω j 0 z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0, dzClosure_eq_of_contDiffOn hΩ isOpen_univ contDiffOn_const j (Set.mem_univ z)]
  simp [dz, dzDir]

theorem dzbarClosure_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (z : Cn n) :
    dzbarClosure Ω j 0 z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0, dzbarClosure_eq_of_contDiffOn hΩ isOpen_univ contDiffOn_const j (Set.mem_univ z)]
  simp [dzbar, dzbarDir]

end BoundaryWirtinger

end Catlin.C87
