import Catlin.C87.W6a.AdmissiblePlane

/-!
# Catlin.C87.W6a.SliceContact

Slice contact `τ(f, V ∩ S)`, generic values on `Gr(m, n)`, and generic variety contact `τ(f, V)`
(blueprint definition `c87:def:W6-slice-contact`; Catlin 1987 (1.3), (3.8), (3.9)).

* `branchContactRatio f γ := (ord (f ∘ γ) : ℝ≥0∞) / (ord γ : ℝ≥0∞)`.
* `componentContact f C := ⨆ (γ) (_ : IsBranchParam C γ), branchContactRatio f γ` (total without
  prior choice of parametrization; collapses to `branchContactRatio f γ₀` for any parametrization
  `γ₀` once reparametrization invariance `c87:aux:W6-reparam` is applied).
* `Catlin.C87.W6.sliceContact f V S`: `⨆ C ∈ irredComponents(V ∩ S), componentContact f C` when
  `admissiblePlane V S` holds, and `⊤` otherwise.
* `HasGenericValueOn D Φ c`, `HasGenericValue Φ c`, `genericValOn D Φ`, `genericVal Φ`, and
  `varietyContact q f V` (`τ(f, V) := gen.val._{S ∈ Gr(n-q+1,n)} τ(f, V ∩ S)`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- Contact ratio `v(f ∘ γ) / v(γ) ∈ [0, ∞]` (`ℝ≥0∞`) along a curve `γ : ℂ → ℂⁿ`. -/
noncomputable def branchContactRatio {n : ℕ} (f : Cn n → ℂ) (γ : ℂ → Cn n) : ℝ≥0∞ :=
  ((ord (f ∘ γ) : ℕ∞) : ℝ≥0∞) / ((ord γ : ℕ∞) : ℝ≥0∞)

/-- Order of contact `τ(f, C) ∈ [0, ∞]` along an irreducible `1`-dimensional germ `C` at `0 ∈ ℂⁿ`,
defined choice-freely as the supremum over branch parametrizations `IsBranchParam C γ`. -/
noncomputable def componentContact {n : ℕ} (f : Cn n → ℂ) (C : SetGerm0 n) : ℝ≥0∞ :=
  ⨆ (γ : ℂ → Cn n) (_ : IsBranchParam C γ), branchContactRatio f γ

/-- [c87:def:W6-slice-contact] Slice order of contact
`τ(f, V ∩ S) := max_j v(f ∘ γ_j) / v(γ_j) ∈ [0, ∞]` (`ℝ≥0∞`) for `f : ℂⁿ → ℂ`, an analytic germ
`V` at `0` of dimension `q`, and an admissible `(n - q + 1)`-plane `S` (`⊤` if `S` is not
admissible for `V`). -/
noncomputable def sliceContact {n q : ℕ} (f : Cn n → ℂ) (V : SetGerm0 n)
    (S : Gr (n + 1 - q) n) : ℝ≥0∞ :=
  open Classical in
  if admissiblePlane V S then
    ⨆ C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents, componentContact f C
  else ⊤

/-- `Φ : Gr(m, n) → α`, viewed on domain `D ⊆ Gr(m, n)`, has generic value `c` (`c = gen.val._S Φ(S)`)
if `{S ∈ D : Φ S = c}` contains a dense open subset of `Gr(m, n)` (`c87:def:W6-slice-contact`). -/
def HasGenericValueOn {m n : ℕ} {α : Type*} (D : Set (Gr m n)) (Φ : Gr m n → α) (c : α) : Prop :=
  ∃ U : Set (Gr m n), IsOpen U ∧ Dense U ∧ U ⊆ D ∧ ∀ S ∈ U, Φ S = c

/-- `Φ : Gr(m, n) → α` has generic value `c` if `{S : Φ S = c}` contains a dense open subset. -/
def HasGenericValue {m n : ℕ} {α : Type*} (Φ : Gr m n → α) (c : α) : Prop :=
  HasGenericValueOn Set.univ Φ c

/-- Total generic-value operator `gen.val._{S ∈ D} Φ(S) ∈ ℝ≥0∞`: returns the unique generic value
when one exists, and `⊤` otherwise. -/
noncomputable def genericValOn {m n : ℕ} (D : Set (Gr m n)) (Φ : Gr m n → ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if h : ∃ c : ℝ≥0∞, HasGenericValueOn D Φ c then Classical.choose h else ⊤

/-- Total generic-value operator `gen.val._S Φ(S) ∈ ℝ≥0∞` on `Gr(m, n)`. -/
noncomputable def genericVal {m n : ℕ} (Φ : Gr m n → ℝ≥0∞) : ℝ≥0∞ :=
  genericValOn Set.univ Φ

/-- Generic order of contact `τ(f, V) := gen.val._{S ∈ Gr(n-q+1, n)} τ(f, V ∩ S) ∈ [0, ∞]`
(`c87:def:W6-slice-contact`). -/
noncomputable def varietyContact {n : ℕ} (q : ℕ) (f : Cn n → ℂ) (V : SetGerm0 n) : ℝ≥0∞ :=
  genericValOn {S : Gr (n + 1 - q) n | admissiblePlane V S} (sliceContact f V)

section API

theorem sliceContact_of_admissible {n q : ℕ} (f : Cn n → ℂ) {V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} (hS : admissiblePlane V S) :
    sliceContact f V S =
      ⨆ C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents, componentContact f C := by
  simp [sliceContact, hS]

theorem sliceContact_of_not_admissible {n q : ℕ} (f : Cn n → ℂ) {V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} (hS : ¬ admissiblePlane V S) :
    sliceContact f V S = ⊤ := by
  simp [sliceContact, hS]

/-- When all branch parametrizations of `C` give the same ratio (`c87:aux:W6-reparam`),
`componentContact f C` equals `branchContactRatio f γ₀` for any single parametrization `γ₀`. -/
theorem componentContact_eq_of_const {n : ℕ} {f : Cn n → ℂ} {C : SetGerm0 n} {γ₀ : ℂ → Cn n}
    (hγ₀ : IsBranchParam C γ₀)
    (hconst : ∀ γ : ℂ → Cn n, IsBranchParam C γ →
      branchContactRatio f γ = branchContactRatio f γ₀) :
    componentContact f C = branchContactRatio f γ₀ := by
  apply le_antisymm
  · exact iSup₂_le fun γ hγ => (hconst γ hγ).le
  · exact le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) => branchContactRatio f γ)
      γ₀ hγ₀

/-- When `(V ∩ S, 0)` equals the germ of a `1`-dimensional complex line `L ∈ Gr(1, n)`,
`sliceContact f V S` equals `componentContact f (ofSet L)`. -/
theorem sliceContact_of_inter_eq_line {n q : ℕ} (f : Cn n → ℂ) {V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} (L : Gr 1 n)
    (hVS : V ⊓ SetGerm.ofSet (S : Set (Cn n)) = SetGerm.ofSet (L : Set (Cn n))) :
    sliceContact f V S = componentContact f (SetGerm.ofSet (L : Set (Cn n))) := by
  have hadm : admissiblePlane V S := admissiblePlane_of_inter_eq_line L hVS
  have hcomp : (SetGerm.ofSet (L : Set (Cn n)) : SetGerm0 n).irredComponents =
      {SetGerm.ofSet (L : Set (Cn n))} :=
    SetGerm.irredComponents_of_irreducible (SetGerm.isIrreducibleAnalyticGerm_submodule L.subspace)
  rw [sliceContact_of_admissible f hadm, hVS, hcomp, iSup_singleton]

/-! ### Germ congruence in `f` at `0 ∈ ℂⁿ` -/

theorem branchContactRatio_congr_of_eventuallyEq {n : ℕ} {f₁ f₂ : Cn n → ℂ}
    (hf : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂) {C : SetGerm0 n} {γ : ℂ → Cn n}
    (hγ : IsBranchParam C γ) :
    branchContactRatio f₁ γ = branchContactRatio f₂ γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
  have hcont : ContinuousAt γ 0 :=
    hdiff.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))
  have ht : Filter.Tendsto γ (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := h0 ▸ hcont.tendsto
  have hcomp : f₁ ∘ γ =ᶠ[𝓝 (0 : ℂ)] f₂ ∘ γ := ht.eventually hf
  simp only [branchContactRatio, ord_congr_complex hcomp]

theorem componentContact_congr_of_eventuallyEq {n : ℕ} {f₁ f₂ : Cn n → ℂ}
    (hf : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂) (C : SetGerm0 n) :
    componentContact f₁ C = componentContact f₂ C :=
  iSup_congr fun _ => iSup_congr fun hγ => branchContactRatio_congr_of_eventuallyEq hf hγ

theorem sliceContact_congr_of_eventuallyEq {n q : ℕ} {f₁ f₂ : Cn n → ℂ}
    (hf : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂) (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    sliceContact f₁ V S = sliceContact f₂ V S := by
  classical
  by_cases hS : admissiblePlane V S
  · simp only [sliceContact, hS, ↓reduceIte]
    exact iSup_congr fun C => iSup_congr fun _ => componentContact_congr_of_eventuallyEq hf C
  · simp [sliceContact, hS]

theorem varietyContact_congr_of_eventuallyEq {n : ℕ} (q : ℕ) {f₁ f₂ : Cn n → ℂ}
    (hf : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂) (V : SetGerm0 n) :
    varietyContact q f₁ V = varietyContact q f₂ V := by
  have hfn : sliceContact (q := q) f₁ V = sliceContact (q := q) f₂ V := by
    funext S
    exact sliceContact_congr_of_eventuallyEq hf V S
  simp [varietyContact, hfn]

/-! ### Uniqueness and evaluation of generic values -/

/-- A generic value on `Gr(m, n)` (`m ≤ n`) is unique because two dense open sets intersect. -/
theorem HasGenericValueOn.unique {m n : ℕ} {α : Type*} (hm : m ≤ n)
    {D₁ D₂ : Set (Gr m n)} {Φ : Gr m n → α} {c₁ c₂ : α}
    (h₁ : HasGenericValueOn D₁ Φ c₁) (h₂ : HasGenericValueOn D₂ Φ c₂) :
    c₁ = c₂ := by
  have : Nonempty (Gr m n) := Gr.nonempty_of_le hm
  obtain ⟨U₁, hU₁o, hU₁d, _, hΦ₁⟩ := h₁
  obtain ⟨U₂, hU₂o, hU₂d, _, hΦ₂⟩ := h₂
  obtain ⟨S, hS₂, hS₁⟩ := hU₁d.inter_open_nonempty U₂ hU₂o hU₂d.nonempty
  exact (hΦ₁ S hS₁).symm.trans (hΦ₂ S hS₂)

theorem genericValOn_eq_of_hasGenericValueOn {m n : ℕ} (hm : m ≤ n)
    {D : Set (Gr m n)} {Φ : Gr m n → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : HasGenericValueOn D Φ c) :
    genericValOn D Φ = c := by
  classical
  have hex : ∃ c' : ℝ≥0∞, HasGenericValueOn D Φ c' := ⟨c, hc⟩
  simp only [genericValOn, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hm hc

theorem genericVal_eq_of_hasGenericValue {m n : ℕ} (hm : m ≤ n)
    {Φ : Gr m n → ℝ≥0∞} {c : ℝ≥0∞} (hc : HasGenericValue Φ c) :
    genericVal Φ = c :=
  genericValOn_eq_of_hasGenericValueOn hm hc

theorem varietyContact_eq_of_hasGenericValueOn {n q : ℕ} (hq : 1 ≤ q)
    {f : Cn n → ℂ} {V : SetGerm0 n} {c : ℝ≥0∞}
    (hc : HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S} (sliceContact f V) c) :
    varietyContact q f V = c :=
  genericValOn_eq_of_hasGenericValueOn (by omega) hc

end API

end Catlin.C87.W6
