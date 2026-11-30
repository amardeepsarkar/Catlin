import Catlin.C83.W9a.Setting
import Catlin.C87.W6b.NormalizedFamily

/-!
# Catlin.C83.W9a.NormalizedFamily

Normalized families of `q`-dimensional complex manifolds `{g_σ : B^q_σ(0) → ℂ^n}_{σ ∈ S_idx}`
approaching `z₀` with order of contact `≥ η > 0` with `{r = 0}` inside `V_r` (Definition 19.8,
blueprint `c83:def:normalized-family`; Catlin 1987, (3.11)–(3.12)).

## Main declarations

* `Catlin.C83.W9.NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η` (`[c83:def:normalized-family]`):
  bundles `1 ≤ q ≤ n`, `η, C₀, c₀, C₁ > 0`, `S_idx ⊆ (0, 1]`, `0 ∈ closure S_idx`, holomorphy on
  `B^q_σ(0)`, and conditions `(F1)`–`(F4)`. Parameterized directly by `(z₀, Vr, r)` so both `W6b`
  (`c87:aux:W6-family-F1F4`, where no metric `g` is present) and `W9` (`Setting.NormalizedFamily`)
  consume the exact same declaration without duplication.
* `ExistsNormalizedFamily z₀ Vr r q η` and `Setting.ExistsNormalizedFamily`: existential-constants
  companions for `c87:aux:W6-family-F1F4`, `c83:thm:3` (3), and `c83:aux:W9-Dq`.
* Exact two-way bridges with locked `Catlin.C87.normalizedFamily` (`W6b`):
  `NormalizedFamily.toC87`, `NormalizedFamily.orderOfContactGe`, `NormalizedFamily.exists_ofC87`,
  and `ExistsNormalizedFamily.ofC87` (proving Steps 2–3 of `c87:aux:W6-family-F1F4` with zero
  `sorry`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Primary node `NormalizedFamily` (`c83:def:normalized-family`) -/

/-- [c83:def:normalized-family] A family `{g_σ : B^q_σ(0) → ℂ^n}_{σ ∈ S_idx}` is a *normalized
family of `q`-dimensional manifolds approaching `z₀` with order of contact `≥ η`* (and constants
`(C₀, c₀, C₁, η)`) if `1 ≤ q ≤ n`, `η, C₀, c₀, C₁ > 0`, `S_idx ⊆ (0, 1]` with `0 ∈ closure S_idx`,
each `g_σ` is holomorphic on `B^q_σ(0)`, and `(F1)`–`(F4)` hold (Definition 19.8; Catlin 1987,
(3.11)–(3.12)). -/
structure NormalizedFamily {n : ℕ} (z₀ : Cn n) (Vr : Set (Cn n)) (r : Cn n → ℝ) (q : ℕ)
    (S_idx : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ C₁ η : ℝ) : Prop where
  /-- Positive manifold dimension `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Ambient dimension bound `q ≤ n`. -/
  hq_le : q ≤ n
  /-- Positive contact exponent `η > 0`. -/
  η_pos : 0 < η
  /-- Positive derivative operator-norm bound `C₀ > 0`. -/
  C₀_pos : 0 < C₀
  /-- Positive Jacobian minor lower bound `c₀ > 0`. -/
  c₀_pos : 0 < c₀
  /-- Positive contact constant `C₁ > 0`. -/
  C₁_pos : 0 < C₁
  /-- Scale set `S_idx ⊆ (0, 1]`. -/
  index_subset : S_idx ⊆ Set.Ioc 0 1
  /-- `0` belongs to `closure S_idx` in `ℝ`. -/
  zero_mem_closure : (0 : ℝ) ∈ closure S_idx
  /-- Each `g_σ` (`σ ∈ S_idx`) is holomorphic on `B^q_σ(0) ⊆ ℂ^q`. -/
  holo : ∀ σ ∈ S_idx, DifferentiableOn ℂ (g σ) (Metric.ball 0 σ)
  /-- `(F1)`: `‖dg_σ(x)‖ ≤ C₀` for all `x ∈ B^q_σ(0)` and `σ ∈ S_idx` (operator norm `ℂ^q → ℂ^n`). -/
  fderiv_le : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ (g σ) x‖ ≤ C₀
  /-- `(F2)`: for each `σ ∈ S_idx`, some `q × q` minor of `dg_σ(0)` has modulus `≥ c₀`. -/
  exists_minor : ∀ σ ∈ S_idx, ∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖C87.holJacMinor (g σ) 0 i‖
  /-- `(F3)`: `g_σ(0) → z₀` as `S_idx ∋ σ → 0`. -/
  approaches : C87.familyApproaches S_idx g z₀
  /-- `(F4)`: there is `σ₀ > 0` such that for `σ ∈ S_idx` with `σ ≤ σ₀`,
  `g_σ(B^q_σ(0)) ⊆ Vr` and `|r(g_σ(x))| ≤ C₁ σ^η` for all `x ∈ B^q_σ(0)`. -/
  contact : ∃ σ₀ : ℝ, 0 < σ₀ ∧
    ∀ σ ∈ S_idx, σ ≤ σ₀ →
      C87.manifoldImage g σ ⊆ Vr ∧
        ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η

/-- Existential-family wrapper: there exists a normalized family of `q`-dimensional manifolds
approaching `z₀` with order of contact `≥ η` in `Vr` (`c87:aux:W6-family-F1F4`, `c83:aux:W9-Dq`). -/
def ExistsNormalizedFamily {n : ℕ} (z₀ : Cn n) (Vr : Set (Cn n)) (r : Cn n → ℝ) (q : ℕ)
    (η : ℝ) : Prop :=
  ∃ (S_idx : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ C₁ : ℝ),
    NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η

/-- Reducible dot-projection for `NormalizedFamily` on `S : Setting n` (`c83:aux:W9-pullback` (5),
`c83:aux:W9-tangency`, `c83:thm:3`). -/
abbrev Setting.NormalizedFamily {n : ℕ} (S : Setting n) :=
  W9.NormalizedFamily S.z₀ S.Vr S.r

/-- Reducible dot-projection for `ExistsNormalizedFamily` on `S : Setting n`. -/
abbrev Setting.ExistsNormalizedFamily {n : ℕ} (S : Setting n) (q : ℕ) (η : ℝ) : Prop :=
  W9.ExistsNormalizedFamily S.z₀ S.Vr S.r q η

/-! ## 2. API and two-way bridge with `Catlin.C87.normalizedFamily` (`W6b`) -/

namespace NormalizedFamily

variable {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
  {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}

theorem one_le_n (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) : 1 ≤ n :=
  h.hq_pos.trans h.hq_le

theorem σ_pos (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) {σ : ℝ} (hσ : σ ∈ S_idx) :
    0 < σ :=
  (h.index_subset hσ).1

theorem σ_le_one (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) {σ : ℝ} (hσ : σ ∈ S_idx) :
    σ ≤ 1 :=
  (h.index_subset hσ).2

/-- Chosen threshold `σ₀ > 0` witnessing `(F4)` (`c83:aux:W9-tangency`, `c83:aux:W9-small`). -/
noncomputable def σ₀ (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) : ℝ :=
  h.contact.choose

theorem σ₀_pos (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) : 0 < h.σ₀ :=
  h.contact.choose_spec.1

theorem manifoldImage_subset_Vr (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η)
    {σ : ℝ} (hσ : σ ∈ S_idx) (hle : σ ≤ h.σ₀) :
    C87.manifoldImage g σ ⊆ Vr :=
  (h.contact.choose_spec.2 σ hσ hle).1

theorem abs_r_le (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η)
    {σ : ℝ} (hσ : σ ∈ S_idx) (hle : σ ≤ h.σ₀) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    |r (g σ x)| ≤ C₁ * σ ^ η :=
  (h.contact.choose_spec.2 σ hσ hle).2 x hx

theorem existsNormalizedFamily (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) :
    ExistsNormalizedFamily z₀ Vr r q η :=
  ⟨S_idx, g, C₀, c₀, C₁, h⟩

/-- Every `W9.NormalizedFamily` is a `C87.normalizedFamily` (`W6b`, `c87:def:3.11`). -/
theorem toC87 (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) :
    C87.normalizedFamily S_idx g C₀ c₀ where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  index_subset := fun _ hσ => (h.index_subset hσ).1
  zero_mem_closure := h.zero_mem_closure
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  holo := h.holo
  fderiv_le := h.fderiv_le
  exists_minor := h.exists_minor

/-- Every `W9.NormalizedFamily` satisfies `C87.familyOrderOfContactGe S_idx g Vr r η`. -/
theorem orderOfContactGe (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η) :
    C87.familyOrderOfContactGe S_idx g Vr r η :=
  (C87.familyOrderOfContactGe_iff_le S_idx g Vr r η).mpr
    ⟨C₁, h.C₁_pos, h.σ₀, h.σ₀_pos, h.contact.choose_spec.2⟩

/-- Passing to a sub-index set `S' ⊆ S_idx` with `0 ∈ closure S'` (`c83:aux:W9-minor-selection`). -/
theorem mono_index (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η)
    {S' : Set ℝ} (hsub : S' ⊆ S_idx) (hcl : (0 : ℝ) ∈ closure S') :
    NormalizedFamily z₀ Vr r q S' g C₀ c₀ C₁ η where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  η_pos := h.η_pos
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  C₁_pos := h.C₁_pos
  index_subset := hsub.trans h.index_subset
  zero_mem_closure := hcl
  holo := fun σ hσ => h.holo σ (hsub hσ)
  fderiv_le := fun σ hσ => h.fderiv_le σ (hsub hσ)
  exists_minor := fun σ hσ => h.exists_minor σ (hsub hσ)
  approaches := h.approaches.mono hsub
  contact :=
    let ⟨σ₀, hσ₀, hc⟩ := h.contact
    ⟨σ₀, hσ₀, fun σ hσ hle => hc σ (hsub hσ) hle⟩

/-- Relaxing constants `C₀ ≤ C₀'`, `0 < c₀' ≤ c₀`, `C₁ ≤ C₁'`. -/
theorem mono_consts (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η)
    {C₀' c₀' C₁' : ℝ} (hC₀ : C₀ ≤ C₀') (hc₀_pos : 0 < c₀') (hc₀ : c₀' ≤ c₀)
    (hC₁ : C₁ ≤ C₁') :
    NormalizedFamily z₀ Vr r q S_idx g C₀' c₀' C₁' η where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  η_pos := h.η_pos
  C₀_pos := h.C₀_pos.trans_le hC₀
  c₀_pos := hc₀_pos
  C₁_pos := h.C₁_pos.trans_le hC₁
  index_subset := h.index_subset
  zero_mem_closure := h.zero_mem_closure
  holo := h.holo
  fderiv_le := fun σ hσ x hx => (h.fderiv_le σ hσ x hx).trans hC₀
  exists_minor := fun σ hσ => by
    obtain ⟨i, hi, hle⟩ := h.exists_minor σ hσ
    exact ⟨i, hi, hc₀.trans hle⟩
  approaches := h.approaches
  contact := by
    obtain ⟨σ₀, hσ₀, hc⟩ := h.contact
    refine ⟨σ₀, hσ₀, fun σ hσ hle => ⟨(hc σ hσ hle).1, fun x hx => ?_⟩⟩
    exact ((hc σ hσ hle).2 x hx).trans
      (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg (h.σ_pos hσ).le η))

/-- Lowering the contact exponent `0 < η' ≤ η` (since `σ ≤ 1` on `S_idx`, `σ^η ≤ σ^{η'}`). -/
theorem mono_eta (h : NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η)
    {η' : ℝ} (hη'_pos : 0 < η') (hη' : η' ≤ η) :
    NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η' where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  η_pos := hη'_pos
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  C₁_pos := h.C₁_pos
  index_subset := h.index_subset
  zero_mem_closure := h.zero_mem_closure
  holo := h.holo
  fderiv_le := h.fderiv_le
  exists_minor := h.exists_minor
  approaches := h.approaches
  contact := by
    obtain ⟨σ₀, hσ₀, hc⟩ := h.contact
    refine ⟨σ₀, hσ₀, fun σ hσ hle => ⟨(hc σ hσ hle).1, fun x hx => ?_⟩⟩
    exact ((hc σ hσ hle).2 x hx).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (h.σ_pos hσ) (h.σ_le_one hσ) hη') h.C₁_pos.le)

/-- Bridge from `C87.normalizedFamily` (`W6b`) to `W9.NormalizedFamily` (`c87:aux:W6-family-F1F4`
Steps 2–3): restricts `S_idx` to `S' ⊆ S_idx ∩ (0, 1]` with `0 ∈ closure S'`. -/
theorem exists_ofC87 (hfam : C87.normalizedFamily S_idx g C₀ c₀)
    (ha : C87.familyApproaches S_idx g z₀)
    (hc : C87.familyOrderOfContactGe S_idx g Vr r η) (hη : 0 < η) :
    ∃ (S' : Set ℝ) (C₁ : ℝ), S' ⊆ S_idx ∧ NormalizedFamily z₀ Vr r q S' g C₀ c₀ C₁ η := by
  obtain ⟨S', C₁, σ₀, hsub, hIoc, hcl, hC₁, hσ₀, hfam', ha', hcont⟩ :=
    hfam.exists_subfamily_Ioc_one ha hc
  exact ⟨S', C₁, hsub,
    { hq_pos := hfam'.hq_pos
      hq_le := hfam'.hq_le
      η_pos := hη
      C₀_pos := hfam'.C₀_pos
      c₀_pos := hfam'.c₀_pos
      C₁_pos := hC₁
      index_subset := hIoc
      zero_mem_closure := hcl
      holo := hfam'.holo
      fderiv_le := hfam'.fderiv_le
      exists_minor := hfam'.exists_minor
      approaches := ha'
      contact := ⟨σ₀, hσ₀, hcont⟩ }⟩

end NormalizedFamily

theorem ExistsNormalizedFamily.ofC87 {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ η : ℝ}
    (hfam : C87.normalizedFamily S_idx g C₀ c₀)
    (ha : C87.familyApproaches S_idx g z₀)
    (hc : C87.familyOrderOfContactGe S_idx g Vr r η) (hη : 0 < η) :
    ExistsNormalizedFamily z₀ Vr r q η := by
  obtain ⟨S', C₁, _, hW9⟩ := NormalizedFamily.exists_ofC87 hfam ha hc hη
  exact hW9.existsNormalizedFamily

theorem ExistsNormalizedFamily.mono_eta {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {η η' : ℝ} (h : ExistsNormalizedFamily z₀ Vr r q η) (hη'_pos : 0 < η') (hη' : η' ≤ η) :
    ExistsNormalizedFamily z₀ Vr r q η' := by
  rcases h with ⟨S_idx, g, C₀, c₀, C₁, hfam⟩
  exact (hfam.mono_eta hη'_pos hη').existsNormalizedFamily

/-! ## 3. Degenerate-case falsity checks -/

section DegenerateCases

theorem not_normalizedFamily_zero_q {n : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {S_idx : Set ℝ} {g : ℝ → Cn 0 → Cn n} {C₀ c₀ C₁ η : ℝ} :
    ¬ NormalizedFamily z₀ Vr r 0 S_idx g C₀ c₀ C₁ η :=
  fun h => Nat.not_succ_le_zero 0 h.hq_pos

theorem not_normalizedFamily_q_gt {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ} (hq : n < q) :
    ¬ NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η :=
  fun h => Nat.not_le_of_gt hq h.hq_le

theorem not_normalizedFamily_dim_zero {q : ℕ} {z₀ : Cn 0} {Vr : Set (Cn 0)} {r : Cn 0 → ℝ}
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn 0} {C₀ c₀ C₁ η : ℝ} :
    ¬ NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η :=
  fun h => Nat.not_succ_le_zero 0 h.one_le_n

theorem not_normalizedFamily_empty {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ} :
    ¬ NormalizedFamily z₀ Vr r q ∅ g C₀ c₀ C₁ η := by
  intro h
  have hmem := h.zero_mem_closure
  simp at hmem

theorem not_normalizedFamily_eta_nonpos {n q : ℕ} {z₀ : Cn n} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ} (hη : η ≤ 0) :
    ¬ NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η :=
  fun h => not_lt_of_ge hη h.η_pos

end DegenerateCases

end Catlin.C83.W9
