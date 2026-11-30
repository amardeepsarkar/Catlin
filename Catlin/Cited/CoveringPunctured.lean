import Catlin.Standard.AnalyticGeometry.CoveringPunctured

/-!
# Catlin.Cited.CoveringPunctured

Foundational result `found:covering-punctured` (Chapter W6 Foundations): classification of finite-sheeted
covering spaces of a ball times a punctured disc `D × Δ*_δ`.

Proved in full (strictly standard Lean kernel axioms, zero `sorry`, zero custom `axiom`) via the
covering-space engine in `Catlin.Standard.AnalyticGeometry.CoveringPunctured`, using Mathlib's
`IsCoveringMap`, `SimplyConnectedSpace`, homotopy/continuous-map lifting
(`IsCoveringMap.existsUnique_continuousMap_lifts`), `Complex.isCoveringMap_exp`, and the universal
cover `D × {w : ℂ | w.re < Real.log δ} → D × Δ*_δ`.

## Main declarations

* `Catlin.Cited.coveringPunctured`: canonical `found:covering-punctured` two-part theorem.
* `coveringPunctured_decomp` and `coveringPunctured_connected`: direct Part `(a)` and Part `(b)`
  projections.
* `coveringPunctured_connected_convex`: generalized Part `(b)` for any nonempty open convex set
  `D` in a real normed space `V`.
* Downstream `c87:aux:W6-sheets` (`Catlin/C87/W6a/Sheets.lean`) adapters:
  `coveringPunctured_isCoveringMap_of_local_sections` and `coveringPunctured_sheets`.
-/

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.CoveringPunctured

namespace Catlin.Cited

/-- [found:covering-punctured] Finite coverings of a ball times a punctured disc.
Let `D = Metric.ball t₀ ε₀ ⊆ ℂ^p` (`Cn p`, `p ≥ 0`; `D` is the singleton `{0}` when `p = 0` and
`0 < ε₀`) and `B = D ×ˢ puncturedDisc δ` (`0 < δ`).
(a) Any covering space `pE : E → B` (`IsCoveringMap pE`) with finitely many (`μ`) sheets is the
disjoint union of finitely many connected open subsets `U₀, ..., U_{K-1}` of `E`, each of which
is a covering of `B` with `e_k ≥ 1` sheets, and `∑ k, e_k = μ`.
(b) If `pE : E → B` is a connected (`ConnectedSpace E`) covering space with finitely many (`e`)
sheets, then `1 ≤ e` and there is a homeomorphism
`Θ : (D ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E` such that
`pE (Θ (t, ζ)) = (t, ζ ^ e)` for all `(t, ζ) ∈ D ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))`.

Reference: A. Hatcher, *Algebraic Topology*, Thm. 1.38 (classification of covering spaces via
subgroups of `π₁(D × Δ*_δ) ≅ ℤ`, proved here directly from the universal cover
`D × {w : ℂ | w.re < log δ} → D × Δ*_δ`, unique lifting, and `2πiℤ`-deck shifts). -/
theorem coveringPunctured.{u} :
    (∀ {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ}, 0 < ε₀ → 0 < δ →
      let B : Set (Cn p × ℂ) := Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ
      ∀ {E : Type u} [TopologicalSpace E] {pE : E → B} (μ : ℕ),
        IsCoveringMap pE →
        (∀ b : B, (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ) →
        ∃ (K : ℕ) (U : Fin K → Set E) (e : Fin K → ℕ),
          Pairwise (fun k₁ k₂ => Disjoint (U k₁) (U k₂)) ∧
          (⋃ k : Fin K, U k) = Set.univ ∧
          (∀ k : Fin K, IsOpen (U k) ∧ IsConnected (U k)) ∧
          (∀ k : Fin K, 1 ≤ e k ∧
            IsCoveringMap (fun y : U k => pE y.1) ∧
            ∀ b : B, ((fun y : U k => pE y.1) ⁻¹' {b}).Finite ∧
              Nat.card ((fun y : U k => pE y.1) ⁻¹' {b}) = e k) ∧
          (∑ k : Fin K, e k) = μ) ∧
    (∀ {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ}, 0 < ε₀ → 0 < δ →
      let D : Set (Cn p) := Metric.ball t₀ ε₀
      let B : Set (Cn p × ℂ) := D ×ˢ puncturedDisc δ
      ∀ {E : Type u} [TopologicalSpace E] [ConnectedSpace E] {pE : E → B} (e : ℕ),
        IsCoveringMap pE →
        (∀ b : B, (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = e) →
        1 ≤ e ∧
        ∃ Θ : (D ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E,
          ∀ (t : Cn p) (ht : t ∈ D) (ζ : ℂ)
            (hζ : ζ ∈ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))),
            (pE (Θ ⟨(t, ζ), ht, hζ⟩) : Cn p × ℂ) = (t, ζ ^ e)) := by
  refine ⟨?_, ?_⟩
  · intro p t₀ ε₀ δ hε₀ hδ B E _ pE μ cov hμ
    exact coveringPunctured_ball_decomp hε₀ hδ μ cov hμ
  · intro p t₀ ε₀ δ hε₀ hδ D B E _ _ pE e cov he
    exact coveringPunctured_ball_connected hε₀ hδ e cov he

/-! ### 1. Direct clause projections and convex generalization -/

/-- Part (a) of `Catlin.Cited.coveringPunctured`: decomposition of a `μ`-sheeted covering of
`Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ` into `K` connected open covering subspaces. -/
theorem coveringPunctured_decomp
    {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E]
    {pE : E → (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ)} (μ : ℕ)
    (cov : IsCoveringMap pE)
    (hμ : ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
      (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ) :
    ∃ (K : ℕ) (U : Fin K → Set E) (e : Fin K → ℕ),
      Pairwise (fun k₁ k₂ => Disjoint (U k₁) (U k₂)) ∧
      (⋃ k : Fin K, U k) = Set.univ ∧
      (∀ k : Fin K, IsOpen (U k) ∧ IsConnected (U k)) ∧
      (∀ k : Fin K, 1 ≤ e k ∧
        IsCoveringMap (fun y : U k => pE y.1) ∧
        ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
          ((fun y : U k => pE y.1) ⁻¹' {b}).Finite ∧
            Nat.card ((fun y : U k => pE y.1) ⁻¹' {b}) = e k) ∧
      (∑ k : Fin K, e k) = μ :=
  coveringPunctured_ball_decomp hε₀ hδ μ cov hμ

/-- Part (b) of `Catlin.Cited.coveringPunctured`: classification of a connected `e`-sheeted
covering of `Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ` via `(t, ζ) ↦ (t, ζ ^ e)`. -/
theorem coveringPunctured_connected
    {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {pE : E → (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ)} (e : ℕ)
    (cov : IsCoveringMap pE)
    (he : ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
      (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = e) :
    1 ≤ e ∧
      ∃ Θ : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E,
        ∀ (t : Cn p) (ht : t ∈ Metric.ball t₀ ε₀) (ζ : ℂ)
          (hζ : ζ ∈ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))),
          (pE (Θ ⟨(t, ζ), ht, hζ⟩) : Cn p × ℂ) = (t, ζ ^ e) :=
  coveringPunctured_ball_connected hε₀ hδ e cov he

/-- General convex-base version of Part (b) for any nonempty open convex set `D` in a real
normed space `V`. -/
theorem coveringPunctured_connected_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) (hDne : D.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {pE : E → (D ×ˢ puncturedDisc δ)} (e : ℕ)
    (cov : IsCoveringMap pE)
    (he : ∀ b : (D ×ˢ puncturedDisc δ), (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = e) :
    1 ≤ e ∧
      ∃ Θ : (D ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E,
        ∀ (t : V) (ht : t ∈ D) (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))),
          (pE (Θ ⟨(t, ζ), ht, hζ⟩) : V × ℂ) = (t, ζ ^ e) :=
  covering_punctured_connected_convex hDo hDc hDne hδ e cov he

/-! ### 2. Downstream `c87:aux:W6-sheets` (`Catlin/C87/W6a/Sheets.lean`) adapters -/

/-- Construct `IsCoveringMap` and constant finite fiber cardinality `μ` on a subset `V_B ⊆ Y`
over `B ⊆ Z` from local disjoint continuous sections (matching `CoverData.local_graphs`). -/
theorem coveringPunctured_isCoveringMap_of_local_sections
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {V_B : Set Y} {B : Set Z} {p : Y → Z}
    (hp_cont : ContinuousOn p V_B)
    (hp_maps : Set.MapsTo p V_B B)
    (μ : ℕ)
    (hloc : ∀ b ∈ B, ∃ N : Set Z, IsOpen N ∧ b ∈ N ∧ N ⊆ B ∧
      ∃ s : Fin μ → Z → Y,
        (∀ l : Fin μ, ContinuousOn (s l) N) ∧
        (∀ l : Fin μ, ∀ u ∈ N, s l u ∈ V_B ∧ p (s l u) = u) ∧
        (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, s l₁ u ≠ s l₂ u) ∧
        V_B ∩ p ⁻¹' N = ⋃ l : Fin μ, s l '' N) :
    let pE : V_B → B := fun y => ⟨p y.1, hp_maps y.2⟩
    IsCoveringMap pE ∧ ∀ b : B, (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ :=
  isCoveringMap_of_local_sections hp_cont hp_maps μ hloc

/-- Combined `c87:aux:W6-sheets` adapter: given a `μ`-sheeted covering `pE : V_B → B` where
`V_B : Set Y` and `B = D ×ˢ puncturedDisc δ₀` (`D = Metric.ball t₀ ε₀`), decomposes `V_B` into `K`
pairwise disjoint open connected subsets `E k ⊆ V_B` with sheet counts `e k ≥ 1` (`∑ e k = μ`)
and parametrizes each `E k` via a homeomorphism `Θ k : (puncturedDisc (δ₀ ^ (1 / e k)) ×ˢ D) ≃ₜ E k`
and total-space map `G k : ℂ × Cn p → Y` satisfying `Set.BijOn` and `pE (G k (ζ, t)) = (t, ζ ^ e k)`. -/
theorem coveringPunctured_sheets
    {p : ℕ} {t₀ : Cn p} {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀)
    {Y : Type*} [TopologicalSpace Y] {V_B : Set Y}
    {pE : V_B → (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ₀)} (μ : ℕ)
    (cov : IsCoveringMap pE)
    (hμ : ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ₀),
      (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ) :
    let D : Set (Cn p) := Metric.ball t₀ ε₀
    ∃ (K : ℕ) (E : Fin K → Set Y) (e : Fin K → ℕ)
      (Θ : ∀ k : Fin K, (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ≃ₜ E k)
      (G : Fin K → ℂ × Cn p → Y),
      Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂)) ∧
      V_B = ⋃ k : Fin K, E k ∧
      (∀ k : Fin K, E k ⊆ V_B ∧ IsOpen {y : V_B | y.1 ∈ E k} ∧ IsConnected (E k)) ∧
      (∀ k : Fin K, 1 ≤ e k) ∧
      (∑ k : Fin K, e k) = μ ∧
      (∀ k : Fin K,
        ContinuousOn (G k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ∧
        Set.BijOn (G k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) (E k) ∧
        (∀ (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))))
            (t : Cn p) (ht : t ∈ D),
          G k (ζ, t) = (Θ k ⟨(ζ, t), hζ, ht⟩).1 ∧
          ∃ hV : G k (ζ, t) ∈ V_B,
            (pE ⟨G k (ζ, t), hV⟩ : Cn p × ℂ) = (t, ζ ^ e k))) := by
  classical
  intro D
  obtain ⟨K, U, e, hdisjU, hcovU, hUc, hUcov, hsum⟩ :=
    coveringPunctured_ball_decomp hε₀ hδ₀ μ cov hμ
  let E : Fin K → Set Y := fun k => Subtype.val '' (U k)
  have hE_sub : ∀ k : Fin K, E k ⊆ V_B := by
    intro k y hy
    rcases hy with ⟨x, _, rfl⟩
    exact x.2
  have hE_eqv_ex : ∀ k : Fin K,
      ∃ eEk : U k ≃ₜ E k, ∀ x : U k, (eEk x).1 = x.1.1 := by
    intro k
    let eEk : U k ≃ₜ E k :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨y.1, hE_sub k y.2⟩, by
          rcases y.2 with ⟨x, hxU, hxy⟩
          have hx_eq : (⟨y.1, hE_sub k y.2⟩ : V_B) = x := Subtype.ext hxy.symm
          simpa [hx_eq] using hxU⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
            (fun x => ⟨x.1, x.2, rfl⟩)
        continuous_invFun :=
          Continuous.subtype_mk
            (Continuous.subtype_mk continuous_subtype_val (fun y => hE_sub k y.2))
            (fun y => by
              rcases y.2 with ⟨x, hxU, hxy⟩
              have hx_eq : (⟨y.1, hE_sub k y.2⟩ : V_B) = x := Subtype.ext hxy.symm
              simpa [hx_eq] using hxU) }
    exact ⟨eEk, fun _ => rfl⟩
  choose hE_eqv hE_eqv_val using hE_eqv_ex
  have hswap_ex : ∀ k : Fin K,
      ∃ sw : (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ≃ₜ
        (D ×ˢ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ)))),
        ∀ (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))))
          (t : Cn p) (ht : t ∈ D),
          sw ⟨(ζ, t), hζ, ht⟩ = ⟨(t, ζ), ht, hζ⟩ := by
    intro k
    let sw : (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ≃ₜ
        (D ×ˢ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ)))) :=
      { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), q.2.2, q.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨sw, fun _ _ _ _ => rfl⟩
  choose hswap hswap_val using hswap_ex
  have hΘ_ex : ∀ k : Fin K,
      ∃ Θk : (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ≃ₜ E k,
        ∀ (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))))
          (t : Cn p) (ht : t ∈ D),
          (pE ⟨(Θk ⟨(ζ, t), hζ, ht⟩).1, hE_sub k (Θk ⟨(ζ, t), hζ, ht⟩).2⟩ : Cn p × ℂ) =
            (t, ζ ^ e k) := by
    intro k
    have : ConnectedSpace (U k) := isConnected_iff_connectedSpace.mp (hUc k).2
    obtain ⟨_, Θ₀, hΘ₀⟩ := coveringPunctured_ball_connected hε₀ hδ₀ (e k) (hUcov k).2.1
      (hUcov k).2.2
    let Θk : (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ≃ₜ E k :=
      ((hswap k).trans Θ₀).trans (hE_eqv k)
    refine ⟨Θk, fun ζ hζ t ht => ?_⟩
    have hval : (Θk ⟨(ζ, t), hζ, ht⟩).1 = (Θ₀ ⟨(t, ζ), ht, hζ⟩).1.1 := by
      dsimp only [Θk, Homeomorph.trans_apply]
      rw [hE_eqv_val k, hswap_val k ζ hζ t ht]
    have hsub : (⟨(Θk ⟨(ζ, t), hζ, ht⟩).1, hE_sub k (Θk ⟨(ζ, t), hζ, ht⟩).2⟩ : V_B) =
        (Θ₀ ⟨(t, ζ), ht, hζ⟩).1 := Subtype.ext hval
    rw [hsub]
    exact hΘ₀ t ht ζ hζ
  choose Θ hΘ using hΘ_ex
  let G : Fin K → ℂ × Cn p → Y := fun k q =>
    if hq : q ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D then
      (Θ k ⟨q, hq⟩).1
    else
      ((hUc k).2.nonempty.some).1
  refine ⟨K, E, e, Θ, G, ?_, ?_, ?_, ?_, hsum, ?_⟩
  · intro k₁ k₂ hk
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, hxy⟩
    have hx_eq : x₁ = x₂ := Subtype.ext hxy.symm
    exact (hdisjU hk).le_bot ⟨hx₁, hx_eq ▸ hx₂⟩
  · ext y
    constructor
    · intro hyV
      have huniv : (⟨y, hyV⟩ : V_B) ∈ ⋃ k : Fin K, U k := by
        rw [hcovU]; trivial
      rcases Set.mem_iUnion.mp huniv with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, ⟨⟨y, hyV⟩, hk, rfl⟩⟩
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
      exact hE_sub k hk
  · intro k
    have hpre_eq : {y : V_B | y.1 ∈ E k} = U k := by
      ext y
      simp only [Set.mem_ofPred_eq, E, Set.mem_image]
      constructor
      · rintro ⟨x, hxU, hxy⟩
        have hxeq : x = y := Subtype.ext hxy
        exact hxeq ▸ hxU
      · intro hyU
        exact ⟨y, hyU, rfl⟩
    refine ⟨hE_sub k, ?_, ?_⟩
    · rw [hpre_eq]
      exact (hUc k).1
    · simpa [E] using (hUc k).2.image Subtype.val continuous_subtype_val.continuousOn
  · exact fun k => (hUcov k).1
  · intro k
    let S_k : Set (ℂ × Cn p) := puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D
    have hG_cont : ContinuousOn (G k) S_k := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S_k.domRestrict (G k) = fun q : S_k => (Θ k q).1 := by
        funext q
        exact dite_eq_left q.2
      rw [heq]
      exact continuous_subtype_val.comp (Θ k).continuous
    have hG_bij : Set.BijOn (G k) S_k (E k) := by
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        change (if h : q ∈ S_k then (Θ k ⟨q, h⟩).1 else _) ∈ E k
        rw [dite_eq_left hq]
        exact (Θ k ⟨q, hq⟩).2
      · intro q₁ hq₁ q₂ hq₂ heq
        change (if h : q₁ ∈ S_k then (Θ k ⟨q₁, h⟩).1 else _) =
          (if h : q₂ ∈ S_k then (Θ k ⟨q₂, h⟩).1 else _) at heq
        rw [dite_eq_left hq₁, dite_eq_left hq₂] at heq
        have hΘeq : Θ k ⟨q₁, hq₁⟩ = Θ k ⟨q₂, hq₂⟩ := Subtype.ext heq
        exact congrArg Subtype.val ((Θ k).injective hΘeq)
      · intro y hy
        obtain ⟨q, hq⟩ := (Θ k).surjective ⟨y, hy⟩
        refine ⟨q.1, q.2, ?_⟩
        change (if h : q.1 ∈ S_k then (Θ k ⟨q.1, h⟩).1 else _) = y
        rw [dite_eq_left q.2]
        exact congrArg Subtype.val hq
    refine ⟨hG_cont, hG_bij, fun ζ hζ t ht => ?_⟩
    have hG_val : G k (ζ, t) = (Θ k ⟨(ζ, t), hζ, ht⟩).1 := dite_eq_left (⟨hζ, ht⟩ : (ζ, t) ∈ S_k)
    have hG_mem : G k (ζ, t) ∈ V_B := hG_val ▸ hE_sub k (Θ k ⟨(ζ, t), hζ, ht⟩).2
    refine ⟨hG_val, hG_mem, ?_⟩
    have hsub : (⟨G k (ζ, t), hG_mem⟩ : V_B) =
        ⟨(Θ k ⟨(ζ, t), hζ, ht⟩).1, hE_sub k (Θ k ⟨(ζ, t), hζ, ht⟩).2⟩ := Subtype.ext hG_val
    rw [hsub]
    exact hΘ k ζ hζ t ht

end Catlin.Cited
