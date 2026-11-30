import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly

/-!
# Catlin.Cited.AnalyticCover

Foundational result `found:analytic-cover` (Chapter W6 Foundations; Gunning–Rossi, Ch. III,
Sect. B; Chirka, *Complex Analytic Sets*, §3.7; Gunning, *Lectures on Complex Analytic Varieties*,
Catlin's [16]): the Local Parametrization Theorem (analytic cover representation) for a pure
`q`-dimensional complex-analytic germ `V` at `0 ∈ ℂⁿ` (`1 ≤ q ≤ n`) with `0` isolated in
`V ∩ {z' = 0}`.

* `Catlin.Cited.analyticCover`: canonical `[found:analytic-cover]` theorem, proved completely
  for all `1 ≤ q ≤ n` (`q = n` via `Catlin.Standard.AnalyticGeometry.AnalyticCover.analyticCover_eq_n`
  and `1 ≤ q < n` via `Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly`) with zero
  `sorry` and zero custom axioms.
* Downstream `0`-`sorry` adapters and `CoverData` bridges (for `c87:def:W6-good-set`,
  `c87:aux:W6-sheets`, and `c87:prop:3.1`):
  - `analyticCover_eq_n`: standalone `0`-`sorry` `q = n` specialization (`V = ⊤`, `μ = 1`, `d = 1`);
  - `analyticCover_of_nhd`: open-neighbourhood representative variant;
  - `analyticCover_isProper_repV`, `analyticCover_projFirst_image`: `IsProperMap` and surjectivity
    `projFirst q '' repV = polydisc r'`;
  - `analyticCover_coverData_of_coneBound`, `analyticCover_coverData_of_normBound`: construct
    `Nonempty (CoverData n q V)` from a cone/norm bound on a representative of `V.purePart q`
    by shrinking the analytic cover into the cone-estimate ball;
  - `coverData_isClosed`, `coverData_isCoveringMap`, `coverData_isCoveringMap_restrict`,
    `coverData_local_graph_at`, `coverData_localBiholomorph`, `coverData_projFirst_image`: prove
    from any `cd : CoverData n q V` (with `q ≤ n`) that `cd.repVq` is closed in `cd.U' × cd.U''`,
    `projFirst q` restricts to a `cd.μ`-sheeted `IsCoveringMap` on `U' \ {d = 0}` and on any
    subset `B ⊆ U' \ {d = 0}` (`c87:aux:W6-sheets` Step 2), and every point of `cd.repVq` away
    from `{d = 0}` is a `q`-dimensional complex manifold point with a local single-sheet holomorphic
    graph and biholomorphic projection (`c87:aux:W6-sheets` Step 5).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.AnalyticCover

namespace Catlin.Cited

/-- Core theorem: local parametrization (analytic cover) in the non-trivial case `1 ≤ q < n`. -/
theorem analyticCover_core_lt {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {V : SetGerm0 n} (hV : V.IsPureVarietyGerm q)
    (hIso : V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)})
    {W₀ : Set (Cn n)} (hW₀ : W₀ ∈ 𝓝 (0 : Cn n)) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ j : Fin (n - q), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
        Set (cylinderSet (polydisc r') (polydisc r''))) ∧
      SetGerm.ofSet repV = V ∧
      cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (let U' : Set (Cn q) := polydisc r'
       let U'' : Set (Cn (n - q)) := polydisc r''
       let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
       let V_cyl : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'}
       let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
       let π_V : V_cyl → U' := fun x => ⟨projFirst q x.1, x.2.2⟩
       let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
       IsProperMap π_V ∧
       repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
       (∀ w' ∈ U', d w' ≠ 0 →
         ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
           ∃ g : Fin μ → Cn q → Cn (n - q),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             repV ∩ cylinderSet N U'' =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) ∧
       IsCoveringMap π_reg ∧
       (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
       (∀ z ∈ V_reg,
         IsComplexManifoldAt q V_reg z ∧
         ∃ (W : Set (Cn n)) (O : Set (Cn q)) (φ : Cn q → Cn n),
           IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ projFirst q z ∈ O ∧ O ⊆ U'_reg ∧
           DifferentiableOn ℂ φ O ∧
           φ '' O = V_reg ∩ W ∧
           (∀ u ∈ O, projFirst q (φ u) = u) ∧
           (∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w))) :=
  Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly.analyticCover_core_lt_std
    hq_pos hq_lt hV hIso hW₀

/-- [found:analytic-cover] Local parametrization (analytic cover): let `V` be a pure
`q`-dimensional complex-analytic germ at `0 ∈ ℂⁿ` (`1 ≤ q ≤ n`), write `z = (z', z'') ∈ ℂ^q × ℂ^{n-q}`
with `π = projFirst q`, and assume `0` is an isolated point of `V ∩ {z' = 0}`
(`V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)}`).
Then inside any prescribed neighbourhood `W₀ ∈ 𝓝 (0 : Cn n)`, there exist polydiscs
`U' = polydisc r' ⊆ ℂ^q` and `U'' = polydisc r'' ⊆ ℂ^{n-q}` centred at `0`, a closed analytic
representative `repV` of `V` in `U' × U''`, an integer `μ ≥ 1`, and a holomorphic function
`d : U' → ℂ` not identically zero on `U'` such that:
(o) `U' × U'' ⊆ W₀`;
(i) `π|_{repV} : repV → U'` is proper and `repV ∩ π⁻¹(0) = {0}`;
(ii) every `w' ∈ U'` with `d w' ≠ 0` has an open neighbourhood `N ⊆ U' \ {d = 0}` such that
`repV ∩ (N × U'')` is the disjoint union of the graphs of `μ` holomorphic maps `g l : N → U''`;
in particular, `π : repV \ π⁻¹({d = 0}) → U' \ {d = 0}` is a `μ`-sheeted covering map
(`IsCoveringMap` with fibers `≃ Fin μ`) and a local biholomorphism of `q`-dimensional complex
manifolds (`IsComplexManifoldAt q`). For `q = n`, the statement holds trivially with `V = (ℂⁿ, 0)`,
`π = id`, `μ = 1`, `d = 1`.
Reference: Gunning–Rossi, Ch. III, Sect. B; Chirka, §3.7; Gunning, *Lectures on Complex Analytic
Varieties: the local parametrization theorem*. -/
theorem analyticCover {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsPureVarietyGerm q)
    (hIso : V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)})
    {W₀ : Set (Cn n)} (hW₀ : W₀ ∈ 𝓝 (0 : Cn n)) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ j : Fin (n - q), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
        Set (cylinderSet (polydisc r') (polydisc r''))) ∧
      SetGerm.ofSet repV = V ∧
      cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (let U' : Set (Cn q) := polydisc r'
       let U'' : Set (Cn (n - q)) := polydisc r''
       let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
       let V_cyl : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'}
       let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
       let π_V : V_cyl → U' := fun x => ⟨projFirst q x.1, x.2.2⟩
       let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
       IsProperMap π_V ∧
       repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
       (∀ w' ∈ U', d w' ≠ 0 →
         ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
           ∃ g : Fin μ → Cn q → Cn (n - q),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             repV ∩ cylinderSet N U'' =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) ∧
       IsCoveringMap π_reg ∧
       (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
       (∀ z ∈ V_reg,
         IsComplexManifoldAt q V_reg z ∧
         ∃ (W : Set (Cn n)) (O : Set (Cn q)) (φ : Cn q → Cn n),
           IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ projFirst q z ∈ O ∧ O ⊆ U'_reg ∧
           DifferentiableOn ℂ φ O ∧
           φ '' O = V_reg ∩ W ∧
           (∀ u ∈ O, projFirst q (φ u) = u) ∧
           (∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w))) := by
  by_cases hqn : q = n
  · subst hqn
    exact Standard.AnalyticGeometry.AnalyticCover.analyticCover_eq_n hq_pos hV hW₀
  · exact analyticCover_core_lt hq_pos (lt_of_le_of_ne hq_le hqn) hV hIso hW₀

/-! ### 1. Standalone `q = n` proof and neighbourhood/properness adapters -/

/-- Unconditional `0`-`sorry` proof of the trivial `q = n` case (`1 ≤ n`, `V = (ℂⁿ, 0)`,
`μ = 1`, `d = 1`) without requiring an explicit isolation hypothesis. -/
theorem analyticCover_eq_n {n : ℕ} (hn : 1 ≤ n) {V : SetGerm0 n}
    (hV : V.IsPureVarietyGerm n) {W₀ : Set (Cn n)} (hW₀ : W₀ ∈ 𝓝 (0 : Cn n)) :
    ∃ (r' : Fin n → ℝ) (r'' : Fin (n - n) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn n → ℂ),
      (∀ i : Fin n, 0 < r' i) ∧
      (∀ j : Fin (n - n), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
        Set (cylinderSet (polydisc r') (polydisc r''))) ∧
      SetGerm.ofSet repV = V ∧
      cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (let U' : Set (Cn n) := polydisc r'
       let U'' : Set (Cn (n - n)) := polydisc r''
       let U'_reg : Set (Cn n) := {w' ∈ U' | d w' ≠ 0}
       let V_cyl : Set (Cn n) := {z ∈ repV | projFirst n z ∈ U'}
       let V_reg : Set (Cn n) := {z ∈ repV | projFirst n z ∈ U'_reg}
       let π_V : V_cyl → U' := fun x => ⟨projFirst n x.1, x.2.2⟩
       let π_reg : V_reg → U'_reg := fun x => ⟨projFirst n x.1, x.2.2⟩
       IsProperMap π_V ∧
       repV ∩ {z : Cn n | projFirst n z = 0} = {(0 : Cn n)} ∧
       (∀ w' ∈ U', d w' ≠ 0 →
         ∃ N : Set (Cn n), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn n | d u = 0} ∧
           ∃ g : Fin μ → Cn n → Cn (n - n),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             repV ∩ cylinderSet N U'' =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) ∧
       IsCoveringMap π_reg ∧
       (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
       (∀ z ∈ V_reg,
         IsComplexManifoldAt n V_reg z ∧
         ∃ (W : Set (Cn n)) (O : Set (Cn n)) (φ : Cn n → Cn n),
           IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ projFirst n z ∈ O ∧ O ⊆ U'_reg ∧
           DifferentiableOn ℂ φ O ∧
           φ '' O = V_reg ∩ W ∧
           (∀ u ∈ O, projFirst n (φ u) = u) ∧
           (∀ w ∈ V_reg ∩ W, φ (projFirst n w) = w))) :=
  Standard.AnalyticGeometry.AnalyticCover.analyticCover_eq_n hn hV hW₀

/-- Open-neighbourhood and representative isolation variant of `analyticCover`. -/
theorem analyticCover_of_nhd {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsPureVarietyGerm q) {S : Set (Cn n)} (hS : SetGerm.ofSet S = V)
    {W₀ : Set (Cn n)} (hW₀o : IsOpen W₀) (h0W₀ : (0 : Cn n) ∈ W₀)
    (hIsoS : S ∩ (coordKernelLq n q : Set (Cn n)) ∩ W₀ = {(0 : Cn n)}) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ j : Fin (n - q), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
        Set (cylinderSet (polydisc r') (polydisc r''))) ∧
      SetGerm.ofSet repV = V ∧
      cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (let U' : Set (Cn q) := polydisc r'
       let U'' : Set (Cn (n - q)) := polydisc r''
       let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
       let V_cyl : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'}
       let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
       let π_V : V_cyl → U' := fun x => ⟨projFirst q x.1, x.2.2⟩
       let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
       IsProperMap π_V ∧
       repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
       (∀ w' ∈ U', d w' ≠ 0 →
         ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
           ∃ g : Fin μ → Cn q → Cn (n - q),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             repV ∩ cylinderSet N U'' =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) ∧
       IsCoveringMap π_reg ∧
       (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
       (∀ z ∈ V_reg,
         IsComplexManifoldAt q V_reg z ∧
         ∃ (W : Set (Cn n)) (O : Set (Cn q)) (φ : Cn q → Cn n),
           IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ projFirst q z ∈ O ∧ O ⊆ U'_reg ∧
           DifferentiableOn ℂ φ O ∧
           φ '' O = V_reg ∩ W ∧
           (∀ u ∈ O, projFirst q (φ u) = u) ∧
           (∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w))) :=
  analyticCover hq_pos hq_le hV (isolated_zero_inter_lq_of_nhd hS hW₀o h0W₀ hIsoS)
    (hW₀o.mem_nhds h0W₀)

/-- Properness of the projection on the subtype `repV` itself (matching `CoverData.isProper_proj`). -/
theorem analyticCover_isProper_repV {n q : ℕ} {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    {repV : Set (Cn n)} (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV)
    (hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
        (⟨projFirst q x.1, x.2.2⟩ : polydisc r'))) :
    IsProperMap (fun x : repV => (⟨projFirst q x.1, (hAna.2.1 x.2).1⟩ : polydisc r')) :=
  (isProperMap_rep_iff hAna.2.1).mp hProper

/-- Surjectivity of `projFirst q` from `repV` onto `polydisc r'`. -/
theorem analyticCover_projFirst_image {n q μ : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} (hr' : ∀ i, 0 < r' i) {r'' : Fin (n - q) → ℝ}
    (hμ : 1 ≤ μ) {repV : Set (Cn n)}
    (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV)
    (hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
        (⟨projFirst q x.1, x.2.2⟩ : polydisc r')))
    {d : Cn q → ℂ} (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0)
    (hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
    projFirst q '' repV = polydisc r' :=
  localGraphs_projFirst_image hqn hr' hμ hAna.2.1 ((isProperMap_rep_iff hAna.2.1).mp hProper)
    hd_holo hd_ne hGraphs

/-! ### 2. `CoverData` construction and downstream `W6a` / `Sheets` adapters -/

/-- Construct `CoverData n q V` from `analyticCover` applied to `V.purePart q`, given purity of
`V.purePart q` and a cone estimate `‖z''‖ ≤ C_c ‖z'‖` on `S ∩ B(0, ρ)` for a representative `S`
of `V.purePart q` (for `c87:def:W6-good-set` and `c87:prop:3.1`). -/
theorem analyticCover_coverData_of_coneBound {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hPure : (V.purePart q).IsPureVarietyGerm q)
    {S : Set (Cn n)} (hS : SetGerm.ofSet S = V.purePart q)
    {ρ C_c : ℝ} (hρ : 0 < ρ) (hC : 0 < C_c)
    (hEst : ∀ z ∈ S ∩ Metric.ball (0 : Cn n) ρ, ‖projRest q z‖ ≤ C_c * ‖projFirst q z‖) :
    Nonempty (CoverData n q V) := by
  have h0S : (0 : Cn n) ∈ S := by
    have hm : (V.purePart q).MemBase := hPure.1.memBase
    rwa [← hS, SetGerm.memBase_ofSet] at hm
  have hIso : V.purePart q ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} :=
    isolated_zero_inter_lq_of_coneBound hS h0S hρ hEst
  obtain ⟨r', r'', repV, μ, d, hr', hr'', hAna, _, hGerm, _, hμ, hd_holo, hd_ne,
      hProper, hFiber0, hGraphs, _⟩ :=
    analyticCover hq_pos hq_le hPure hIso (Metric.ball_mem_nhds (0 : Cn n) hρ)
  have hGerm_eq : (SetGerm.ofSet repV : SetGerm0 n) = SetGerm.ofSet S := hGerm.trans hS.symm
  obtain ⟨W_eq, hW_eq_o, h0W_eq, hEq_repS⟩ := SetGerm.ofSet_eq_iff_nhd.mp hGerm_eq
  obtain ⟨ρ_c, hρ_c_pos, hball_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hW_eq_o) 0
    ⟨Metric.mem_ball_self hρ, h0W_eq⟩
  have h0repV : (0 : Cn n) ∈ repV := by
    have hm : (V.purePart q).MemBase := hPure.1.memBase
    rwa [← hGerm, SetGerm.memBase_ofSet] at hm
  have hProper' := (isProperMap_rep_iff hAna.2.1).mp hProper
  obtain ⟨r'₁, r''₁, hr'₁, hr''₁, hr'₁_le, _, hCyl₁_sub, hAna₁, hGerm₁, hd_ne₁,
      hProper₁, hFiber0₁, hGraphs₁⟩ :=
    analyticCover_shrink hq_le hr' hr'' hAna h0repV hμ hd_holo hd_ne hProper' hFiber0 hGraphs
      (Metric.ball_mem_nhds (0 : Cn n) hρ_c_pos)
  refine ⟨{
    r' := r'₁
    r'' := r''₁
    hr'_pos := hr'₁
    hr''_pos := hr''₁
    repVq := repV ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
    isAnalytic_repVq := hAna₁
    germ_repVq := hGerm₁.trans hGerm
    ρ_c := ρ_c
    C_c := C_c
    hρ_pos := hρ_c_pos
    hC_pos := hC
    cyl_subset_ball := hCyl₁_sub
    cone_est := by
      intro z hz
      have hz_rep : z ∈ repV := hz.1.1
      have hz_ballW : z ∈ Metric.ball (0 : Cn n) ρ ∩ W_eq := hball_sub hz.2
      have hz_SW : z ∈ S ∩ W_eq := hEq_repS ▸ ⟨hz_rep, hz_ballW.2⟩
      exact hEst z ⟨hz_SW.1, hz_ballW.1⟩
    μ := μ
    hμ_pos := hμ
    d := d
    holo_d := hd_holo.mono fun u hu i => lt_of_lt_of_le (hu i) (hr'₁_le i)
    d_not_ident_zero := hd_ne₁
    isProper_proj := hProper₁
    fiber_zero := hFiber0₁
    local_graphs := hGraphs₁
  }⟩

/-- Variant of `analyticCover_coverData_of_coneBound` accepting the ambient norm estimate
`‖z‖ ≤ C_c * ‖projFirst q z‖` produced directly by `ConeEstimate.coneEstimate`. -/
theorem analyticCover_coverData_of_normBound {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hPure : (V.purePart q).IsPureVarietyGerm q)
    {S : Set (Cn n)} (hS : SetGerm.ofSet S = V.purePart q)
    {ρ C_c : ℝ} (hρ : 0 < ρ) (hC : 0 < C_c)
    (hEst : ∀ z ∈ S ∩ Metric.ball (0 : Cn n) ρ, ‖z‖ ≤ C_c * ‖projFirst q z‖) :
    Nonempty (CoverData n q V) :=
  analyticCover_coverData_of_coneBound hq_pos hq_le hPure hS hρ hC
    fun z hz => (norm_projRest_le hq_le z).trans (hEst z hz)

/-- For any `cd : CoverData n q V`, `cd.repVq` is closed in `cd.U' × cd.U''`. -/
theorem coverData_isClosed {n q : ℕ} {V : SetGerm0 n} (cd : CoverData n q V) :
    IsClosed ({x : cylinderSet cd.U' cd.U'' | x.1 ∈ cd.repVq} :
      Set (cylinderSet cd.U' cd.U'')) :=
  isAnalyticSet_isClosed_subtype cd.isAnalytic_repVq

/-- For any `cd : CoverData n q V` with `q ≤ n`, the projection `projFirst q` restricts to a
`cd.μ`-sheeted covering map `V_reg → U'_reg` over `U'_reg = {w' ∈ cd.U' | cd.d w' ≠ 0}`. -/
theorem coverData_isCoveringMap {n q : ℕ} (hqn : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) :
    let U'_reg : Set (Cn q) := {w' ∈ cd.U' | cd.d w' ≠ 0}
    let V_reg : Set (Cn n) := {z ∈ cd.repVq | projFirst q z ∈ U'_reg}
    let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
    IsCoveringMap π_reg ∧
    (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin cd.μ)) ∧
    (∀ w' : U'_reg, Nat.card (π_reg ⁻¹' {w'}) = cd.μ) := by
  have hMain := localGraphs_isEvenlyCovered hqn (isOpen_polydisc cd.r') (isOpen_polydisc cd.r'')
    cd.isAnalytic_repVq.2.1 cd.holo_d.continuousOn
    (fun w' hw' hdw' => by
      obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ :=
        cd.local_graphs w' hw' hdw'
      exact ⟨N, hNo, hw'N, hNU', g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep_eq⟩)
  exact ⟨hMain.2.1, hMain.2.2.1, hMain.2.2.2⟩

/-- Restriction of the `cd.μ`-sheeted covering map to any subset `B ⊆ cd.U' \ {cd.d = 0}`
(directly serving `c87:aux:W6-sheets` Step 2). -/
theorem coverData_isCoveringMap_restrict {n q : ℕ} (hqn : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) {B : Set (Cn q)} (hBU' : B ⊆ {w' ∈ cd.U' | cd.d w' ≠ 0}) :
    let V_B : Set (Cn n) := {z ∈ cd.repVq | projFirst q z ∈ B}
    let π_B : V_B → B := fun x => ⟨projFirst q x.1, x.2.2⟩
    IsCoveringMap π_B ∧
    (∀ w' : B, Nonempty ((π_B ⁻¹' {w'}) ≃ Fin cd.μ)) ∧
    (∀ w' : B, Nat.card (π_B ⁻¹' {w'}) = cd.μ) :=
  localGraphs_isCoveringMap_restrict hqn (isOpen_polydisc cd.r') (isOpen_polydisc cd.r'')
    cd.isAnalytic_repVq.2.1 cd.holo_d.continuousOn
    (fun w' hw' hdw' => by
      obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ :=
        cd.local_graphs w' hw' hdw'
      exact ⟨N, hNo, hw'N, hNU', g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep_eq⟩)
    hBU'

/-- Local single-sheet holomorphic graph neighbourhood and biholomorphism around any point
`z ∈ cd.repVq` with `cd.d (projFirst q z) ≠ 0` (directly serving `c87:aux:W6-sheets` Step 5). -/
theorem coverData_localBiholomorph {n q : ℕ} (hqn : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) {z : Cn n} (hz_rep : z ∈ cd.repVq)
    (hz_d : cd.d (projFirst q z) ≠ 0) :
    let U'_reg : Set (Cn q) := {w' ∈ cd.U' | cd.d w' ≠ 0}
    let V_reg : Set (Cn n) := {w ∈ cd.repVq | projFirst q w ∈ U'_reg}
    IsComplexManifoldAt q V_reg z ∧
    IsComplexManifoldAt q cd.repVq z ∧
    ∃ (W : Set (Cn n)) (O : Set (Cn q)) (W'' : Set (Cn (n - q)))
      (φ : Cn q → Cn n) (ϕ : Cn q → Cn (n - q)),
      IsOpen W ∧ z ∈ W ∧ W = cylinderSet O W'' ∧ W ⊆ cylinderSet cd.U' cd.U'' ∧
      IsOpen O ∧ projFirst q z ∈ O ∧ O ⊆ U'_reg ∧
      IsOpen W'' ∧ projRest q z ∈ W'' ∧ W'' ⊆ cd.U'' ∧
      DifferentiableOn ℂ ϕ O ∧ (∀ u ∈ O, ϕ u ∈ W'') ∧
      DifferentiableOn ℂ φ O ∧ (∀ u ∈ O, φ u = combineCoords u (ϕ u)) ∧
      φ '' O = V_reg ∩ W ∧ V_reg ∩ W = cd.repVq ∩ W ∧
      cd.repVq ∩ cylinderSet O W'' =
        {w : Cn n | projFirst q w ∈ O ∧ projRest q w = ϕ (projFirst q w)} ∧
      (∀ u ∈ O, projFirst q (φ u) = u) ∧
      (∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w) := by
  have hz_reg : z ∈ {w ∈ cd.repVq | projFirst q w ∈ {w' ∈ cd.U' | cd.d w' ≠ 0}} :=
    ⟨hz_rep, (cd.isAnalytic_repVq.2.1 hz_rep).1, hz_d⟩
  exact localGraphs_localBiholomorph hqn (isOpen_polydisc cd.r') (isOpen_polydisc cd.r'')
    cd.isAnalytic_repVq.2.1 cd.holo_d.continuousOn cd.local_graphs z hz_reg

/-- Surjectivity `projFirst q '' cd.repVq = cd.U'` for any `cd : CoverData n q V` with `q ≤ n`. -/
theorem coverData_projFirst_image {n q : ℕ} (hqn : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) :
    projFirst q '' cd.repVq = cd.U' :=
  localGraphs_projFirst_image hqn cd.hr'_pos cd.hμ_pos cd.isAnalytic_repVq.2.1
    cd.isProper_proj cd.holo_d cd.d_not_ident_zero cd.local_graphs

end Catlin.Cited
