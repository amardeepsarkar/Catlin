import Catlin.Standard.AnalyticGeometry.Cover.MultiBranchDiscriminant

/-!
# Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly

Full assembly of the Local Parametrization Theorem (`Catlin.Cited.analyticCover_core_lt`) from
`MultiBranchDiscriminant.multi_branch_cover_disjoint`, polydisc shrinking into `W₀`, and the
covering-map / complex-manifold derivations in `Catlin.Standard.AnalyticGeometry.AnalyticCover`.

Supporting infrastructure for `pf-p10-cover-assembly` and `rm-analyticCover_core_lt`.

## Main declarations

* `assemble_cover_from_local_graphs`: derives closedness, `IsCoveringMap`, `Fin μ` fibre
  equivalences, `IsComplexManifoldAt q`, and local holomorphic inverse charts from local graph
  decompositions.
* `analyticCover_core_lt_std` (target of `pf-p10-cover-assembly` and `rm-analyticCover_core_lt`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Cover.PrimeCover
open Catlin.Standard.AnalyticGeometry.Cover.MultiBranchDiscriminant

namespace Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly

/-- Discharges relative closedness, `IsCoveringMap`, `Fin μ` fibre bijections,
`IsComplexManifoldAt q`, and local single-sheet inverse charts from local holomorphic graph data. -/
theorem assemble_cover_from_local_graphs {n q μ : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    {repV : Set (Cn n)} {d : Cn q → ℂ} {V : SetGerm0 n} {W₀ : Set (Cn n)}
    (hr' : ∀ i : Fin q, 0 < r' i)
    (hr'' : ∀ j : Fin (n - q), 0 < r'' j)
    (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV)
    (hGerm : SetGerm.ofSet repV = V)
    (hSubW₀ : cylinderSet (polydisc r') (polydisc r'') ⊆ W₀)
    (hμ : 1 ≤ μ)
    (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0)
    (hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} => (⟨projFirst q x.1, x.2.2⟩ : polydisc r')))
    (hFiber0 : repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)})
    (hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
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
  have hClosed : IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
      Set (cylinderSet (polydisc r') (polydisc r''))) :=
    isAnalyticSet_isClosed_subtype hAna
  have hCovAll := localGraphs_isEvenlyCovered hqn (isOpen_polydisc r') (isOpen_polydisc r'')
    hAna.2.1 hd_holo.continuousOn (fun w' hw' hdw' => by
      obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ :=
        hGraphs w' hw' hdw'
      exact ⟨N, hNo, hw'N, hNU', g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep_eq⟩)
  have hBihol := localGraphs_localBiholomorph hqn (isOpen_polydisc r') (isOpen_polydisc r'')
    hAna.2.1 hd_holo.continuousOn hGraphs
  refine ⟨hr', hr'', hAna, hClosed, hGerm, hSubW₀, hμ, hd_holo, hd_ne, hProper, hFiber0, hGraphs,
    hCovAll.2.1, hCovAll.2.2.1, fun z hz => ?_⟩
  obtain ⟨hMan, _, W, O, _, φ, _, hWo, hzW, _, _, hOo, hpfO, hOU', _, _, _, _, _,
    hφ_diff, _, himg, _, _, hleft, hright⟩ := hBihol z hz
  exact ⟨hMan, W, O, φ, hWo, hzW, hOo, hpfO, hOU', hφ_diff, himg, hleft, hright⟩

/-- Local parametrization (analytic cover) in the non-trivial case `1 ≤ q < n`
(`pf-p10-cover-assembly` target, matching `Catlin.Cited.analyticCover_core_lt`). -/
theorem analyticCover_core_lt_std {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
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
  obtain ⟨r', r'', repV, μ, d, hr', hr'', hAna, hGerm, hμ, hd_holo, hd_ne,
      _, hProper, hFiber0, hGraphs⟩ :=
    multi_branch_cover_disjoint hq_pos hq_lt hV hIso
  have h0repV : (0 : Cn n) ∈ repV :=
    (hFiber0.symm ▸ Set.mem_singleton (0 : Cn n)).1
  have hProper' := (isProperMap_rep_iff hAna.2.1).mp hProper
  obtain ⟨r'₁, r''₁, hr'₁, hr''₁, hr'₁_le, _, hCyl₁_sub, hAna₁, hGerm₁, hd_ne₁,
      hProper₁, hFiber0₁, hGraphs₁⟩ :=
    analyticCover_shrink hq_lt.le hr' hr'' hAna h0repV hμ hd_holo hd_ne hProper' hFiber0 hGraphs hW₀
  exact ⟨r'₁, r''₁, repV ∩ cylinderSet (polydisc r'₁) (polydisc r''₁), μ, d,
    assemble_cover_from_local_graphs hq_lt.le hr'₁ hr''₁ hAna₁ (hGerm₁.trans hGerm) hCyl₁_sub hμ
      (hd_holo.mono fun u hu i => lt_of_lt_of_le (hu i) (hr'₁_le i)) hd_ne₁
      ((isProperMap_rep_iff hAna₁.2.1).mpr hProper₁) hFiber0₁ hGraphs₁⟩

end Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
