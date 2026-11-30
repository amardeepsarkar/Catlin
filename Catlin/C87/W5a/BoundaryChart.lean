import Mathlib
import Catlin.C87.W5a.AdaptedFrame

/-!
# Catlin.C87.W5a.BoundaryChart

Admissible boundary charts `𝒱 = (W, V, Φ, L)` at `z₀ ∈ bΩ` (Definition 15.18, Catlin 1987, §2):
* `TangentialSpace d = EuclideanSpace ℝ (Fin d)` (`ℝ^d`) and
  `ChartSpace n = TangentialSpace (2 * n - 1) × ℝ` (`y = (x, r)`).
* `BoundaryChart S z₀` (`[pde:def:boundary-chart]`): open `W ⊆ S.Nhd`, `C^∞` diffeomorphism
  `Φ : W → Φ(W)` onto an open subset of `ChartSpace n` with inverse `Φinv` and `(Φ z).2 = S.r z`,
  strongly adapted frame `L` on `W`, and open `V ∋ z₀` with `closure V` compact and `⊆ W`.
* Derived diffeomorphism, domain/boundary image, `V`-shrinking (`shrink_V`), and `W`-restriction
  (`restrict_W`) lemmas.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87

/-- Tangential Euclidean space `ℝ^d` (`L²`-normed `EuclideanSpace ℝ (Fin d)`). -/
abbrev TangentialSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- Boundary-flattened chart space `ℝ^{2n-1} × ℝ` with coordinates `y = (x, r)`. -/
abbrev ChartSpace (n : ℕ) : Type :=
  TangentialSpace (2 * n - 1) × ℝ

section Charts

variable {n : ℕ}

/-- [pde:def:boundary-chart] Admissible boundary chart `𝒱 = (W, V, Φ, L)` at a boundary point
`z₀ ∈ bΩ`: `W ⊆ S.Nhd` is an open neighbourhood, `Φ : W → Φ(W) ⊆ ℝ^{2n-1} × ℝ` is a `C^∞`
diffeomorphism onto an open set with inverse `Φinv` and last coordinate `(Φ z).2 = S.r z`,
`L` is a strongly adapted frame on `W`, and `V ∋ z₀` is open with `closure V ⊆ W` compact. -/
structure BoundaryChart (S : Setting n) (z₀ : Cn n) where
  W : Set (Cn n)
  V : Set (Cn n)
  Φ : Cn n → ChartSpace n
  Φinv : ChartSpace n → Cn n
  L : Fin n → VField n
  hz₀ : z₀ ∈ frontier S.Ω
  isOpen_W : IsOpen W
  W_sub : W ⊆ S.Nhd
  isOpen_image : IsOpen (Φ '' W)
  smooth_Φ : ContDiffOn ℝ ∞ Φ W
  smooth_Φinv : ContDiffOn ℝ ∞ Φinv (Φ '' W)
  left_inv : ∀ z ∈ W, Φinv (Φ z) = z
  last_eq_r : ∀ z ∈ W, (Φ z).2 = S.r z
  adapted : AdaptedFrame S W L
  isOpen_V : IsOpen V
  z₀_mem_V : z₀ ∈ V
  compact_clV : IsCompact (closure V)
  clV_sub_W : closure V ⊆ W

namespace BoundaryChart

variable {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)

theorem V_sub_W : chart.V ⊆ chart.W :=
  subset_closure.trans chart.clV_sub_W

theorem z₀_mem_W : z₀ ∈ chart.W :=
  chart.V_sub_W chart.z₀_mem_V

theorem V_sub_Nhd : chart.V ⊆ S.Nhd :=
  chart.V_sub_W.trans chart.W_sub

theorem mapsTo_Φ : Set.MapsTo chart.Φ chart.W (chart.Φ '' chart.W) :=
  Set.mapsTo_image chart.Φ chart.W

theorem mapsTo_Φinv : Set.MapsTo chart.Φinv (chart.Φ '' chart.W) chart.W := by
  rintro _ ⟨z, hz, rfl⟩
  rw [chart.left_inv z hz]
  exact hz

theorem right_inv {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    chart.Φ (chart.Φinv y) = y := by
  rcases hy with ⟨z, hz, rfl⟩
  rw [chart.left_inv z hz]

theorem injOn_Φ : Set.InjOn chart.Φ chart.W := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [← chart.left_inv z₁ hz₁, ← chart.left_inv z₂ hz₂, heq]

theorem bijOn_Φ : Set.BijOn chart.Φ chart.W (chart.Φ '' chart.W) :=
  chart.injOn_Φ.bijOn_image

theorem r_Φinv {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    S.r (chart.Φinv y) = y.2 := by
  rcases hy with ⟨z, hz, rfl⟩
  rw [chart.left_inv z hz, chart.last_eq_r z hz]

theorem snd_Φ_z₀ : (chart.Φ z₀).2 = 0 := by
  rw [chart.last_eq_r z₀ chart.z₀_mem_W]
  exact (S.isDef.frontier_iff z₀).mp chart.hz₀

/-- `Φ(W ∩ Ω) = Φ(W) ∩ {r < 0}` (`pde:def:boundary-chart`). -/
theorem image_inter_Ω :
    chart.Φ '' (chart.W ∩ S.Ω) = chart.Φ '' chart.W ∩ {y : ChartSpace n | y.2 < 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzW, hzΩ⟩, rfl⟩
    refine ⟨⟨z, hzW, rfl⟩, ?_⟩
    change (chart.Φ z).2 < 0
    rw [chart.last_eq_r z hzW]
    exact (S.isDef.mem_iff z).mp hzΩ
  · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
    refine ⟨z, ⟨hzW, (S.isDef.mem_iff z).mpr ?_⟩, rfl⟩
    change (chart.Φ z).2 < 0 at hy
    rwa [chart.last_eq_r z hzW] at hy

/-- `Φ(W ∩ Ω̄) = Φ(W) ∩ {r ≤ 0}` (`pde:def:boundary-chart`). -/
theorem image_inter_closure :
    chart.Φ '' (chart.W ∩ closure S.Ω) = chart.Φ '' chart.W ∩ {y : ChartSpace n | y.2 ≤ 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzW, hzcl⟩, rfl⟩
    refine ⟨⟨z, hzW, rfl⟩, ?_⟩
    change (chart.Φ z).2 ≤ 0
    rw [chart.last_eq_r z hzW]
    exact (S.mem_closure_iff z).mp hzcl
  · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
    refine ⟨z, ⟨hzW, (S.mem_closure_iff z).mpr ?_⟩, rfl⟩
    change (chart.Φ z).2 ≤ 0 at hy
    rwa [chart.last_eq_r z hzW] at hy

/-- `Φ(W ∩ bΩ) = Φ(W) ∩ {r = 0}` (`pde:def:boundary-chart`). -/
theorem image_inter_frontier :
    chart.Φ '' (chart.W ∩ frontier S.Ω) = chart.Φ '' chart.W ∩ {y : ChartSpace n | y.2 = 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzW, hzf⟩, rfl⟩
    refine ⟨⟨z, hzW, rfl⟩, ?_⟩
    change (chart.Φ z).2 = 0
    rw [chart.last_eq_r z hzW]
    exact (S.isDef.frontier_iff z).mp hzf
  · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
    refine ⟨z, ⟨hzW, (S.isDef.frontier_iff z).mpr ?_⟩, rfl⟩
    change (chart.Φ z).2 = 0 at hy
    rwa [chart.last_eq_r z hzW] at hy

theorem isCompact_image_clV : IsCompact (chart.Φ '' closure chart.V) :=
  chart.compact_clV.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono chart.clV_sub_W)

/-- Shrinking `V` (`pde:def:boundary-chart`): if `V'` is open with `z₀ ∈ V'` and
`closure V' ⊆ chart.V`, then `(W, V', Φ, L)` is again an admissible boundary chart at `z₀`. -/
def shrink_V {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀' : z₀ ∈ V')
    (hcl : closure V' ⊆ chart.V) : BoundaryChart S z₀ :=
  have hcl_sub : closure V' ⊆ closure chart.V := hcl.trans subset_closure
  { chart with
    V := V'
    isOpen_V := hV'
    z₀_mem_V := hz₀'
    compact_clV := chart.compact_clV.of_isClosed_subset isClosed_closure hcl_sub
    clV_sub_W := hcl_sub.trans chart.clV_sub_W }

/-- Restricting `W` to a smaller open neighbourhood `W' ⊆ chart.W` containing `closure chart.V`. -/
def restrict_W {W' : Set (Cn n)} (hW' : IsOpen W') (hsub : W' ⊆ chart.W)
    (hcl : closure chart.V ⊆ W') : BoundaryChart S z₀ :=
  have himg_eq : chart.Φ '' W' = chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' W' := by
    ext y
    constructor
    · rintro ⟨z, hzW', rfl⟩
      refine ⟨⟨z, hsub hzW', rfl⟩, ?_⟩
      change chart.Φinv (chart.Φ z) ∈ W'
      rw [chart.left_inv z (hsub hzW')]
      exact hzW'
    · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change chart.Φinv (chart.Φ z) ∈ W' at hy
      rwa [chart.left_inv z hzW] at hy
  have himg_open : IsOpen (chart.Φ '' W') := by
    rw [himg_eq]
    exact chart.smooth_Φinv.continuousOn.isOpen_inter_preimage chart.isOpen_image hW'
  { chart with
    W := W'
    isOpen_W := hW'
    W_sub := hsub.trans chart.W_sub
    isOpen_image := himg_open
    smooth_Φ := chart.smooth_Φ.mono hsub
    smooth_Φinv := chart.smooth_Φinv.mono (Set.image_mono hsub)
    left_inv := fun z hz => chart.left_inv z (hsub hz)
    last_eq_r := fun z hz => chart.last_eq_r z (hsub hz)
    adapted := chart.adapted.mono hW' hsub
    clV_sub_W := hcl }

end BoundaryChart

end Charts

end Catlin.C87
