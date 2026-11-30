import Catlin.Standard.Psh.PshHessian

/-!
# Catlin.Standard.Psh.W9Psh

General `[-\infty, +\infty)` (`EReal`) plurisubharmonicity on open subsets `U ⊆ ℂᴺ` (Hörmander,
*An Introduction to Complex Analysis in Several Variables*, 3rd ed., §1.6 and §2.6):

1. **Intrinsic `EReal` plurisubharmonicity on `U ⊆ ℂᴺ` (`IsERealPshOn`, `IsProperERealPshOn`):**
   upper semicontinuity, `< ⊤`, and the circle sub-mean-value inequality against continuous real
   majorants on `[0, 2π]` along closed complex discs in `U` (Hörmander Def. 1.6.1, Thm. 1.6.3,
   Def. 2.6.1), matching verbatim on `U = Set.univ` the 4-conjunct predicate of
   `Catlin.C83.W9.logPsh` (`Catlin/C83/W9b/LogPsh.lean`).
2. **`C⁰` and `C²` complex Hessian equivalences (`found:W9-psh`(a)):**
   for continuous `u : Cn N → ℝ` on `U`, `CConvexGromov.IsContinuousPSH U u`,
   `IsERealPshOn U (fun z => (u z : EReal))`, and `IsProperERealPshOn U (fun z => (u z : EReal))`
   coincide; for `C²` real `u` on open `U ⊆ ℂᴺ`, all three are equivalent to
   `∀ z ∈ U, ∀ v : Cn N, 0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re`
   (`Catlin.C84.IsPshOn U u` and `∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef`).
3. **Polar-locus identity principle on connected components (`IsOpen U`):**
   for any `φ` satisfying `IsERealPshOn U φ` on open `U ⊆ ℂᴺ`, `{z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥}`
   is clopen in `U`; hence on every connected component `connectedComponentIn U z` (`z ∈ U`),
   either `φ ≡ ⊥` or `φ` is proper plurisubharmonic with `{φ ≠ ⊥}` dense in that component.
4. **Decreasing pointwise limits (`found:W9-psh`(b)):**
   if `φ_seq : ℕ → Cn N → EReal` is a decreasing sequence of plurisubharmonic functions on `U`
   converging pointwise on `U` to `φ` (in particular `φ z = ⨅ m, φ_seq m z`), then `φ` satisfies
   `IsERealPshOn U φ`, and on every connected component of open `U`, either `φ ≡ ⊥` or `φ` is
   proper plurisubharmonic (with `{φ ≠ ⊥}` dense).

This module has zero `Catlin.Cited` imports and serves as the shared `Catlin/Standard/Psh/`
foundation for `found:W9-psh` (`Catlin.Cited.W9Psh`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Standard.Psh

/-! ## 1. `[-\infty, +\infty)` (`EReal`) plurisubharmonicity on subsets of `ℂᴺ` -/

section Defs

/-- General `[-\infty, +\infty)` (`EReal`) plurisubharmonicity on `U ⊆ ℂᴺ` in Hörmander's sense
(Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., Def. 1.6.1,
Thm. 1.6.3, and Def. 2.6.1, permitting `φ ≡ ⊥` on connected components):
`φ` is upper semicontinuous on `U`, satisfies `φ z < ⊤` for all `z ∈ U`, and obeys the circle
sub-mean-value inequality against every continuous real majorant `g` on `[0, 2π]` along every
closed complex disc `{a + ζ • b : ‖ζ‖ ≤ 1} ⊆ U`. -/
def IsERealPshOn {N : ℕ} (U : Set (Cn N)) (φ : Cn N → EReal) : Prop :=
  UpperSemicontinuousOn φ U ∧
    (∀ z ∈ U, φ z < ⊤) ∧
    ∀ (a b : Cn N), (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ U) →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal)

/-- Proper `[-\infty, +\infty)` (`EReal`) plurisubharmonicity on `U ⊆ ℂᴺ`: `φ` satisfies
`IsERealPshOn U φ` and is not identically `-∞` (`⊥`) on any connected component
`connectedComponentIn U z` (`z ∈ U`) of `U`. -/
def IsProperERealPshOn {N : ℕ} (U : Set (Cn N)) (φ : Cn N → EReal) : Prop :=
  IsERealPshOn U φ ∧ ∀ z ∈ U, ∃ w ∈ connectedComponentIn U z, φ w ≠ ⊥

theorem IsProperERealPshOn.isERealPshOn {N : ℕ} {U : Set (Cn N)} {φ : Cn N → EReal}
    (h : IsProperERealPshOn U φ) : IsERealPshOn U φ :=
  h.1

theorem IsERealPshOn.mono {N : ℕ} {V U : Set (Cn N)} {φ : Cn N → EReal}
    (hVU : V ⊆ U) (h : IsERealPshOn U φ) : IsERealPshOn V φ :=
  ⟨h.1.mono hVU, fun z hz => h.2.1 z (hVU hz),
    fun a b hdisc g hg hmaj => h.2.2 a b (fun ζ hζ => hVU (hdisc ζ hζ)) g hg hmaj⟩

@[simp] theorem isERealPshOn_empty {N : ℕ} (φ : Cn N → EReal) :
    IsERealPshOn (∅ : Set (Cn N)) φ :=
  ⟨fun _ hx => False.elim hx, fun _ hz => False.elim hz,
    fun _ _ hdisc => False.elim (hdisc 0 (by simp))⟩

@[simp] theorem isProperERealPshOn_empty {N : ℕ} (φ : Cn N → EReal) :
    IsProperERealPshOn (∅ : Set (Cn N)) φ :=
  ⟨isERealPshOn_empty φ, fun _ hz => False.elim hz⟩

theorem isERealPshOn_const_bot {N : ℕ} (U : Set (Cn N)) :
    IsERealPshOn U (fun _ => (⊥ : EReal)) :=
  ⟨continuousOn_const.upperSemicontinuousOn, fun _ _ => bot_lt_top,
    fun _ _ _ _ _ _ => bot_le⟩

/-- Unfolded characterization of `IsERealPshOn Set.univ φ` on `ℂᴺ`. -/
theorem isERealPshOn_univ_iff {N : ℕ} {φ : Cn N → EReal} :
    IsERealPshOn Set.univ φ ↔
      UpperSemicontinuous φ ∧
        (∀ z : Cn N, φ z < ⊤) ∧
        ∀ (a b : Cn N) (g : ℝ → ℝ),
          ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
          (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
          φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) := by
  constructor
  · rintro ⟨husc, hlt, hmaj⟩
    exact ⟨upperSemicontinuousOn_univ_iff.mp husc, fun z => hlt z (Set.mem_univ z),
      fun a b g hg hm => hmaj a b (fun _ _ => Set.mem_univ _) g hg hm⟩
  · rintro ⟨husc, hlt, hmaj⟩
    exact ⟨upperSemicontinuousOn_univ_iff.mpr husc, fun z _ => hlt z,
      fun a b _ g hg hm => hmaj a b g hg hm⟩

/-- On a preconnected set `U ⊆ ℂᴺ`, `IsERealPshOn U φ` upgrades to `IsProperERealPshOn U φ` as soon
as `φ w ≠ ⊥` at a single point `w ∈ U`. -/
theorem isProperERealPshOn_of_isPreconnected {N : ℕ} {U : Set (Cn N)}
    (hconn : IsPreconnected U) {φ : Cn N → EReal}
    (hpsh : IsERealPshOn U φ) (hne : ∃ w ∈ U, φ w ≠ ⊥) :
    IsProperERealPshOn U φ := by
  refine ⟨hpsh, fun z hz => ?_⟩
  rw [hconn.connectedComponentIn hz]
  exact hne

/-- On `U = Set.univ`, `IsProperERealPshOn Set.univ φ` is equivalent verbatim to the 4-conjunct
plurisubharmonicity predicate in `Catlin.C83.W9.logPsh` (`Catlin/C83/W9b/LogPsh.lean`). -/
theorem isProperERealPshOn_univ_iff {N : ℕ} {φ : Cn N → EReal} :
    IsProperERealPshOn Set.univ φ ↔
      UpperSemicontinuous φ ∧
        (∀ z : Cn N, φ z < ⊤) ∧
        (∃ z : Cn N, φ z ≠ ⊥) ∧
        ∀ (a b : Cn N) (g : ℝ → ℝ),
          ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
          (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
          φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) := by
  constructor
  · rintro ⟨hpsh, hcomp⟩
    rw [isERealPshOn_univ_iff] at hpsh
    obtain ⟨w, _, hw⟩ := hcomp 0 (Set.mem_univ 0)
    exact ⟨hpsh.1, hpsh.2.1, ⟨w, hw⟩, hpsh.2.2⟩
  · rintro ⟨husc, hlt, ⟨w, hw⟩, hmaj⟩
    exact isProperERealPshOn_of_isPreconnected isPreconnected_univ
      (isERealPshOn_univ_iff.mpr ⟨husc, hlt, hmaj⟩) ⟨w, Set.mem_univ w, hw⟩

end Defs

/-! ## 2. Part (a): `C⁰` Sub-Mean-Value Bridge and `C²` Complex Hessian Equivalences -/

section PartA

private theorem upperSemicontinuousOn_coe_of_continuousOn {X : Type*} [TopologicalSpace X]
    {U : Set X} {u : X → ℝ} (hu : ContinuousOn u U) :
    UpperSemicontinuousOn (fun z => (u z : EReal)) U := by
  intro x hx y hlt
  induction y with
  | bot => exact absurd hlt not_lt_bot
  | top => exact Filter.Eventually.of_forall fun _ => EReal.coe_lt_top _
  | coe r =>
      have hux : u x < r := EReal.coe_lt_coe_iff.mp hlt
      exact ((hu x hx).eventually (Iio_mem_nhds hux)).mono fun _ hx' =>
        EReal.coe_lt_coe_iff.mpr hx'

/-- Finite real functions coerced to `EReal` are never `⊥`, so `IsProperERealPshOn` and
`IsERealPshOn` coincide unconditionally for `z ↦ (u z : EReal)`. -/
theorem isProperERealPshOn_coe_iff_isERealPshOn {N : ℕ} {U : Set (Cn N)} {u : Cn N → ℝ} :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔ IsERealPshOn U (fun z => (u z : EReal)) :=
  ⟨fun h => h.1, fun h => ⟨h, fun z hz => ⟨z, mem_connectedComponentIn hz, EReal.coe_ne_bot _⟩⟩⟩

/-- For any continuous real function `u : Cn N → ℝ` on `U`, closed-disc sub-mean-value
plurisubharmonicity `CConvexGromov.IsContinuousPSH U u` is equivalent to
`IsERealPshOn U (fun z => (u z : EReal))`. -/
theorem isContinuousPSH_iff_isERealPshOn {N : ℕ} {U : Set (Cn N)} {u : Cn N → ℝ}
    (hu : ContinuousOn u U) :
    CConvexGromov.IsContinuousPSH U u ↔ IsERealPshOn U (fun z => (u z : EReal)) := by
  constructor
  · intro hpsh
    refine ⟨upperSemicontinuousOn_coe_of_continuousOn hu, fun _ _ => EReal.coe_lt_top _, ?_⟩
    intro a b hdisc g hg_cont hmaj
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hua := hpsh.2 a b hdisc
    have hu_int : IntervalIntegrable
        (fun θ : ℝ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) volume 0 (2 * Real.pi) :=
      CConvexGromov.intervalIntegrable_comp_circleDiscMap hu hdisc
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc hpi_pos.le hg_cont
    have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
      intervalIntegral.integral_mono_on hpi_pos.le hu_int hg_int fun θ hθ =>
        EReal.coe_le_coe_iff.mp (hmaj θ hθ)
    exact EReal.coe_le_coe_iff.mpr
      (hua.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi_pos.le)))
  · intro hpsh
    refine ⟨hu, fun a b hdisc => ?_⟩
    let g : ℝ → ℝ := fun θ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (CConvexGromov.continuous_comp_circleDiscMap hu hdisc).continuousOn
    exact EReal.coe_le_coe_iff.mp (hpsh.2.2 a b hdisc g hg_cont fun _ _ => le_rfl)

/-- For any continuous real function `u : Cn N → ℝ` on `U`, `CConvexGromov.IsContinuousPSH U u`
is equivalent to `IsProperERealPshOn U (fun z => (u z : EReal))`. -/
theorem isContinuousPSH_iff_isProperERealPshOn {N : ℕ} {U : Set (Cn N)} {u : Cn N → ℝ}
    (hu : ContinuousOn u U) :
    CConvexGromov.IsContinuousPSH U u ↔ IsProperERealPshOn U (fun z => (u z : EReal)) :=
  (isContinuousPSH_iff_isERealPshOn hu).trans isProperERealPshOn_coe_iff_isERealPshOn.symm

/-- Constant real functions are proper `EReal` plurisubharmonic on any set `U ⊆ ℂᴺ`. -/
theorem isProperERealPshOn_const_coe {N : ℕ} (U : Set (Cn N)) (c : ℝ) :
    IsProperERealPshOn U (fun _ => (c : EReal)) :=
  (isContinuousPSH_iff_isProperERealPshOn continuousOn_const).mp
    (CConvexGromov.isContinuousPSH_const U c)

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsProperERealPshOn` form): a real `C²` function `u` on an
open set `U ⊆ ℂᴺ` satisfies `IsProperERealPshOn U (fun z => (u z : EReal))` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re := by
  rw [← isContinuousPSH_iff_isProperERealPshOn hu.continuousOn, isContinuousPSH_iff_isPshOn hU hu]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsERealPshOn` form): a real `C²` function `u` on an open
set `U ⊆ ℂᴺ` satisfies `IsERealPshOn U (fun z => (u z : EReal))` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isERealPshOn_coe_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re :=
  isProperERealPshOn_coe_iff_isERealPshOn.symm.trans
    (isProperERealPshOn_coe_iff_hessian_sum_nonneg hU hu)

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsContinuousPSH` form): a real `C²` function `u` on an
open set `U ⊆ ℂᴺ` satisfies `CConvexGromov.IsContinuousPSH U u` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isContinuousPSH_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    CConvexGromov.IsContinuousPSH U u ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re := by
  rw [isContinuousPSH_iff_isPshOn hU hu]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- Equivalence between `IsProperERealPshOn U (fun z => (u z : EReal))` and `Catlin.C84.IsPshOn U u`
for real `C²` functions `u` on open `U ⊆ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔ C84.IsPshOn U u :=
  (isContinuousPSH_iff_isProperERealPshOn hu.continuousOn).symm.trans
    (isContinuousPSH_iff_isPshOn hU hu)

/-- Equivalence between `IsProperERealPshOn U (fun z => (u z : EReal))` and
`∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef` for real `C²` functions `u` on open
`U ⊆ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_complexHessian_posSemidef {N : ℕ} {U : Set (Cn N)}
    (hU : IsOpen U) {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, (DF78.complexHessian u z).PosSemidef :=
  (isContinuousPSH_iff_isProperERealPshOn hu.continuousOn).symm.trans
    (isContinuousPSH_iff_complexHessian_posSemidef hU hu)

/-- Global `ℂᴺ` constructor for `IsProperERealPshOn Set.univ` from `ContDiff ℝ 2 u` and
nonnegativity of the complex Hessian quadratic form (`c83:aux:W9-log-psh` Step 2). -/
theorem isProperERealPshOn_univ_of_contDiff_hessian_nonneg {N : ℕ} {u : Cn N → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hhess : ∀ z v : Cn N,
      0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re) :
    IsProperERealPshOn Set.univ (fun z => (u z : EReal)) :=
  (isProperERealPshOn_coe_iff_hessian_sum_nonneg isOpen_univ hu.contDiffOn).mpr fun z _ v =>
    hhess z v

end PartA

/-! ## 3. Polar-Locus Identity Principle on Connected Components (`IsOpen U`) -/

section PolarIdentity

private theorem eventually_lt_comp_circleDiscMap {N : ℕ} {U : Set (Cn N)} {φ : Cn N → EReal}
    (husc : UpperSemicontinuousOn φ U) {a b : Cn N}
    (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ U)
    {θ : ℝ} {y : EReal}
    (hlt : φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) < y) :
    ∀ᶠ t : ℝ in 𝓝 θ, φ (a + Complex.exp ((t : ℂ) * Complex.I) • b) < y := by
  let γ : ℝ → Cn N := fun t => a + Complex.exp ((t : ℂ) * Complex.I) • b
  have hγ_mem : ∀ t : ℝ, γ t ∈ U := CConvexGromov.circleDiscMap_mem hdisc
  have hγ_tend : Filter.Tendsto γ (𝓝 θ) (𝓝[U] (γ θ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      ((CConvexGromov.continuous_circleDiscMap a b).tendsto θ)
      (Filter.Eventually.of_forall hγ_mem)
  exact hγ_tend.eventually (husc (γ θ) (hγ_mem θ) y hlt)

/-- An upper semicontinuous function `< ⊤` on `U` is bounded above by a finite real constant along
every closed-disc boundary circle in `U`. -/
private theorem exists_real_upper_bound_on_circle {N : ℕ} {U : Set (Cn N)} {φ : Cn N → EReal}
    (husc : UpperSemicontinuousOn φ U) (hlt_top : ∀ z ∈ U, φ z < ⊤)
    {a b : Cn N} (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ U) :
    ∃ M : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (M : EReal) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let γ : ℝ → Cn N := fun t => a + Complex.exp ((t : ℂ) * Complex.I) • b
  have h_ex : ∀ θ : ℝ, ∃ m : ℕ, φ (γ θ) < ((m : ℕ) : EReal) := by
    intro θ
    have htop := hlt_top (γ θ) (CConvexGromov.circleDiscMap_mem hdisc θ)
    rcases eq_bot_or_bot_lt (φ (γ θ)) with hbot | hbot_lt
    · refine ⟨0, ?_⟩
      rw [hbot]
      exact bot_lt_iff_ne_bot.mpr (by simp)
    · lift φ (γ θ) to ℝ using ⟨htop.ne, hbot_lt.ne'⟩ with r hr
      obtain ⟨m, hm⟩ := exists_nat_gt r
      exact ⟨m, EReal.coe_lt_coe_iff.mpr hm⟩
  choose mOf hmOf using h_ex
  let V : ℝ → Set ℝ := fun θ => {t : ℝ | φ (γ t) < ((mOf θ : ℕ) : EReal)}
  have hV : ∀ θ ∈ S, V θ ∈ 𝓝[S] θ := fun θ _ =>
    nhdsWithin_le_nhds (eventually_lt_comp_circleDiscMap husc hdisc (hmOf θ))
  obtain ⟨t_fin, _, hcov⟩ := isCompact_Icc.elim_nhdsWithin_subcover V hV
  refine ⟨((t_fin.sup mOf : ℕ) : ℝ), fun θ hθ => ?_⟩
  rcases Set.mem_iUnion₂.mp (hcov hθ) with ⟨x, hx_mem, hθ_Vx⟩
  have hle_nat : (mOf x : ℝ) ≤ ((t_fin.sup mOf : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup hx_mem)
  exact (le_of_lt hθ_Vx).trans (EReal.coe_le_coe_iff.mpr hle_nat)

/-- For open `U ⊆ ℂᴺ`, the set `{z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥}` where `φ` vanishes identically to
`-∞` on a neighbourhood is open. -/
private theorem isOpen_eventually_eq_bot {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    (φ : Cn N → EReal) :
    IsOpen {z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzU, hbot⟩
  have hU_nhds : U ∈ 𝓝 z := hU.mem_nhds hzU
  have h_ev_nhds : ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y, φ w = ⊥ := eventually_eventually_nhds.mpr hbot
  filter_upwards [hU_nhds, h_ev_nhds] with y hyU hybot
  exact ⟨hyU, hybot⟩

/-- Sub-mean-value clopenness of the polar interior: if `IsOpen U` and `IsERealPshOn U φ`, then
`{z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥}` is closed in `U`. -/
private theorem inter_closure_eventually_eq_bot_subset {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {φ : Cn N → EReal} (hpsh : IsERealPshOn U φ) :
    U ∩ closure {z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥} ⊆ {z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥} := by
  let W : Set (Cn N) := {z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥}
  rintro z₀ ⟨hz₀U, hz₀_cl⟩
  obtain ⟨R, hR_pos, hball_R⟩ := Metric.isOpen_iff.mp hU z₀ hz₀U
  let r : ℝ := R / 4
  have hr_pos : 0 < r := by positivity
  obtain ⟨x₀, hx₀_ball, hx₀_W⟩ :=
    mem_closure_iff.mp hz₀_cl (Metric.ball z₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  obtain ⟨ε, hε_pos, hball_ε⟩ := Metric.eventually_nhds_iff_ball.mp hx₀_W.2
  refine ⟨hz₀U, Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hr_pos) fun a ha_ball => ?_⟩
  have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • (x₀ - a) ∈ U := by
    intro ζ hζ
    apply hball_R
    rw [Metric.mem_ball, dist_eq_norm]
    have ha_norm : ‖a - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball
    have hx_norm : ‖x₀ - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_ball
    have hxa : ‖x₀ - a‖ < 2 * r := by
      calc ‖x₀ - a‖ = ‖(x₀ - z₀) - (a - z₀)‖ := by abel_nf
        _ ≤ ‖x₀ - z₀‖ + ‖a - z₀‖ := norm_sub_le _ _
        _ < r + r := add_lt_add hx_norm ha_norm
        _ = 2 * r := by ring
    calc ‖a + ζ • (x₀ - a) - z₀‖
        = ‖(a - z₀) + ζ • (x₀ - a)‖ := by abel_nf
      _ ≤ ‖a - z₀‖ + ‖ζ • (x₀ - a)‖ := norm_add_le _ _
      _ = ‖a - z₀‖ + ‖ζ‖ * ‖x₀ - a‖ := by rw [norm_smul]
      _ ≤ ‖a - z₀‖ + 1 * ‖x₀ - a‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hζ (norm_nonneg _))
      _ < r + 1 * (2 * r) := by linarith
      _ < R := by dsimp [r]; linarith
  let γ : ℝ → Cn N := fun θ => a + Complex.exp ((θ : ℂ) * Complex.I) • (x₀ - a)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_cont : ContinuousAt γ 0 := (CConvexGromov.continuous_circleDiscMap a (x₀ - a)).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.continuousAt_iff.mp hγ_cont ε hε_pos
  let δ : ℝ := min δ₀ Real.pi
  have hδ_pos : 0 < δ := lt_min hδ₀_pos Real.pi_pos
  have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hγ_bot : ∀ θ : ℝ, 0 ≤ θ → θ < δ → φ (γ θ) = ⊥ := by
    intro θ hθ_nn hθ_lt
    have hθ_δ₀ : dist θ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_nn]
      exact lt_of_lt_of_le hθ_lt (min_le_left _ _)
    have hmem : γ θ ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, ← hγ0]
      exact hδ₀_ball hθ_δ₀
    exact hball_ε ( γ θ ) hmem
  obtain ⟨M, hM_bound⟩ := exists_real_upper_bound_on_circle hpsh.1 hpsh.2.1 hdisc
  by_contra hne_bot
  have ha_lt_top : φ a < ⊤ := hpsh.2.1 a (hball_R (Metric.ball_subset_ball (by dsimp [r]; linarith) ha_ball))
  have ha_gt_bot : ⊥ < φ a := bot_lt_iff_ne_bot.mpr hne_bot
  lift φ a to ℝ using ⟨ha_lt_top.ne, ha_gt_bot.ne'⟩ with r_val hr_val
  let K : ℝ := min M ((2 * Real.pi * (r_val - 1) - (2 * Real.pi - δ / 2) * M) / (δ / 2))
  have hK_le_M : K ≤ M := min_le_left _ _
  let g_K : ℝ → ℝ := fun θ => K + (M - K) * max 0 (min 1 ((θ - δ / 2) / (δ / 2)))
  have hg_K_cont : Continuous g_K := by
    refine continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.min ?_)))
    exact (continuous_id.sub continuous_const).div_const _
  have hmaj_K : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), φ (γ θ) ≤ (g_K θ : EReal) := by
    intro θ hθ
    rcases lt_or_ge θ δ with hθ_lt | hθ_ge
    · rw [hγ_bot θ hθ.1 hθ_lt]
      exact bot_le
    · have h1 : (1 : ℝ) ≤ (θ - δ / 2) / (δ / 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hmin : min (1 : ℝ) ((θ - δ / 2) / (δ / 2)) = 1 := min_eq_left h1
      have hg_eq : g_K θ = M := by
        dsimp [g_K]
        rw [hmin, max_eq_right zero_le_one]
        ring
      rw [hg_eq]
      exact hM_bound θ hθ
  have h_sub := hpsh.2.2 a (x₀ - a) hdisc g_K hg_K_cont.continuousOn hmaj_K
  rw [← hr_val] at h_sub
  have hr_le : r_val ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g_K θ :=
    EReal.coe_le_coe_iff.mp h_sub
  have h_int1 : (∫ θ in (0 : ℝ)..(δ / 2), g_K θ) ≤ (δ / 2) * K := by
    have hle1 : ∀ θ ∈ Set.Icc (0 : ℝ) (δ / 2), g_K θ ≤ K := by
      intro θ hθ
      have hq : (θ - δ / 2) / (δ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) (by positivity)
      have hmax : max (0 : ℝ) (min 1 ((θ - δ / 2) / (δ / 2))) = 0 :=
        max_eq_left (min_le_of_right_le hq)
      dsimp [g_K]
      rw [hmax, mul_zero, add_zero]
    calc (∫ θ in (0 : ℝ)..(δ / 2), g_K θ)
        ≤ ∫ _ in (0 : ℝ)..(δ / 2), K :=
          intervalIntegral.integral_mono_on (by positivity)
            (hg_K_cont.intervalIntegrable _ _) intervalIntegrable_const hle1
      _ = (δ / 2) * K := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h_int2 : (∫ θ in (δ / 2)..(2 * Real.pi), g_K θ) ≤ (2 * Real.pi - δ / 2) * M := by
    have hle2 : ∀ θ ∈ Set.Icc (δ / 2) (2 * Real.pi), g_K θ ≤ M := by
      intro θ _
      have hmax : max (0 : ℝ) (min 1 ((θ - δ / 2) / (δ / 2))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hmul : (M - K) * max (0 : ℝ) (min 1 ((θ - δ / 2) / (δ / 2))) ≤ M - K :=
        mul_le_of_le_one_right (by linarith) hmax
      dsimp [g_K]
      linarith
    calc (∫ θ in (δ / 2)..(2 * Real.pi), g_K θ)
        ≤ ∫ _ in (δ / 2)..(2 * Real.pi), M :=
          intervalIntegral.integral_mono_on (by linarith)
            (hg_K_cont.intervalIntegrable _ _) intervalIntegrable_const hle2
      _ = (2 * Real.pi - δ / 2) * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have h_split := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := δ / 2) (c := 2 * Real.pi)
    (hg_K_cont.intervalIntegrable _ _) (hg_K_cont.intervalIntegrable _ _)).symm
  have h_tot : (∫ θ in (0 : ℝ)..(2 * Real.pi), g_K θ) ≤
      (δ / 2) * K + (2 * Real.pi - δ / 2) * M := by
    rw [h_split]
    exact add_le_add h_int1 h_int2
  have hK_bound : (δ / 2) * K ≤
      2 * Real.pi * (r_val - 1) - (2 * Real.pi - δ / 2) * M := by
    have hmin_r : K ≤ (2 * Real.pi * (r_val - 1) - (2 * Real.pi - δ / 2) * M) / (δ / 2) :=
      min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hmin_r (by positivity : (0 : ℝ) ≤ δ / 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have h_avg_le : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), g_K θ) ≤ r_val - 1 := by
    have hsum_le : (∫ θ in (0 : ℝ)..(2 * Real.pi), g_K θ) ≤ 2 * Real.pi * (r_val - 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpi_pos.le)
    rwa [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  linarith

/-- Connected-component polar-locus dichotomy on an open set `U ⊆ ℂᴺ`: if `IsERealPshOn U φ`, then
on every connected component `C = connectedComponentIn U z` (`z ∈ U`), either `φ ≡ ⊥` on `C`, or
`φ` is proper plurisubharmonic on `C` and `{w | φ w ≠ ⊥}` meets every nonempty open subset of `C`
(i.e. `{w ∈ C | φ w ≠ ⊥}` is dense in `C`). -/
theorem eq_bot_or_isProperERealPshOn_and_dense_on_component {N : ℕ} {U : Set (Cn N)}
    (hU : IsOpen U) {φ : Cn N → EReal} (hpsh : IsERealPshOn U φ) {z : Cn N} (_hz : z ∈ U) :
    (∀ w ∈ connectedComponentIn U z, φ w = ⊥) ∨
      (IsProperERealPshOn (connectedComponentIn U z) φ ∧
        ∀ V : Set (Cn N), IsOpen V → (V ∩ connectedComponentIn U z).Nonempty →
          ∃ w ∈ V ∩ connectedComponentIn U z, φ w ≠ ⊥) := by
  let C : Set (Cn N) := connectedComponentIn U z
  by_cases hall : ∀ w ∈ C, φ w = ⊥
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨w₀, hw₀C, hw₀_ne⟩ := hall
    refine Or.inr ⟨isProperERealPshOn_of_isPreconnected isPreconnected_connectedComponentIn
      (hpsh.mono (connectedComponentIn_subset U z)) ⟨w₀, hw₀C, hw₀_ne⟩, ?_⟩
    intro V hV hVC_ne
    by_contra hnone
    push Not at hnone
    let W : Set (Cn N) := {x ∈ U | ∀ᶠ w in 𝓝 x, φ w = ⊥}
    have hW_open : IsOpen W := isOpen_eventually_eq_bot hU φ
    have hW_cl : U ∩ closure W ⊆ W := inter_closure_eventually_eq_bot_subset hU hpsh
    obtain ⟨x₁, hx₁V, hx₁C⟩ := hVC_ne
    have hC_open : IsOpen C := hU.connectedComponentIn
    have hx₁W : x₁ ∈ W := by
      refine ⟨connectedComponentIn_subset U z hx₁C, ?_⟩
      exact Filter.mem_of_superset ((hV.inter hC_open).mem_nhds ⟨hx₁V, hx₁C⟩)
        fun y hy => hnone y hy
    have hC_cov : C ⊆ W ∪ (closure W)ᶜ := by
      intro y hyC
      by_cases hy_cl : y ∈ closure W
      · exact Or.inl (hW_cl ⟨connectedComponentIn_subset U z hyC, hy_cl⟩)
      · exact Or.inr hy_cl
    rcases (C ∩ (closure W)ᶜ).eq_empty_or_nonempty with hemp | hne_compl
    · have hw₀_cl : w₀ ∈ closure W := by
        by_contra hw₀_ncl
        exact Set.notMem_empty w₀ (hemp ▸ ⟨hw₀C, hw₀_ncl⟩)
      have hw₀W : w₀ ∈ W := hW_cl ⟨connectedComponentIn_subset U z hw₀C, hw₀_cl⟩
      exact hw₀_ne hw₀W.2.self_of_nhds
    · obtain ⟨y, _, hyW, hy_ncl⟩ := isPreconnected_connectedComponentIn W (closure W)ᶜ
        hW_open isClosed_closure.isOpen_compl hC_cov ⟨x₁, hx₁C, hx₁W⟩ hne_compl
      exact hy_ncl (subset_closure hyW)

end PolarIdentity

/-! ## 4. Part (b): Decreasing Pointwise Limits of Plurisubharmonic Functions -/

section PartB

private theorem exists_real_between_of_lt_coe {x : EReal} {r : ℝ} (h : x < (r : EReal)) :
    ∃ c : ℝ, x < (c : EReal) ∧ c < r := by
  induction x with
  | bot => exact ⟨r - 1, bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot (r - 1)), by linarith⟩
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe s =>
      have hsr : s < r := EReal.coe_lt_coe_iff.mp h
      exact ⟨(s + r) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

private theorem ereal_le_coe_of_forall_pos_le_add {x : EReal} {I : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((I + ε : ℝ) : EReal)) :
    x ≤ (I : EReal) := by
  induction x with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hnot
      have hlt : I < r := lt_of_not_ge hnot
      have hle : r ≤ I + (r - I) / 2 := EReal.coe_le_coe_iff.mp (h ((r - I) / 2) (by linarith))
      linarith

/-- Hörmander §1.6 / §2.6 (`found:W9-psh`(b), `IsERealPshOn` core): if `φ_seq : ℕ → Cn N → EReal`
is a sequence of `IsERealPshOn U` functions that is pointwise antitone (decreasing) on `U` and
converges pointwise on `U` to `φ`, then `IsERealPshOn U φ`. -/
theorem isERealPshOn_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z))) :
    IsERealPshOn U φ := by
  have hφ_le : ∀ z ∈ U, ∀ m : ℕ, φ z ≤ φ_seq m z := fun z hz m =>
    le_of_tendsto (hlim z hz) (Filter.eventually_atTop.mpr ⟨m, fun k hk => hanti z hz hk⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hlt
    obtain ⟨m, hm⟩ := ((hlim x hx).eventually (Iio_mem_nhds hlt)).exists
    filter_upwards [(hpsh m).1 x hx y hm, self_mem_nhdsWithin] with x' hx'_lt hx'_U
    exact lt_of_le_of_lt (hφ_le x' hx'_U m) hx'_lt
  · intro z hz
    exact lt_of_le_of_lt (hφ_le z hz 0) ((hpsh 0).2.1 z hz)
  · intro a b hdisc g hg_cont hmaj
    have haU : a ∈ U := by simpa using hdisc 0 (by simp)
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let I_val : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    refine ereal_le_coe_of_forall_pos_le_add fun ε hε => ?_
    let S : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    let γ : ℝ → Cn N := fun t => a + Complex.exp ((t : ℂ) * Complex.I) • b
    have h_ex : ∀ θ ∈ S, ∃ m : ℕ,
        {t : ℝ | φ_seq m (γ t) < ((g t + ε : ℝ) : EReal)} ∈ 𝓝[S] θ := by
      intro θ hθ
      have hlt_ε : φ (γ θ) < ((g θ + ε : ℝ) : EReal) :=
        lt_of_le_of_lt (hmaj θ hθ) (EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨m, hm⟩ :=
        ((hlim (γ θ) (CConvexGromov.circleDiscMap_mem hdisc θ)).eventually
          (Iio_mem_nhds hlt_ε)).exists
      obtain ⟨c, hc_lt, hc_gt⟩ := exists_real_between_of_lt_coe hm
      have h1 : ∀ᶠ t in 𝓝[S] θ, φ_seq m (γ t) < (c : EReal) :=
        nhdsWithin_le_nhds (eventually_lt_comp_circleDiscMap (hpsh m).1 hdisc hc_lt)
      have h2 : ∀ᶠ t in 𝓝[S] θ, c < g t + ε :=
        ((hg_cont θ hθ).add continuousWithinAt_const).eventually (Ioi_mem_nhds hc_gt)
      refine ⟨m, ?_⟩
      filter_upwards [h1, h2] with t ht1 ht2
      exact lt_trans ht1 (EReal.coe_lt_coe_iff.mpr ht2)
    let mOf : ℝ → ℕ := fun θ =>
      if hθ : θ ∈ S then Classical.choose (h_ex θ hθ) else 0
    let U_cov : ℝ → Set ℝ := fun θ =>
      {t : ℝ | φ_seq (mOf θ) (γ t) < ((g t + ε : ℝ) : EReal)}
    have hU_cov : ∀ θ ∈ S, U_cov θ ∈ 𝓝[S] θ := by
      intro θ hθ
      dsimp only [U_cov, mOf]
      split_ifs
      exact Classical.choose_spec (h_ex θ hθ)
    obtain ⟨t_fin, _, hcov⟩ := isCompact_Icc.elim_nhdsWithin_subcover U_cov hU_cov
    let M : ℕ := t_fin.sup mOf
    have hmaj_M : ∀ θ ∈ S, φ_seq M (γ θ) ≤ ((g θ + ε : ℝ) : EReal) := by
      intro θ hθ
      rcases Set.mem_iUnion₂.mp (hcov hθ) with ⟨x, hx_mem, hθ_Ux⟩
      have h_anti_M : φ_seq M (γ θ) ≤ φ_seq (mOf x) (γ θ) :=
        hanti (γ θ) (CConvexGromov.circleDiscMap_mem hdisc θ) (Finset.le_sup hx_mem)
      exact h_anti_M.trans (le_of_lt hθ_Ux)
    have hM_ineq := (hpsh M).2.2 a b hdisc (fun t => g t + ε)
      (hg_cont.add continuousOn_const) hmaj_M
    have hg_int : IntervalIntegrable g volume (0 : ℝ) (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc hpi_pos.le hg_cont
    have h_int_eq : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + ε)) =
        I_val + ε := by
      rw [intervalIntegral.integral_add hg_int intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hpi_pos.ne', one_mul]
    rw [h_int_eq] at hM_ineq
    exact (hφ_le a haU M).trans hM_ineq

/-- Pointwise `iInf` specialization of `isERealPshOn_of_antitone_tendsto`: for any sequence of
`IsERealPshOn U` functions that is pointwise antitone on `U`, `z ↦ ⨅ m, φ_seq m z` satisfies
`IsERealPshOn U`. -/
theorem isERealPshOn_iInf_of_antitone {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z)) :
    IsERealPshOn U (fun z => ⨅ m : ℕ, φ_seq m z) :=
  isERealPshOn_of_antitone_tendsto hpsh hanti fun z hz => tendsto_atTop_iInf (hanti z hz)

/-- Full open-set decreasing limit theorem (`found:W9-psh`(b)): the pointwise limit `φ` on an open
set `U ⊆ ℂᴺ` of a decreasing sequence of plurisubharmonic functions satisfies `IsERealPshOn U φ`,
and on every connected component `connectedComponentIn U z` (`z ∈ U`), either `φ ≡ ⊥` or `φ` is
proper plurisubharmonic with `{φ ≠ ⊥}` dense in that component. -/
theorem antitone_limit_psh_or_eq_bot_on_component {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z))) :
    IsERealPshOn U φ ∧
      ∀ z ∈ U,
        (∀ w ∈ connectedComponentIn U z, φ w = ⊥) ∨
        (IsProperERealPshOn (connectedComponentIn U z) φ ∧
          ∀ V : Set (Cn N), IsOpen V → (V ∩ connectedComponentIn U z).Nonempty →
            ∃ w ∈ V ∩ connectedComponentIn U z, φ w ≠ ⊥) := by
  have hφ := isERealPshOn_of_antitone_tendsto hpsh hanti hlim
  exact ⟨hφ, fun z hz => eq_bot_or_isProperERealPshOn_and_dense_on_component hU hφ hz⟩

/-- Proper `EReal` plurisubharmonicity of a decreasing pointwise limit when `φ` is not identically
`⊥` on any connected component of `U`. -/
theorem isProperERealPshOn_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z)))
    (hproper : ∀ z ∈ U, ∃ w ∈ connectedComponentIn U z, φ w ≠ ⊥) :
    IsProperERealPshOn U φ :=
  ⟨isERealPshOn_of_antitone_tendsto hpsh hanti hlim, hproper⟩

/-- Preconnected-domain specialization of `isProperERealPshOn_of_antitone_tendsto`: if `U` is
preconnected and `∃ w ∈ U, φ w ≠ ⊥`, then the decreasing pointwise limit `φ` satisfies
`IsProperERealPshOn U φ`. -/
theorem isProperERealPshOn_of_isPreconnected_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    (hconn : IsPreconnected U)
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z)))
    (hne : ∃ w ∈ U, φ w ≠ ⊥) :
    IsProperERealPshOn U φ :=
  isProperERealPshOn_of_isPreconnected hconn
    (isERealPshOn_of_antitone_tendsto hpsh hanti hlim) hne

/-- Global `ℂᴺ` decreasing pointwise limit in the exact 4-conjunct form of `Catlin.C83.W9.logPsh`
(`c83:aux:W9-log-psh` Step 4). -/
theorem ereal_psh_univ_of_antitone_tendsto {N : ℕ}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, IsERealPshOn Set.univ (φ_seq m))
    (hanti : ∀ z : Cn N, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z : Cn N, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z)))
    (hne : ∃ z : Cn N, φ z ≠ ⊥) :
    UpperSemicontinuous φ ∧
      (∀ z : Cn N, φ z < ⊤) ∧
      (∃ z : Cn N, φ z ≠ ⊥) ∧
      ∀ (a b : Cn N) (g : ℝ → ℝ),
        ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) := by
  obtain ⟨z₀, hz₀⟩ := hne
  exact isProperERealPshOn_univ_iff.mp
    (isProperERealPshOn_of_isPreconnected_of_antitone_tendsto isPreconnected_univ hpsh
      (fun z _ => hanti z) (fun z _ => hlim z) ⟨z₀, Set.mem_univ z₀, hz₀⟩)

/-- Combined `C²`-regularization + decreasing-limit pipeline on `ℂᴺ` (`c83:aux:W9-log-psh`
Steps 2–4): if `u_seq : ℕ → Cn N → ℝ` is a sequence of real `C²` functions with nonnegative Levi
form whose `EReal` coercions decrease pointwise to `φ` with `∃ z, φ z ≠ ⊥`, then `φ` satisfies the
4-conjunct `EReal` plurisubharmonicity predicate on `ℂᴺ`. -/
theorem ereal_psh_univ_of_contDiff_antitone_tendsto {N : ℕ}
    {u_seq : ℕ → Cn N → ℝ} {φ : Cn N → EReal}
    (hu : ∀ m : ℕ, ContDiff ℝ 2 (u_seq m))
    (hhess : ∀ (m : ℕ) (z v : Cn N),
      0 ≤ (∑ j : Fin N, ∑ k : Fin N,
        dz j (dzbar k (cplx (u_seq m))) z * v j * conj (v k)).re)
    (hanti : ∀ z : Cn N, Antitone (fun m : ℕ => u_seq m z))
    (hlim : ∀ z : Cn N,
      Filter.Tendsto (fun m : ℕ => (u_seq m z : EReal)) Filter.atTop (nhds (φ z)))
    (hne : ∃ z : Cn N, φ z ≠ ⊥) :
    UpperSemicontinuous φ ∧
      (∀ z : Cn N, φ z < ⊤) ∧
      (∃ z : Cn N, φ z ≠ ⊥) ∧
      ∀ (a b : Cn N) (g : ℝ → ℝ),
        ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) :=
  ereal_psh_univ_of_antitone_tendsto
    (fun m => (isProperERealPshOn_univ_of_contDiff_hessian_nonneg (hu m) (hhess m)).isERealPshOn)
    (fun z _ _ hmk => EReal.coe_le_coe_iff.mpr (hanti z hmk))
    hlim hne

end PartB

end Catlin.Standard.Psh
