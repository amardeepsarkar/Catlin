import Catlin.Standard.Psh.W9Psh

/-!
# Catlin.Cited.W9Psh

Foundational result `found:W9-psh` (Chapter W9 Foundations, Hörmander *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., §1.6 and §2.6):

* **(a) Complex Hessian characterization:** A real `C²` function `u` on an open set `U ⊆ ℂᴺ` is
  plurisubharmonic (in `Standard.Psh.IsERealPshOn U (fun z => (u z : EReal))`,
  `Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal))`, and
  `CConvexGromov.IsContinuousPSH U u`) iff `0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re`
  for all `z ∈ U` and `v ∈ ℂᴺ` (and iff `Catlin.C84.IsPshOn U u`, resp.
  `∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef`).
* **(b) Decreasing pointwise limits:** The pointwise limit `φ : Cn N → EReal` of a decreasing
  sequence `φ_seq : ℕ → Cn N → EReal` of plurisubharmonic functions on an open set `U ⊆ ℂᴺ`
  satisfies `Standard.Psh.IsERealPshOn U φ`, and on each connected component
  `connectedComponentIn U z` (`z ∈ U`), either `φ ≡ ⊥` or `φ` is proper plurisubharmonic with
  `{w ∈ connectedComponentIn U z | φ w ≠ ⊥}` dense in that component.

Proved completely without `sorry` or custom axioms via `Catlin.Standard.Psh.W9Psh` (sharing the
`C²` complex-Hessian core in `Catlin.Standard.Psh.PshHessian` with `found:psh-hessian`), together
with 4-conjunct `ℂᴺ` adapters matching `Catlin.C83.W9.logPsh` (`Catlin/C83/W9b/LogPsh.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Cited

/-- [found:W9-psh] Basic facts on plurisubharmonic functions (Hörmander, *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., §2.6 and §1.6):
(a) a real `C²` function `u` on an open set `U ⊆ ℂᴺ` is plurisubharmonic — in `IsERealPshOn`,
`IsProperERealPshOn`, and `CConvexGromov.IsContinuousPSH` — iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`;
(b) the pointwise limit `φ` on an open set `U ⊆ ℂᴺ` of a decreasing sequence `φ_seq` of
plurisubharmonic functions satisfies `IsERealPshOn U φ`, and on every connected component
`connectedComponentIn U z` (`z ∈ U`), either `φ ≡ ⊥` or `φ` is proper plurisubharmonic with
`{w | φ w ≠ ⊥}` dense in that component. -/
theorem w9Psh :
    (∀ {N : ℕ} {U : Set (Cn N)}, IsOpen U → ∀ {u : Cn N → ℝ}, ContDiffOn ℝ 2 u U →
      (Standard.Psh.IsERealPshOn U (fun z => (u z : EReal)) ↔
        ∀ z ∈ U, ∀ v : Cn N,
          0 ≤ (∑ j : Fin N, ∑ k : Fin N,
            dz j (dzbar k (cplx u)) z * v j * conj (v k)).re) ∧
      (Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal)) ↔
        ∀ z ∈ U, ∀ v : Cn N,
          0 ≤ (∑ j : Fin N, ∑ k : Fin N,
            dz j (dzbar k (cplx u)) z * v j * conj (v k)).re) ∧
      (CConvexGromov.IsContinuousPSH U u ↔
        ∀ z ∈ U, ∀ v : Cn N,
          0 ≤ (∑ j : Fin N, ∑ k : Fin N,
            dz j (dzbar k (cplx u)) z * v j * conj (v k)).re)) ∧
    (∀ {N : ℕ} {U : Set (Cn N)}, IsOpen U →
      ∀ {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal},
        (∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m)) →
        (∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z)) →
        (∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z))) →
        Standard.Psh.IsERealPshOn U φ ∧
          ∀ z ∈ U,
            (∀ w ∈ connectedComponentIn U z, φ w = ⊥) ∨
            (Standard.Psh.IsProperERealPshOn (connectedComponentIn U z) φ ∧
              ∀ V : Set (Cn N), IsOpen V → (V ∩ connectedComponentIn U z).Nonempty →
                ∃ w ∈ V ∩ connectedComponentIn U z, φ w ≠ ⊥)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ hU _ hu
    exact ⟨Standard.Psh.isERealPshOn_coe_iff_hessian_sum_nonneg hU hu,
      Standard.Psh.isProperERealPshOn_coe_iff_hessian_sum_nonneg hU hu,
      Standard.Psh.isContinuousPSH_iff_hessian_sum_nonneg hU hu⟩
  · intro _ _ hU _ _ hpsh hanti hlim
    exact Standard.Psh.antitone_limit_psh_or_eq_bot_on_component hU hpsh hanti hlim

/-! ### Part (a): Complex Hessian characterizations of `C²` plurisubharmonicity -/

/-- Projection of `w9Psh` Part (a): `IsERealPshOn U (fun z => (u z : EReal))` iff the complex
Hessian quadratic form of `u ∈ C²(U)` is nonnegative on `U`. -/
theorem w9Psh_isERealPshOn_coe_iff {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    Standard.Psh.IsERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re :=
  (w9Psh.1 hU hu).1

/-- Projection of `w9Psh` Part (a): `IsProperERealPshOn U (fun z => (u z : EReal))` iff the
complex Hessian quadratic form of `u ∈ C²(U)` is nonnegative on `U`. -/
theorem w9Psh_isProperERealPshOn_coe_iff {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re :=
  (w9Psh.1 hU hu).2.1

/-- Projection of `w9Psh` Part (a): `CConvexGromov.IsContinuousPSH U u` iff the complex Hessian
quadratic form of `u ∈ C²(U)` is nonnegative on `U`. -/
theorem w9Psh_isContinuousPSH_iff {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    CConvexGromov.IsContinuousPSH U u ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re :=
  (w9Psh.1 hU hu).2.2

/-- Equivalence between `CConvexGromov.IsContinuousPSH U u` and
`Standard.Psh.IsERealPshOn U (fun z => (u z : EReal))` for any continuous `u : Cn N → ℝ` on `U`. -/
theorem w9Psh_isContinuousPSH_iff_isERealPshOn {N : ℕ} {U : Set (Cn N)} {u : Cn N → ℝ}
    (hu : ContinuousOn u U) :
    CConvexGromov.IsContinuousPSH U u ↔ Standard.Psh.IsERealPshOn U (fun z => (u z : EReal)) :=
  Standard.Psh.isContinuousPSH_iff_isERealPshOn hu

/-- Equivalence between `CConvexGromov.IsContinuousPSH U u` and
`Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal))` for any continuous `u : Cn N → ℝ`
on `U`. -/
theorem w9Psh_isContinuousPSH_iff_isProperERealPshOn {N : ℕ} {U : Set (Cn N)} {u : Cn N → ℝ}
    (hu : ContinuousOn u U) :
    CConvexGromov.IsContinuousPSH U u ↔
      Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal)) :=
  Standard.Psh.isContinuousPSH_iff_isProperERealPshOn hu

/-- Equivalence between `Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal))` and
`Catlin.C84.IsPshOn U u` for `u ∈ C²(U)` on open `U ⊆ ℂᴺ`. -/
theorem w9Psh_isProperERealPshOn_coe_iff_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal)) ↔ C84.IsPshOn U u :=
  Standard.Psh.isProperERealPshOn_coe_iff_isPshOn hU hu

/-- Equivalence between `Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal))` and
`∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef` for `u ∈ C²(U)` on open `U ⊆ ℂᴺ`. -/
theorem w9Psh_isProperERealPshOn_coe_iff_complexHessian_posSemidef {N : ℕ} {U : Set (Cn N)}
    (hU : IsOpen U) {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    Standard.Psh.IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, (DF78.complexHessian u z).PosSemidef :=
  Standard.Psh.isProperERealPshOn_coe_iff_complexHessian_posSemidef hU hu

/-- Global `ℂᴺ` constructor for `Standard.Psh.IsProperERealPshOn Set.univ` from `ContDiff ℝ 2 u`
and nonnegativity of the complex Hessian quadratic form (`c83:aux:W9-log-psh` Step 2). -/
theorem w9Psh_isProperERealPshOn_univ_of_contDiff_hessian_nonneg {N : ℕ} {u : Cn N → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hhess : ∀ z v : Cn N,
      0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re) :
    Standard.Psh.IsProperERealPshOn Set.univ (fun z => (u z : EReal)) :=
  Standard.Psh.isProperERealPshOn_univ_of_contDiff_hessian_nonneg hu hhess

/-- Constant real functions are proper `EReal` plurisubharmonic on any set `U ⊆ ℂᴺ`. -/
theorem w9Psh_isProperERealPshOn_const_coe {N : ℕ} (U : Set (Cn N)) (c : ℝ) :
    Standard.Psh.IsProperERealPshOn U (fun _ => (c : EReal)) :=
  Standard.Psh.isProperERealPshOn_const_coe U c

/-! ### Part (b): Decreasing pointwise limits and polar-locus dichotomy -/

/-- Decreasing pointwise limit of `IsERealPshOn U` functions is `IsERealPshOn U`. -/
theorem w9Psh_isERealPshOn_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z))) :
    Standard.Psh.IsERealPshOn U φ :=
  Standard.Psh.isERealPshOn_of_antitone_tendsto hpsh hanti hlim

/-- Pointwise `iInf` of an antitone sequence of `IsERealPshOn U` functions is `IsERealPshOn U`. -/
theorem w9Psh_isERealPshOn_iInf_of_antitone {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z)) :
    Standard.Psh.IsERealPshOn U (fun z => ⨅ m : ℕ, φ_seq m z) :=
  Standard.Psh.isERealPshOn_iInf_of_antitone hpsh hanti

/-- Connected-component polar-locus dichotomy on an open set `U ⊆ ℂᴺ`: if
`Standard.Psh.IsERealPshOn U φ`, then on every connected component `connectedComponentIn U z`
(`z ∈ U`), either `φ ≡ ⊥` or `φ` is proper plurisubharmonic with `{φ ≠ ⊥}` dense in that
component. -/
theorem w9Psh_polar_dichotomy {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {φ : Cn N → EReal} (hpsh : Standard.Psh.IsERealPshOn U φ) {z : Cn N} (hz : z ∈ U) :
    (∀ w ∈ connectedComponentIn U z, φ w = ⊥) ∨
      (Standard.Psh.IsProperERealPshOn (connectedComponentIn U z) φ ∧
        ∀ V : Set (Cn N), IsOpen V → (V ∩ connectedComponentIn U z).Nonempty →
          ∃ w ∈ V ∩ connectedComponentIn U z, φ w ≠ ⊥) :=
  Standard.Psh.eq_bot_or_isProperERealPshOn_and_dense_on_component hU hpsh hz

/-- Projection of `w9Psh` Part (b): full open-set decreasing limit theorem with the
connected-component `≡ ⊥` / proper-dense dichotomy. -/
theorem w9Psh_antitone_limit_or_eq_bot_on_component {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z))) :
    Standard.Psh.IsERealPshOn U φ ∧
      ∀ z ∈ U,
        (∀ w ∈ connectedComponentIn U z, φ w = ⊥) ∨
        (Standard.Psh.IsProperERealPshOn (connectedComponentIn U z) φ ∧
          ∀ V : Set (Cn N), IsOpen V → (V ∩ connectedComponentIn U z).Nonempty →
            ∃ w ∈ V ∩ connectedComponentIn U z, φ w ≠ ⊥) :=
  w9Psh.2 hU hpsh hanti hlim

/-- Decreasing pointwise limit satisfies `IsProperERealPshOn U φ` when `φ` is not identically
`⊥` on any connected component of `U`. -/
theorem w9Psh_isProperERealPshOn_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z)))
    (hproper : ∀ z ∈ U, ∃ w ∈ connectedComponentIn U z, φ w ≠ ⊥) :
    Standard.Psh.IsProperERealPshOn U φ :=
  Standard.Psh.isProperERealPshOn_of_antitone_tendsto hpsh hanti hlim hproper

/-- Preconnected-domain decreasing pointwise limit: if `U` is preconnected and `∃ w ∈ U, φ w ≠ ⊥`,
then `φ` satisfies `Standard.Psh.IsProperERealPshOn U φ`. -/
theorem w9Psh_isProperERealPshOn_of_isPreconnected_of_antitone_tendsto {N : ℕ} {U : Set (Cn N)}
    (hconn : IsPreconnected U)
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn U (φ_seq m))
    (hanti : ∀ z ∈ U, Antitone (fun m : ℕ => φ_seq m z))
    (hlim : ∀ z ∈ U, Filter.Tendsto (fun m : ℕ => φ_seq m z) Filter.atTop (nhds (φ z)))
    (hne : ∃ w ∈ U, φ w ≠ ⊥) :
    Standard.Psh.IsProperERealPshOn U φ :=
  Standard.Psh.isProperERealPshOn_of_isPreconnected_of_antitone_tendsto hconn hpsh hanti hlim hne

/-! ### Global `ℂᴺ` 4-conjunct adapters (`Catlin.C83.W9.logPsh`) -/

/-- Unfolded characterization of `Standard.Psh.IsERealPshOn Set.univ φ` on `ℂᴺ`. -/
theorem w9Psh_isERealPshOn_univ_iff {N : ℕ} {φ : Cn N → EReal} :
    Standard.Psh.IsERealPshOn Set.univ φ ↔
      UpperSemicontinuous φ ∧
        (∀ z : Cn N, φ z < ⊤) ∧
        ∀ (a b : Cn N) (g : ℝ → ℝ),
          ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
          (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
          φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) :=
  Standard.Psh.isERealPshOn_univ_iff

/-- Equivalence between `Standard.Psh.IsProperERealPshOn Set.univ φ` and the exact 4-conjunct
plurisubharmonicity predicate of `Catlin.C83.W9.logPsh` (`Catlin/C83/W9b/LogPsh.lean`). -/
theorem w9Psh_isProperERealPshOn_univ_iff {N : ℕ} {φ : Cn N → EReal} :
    Standard.Psh.IsProperERealPshOn Set.univ φ ↔
      UpperSemicontinuous φ ∧
        (∀ z : Cn N, φ z < ⊤) ∧
        (∃ z : Cn N, φ z ≠ ⊥) ∧
        ∀ (a b : Cn N) (g : ℝ → ℝ),
          ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
          (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
          φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) :=
  Standard.Psh.isProperERealPshOn_univ_iff

/-- Global `ℂᴺ` decreasing pointwise limit in the exact 4-conjunct form of `Catlin.C83.W9.logPsh`
(`c83:aux:W9-log-psh` Step 4). -/
theorem w9Psh_univ_of_antitone_tendsto {N : ℕ}
    {φ_seq : ℕ → Cn N → EReal} {φ : Cn N → EReal}
    (hpsh : ∀ m : ℕ, Standard.Psh.IsERealPshOn Set.univ (φ_seq m))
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
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) :=
  Standard.Psh.ereal_psh_univ_of_antitone_tendsto hpsh hanti hlim hne

/-- Combined `C²`-regularization + decreasing-limit pipeline on `ℂᴺ` (`c83:aux:W9-log-psh`
Steps 2–4): if `u_seq : ℕ → Cn N → ℝ` are real `C²` functions with nonnegative complex Hessian
whose `EReal` coercions decrease pointwise to `φ` with `∃ z, φ z ≠ ⊥`, then `φ` satisfies the
4-conjunct `EReal` plurisubharmonicity predicate of `Catlin.C83.W9.logPsh`. -/
theorem w9Psh_univ_of_contDiff_antitone_tendsto {N : ℕ}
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
  Standard.Psh.ereal_psh_univ_of_contDiff_antitone_tendsto hu hhess hanti hlim hne

end Catlin.Cited
