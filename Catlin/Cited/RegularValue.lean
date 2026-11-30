import Catlin.Core.Domain
import Catlin.Standard.Calculus.RegularValue

/-!
# Regular level sets are submanifolds (`found:regular-value`)

Formalizes `Catlin.Cited.regularValue` (blueprint `found:regular-value`, Lee Cor. 5.14 and
Prop. 5.38) from `Catlin.Standard.Calculus.RegularValue`, together with projection corollaries,
finite-index (`Fintype`) variants, Euclidean slice-chart variants, tangent-space graph
parameterizations, and CR / `(1,0)`-differential helpers for downstream use in `c84:prop:2.1`
(and `W4e`).
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- Real vector-space dimension of `Cn n = ℂⁿ` is `2 * n`. -/
theorem finrank_real_Cn (n : ℕ) : Module.finrank ℝ (Cn n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Cn n), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- [found:regular-value] Regular level sets are submanifolds.
If `f₁, …, fₘ ∈ C^∞(U; ℝ)` on an open set `U ⊆ ℂⁿ` and `df₁(z), …, dfₘ(z)` are `ℝ`-linearly
independent for every `z ∈ U`, then `M = {z ∈ U | ∀ i, f i z = 0}` is an embedded `C^∞`
submanifold of real codimension `m` with `T_z M = ⋂_i ker df_i(z)` for every `z ∈ M`:
1. (Real codimension `m`) For every `z ∈ U`, `m ≤ 2 * n` and
   `Module.finrank ℝ (⨅ i, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap) + m = 2 * n`.
2. (Smooth slice charts) Around every `z₀ ∈ M`, there is a `C^∞` diffeomorphism `Φ : W ↔ W'`
   (with smooth inverse `Ψ`) between an open neighbourhood `W ⊆ U` of `z₀` and an open
   neighbourhood `W'` of `(0, 0)` in `ℝ^{2n-m} × ℝ^m` such that `Φ z₀ = (0, 0)`,
   `(Φ w).2 i = f i w` on `W`, and `M ∩ W = {w ∈ W | (Φ w).2 = 0}`.
3. (Tangent space `T_z M = ⋂_i ker df_i(z)`) At every `z ∈ M`, a vector `v : Cn n` lies in
   `⋂_i ker df_i(z)` if and only if it is the velocity at `0` of a smooth curve `γ : ℝ → Cn n`
   with `γ 0 = z` lying locally in `M`, and if and only if `fderiv ℝ φ z v = 0` for every smooth
   real function `φ` vanishing on `M` in an open neighbourhood of `z`.
Reference: Lee, *Introduction to Smooth Manifolds* (2nd ed.), Cor. 5.14 and Prop. 5.38. -/
theorem regularValue {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {f : Fin m → Cn n → ℝ}
    (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z)) :
    (∀ z ∈ U, m ≤ 2 * n ∧
      Module.finrank ℝ
        (⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap : Submodule ℝ (Cn n)) + m =
          2 * n) ∧
    (∀ z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0},
      ∃ (W : Set (Cn n))
        (W' : Set (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)))
        (Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m))
        (Ψ : EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m) → Cn n),
        IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
        IsOpen W' ∧ (0, 0) ∈ W' ∧
        ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
        Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
        (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
        Φ z₀ = (0, 0) ∧
        (∀ w ∈ W, ∀ i : Fin m, (Φ w).2 i = f i w) ∧
        {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0}) ∧
    (∀ z ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}, ∀ v : Cn n,
      ((∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
        ∃ γ : ℝ → Cn n, SmoothNear γ 0 ∧ γ 0 = z ∧
          (∀ᶠ t in nhds 0, γ t ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) ∧ HasDerivAt γ v 0) ∧
      ((∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
        ∀ φ : Cn n → ℝ,
          (∃ W : Set (Cn n), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧
            ∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, φ w = 0) →
          fderiv ℝ φ z v = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simpa [finrank_real_Cn] using regularLevelSet_codim hlin hz
  · intro z₀ hz₀
    exact regularLevelSet_sliceChart hU hf hlin hz₀ (by rw [finrank_real_Cn])
  · intro z hz v
    exact ⟨regularLevelSet_mem_ker_iff_curve hU hf hlin hz v,
      regularLevelSet_mem_ker_iff_vanishing hU hf hlin hz v⟩

/-- Codimension projection of `Catlin.Cited.regularValue`. -/
theorem regularValue_codim {n m : ℕ} {U : Set (Cn n)} {f : Fin m → Cn n → ℝ}
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : Cn n} (hz : z ∈ U) :
    m ≤ 2 * n ∧
      Module.finrank ℝ
        (⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap : Submodule ℝ (Cn n)) + m =
          2 * n := by
  simpa [finrank_real_Cn] using regularLevelSet_codim hlin hz

/-- Smooth slice-chart projection of `Catlin.Cited.regularValue`. -/
theorem regularValue_sliceChart {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : Cn n} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) :
    ∃ (W : Set (Cn n))
      (W' : Set (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)))
      (Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m))
      (Ψ : EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m) → Cn n),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ (0, 0) ∈ W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      Φ z₀ = (0, 0) ∧
      (∀ w ∈ W, ∀ i : Fin m, (Φ w).2 i = f i w) ∧
      {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0} :=
  (regularValue hU hf hlin).2.1 z₀ hz₀

/-- Smooth slice chart valued in `EuclideanSpace ℝ (Fin (2 * n))`, where the last `m` coordinates
(`2 * n - m ≤ j.val`) coincide with `f` and cut out `M ∩ W`. -/
theorem regularValue_sliceChart_euclidean {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : Cn n} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) :
    ∃ (W : Set (Cn n)) (W' : Set (EuclideanSpace ℝ (Fin (2 * n))))
      (Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n)))
      (Ψ : EuclideanSpace ℝ (Fin (2 * n)) → Cn n),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ 0 ∈ W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      Φ z₀ = 0 ∧
      {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W =
        {w ∈ W | ∀ j : Fin (2 * n), 2 * n - m ≤ j.val → Φ w j = 0} := by
  have hm : m ≤ 2 * n := (regularValue_codim hlin hz₀.1).1
  obtain ⟨W, W₀', Φ₀, Ψ₀, hW_open, hz₀_W, hWU, hW₀'_open, h0_W₀',
      hΦ₀, hΨ₀, hMapsΦ₀, hMapsΨ₀, hLeft₀, hRight₀, hΦ₀_z₀, _, hslice₀⟩ :=
    regularValue_sliceChart hU hf hlin hz₀
  let joinLin :
      (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * n)) :=
    { toFun := fun p => WithLp.toLp 2 fun j : Fin (2 * n) =>
        if h : j.val < 2 * n - m then p.1 ⟨j.val, h⟩
        else p.2 ⟨j.val - (2 * n - m), by omega⟩
      map_add' := fun p q => by
        ext j
        by_cases h : j.val < 2 * n - m <;> simp [h]
      map_smul' := fun c p => by
        ext j
        by_cases h : j.val < 2 * n - m <;> simp [h] }
  let splitLin :
      EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun y =>
        (WithLp.toLp 2 fun i : Fin (2 * n - m) => y ⟨i.val, by omega⟩,
         WithLp.toLp 2 fun i : Fin m => y ⟨(2 * n - m) + i.val, by omega⟩)
      map_add' := fun y₁ y₂ => by ext i <;> simp
      map_smul' := fun c y => by ext i <;> simp }
  have hsplit_join : ∀ p, splitLin (joinLin p) = p := by
    intro p
    ext i <;> simp [splitLin, joinLin]
  have hjoin_split : ∀ y, joinLin (splitLin y) = y := by
    intro y
    ext j
    by_cases h : j.val < 2 * n - m
    · simp [joinLin, splitLin, h]
    · have hadd : (2 * n - m) + (j.val - (2 * n - m)) = j.val := by omega
      simp [joinLin, splitLin, h, hadd]
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  let e_lin : (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) :=
    LinearEquiv.mk joinLin splitLin hsplit_join hjoin_split
  let e : (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) :=
    e_lin.toContinuousLinearEquiv
  let W' : Set (EuclideanSpace ℝ (Fin (2 * n))) := e.symm ⁻¹' W₀'
  have hW'_open : IsOpen W' := hW₀'_open.preimage e.symm.continuous
  have h0_W' : (0 : EuclideanSpace ℝ (Fin (2 * n))) ∈ W' := by
    change e.symm 0 ∈ W₀'
    rw [map_zero]
    exact h0_W₀'
  let Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n)) := fun w => e (Φ₀ w)
  let Ψ : EuclideanSpace ℝ (Fin (2 * n)) → Cn n := fun y => Ψ₀ (e.symm y)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ W := e.toContinuousLinearMap.contDiff.comp_contDiffOn hΦ₀
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ W' :=
    hΨ₀.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hy => hy
  have hMapsΦ : Set.MapsTo Φ W W' := by
    intro w hw
    change e.symm (e (Φ₀ w)) ∈ W₀'
    simpa using hMapsΦ₀ hw
  have hMapsΨ : Set.MapsTo Ψ W' W := fun y hy => hMapsΨ₀ hy
  have hLeft : ∀ w ∈ W, Ψ (Φ w) = w := fun w hw => by
    simp [Ψ, Φ, hLeft₀ w hw]
  have hRight : ∀ y ∈ W', Φ (Ψ y) = y := fun y hy => by
    simp [Ψ, Φ, hRight₀ (e.symm y) hy]
  have hΦ_z₀ : Φ z₀ = 0 := by simp [Φ, hΦ₀_z₀]
  have hslice :
      {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W =
        {w ∈ W | ∀ j : Fin (2 * n), 2 * n - m ≤ j.val → Φ w j = 0} := by
    rw [hslice₀]
    ext w
    constructor
    · rintro ⟨hwW, h⟩
      refine ⟨hwW, fun j hj => ?_⟩
      have hj' : ¬ j.val < 2 * n - m := by omega
      change joinLin (Φ₀ w) j = 0
      simp [joinLin, hj', h]
    · rintro ⟨hwW, h⟩
      refine ⟨hwW, ?_⟩
      ext i
      have hj : 2 * n - m ≤ (2 * n - m) + i.val := by omega
      have hj_lt : (2 * n - m) + i.val < 2 * n := by omega
      have h0 := h ⟨(2 * n - m) + i.val, hj_lt⟩ hj
      have hj' : ¬ ((2 * n - m) + i.val < 2 * n - m) := by omega
      have hsub : (2 * n - m) + i.val - (2 * n - m) = i.val := by omega
      have h0' : joinLin (Φ₀ w) ⟨(2 * n - m) + i.val, hj_lt⟩ = 0 := h0
      simpa [joinLin, hj', hsub] using h0'
  exact ⟨W, W', Φ, Ψ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
    hΦ_smooth, hΨ_smooth, hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀, hslice⟩

/-- Smooth tangent-space parameterization around `z₀ ∈ M` over the common kernel
`K = ⨅ i, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap`. -/
theorem regularValue_tangentGraph {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : Cn n} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) :
    let K : Submodule ℝ (Cn n) := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
    ∃ (W : Set (Cn n)) (V : Set K) (ψ : K → Cn n) (π : Cn n →L[ℝ] K),
      (∀ u : K, π u = u) ∧
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen V ∧ (0 : K) ∈ V ∧
      ContDiffOn ℝ ∞ ψ V ∧
      ψ 0 = z₀ ∧
      HasFDerivAt ψ K.subtypeL 0 ∧
      Set.MapsTo ψ V ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) ∧
      Set.MapsTo (fun w => π (w - z₀)) ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) V ∧
      (∀ u ∈ V, π (ψ u - z₀) = u) ∧
      (∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, ψ (π (w - z₀)) = w) :=
  regularLevelSet_tangentGraph hU hf hlin hz₀

/-- Smooth-curve characterization of `T_z M = ⋂_i ker df_i(z)` at `z ∈ M`. -/
theorem regularValue_tangent_curves {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : Cn n} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) (v : Cn n) :
    (∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
      ∃ γ : ℝ → Cn n, SmoothNear γ 0 ∧ γ 0 = z ∧
        (∀ᶠ t in nhds 0, γ t ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) ∧ HasDerivAt γ v 0 :=
  regularLevelSet_mem_ker_iff_curve hU hf hlin hz v

/-- Vanishing-function characterization of `T_z M = ⋂_i ker df_i(z)` at `z ∈ M`. -/
theorem regularValue_tangent_vanishing {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : Cn n} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) (v : Cn n) :
    (∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
      ∀ φ : Cn n → ℝ,
        (∃ W : Set (Cn n), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧
          ∀ w ∈ {w ∈ U | ∀ i : Fin m, f i w = 0} ∩ W, φ w = 0) →
        fderiv ℝ φ z v = 0 :=
  regularLevelSet_mem_ker_iff_vanishing hU hf hlin hz v

/-- Directional derivative along `v ∈ ⋂_i ker df_i(z)` vanishes for any map `φ` differentiable at
`z ∈ M` that vanishes on `M` near `z`. -/
theorem regularValue_fderiv_eq_zero_of_vanishing
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin m → Cn n → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : Cn n} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0})
    {v : Cn n} (hv : ∀ i : Fin m, fderiv ℝ (f i) z v = 0)
    {φ : Cn n → G} (hφ_diff : DifferentiableAt ℝ φ z)
    (hφ_van : ∀ᶠ w in nhdsWithin z {w ∈ U | ∀ i : Fin m, f i w = 0}, φ w = 0) :
    fderiv ℝ φ z v = 0 :=
  regularLevelSet_fderiv_eq_zero_of_vanishing hU hf hlin hz hv hφ_diff hφ_van

/-- Arbitrary `Fintype`-indexed version of `Catlin.Cited.regularValue` (useful when defining
functions are indexed by a subset or subtype of `Fin n`, as in `c84:prop:2.1` where
`k ∈ {1} ∪ {p + 2, …, v}`). -/
theorem regularValue_fintype {n : ℕ} {ι : Type*} [Fintype ι] {U : Set (Cn n)} (hU : IsOpen U)
    {f : ι → Cn n → ℝ} (hf : ∀ i : ι, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : ι => fderiv ℝ (f i) z)) :
    let m := Fintype.card ι
    (∀ z ∈ U, m ≤ 2 * n ∧
      Module.finrank ℝ
        (⨅ i : ι, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap : Submodule ℝ (Cn n)) + m =
          2 * n) ∧
    (∀ z₀ ∈ {z ∈ U | ∀ i : ι, f i z = 0},
      ∃ (W : Set (Cn n))
        (W' : Set (EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m)))
        (Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m))
        (Ψ : EuclideanSpace ℝ (Fin (2 * n - m)) × EuclideanSpace ℝ (Fin m) → Cn n),
        IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
        IsOpen W' ∧ (0, 0) ∈ W' ∧
        ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
        Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
        (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
        Φ z₀ = (0, 0) ∧
        {z ∈ U | ∀ i : ι, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0}) ∧
    (∀ z ∈ {z ∈ U | ∀ i : ι, f i z = 0}, ∀ v : Cn n,
      ((∀ i : ι, fderiv ℝ (f i) z v = 0) ↔
        ∃ γ : ℝ → Cn n, SmoothNear γ 0 ∧ γ 0 = z ∧
          (∀ᶠ t in nhds 0, γ t ∈ {z ∈ U | ∀ i : ι, f i z = 0}) ∧ HasDerivAt γ v 0) ∧
      ((∀ i : ι, fderiv ℝ (f i) z v = 0) ↔
        ∀ φ : Cn n → ℝ,
          (∃ W : Set (Cn n), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧
            ∀ w ∈ {z ∈ U | ∀ i : ι, f i z = 0} ∩ W, φ w = 0) →
          fderiv ℝ φ z v = 0)) := by
  intro m
  let σ : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin m → Cn n → ℝ := fun j => f (σ j)
  have hg : ∀ j : Fin m, ContDiffOn ℝ ∞ (g j) U := fun j => hf (σ j)
  have hlin_g : ∀ z ∈ U, LinearIndependent ℝ (fun j : Fin m => fderiv ℝ (g j) z) := fun z hz =>
    (hlin z hz).comp σ σ.injective
  have hset : {z ∈ U | ∀ j : Fin m, g j z = 0} = {z ∈ U | ∀ i : ι, f i z = 0} := by
    ext z
    exact ⟨fun h => ⟨h.1, fun i => by simpa [g] using h.2 (σ.symm i)⟩,
      fun h => ⟨h.1, fun j => h.2 (σ j)⟩⟩
  have hker_vec : ∀ z v, (∀ j : Fin m, fderiv ℝ (g j) z v = 0) ↔
      (∀ i : ι, fderiv ℝ (f i) z v = 0) := fun z v =>
    ⟨fun h i => by simpa [g] using h (σ.symm i), fun h j => h (σ j)⟩
  have hker_sub : ∀ z,
      (⨅ j : Fin m, LinearMap.ker (fderiv ℝ (g j) z).toLinearMap : Submodule ℝ (Cn n)) =
        (⨅ i : ι, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap : Submodule ℝ (Cn n)) := by
    intro z
    ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hker_vec z v
  obtain ⟨hcod, hchart, htan⟩ := regularValue hU hg hlin_g
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := hcod z hz
    rw [hker_sub z] at h2
    exact ⟨h1, h2⟩
  · intro z₀ hz₀
    rw [← hset] at hz₀
    obtain ⟨W, W', Φ, Ψ, hW, hz₀W, hWU, hW', h0W', hΦ, hΨ, hMΦ, hMΨ, hL, hR, hΦ0, _, hsl⟩ :=
      hchart z₀ hz₀
    rw [hset] at hsl
    exact ⟨W, W', Φ, Ψ, hW, hz₀W, hWU, hW', h0W', hΦ, hΨ, hMΦ, hMΨ, hL, hR, hΦ0, hsl⟩
  · intro z hz v
    rw [← hset] at hz
    have ht := htan z hz v
    simpa [hset, hker_vec z v] using ht

/-! ### `(1,0)` / CR differential helpers for `c84:prop:2.1` -/

/-- The `(1,0)` differential `ξ ↦ dAt f z ξ` packaged as a continuous `ℂ`-linear functional. -/
noncomputable def dAtCLM {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => dAt f z ξ
      map_add' := fun ξ η => by
        rw [dAt_eq_dzDir, dAt_eq_dzDir, dAt_eq_dzDir, dzDir_add_dir]
      map_smul' := fun c ξ => by
        rw [dAt_eq_dzDir, dAt_eq_dzDir, dzDir_smul_dir]
        rfl }

@[simp]
theorem dAtCLM_apply {n : ℕ} (f : Cn n → ℂ) (z ξ : Cn n) :
    dAtCLM f z ξ = dAt f z ξ :=
  rfl

private theorem fderiv_cplx_apply {n : ℕ} (r : Cn n → ℝ) (z v : Cn n) :
    fderiv ℝ (cplx r) z v = (fderiv ℝ r z v : ℂ) := by
  by_cases hr : DifferentiableAt ℝ r z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ r) z v = _
    rw [h]
    rfl
  · have hc : ¬ DifferentiableAt ℝ (cplx r) z := fun hcr =>
      hr (Complex.reCLM.differentiableAt.comp z hcr)
    simp [fderiv_zero_of_not_differentiableAt hr, fderiv_zero_of_not_differentiableAt hc]

/-- For a real function `r : Cn n → ℝ`, `dr(z)(ξ) = 2 Re(∂r(z)(ξ))` and
`dr(z)(i ξ) = -2 Im(∂r(z)(ξ))` unconditionally. -/
theorem fderiv_real_eq_re_im_dAt {n : ℕ} (r : Cn n → ℝ) (z ξ : Cn n) :
    fderiv ℝ r z ξ = 2 * (dAt (cplx r) z ξ).re ∧
      fderiv ℝ r z (Complex.I • ξ) = -2 * (dAt (cplx r) z ξ).im := by
  rw [dAt_eq_dzDir]
  constructor <;> simp [dzDir, fderiv_cplx_apply]

/-- For a family of real functions `r : ι → Cn n → ℝ`, a vector `ξ` lies in the CR intersection
`{ξ | (∀ i, dr_i(z) ξ = 0) ∧ (∀ i, dr_i(z)(i ξ) = 0)}` iff `∀ i, ∂r_i(z) ξ = 0`. -/
theorem mem_crKer_iff_dAt_eq_zero {n : ℕ} {ι : Type*} (r : ι → Cn n → ℝ) (z ξ : Cn n) :
    ((∀ i : ι, fderiv ℝ (r i) z ξ = 0) ∧ (∀ i : ι, fderiv ℝ (r i) z (Complex.I • ξ) = 0)) ↔
      ∀ i : ι, dAt (cplx (r i)) z ξ = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain ⟨hre, him⟩ := fderiv_real_eq_re_im_dAt (r i) z ξ
    have hre0 : (dAt (cplx (r i)) z ξ).re = 0 := by linarith [h1 i]
    have him0 : (dAt (cplx (r i)) z ξ).im = 0 := by linarith [h2 i]
    exact Complex.ext hre0 him0
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [(fderiv_real_eq_re_im_dAt (r i) z ξ).1, h i]; simp
    · rw [(fderiv_real_eq_re_im_dAt (r i) z ξ).2, h i]; simp

/-- If the `(1,0)` differentials `∂r_i(z)` of real functions `r_i` are `ℂ`-linearly independent,
then their real differentials `dr_i(z)` are `ℝ`-linearly independent (`c84:prop:2.1` Step 10). -/
theorem linearIndependent_fderiv_of_dAtCLM {n : ℕ} {ι : Type*} {r : ι → Cn n → ℝ} {z : Cn n}
    (h : LinearIndependent ℂ (fun i : ι => dAtCLM (cplx (r i)) z)) :
    LinearIndependent ℝ (fun i : ι => fderiv ℝ (r i) z) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s a ha i hi
  have hc : ∑ j ∈ s, (a j : ℂ) • dAtCLM (cplx (r j)) z = 0 := by
    ext ξ
    have hξ1 : ∑ j ∈ s, a j * fderiv ℝ (r j) z ξ = 0 := by
      simpa [sum_apply, smul_apply, smul_eq_mul, zero_apply] using
        congr_arg (fun L : Cn n →L[ℝ] ℝ => L ξ) ha
    have hξ2 : ∑ j ∈ s, a j * fderiv ℝ (r j) z (Complex.I • ξ) = 0 := by
      simpa [sum_apply, smul_apply, smul_eq_mul, zero_apply] using
        congr_arg (fun L : Cn n →L[ℝ] ℝ => L (Complex.I • ξ)) ha
    have hd : ∀ j, dAt (cplx (r j)) z ξ =
        (1 / 2 : ℂ) * ((fderiv ℝ (r j) z ξ : ℂ) -
          Complex.I * (fderiv ℝ (r j) z (Complex.I • ξ) : ℂ)) := by
      intro j
      rw [dAt_eq_dzDir]
      simp [dzDir, fderiv_cplx_apply]
    simp only [sum_apply, smul_apply, dAtCLM_apply, zero_apply, smul_eq_mul, hd]
    have hξ1c : ∑ j ∈ s, (a j : ℂ) * (fderiv ℝ (r j) z ξ : ℂ) = 0 := by
      exact_mod_cast hξ1
    have hξ2c : ∑ j ∈ s, (a j : ℂ) * (fderiv ℝ (r j) z (Complex.I • ξ) : ℂ) = 0 := by
      exact_mod_cast hξ2
    calc
      ∑ j ∈ s, (a j : ℂ) * ((1 / 2 : ℂ) * ((fderiv ℝ (r j) z ξ : ℂ) -
          Complex.I * (fderiv ℝ (r j) z (Complex.I • ξ) : ℂ)))
        = (1 / 2 : ℂ) * ((∑ j ∈ s, (a j : ℂ) * (fderiv ℝ (r j) z ξ : ℂ)) -
            Complex.I * (∑ j ∈ s, (a j : ℂ) * (fderiv ℝ (r j) z (Complex.I • ξ) : ℂ))) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hξ1c, hξ2c]; simp
  exact Complex.ofReal_eq_zero.mp (h s (fun j => (a j : ℂ)) hc i hi)

/-- Complex rank-nullity for `ℂ`-linearly independent `(1,0)` differentials on `Cn n`
(`c84:prop:2.1` Step 11). -/
theorem finrank_dAtCLM_ker_add {n : ℕ} {ι : Type*} [Fintype ι] {r : ι → Cn n → ℝ} {z : Cn n}
    (h : LinearIndependent ℂ (fun i : ι => dAtCLM (cplx (r i)) z)) :
    Fintype.card ι ≤ n ∧
      Module.finrank ℂ
        (⨅ i : ι, LinearMap.ker (dAtCLM (cplx (r i)) z).toLinearMap : Submodule ℂ (Cn n)) +
          Fintype.card ι = n := by
  let m := Fintype.card ι
  let σ : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let L : Cn n →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin m => dAtCLM (cplx (r (σ j))) z)
  have hL_apply : ∀ (v : Cn n) (j : Fin m), L v j = dAtCLM (cplx (r (σ j))) z v := fun _ _ => rfl
  have hlin_m : LinearIndependent ℂ (fun j : Fin m => dAtCLM (cplx (r (σ j))) z) :=
    h.comp σ σ.injective
  have hsurj : Function.Surjective L.toLinearMap := by
    rw [← LinearMap.range_eq_top]
    rw [← Submodule.orthogonal_eq_bot_iff]
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ j : Fin m, conj (c j) • dAtCLM (cplx (r (σ j))) z = 0 := by
      ext v
      have hinner : inner ℂ c (L v) = 0 :=
        (Submodule.mem_orthogonal' _ c).mp hc _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simp only [Pi.star_def, RCLike.star_def, dotProduct, hL_apply,
        sum_apply, smul_apply, smul_eq_mul, zero_apply] at hinner ⊢
      simpa [mul_comm] using hinner
    have hc0 : ∀ j : Fin m, conj (c j) = 0 := Fintype.linearIndependent_iff.mp hlin_m _ hsum
    ext j
    have hcj : c j = 0 := by simpa using congr_arg conj (hc0 j)
    simpa using hcj
  have hker : LinearMap.ker L.toLinearMap =
      ⨅ i : ι, LinearMap.ker (dAtCLM (cplx (r i)) z).toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
    constructor
    · intro hv i
      have hj := congr_arg (fun y : EuclideanSpace ℂ (Fin m) => y (σ.symm i)) hv
      simpa [hL_apply] using hj
    · intro hv
      ext j
      simpa [hL_apply] using hv (σ j)
  have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, hker, add_comm] at hrn
  exact ⟨by omega, hrn⟩

end Catlin.Cited
