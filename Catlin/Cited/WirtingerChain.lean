import Catlin.Standard.Holomorphic.WirtingerChainParam

/-!
# Catlin.Cited.WirtingerChain

Foundational result `found:wirtinger-chain` (Chapter W2 Foundations): chain rule for Wirtinger
derivatives of smooth maps `F : V → U` between open subsets `V ⊆ ℂᵏ` and `U ⊆ ℂᵐ`, together with
conjugation of Wirtinger derivatives and parameter-space (`ℂⁿ × ℂᴺ`) wrappers for `dzParam`,
`dzbarParam`, `dtheta`, and `dthetabar` used in `W2a`, `W2b` (`c84:lem:9.1`), and `W3c`
(`c84:aux:W3-hol-normalization`).

Proved from Mathlib via `Catlin.Standard.Holomorphic.WirtingerChain` and
`Catlin.Standard.Holomorphic.WirtingerChainParam`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:wirtinger-chain] Chain rule for Wirtinger derivatives: for open sets `V ⊆ ℂᵏ` and
`U ⊆ ℂᵐ`, a smooth map `F : V → U`, and `f ∈ C^∞(U; ℂ)`, for each `y ∈ V` and `q : Fin k`,
`∂_{y_q}(f ∘ F)(y) = ∑ i, (∂_{x_i} f (F y) * ∂_{y_q} F_i (y) + ∂_{x̄_i} f (F y) * ∂_{y_q} F̄_i (y))`,
the analogous formula holds with `∂_{ȳ_q}` in place of `∂_{y_q}`, and
`∂_{y_q} F̄_i (y) = conj (∂_{ȳ_q} F_i (y))` (together with
`∂_{ȳ_q} F̄_i (y) = conj (∂_{y_q} F_i (y))`).
Reference: Krantz, *Function Theory of Several Complex Variables*, §1.1. -/
theorem wirtingerChain {k m : ℕ} {V : Set (Cn k)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {F : Cn k → Cn m} (hF : ContDiffOn ℝ ∞ F V) (hMaps : Set.MapsTo F V U) :
    (∀ ⦃f : Cn m → ℂ⦄, ContDiffOn ℝ ∞ f U → ∀ ⦃y : Cn k⦄, y ∈ V → ∀ q : Fin k,
      dz q (f ∘ F) y =
        ∑ i : Fin m,
          (dz i f (F y) * dz q (fun w => F w i) y +
            dzbar i f (F y) * dz q (fun w => conj (F w i)) y) ∧
      dzbar q (f ∘ F) y =
        ∑ i : Fin m,
          (dz i f (F y) * dzbar q (fun w => F w i) y +
            dzbar i f (F y) * dzbar q (fun w => conj (F w i)) y)) ∧
    (∀ ⦃y : Cn k⦄, y ∈ V → ∀ (q : Fin k) (i : Fin m),
      dz q (fun w => conj (F w i)) y = conj (dzbar q (fun w => F w i) y) ∧
      dzbar q (fun w => conj (F w i)) y = conj (dz q (fun w => F w i) y)) := by
  refine ⟨?_, ?_⟩
  · intro f hf y hy q
    have hfAt : DifferentiableAt ℝ f (F y) :=
      (hf.contDiffAt (hU.mem_nhds (hMaps hy))).differentiableAt (by simp)
    have hFAt : DifferentiableAt ℝ F y :=
      (hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    exact ⟨dz_comp_sum hfAt hFAt q, dzbar_comp_sum hfAt hFAt q⟩
  · intro y _ q i
    exact ⟨dz_conj_eq_conj_dzbar q (fun w => F w i) y,
      dzbar_conj_eq_conj_dz q (fun w => F w i) y⟩

/-- Projection of `Catlin.Cited.wirtingerChain` for `∂_{y_q}(f ∘ F)`. -/
theorem wirtingerChain_dz {k m : ℕ} {V : Set (Cn k)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {F : Cn k → Cn m} (hF : ContDiffOn ℝ ∞ F V) (hMaps : Set.MapsTo F V U)
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ ∞ f U) {y : Cn k} (hy : y ∈ V) (q : Fin k) :
    dz q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dz q (fun w => F w i) y +
          dzbar i f (F y) * dz q (fun w => conj (F w i)) y) :=
  ((wirtingerChain hV hU hF hMaps).1 hf hy q).1

/-- Projection of `Catlin.Cited.wirtingerChain` for `∂_{ȳ_q}(f ∘ F)`. -/
theorem wirtingerChain_dzbar {k m : ℕ} {V : Set (Cn k)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {F : Cn k → Cn m} (hF : ContDiffOn ℝ ∞ F V) (hMaps : Set.MapsTo F V U)
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ ∞ f U) {y : Cn k} (hy : y ∈ V) (q : Fin k) :
    dzbar q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dzbar q (fun w => F w i) y +
          dzbar i f (F y) * dzbar q (fun w => conj (F w i)) y) :=
  ((wirtingerChain hV hU hF hMaps).1 hf hy q).2

/-- Combined `∂_{y_q}(f ∘ F)` projection of `Catlin.Cited.wirtingerChain` with `∂_{y_q} F̄_i`
rewritten as `conj (∂_{ȳ_q} F_i)`. -/
theorem wirtingerChain_dz_conj {k m : ℕ} {V : Set (Cn k)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {F : Cn k → Cn m} (hF : ContDiffOn ℝ ∞ F V) (hMaps : Set.MapsTo F V U)
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ ∞ f U) {y : Cn k} (hy : y ∈ V) (q : Fin k) :
    dz q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dz q (fun w => F w i) y +
          dzbar i f (F y) * conj (dzbar q (fun w => F w i) y)) := by
  rw [wirtingerChain_dz hV hU hF hMaps hf hy q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((wirtingerChain hV hU hF hMaps).2 hy q i).1]

/-- Combined `∂_{ȳ_q}(f ∘ F)` projection of `Catlin.Cited.wirtingerChain` with `∂_{ȳ_q} F̄_i`
rewritten as `conj (∂_{y_q} F_i)`. -/
theorem wirtingerChain_dzbar_conj {k m : ℕ} {V : Set (Cn k)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {F : Cn k → Cn m} (hF : ContDiffOn ℝ ∞ F V) (hMaps : Set.MapsTo F V U)
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ ∞ f U) {y : Cn k} (hy : y ∈ V) (q : Fin k) :
    dzbar q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dzbar q (fun w => F w i) y +
          dzbar i f (F y) * conj (dz q (fun w => F w i) y)) := by
  rw [wirtingerChain_dzbar hV hU hF hMaps hf hy q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((wirtingerChain hV hU hF hMaps).2 hy q i).2]

/-- Parameter-space (`ℂⁿ × ℂᴺ`) counterpart of `Catlin.Cited.wirtingerChain` for fiberwise
compositions `(w, θ) ↦ f (Φ (w, θ), θ)`, giving `dzParam`, `dzbarParam`, `dtheta`, and `dthetabar`
simultaneously (`c84:lem:9.1` & `c84:aux:W3-hol-normalization`). -/
theorem wirtingerChain_param_fiber {n m N : ℕ}
    {V : Set (Cn n × Cn N)} {U : Set (Cn m × Cn N)}
    (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn n × Cn N → Cn m} (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hMaps : ∀ x ∈ V, (Φ x, x.2) ∈ U)
    {f : Cn m × Cn N → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {x : Cn n × Cn N} (hx : x ∈ V) :
    (∀ j : Fin n,
      dzParam j (fun y => f (Φ y, y.2)) x =
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dzParam j (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * dzParam j (fun y => conj (Φ y i)) x) ∧
      dzbarParam j (fun y => f (Φ y, y.2)) x =
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dzbarParam j (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * dzbarParam j (fun y => conj (Φ y i)) x)) ∧
    (∀ l : Fin N,
      dtheta l (fun y => f (Φ y, y.2)) x =
        dtheta l f (Φ x, x.2) +
          ∑ i : Fin m,
            (dzParam i f (Φ x, x.2) * dtheta l (fun y => Φ y i) x +
              dzbarParam i f (Φ x, x.2) * dtheta l (fun y => conj (Φ y i)) x) ∧
      dthetabar l (fun y => f (Φ y, y.2)) x =
        dthetabar l f (Φ x, x.2) +
          ∑ i : Fin m,
            (dzParam i f (Φ x, x.2) * dthetabar l (fun y => Φ y i) x +
              dzbarParam i f (Φ x, x.2) * dthetabar l (fun y => conj (Φ y i)) x)) := by
  have hfAt : DifferentiableAt ℝ f (Φ x, x.2) :=
    (hf.contDiffAt (hU.mem_nhds (hMaps x hx))).differentiableAt (by simp)
  have hΦAt : DifferentiableAt ℝ Φ x :=
    (hΦ.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  exact ⟨fun j => ⟨dzParam_comp_fiber hfAt hΦAt j, dzbarParam_comp_fiber hfAt hΦAt j⟩,
    fun l => ⟨dtheta_comp_fiber hfAt hΦAt l, dthetabar_comp_fiber hfAt hΦAt l⟩⟩

/-- Parameter-space (`ℂⁿ × ℂᴺ`) counterpart of `Catlin.Cited.wirtingerChain` for compositions
`(w, θ) ↦ s (Φ (w, θ))` with `s : ℂᵐ → ℂ` (`c84:lem:9.1` Step 2(e),(f)). -/
theorem wirtingerChain_param_cn {n m N : ℕ}
    {V : Set (Cn n × Cn N)} {U : Set (Cn m)}
    (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn n × Cn N → Cn m} (hΦ : ContDiffOn ℝ ∞ Φ V) (hMaps : Set.MapsTo Φ V U)
    {s : Cn m → ℂ} (hs : ContDiffOn ℝ ∞ s U)
    {x : Cn n × Cn N} (hx : x ∈ V) :
    (∀ j : Fin n,
      dzParam j (s ∘ Φ) x =
        ∑ i : Fin m,
          (dz i s (Φ x) * dzParam j (fun y => Φ y i) x +
            dzbar i s (Φ x) * dzParam j (fun y => conj (Φ y i)) x) ∧
      dzbarParam j (s ∘ Φ) x =
        ∑ i : Fin m,
          (dz i s (Φ x) * dzbarParam j (fun y => Φ y i) x +
            dzbar i s (Φ x) * dzbarParam j (fun y => conj (Φ y i)) x)) ∧
    (∀ l : Fin N,
      dtheta l (s ∘ Φ) x =
        ∑ i : Fin m,
          (dz i s (Φ x) * dtheta l (fun y => Φ y i) x +
            dzbar i s (Φ x) * dtheta l (fun y => conj (Φ y i)) x) ∧
      dthetabar l (s ∘ Φ) x =
        ∑ i : Fin m,
          (dz i s (Φ x) * dthetabar l (fun y => Φ y i) x +
            dzbar i s (Φ x) * dthetabar l (fun y => conj (Φ y i)) x)) := by
  have hsAt : DifferentiableAt ℝ s (Φ x) :=
    (hs.contDiffAt (hU.mem_nhds (hMaps hx))).differentiableAt (by simp)
  have hΦAt : DifferentiableAt ℝ Φ x :=
    (hΦ.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  exact ⟨fun j => ⟨dzParam_comp_cn hsAt hΦAt j, dzbarParam_comp_cn hsAt hΦAt j⟩,
    fun l => ⟨dtheta_comp_cn hsAt hΦAt l, dthetabar_comp_cn hsAt hΦAt l⟩⟩

end Catlin.Cited
