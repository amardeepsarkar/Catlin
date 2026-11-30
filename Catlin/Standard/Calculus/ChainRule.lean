import Mathlib
import Catlin.Core.VectorField
import Catlin.Standard.Holomorphic.Pullback

/-!
# Catlin.Standard.Calculus.ChainRule

Holomorphic and diagonal-linear Wirtinger chain rules on `ℂᴺ` and complex normed spaces,
supporting the foundational leaf `found:chain-rule` (`Catlin.Cited.chainRule`) and its
downstream equivariance caller `c87:aux:W7a-dilation-equivariance`.

Builds on the shared Wirtinger chain-rule and diagonal-map infrastructure in
`Catlin.Standard.Holomorphic.WirtingerChain` and `Catlin.Standard.Holomorphic.Pullback`:
* General `C¹` / `C^k` (`1 ≤ k`) and pointwise `DifferentiableAt` holomorphic chain rules (`ℝ`- and
  `ℂ`-Fréchet derivatives, directional `dzDir`/`dzbarDir`, rectangular `Cn M → Cn N`, and `Cn N → Cn N`).
* Unconditional equivariance under invertible diagonal linear maps `Δ(z) = (c_k z_k)_k` (`c_k ≠ 0`)
  without spurious differentiability hypotheses on test functions or smoothness hypotheses on vector
  fields: first-order `dz`/`dzbar`, mixed second-order `dz_dzbar`, multi-index `wirt`,
  `VField.apply`/`applyBar`, `CVField.apply`, `leviAt`, `CVField.ddbar`, and generic list-`∂∂̄`
  evaluation matching `C84.evalListDdbar`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.Standard.Holomorphic

namespace Catlin.Standard.Calculus.ChainRule

/-! ### 1. General `C¹` / `C^k` / `DifferentiableAt` holomorphic chain rules -/

section HolomorphicChain

/-- Real Fréchet derivative (`HasFDerivAt`) of a composition `f ∘ Φ` with `Φ` complex
differentiable at `w` and `f` real differentiable at `Φ w`. -/
theorem holomorphic_hasFDerivAt_comp {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → E'} {f : E' → F} {w : E}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) :
    HasFDerivAt (f ∘ Φ) ((fderiv ℝ f (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ)) w :=
  hf.hasFDerivAt.comp w (hΦ.hasFDerivAt.restrictScalars ℝ)

/-- Real `fderiv` composition formula when `Φ` is `ℂ`-differentiable at `w` and `f` is
`ℝ`-differentiable at `Φ w`. -/
theorem holomorphic_fderiv_comp {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → E'} {f : E' → F} {w : E}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) :
    fderiv ℝ (f ∘ Φ) w = (fderiv ℝ f (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ) :=
  (holomorphic_hasFDerivAt_comp hf hΦ).fderiv

/-- Coordinate-free directional holomorphic chain rule on open sets `V ⊆ E`, `U ⊆ E'` for any
`C^k` (`1 ≤ k : ℕ∞ω`) function `f` on `U`. -/
theorem holomorphic_chainRule_dir {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {V : Set E} {U : Set E'} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : E → E'} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {k : ℕ∞ω} (hk : 1 ≤ k) {f : E' → ℂ} (hf : ContDiffOn ℝ k f U)
    {w : E} (hw : w ∈ V) (v : E) :
    dzDir v (f ∘ Φ) w = dzDir (fderiv ℂ Φ w v) f (Φ w) ∧
    dzbarDir v (f ∘ Φ) w = dzbarDir (fderiv ℂ Φ w v) f (Φ w) := by
  have hfAt : DifferentiableAt ℝ f (Φ w) :=
    ((hf.of_le hk).contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt one_ne_zero
  have hΦAt : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hV.mem_nhds hw)
  exact ⟨dzDir_comp_holomorphic hfAt hΦAt v, dzbarDir_comp_holomorphic hfAt hΦAt v⟩

/-- Pointwise holomorphic Wirtinger chain rule for maps `Φ : ℂᴹ → ℂᴺ` (`DifferentiableAt ℂ Φ w`
and `DifferentiableAt ℝ f (Φ w)`). -/
theorem holomorphic_chainRule_differentiableAt {M N : ℕ}
    {Φ : Cn M → Cn N} {f : Cn N → ℂ} {w : Cn M}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) (j : Fin M) :
    dz j (f ∘ Φ) w = ∑ l : Fin N, dz l f (Φ w) * dz j (fun y => Φ y l) w ∧
    dzbar j (f ∘ Φ) w = ∑ l : Fin N, dzbar l f (Φ w) * conj (dz j (fun y => Φ y l) w) :=
  ⟨dz_comp_holomorphic hf hΦ j, dzbar_comp_holomorphic hf hΦ j⟩

/-- Rectangular holomorphic Wirtinger chain rule on open sets `V ⊆ ℂᴹ`, `U ⊆ ℂᴺ` for any
`C^k` (`1 ≤ k : ℕ∞ω`) function `f` on `U`. -/
theorem holomorphic_chainRule_rect {M N : ℕ} {V : Set (Cn M)} {U : Set (Cn N)}
    (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn M → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {k : ℕ∞ω} (hk : 1 ≤ k) {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    {w : Cn M} (hw : w ∈ V) (j : Fin M) :
    dz j (f ∘ Φ) w = ∑ l : Fin N, dz l f (Φ w) * dz j (fun y => Φ y l) w ∧
    dzbar j (f ∘ Φ) w = ∑ l : Fin N, dzbar l f (Φ w) * conj (dz j (fun y => Φ y l) w) := by
  have hfAt : DifferentiableAt ℝ f (Φ w) :=
    ((hf.of_le hk).contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt one_ne_zero
  have hΦAt : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hV.mem_nhds hw)
  exact holomorphic_chainRule_differentiableAt hfAt hΦAt j

/-- Square `C¹` holomorphic Wirtinger chain rule on open sets `V, U ⊆ ℂᴺ`, directly backing
`Catlin.Cited.chainRule`. -/
theorem holomorphic_chainRule_c1 {N : ℕ} {V U : Set (Cn N)}
    (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ 1 f U)
    {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dz j (f ∘ Φ) w = ∑ k : Fin N, dz k f (Φ w) * dz j (fun y => Φ y k) w ∧
    dzbar j (f ∘ Φ) w = ∑ k : Fin N, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w) :=
  holomorphic_chainRule_rect hV hU hΦ hMaps le_rfl hf hw j

/-- Vanishing of `∂̄_{w_j} Φ_l` on `V` for a holomorphic map `Φ : ℂᴹ → ℂᴺ`. -/
theorem holomorphic_coord_dzbar_eq_zero {M N : ℕ} {V : Set (Cn M)} (hV : IsOpen V)
    {Φ : Cn M → Cn N} (hΦ : DifferentiableOn ℂ Φ V)
    {w : Cn M} (hw : w ∈ V) (j : Fin M) (l : Fin N) :
    dzbar j (fun y => Φ y l) w = 0 :=
  dzbar_of_differentiableAt_complex
    (differentiableAt_complex_cn_iff.mp (hΦ.differentiableAt (hV.mem_nhds hw)) l) j

end HolomorphicChain

/-! ### 2. Unconditional diagonal linear change-of-variables engine -/

section DiagonalEquivariance

private theorem dz_eq_zero_of_not_differentiableAt {n : ℕ} {g : Cn n → ℂ} {x : Cn n}
    (hg : ¬ DifferentiableAt ℝ g x) (j : Fin n) :
    dz j g x = 0 := by
  simp [dz, dzDir, fderiv_zero_of_not_differentiableAt hg]

private theorem dzbar_eq_zero_of_not_differentiableAt {n : ℕ} {g : Cn n → ℂ} {x : Cn n}
    (hg : ¬ DifferentiableAt ℝ g x) (j : Fin n) :
    dzbar j g x = 0 := by
  simp [dzbar, dzbarDir, fderiv_zero_of_not_differentiableAt hg]

/-- An invertible diagonal linear map `Δ(z) = (c_k z_k)_k` (`c_k ≠ 0`) preserves real
differentiability of any function `g` at every point `w`. -/
theorem differentiableAt_comp_of_eq_diagMap_iff {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (g : Cn n → ℂ) (w : Cn n) :
    DifferentiableAt ℝ (g ∘ Δ) w ↔ DifferentiableAt ℝ g (Δ w) := by
  let eCLE := diagCLE c hc
  have heq : (eCLE : Cn n → Cn n) = Δ := by
    funext z
    apply Cn.ext
    intro k
    exact (hΔ z k).symm
  constructor
  · intro hcomp
    have hcomp' : DifferentiableAt ℝ (g ∘ (eCLE : Cn n → Cn n)) w := by
      simpa [heq] using hcomp
    have hinv : DifferentiableAt ℝ ((eCLE.symm : Cn n → Cn n)) (Δ w) :=
      eCLE.symm.differentiable.differentiableAt.restrictScalars ℝ
    have hpt : eCLE.symm (Δ w) = w := by
      rw [← heq]
      exact eCLE.symm_apply_apply w
    have hcomp'' : DifferentiableAt ℝ (g ∘ (eCLE : Cn n → Cn n)) (eCLE.symm (Δ w)) := by
      rw [hpt]
      exact hcomp'
    have hfun : (g ∘ (eCLE : Cn n → Cn n)) ∘ (eCLE.symm : Cn n → Cn n) = g := by
      funext z
      simp
    have hres := hcomp''.comp (Δ w) hinv
    simpa [hfun] using hres
  · intro hg
    have hf : DifferentiableAt ℝ (eCLE : Cn n → Cn n) w :=
      eCLE.differentiable.differentiableAt.restrictScalars ℝ
    exact hg.comp w (by simpa [heq] using hf)

/-- Unconditional first-order `∂_{w_j}` diagonal chain rule (requires no differentiability on `g`). -/
theorem dz_comp_of_eq_diagMap_of_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (g : Cn n → ℂ) (w : Cn n) (j : Fin n) :
    dz j (g ∘ Δ) w = c j * dz j g (Δ w) := by
  by_cases hg : DifferentiableAt ℝ g (Δ w)
  · exact dz_comp_of_eq_diagMap hΔ hg j
  · have hcomp : ¬ DifferentiableAt ℝ (g ∘ Δ) w :=
      fun h => hg ((differentiableAt_comp_of_eq_diagMap_iff hc hΔ g w).mp h)
    rw [dz_eq_zero_of_not_differentiableAt hcomp j, dz_eq_zero_of_not_differentiableAt hg j, mul_zero]

/-- Unconditional first-order `∂_{w̄_j}` diagonal chain rule (requires no differentiability on `g`). -/
theorem dzbar_comp_of_eq_diagMap_of_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (g : Cn n → ℂ) (w : Cn n) (j : Fin n) :
    dzbar j (g ∘ Δ) w = conj (c j) * dzbar j g (Δ w) := by
  by_cases hg : DifferentiableAt ℝ g (Δ w)
  · exact dzbar_comp_of_eq_diagMap hΔ hg j
  · have hcomp : ¬ DifferentiableAt ℝ (g ∘ Δ) w :=
      fun h => hg ((differentiableAt_comp_of_eq_diagMap_iff hc hΔ g w).mp h)
    rw [dzbar_eq_zero_of_not_differentiableAt hcomp j, dzbar_eq_zero_of_not_differentiableAt hg j,
      mul_zero]

/-- Unconditional mixed second-order `∂_{w_j} ∂_{w̄_k}` diagonal chain rule. -/
theorem dz_dzbar_comp_of_eq_diagMap_of_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z i, Δ z i = c i * z i) (g : Cn n → ℂ) (w : Cn n) (j k : Fin n) :
    dz j (dzbar k (g ∘ Δ)) w = c j * conj (c k) * dz j (dzbar k g) (Δ w) := by
  have h1 : dzbar k (g ∘ Δ) = fun y => conj (c k) * (dzbar k g ∘ Δ) y :=
    funext fun y => dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ g y k
  rw [h1, dz_const_mul, dz_comp_of_eq_diagMap_of_ne_zero hc hΔ (dzbar k g) w j]
  ring

/-- Unconditional mixed second-order `∂_{w̄_j} ∂_{w_k}` diagonal chain rule. -/
theorem dzbar_dz_comp_of_eq_diagMap_of_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z i, Δ z i = c i * z i) (g : Cn n → ℂ) (w : Cn n) (j k : Fin n) :
    dzbar j (dz k (g ∘ Δ)) w = conj (c j) * c k * dzbar j (dz k g) (Δ w) := by
  have h1 : dz k (g ∘ Δ) = fun y => c k * (dz k g ∘ Δ) y :=
    funext fun y => dz_comp_of_eq_diagMap_of_ne_zero hc hΔ g y k
  rw [h1, dzbar_const_mul, dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ (dz k g) w j]
  ring

private theorem iterate_dz_comp_diag_uncond {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (j : Fin n) (m : ℕ) :
    ∀ (g : Cn n → ℂ) (w : Cn n),
      (dz j)^[m] (g ∘ Δ) w = c j ^ m * ((dz j)^[m] g (Δ w)) := by
  induction m with
  | zero => intro g w; simp
  | succ m ih =>
    intro g w
    have hfun : (dz j)^[m] (g ∘ Δ) = fun y => c j ^ m * (((dz j)^[m] g) ∘ Δ) y :=
      funext fun y => ih g y
    rw [Function.iterate_succ_apply', hfun, dz_const_mul,
      dz_comp_of_eq_diagMap_of_ne_zero hc hΔ ((dz j)^[m] g) w j, Function.iterate_succ_apply']
    ring

private theorem iterate_dzbar_comp_diag_uncond {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (j : Fin n) (m : ℕ) :
    ∀ (g : Cn n → ℂ) (w : Cn n),
      (dzbar j)^[m] (g ∘ Δ) w = conj (c j) ^ m * ((dzbar j)^[m] g (Δ w)) := by
  induction m with
  | zero => intro g w; simp
  | succ m ih =>
    intro g w
    have hfun : (dzbar j)^[m] (g ∘ Δ) = fun y => conj (c j) ^ m * (((dzbar j)^[m] g) ∘ Δ) y :=
      funext fun y => ih g y
    rw [Function.iterate_succ_apply', hfun, dzbar_const_mul,
      dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ ((dzbar j)^[m] g) w j,
      Function.iterate_succ_apply']
    ring

private theorem foldr_comp_diag_uncond {n : ℕ} {Δ : Cn n → Cn n}
    (op : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (scalar : Fin n → ℂ)
    (hop_const : ∀ (j : Fin n) (a : ℂ) (g : Cn n → ℂ) (w : Cn n),
      op j (fun z => a * g z) w = a * op j g w)
    (hop_diag : ∀ (j : Fin n) (m : ℕ) (g : Cn n → ℂ) (w : Cn n),
      (op j)^[m] (g ∘ Δ) w = scalar j ^ m * ((op j)^[m] g (Δ w)))
    (k : Fin n → ℕ) :
    ∀ (l : _root_.List (Fin n)), l.Nodup →
      ∀ (g : Cn n → ℂ) (w : Cn n),
        l.foldr (fun j h => (op j)^[k j] h) (g ∘ Δ) w =
          (∏ j ∈ l.toFinset, scalar j ^ k j) *
            l.foldr (fun j h => (op j)^[k j] h) g (Δ w) := by
  have hop_iter_const : ∀ (j : Fin n) (m : ℕ) (a : ℂ) (g : Cn n → ℂ),
      (op j)^[m] (fun z => a * g z) = fun z => a * (op j)^[m] g z := by
    intro j m a g
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      have h1 : op j (fun z => a * g z) = fun z => a * op j g z :=
        funext fun z => hop_const j a g z
      simp only [Function.iterate_succ_apply, h1]
      exact ih (op j g)
  intro l hl
  induction l with
  | nil => intro g w; simp
  | cons a tail ih =>
    intro g w
    rcases _root_.List.nodup_cons.mp hl with ⟨ha_not_mem, htail_nodup⟩
    have hfun : tail.foldr (fun j h => (op j)^[k j] h) (g ∘ Δ) =
        fun y => (∏ j ∈ tail.toFinset, scalar j ^ k j) *
          ((tail.foldr (fun j h => (op j)^[k j] h) g) ∘ Δ) y :=
      funext fun y => ih htail_nodup g y
    simp only [_root_.List.foldr_cons]
    rw [hfun, hop_iter_const a (k a)]
    dsimp only
    rw [hop_diag a (k a)]
    have ha_fin : a ∉ tail.toFinset := by simpa [_root_.List.mem_toFinset] using ha_not_mem
    simp only [_root_.List.toFinset_cons, Finset.prod_insert ha_fin]
    ring

/-- Unconditional higher-order Wirtinger chain rule for an invertible diagonal linear map
`Δ(z) = (c_k z_k)_k` (`c_k ≠ 0`):
`D^α D̄^β (g ∘ Δ)(w) = (∏_j c_j^{α_j} conj(c_j)^{β_j}) (D^α D̄^β g)(Δ w)`. -/
theorem wirt_comp_of_eq_diagMap_of_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k)
    (g : Cn n → ℂ) (α β : Fin n → ℕ) (w : Cn n) :
    wirt α β (g ∘ Δ) w =
      (∏ j : Fin n, c j ^ α j * conj (c j) ^ β j) * wirt α β g (Δ w) := by
  unfold wirt wirtDir
  change (_root_.List.finRange n).foldr (fun j h => (dz j)^[α j] h)
      ((_root_.List.finRange n).foldr (fun j h => (dzbar j)^[β j] h) (g ∘ Δ)) w =
    (∏ j : Fin n, c j ^ α j * conj (c j) ^ β j) *
      ((_root_.List.finRange n).foldr (fun j h => (dz j)^[α j] h)
        ((_root_.List.finRange n).foldr (fun j h => (dzbar j)^[β j] h) g) (Δ w))
  have hnodup : (_root_.List.finRange n).Nodup := _root_.List.nodup_finRange n
  have htoFinset : (_root_.List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  have hbar : (_root_.List.finRange n).foldr (fun j h => (dzbar j)^[β j] h) (g ∘ Δ) =
      fun y => (∏ j : Fin n, conj (c j) ^ β j) *
        (((_root_.List.finRange n).foldr (fun j h => (dzbar j)^[β j] h) g) ∘ Δ) y := by
    funext y
    have h := foldr_comp_diag_uncond dzbar (fun j => conj (c j))
      (fun j a h z => dzbar_const_mul j a h z)
      (iterate_dzbar_comp_diag_uncond hc hΔ) β (_root_.List.finRange n) hnodup g y
    simpa [htoFinset] using h
  have hdz_iter_const : ∀ (j : Fin n) (m : ℕ) (a : ℂ) (h : Cn n → ℂ),
      (dz j)^[m] (fun z => a * h z) = fun z => a * (dz j)^[m] h z := by
    intro j m a h
    induction m generalizing h with
    | zero => rfl
    | succ m ih =>
      have h1 : dz j (fun z => a * h z) = fun z => a * dz j h z :=
        funext fun z => dz_const_mul j a h z
      simp only [Function.iterate_succ_apply, h1]
      exact ih (dz j h)
  have hfold_const : ∀ (l : _root_.List (Fin n)) (a : ℂ) (h : Cn n → ℂ),
      l.foldr (fun j u => (dz j)^[α j] u) (fun z => a * h z) =
        fun z => a * l.foldr (fun j u => (dz j)^[α j] u) h z := by
    intro l a h
    induction l with
    | nil => rfl
    | cons b tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact hdz_iter_const b (α b) a _
  rw [hbar, hfold_const]
  dsimp only
  have hdz := foldr_comp_diag_uncond dz c
    (fun j a h z => dz_const_mul j a h z)
    (iterate_dz_comp_diag_uncond hc hΔ) α (_root_.List.finRange n) hnodup
    ((_root_.List.finRange n).foldr (fun j h => (dzbar j)^[β j] h) g) w
  rw [htoFinset] at hdz
  rw [hdz, ← mul_assoc, mul_comm (∏ j : Fin n, conj (c j) ^ β j), ← Finset.prod_mul_distrib]

/-- Unconditional higher-order Wirtinger chain rule for a positive real diagonal linear map
`Δ(z) = (e_k z_k)_k` (`e_k > 0`):
`D^α D̄^β (g ∘ Δ)(w) = ((∏_j e_j^{(α + β)_j} : ℝ) : ℂ) * (D^α D̄^β g)(Δ w)`. -/
theorem wirt_comp_of_eq_diagReal_pos {n : ℕ} {e : Fin n → ℝ} (he : ∀ k, 0 < e k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (e k : ℂ) * z k)
    (g : Cn n → ℂ) (α β : Fin n → ℕ) (w : Cn n) :
    wirt α β (g ∘ Δ) w =
      ((∏ j : Fin n, e j ^ (α + β) j : ℝ) : ℂ) * wirt α β g (Δ w) := by
  have hc : ∀ k, (e k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (he k).ne'
  rw [wirt_comp_of_eq_diagMap_of_ne_zero hc hΔ g α β w]
  congr 1
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.conj_ofReal, Pi.add_apply, pow_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow]

/-- Action of the diagonal pull-back `(1,0)` field `Φ^# X` on `g ∘ Δ`. -/
theorem vfield_pullback_diag_apply {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (X : VField n) (g : Cn n → ℂ) (w : Cn n) :
    (VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹).apply (g ∘ Δ) w =
      X.apply g (Δ w) := by
  have hc : ∀ j, (e j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (he j).ne'
  simp only [VField.apply_def, VField.ofCoeff_apply, VField.coeff_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dz_comp_of_eq_diagMap_of_ne_zero hc hΔ g w j]
  have hej : (e j : ℂ) ≠ 0 := hc j
  calc X (Δ w) j * (e j : ℂ)⁻¹ * ((e j : ℂ) * dz j g (Δ w))
      = X (Δ w) j * ((e j : ℂ)⁻¹ * (e j : ℂ)) * dz j g (Δ w) := by ring
    _ = X (Δ w) j * dz j g (Δ w) := by rw [inv_mul_cancel₀ hej, mul_one]

/-- Action of the conjugate diagonal pull-back `(0,1)` field `overline{Φ^# X}` on `g ∘ Δ`. -/
theorem vfield_pullback_diag_applyBar {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (X : VField n) (g : Cn n → ℂ) (w : Cn n) :
    (VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹).applyBar (g ∘ Δ) w =
      X.applyBar g (Δ w) := by
  have hc : ∀ j, (e j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (he j).ne'
  simp only [VField.applyBar_def, VField.ofCoeff_apply, VField.coeff_apply, map_mul, map_inv₀,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ g w j, Complex.conj_ofReal]
  have hej : (e j : ℂ) ≠ 0 := hc j
  calc conj (X (Δ w) j) * (e j : ℂ)⁻¹ * ((e j : ℂ) * dzbar j g (Δ w))
      = conj (X (Δ w) j) * ((e j : ℂ)⁻¹ * (e j : ℂ)) * dzbar j g (Δ w) := by ring
    _ = conj (X (Δ w) j) * dzbar j g (Δ w) := by rw [inv_mul_cancel₀ hej, mul_one]

/-- Action of the complex vector field diagonal pull-back `⟨pullVF Z.hol, pullVF Z.bar⟩` on
`g ∘ Δ`. -/
theorem cvfield_pullback_diag_apply {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (Z : CVField n) (g : Cn n → ℂ) (w : Cn n) :
    let pullVF : VField n → VField n := fun X =>
      VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹
    ({ hol := pullVF Z.hol, bar := pullVF Z.bar } : CVField n).apply (g ∘ Δ) w =
      Z.apply g (Δ w) := by
  simp only [CVField.apply]
  rw [vfield_pullback_diag_apply he hΔ Z.hol g w,
    vfield_pullback_diag_applyBar he hΔ Z.bar g w]

/-- Complex Hessian bilinear sum invariance under positive real diagonal change of variables. -/
theorem diag_hessian_sum {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (u x : Fin n → Cn n → ℂ) (w : Cn n) :
    (∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k (f ∘ Δ)) w * (u j (Δ w) / (e j : ℂ)) * (x k (Δ w) / (e k : ℂ))) =
      ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) (Δ w) * u j (Δ w) * x k (Δ w) := by
  have hc : ∀ j, (e j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (he j).ne'
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [dz_dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ f w j k, Complex.conj_ofReal]
  have hej : (e j : ℂ) ≠ 0 := hc j
  have hek : (e k : ℂ) ≠ 0 := hc k
  field_simp [hej, hek]

/-- Levi form equivariance under positive real diagonal change of variables. -/
theorem leviAt_pullback_diag {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (X Y : VField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    leviAt (f ∘ Δ) w (pullVF X w) (pullVF Y w) = leviAt f (Δ w) (X (Δ w)) (Y (Δ w)) := by
  have hc : ∀ j, (e j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (he j).ne'
  simp only [leviAt_def, VField.ofCoeff_apply, VField.coeff_apply, map_mul, map_inv₀,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [dz_dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ f w j k, Complex.conj_ofReal]
  have hej : (e j : ℂ) ≠ 0 := hc j
  have hek : (e k : ℂ) ≠ 0 := hc k
  calc ((e j : ℂ) * (e k : ℂ) * dz j (dzbar k f) (Δ w)) *
        (X (Δ w) j * (e j : ℂ)⁻¹) * (conj (Y (Δ w) k) * (e k : ℂ)⁻¹)
      = dz j (dzbar k f) (Δ w) * X (Δ w) j * conj (Y (Δ w) k) *
          ((e j : ℂ) * (e j : ℂ)⁻¹) * ((e k : ℂ) * (e k : ℂ)⁻¹) := by ring
    _ = dz j (dzbar k f) (Δ w) * X (Δ w) j * conj (Y (Δ w) k) := by
          rw [mul_inv_cancel₀ hej, mul_inv_cancel₀ hek, mul_one, mul_one]

/-- Complex Hessian `CVField.ddbar` invariance under positive real diagonal change of variables for
arbitrary complex vector fields `Z₁, Z₂`. -/
theorem ddbar_pullback_diag {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (Z₁ Z₂ : CVField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    CVField.ddbar (f ∘ Δ) ⟨pullVF Z₁.hol, pullVF Z₁.bar⟩ ⟨pullVF Z₂.hol, pullVF Z₂.bar⟩ w =
      CVField.ddbar f Z₁ Z₂ (Δ w) := by
  simp only [CVField.ddbar]
  rw [leviAt_pullback_diag he hΔ f Z₁.hol Z₂.bar w,
    leviAt_pullback_diag he hΔ f Z₂.hol Z₁.bar w]

/-- Pure `(1,0)` / `(0,1)` `CVField.ddbar` invariance under positive real diagonal change of
variables. -/
theorem ddbar_pullback_diag_ofHol_ofBar {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (X Y : VField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    CVField.ddbar (f ∘ Δ) (CVField.ofHol (pullVF X)) (CVField.ofBar (pullVF Y)) w =
      CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (Δ w) := by
  intro pullVF
  have hp0 : pullVF 0 = 0 := by
    ext z j
    simp [pullVF]
  have h1 : CVField.ofHol (pullVF X) =
      ⟨pullVF (CVField.ofHol X).hol, pullVF (CVField.ofHol X).bar⟩ := by
    simp [CVField.ofHol, hp0]
  have h2 : CVField.ofBar (pullVF Y) =
      ⟨pullVF (CVField.ofBar Y).hol, pullVF (CVField.ofBar Y).bar⟩ := by
    simp [CVField.ofBar, hp0]
  rw [h1, h2]
  exact ddbar_pullback_diag he hΔ f (CVField.ofHol X) (CVField.ofBar Y) w

/-- Scalar linearity of `CVField.apply` without differentiability assumptions. -/
theorem cvfield_apply_const_mul {n : ℕ} (c : ℂ) (Z : CVField n) (g : Cn n → ℂ) (w : Cn n) :
    Z.apply (fun y => c * g y) w = c * Z.apply g w := by
  simp only [CVField.apply, VField.apply_def, VField.applyBar_def, dz_const_mul, dzbar_const_mul,
    Finset.mul_sum, mul_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ => by ring)
    (Finset.sum_congr rfl fun j _ => by ring)

/-- Generic list-`∂∂̄` equivariance under positive real diagonal change of variables and per-entry
real scaling, parameterized over any evaluator matching `C84.evalListDdbar` (without smoothness
hypotheses on the vector fields). -/
theorem evalList_ddbar_diag_realSmul_generic {n : ℕ} {α : Type*}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (scale : α → ℝ) (field : α → CVField n)
    (c₀ : ℝ) (f : Cn n → ℂ) (w : _root_.List α) (y : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j z => L.coeff j (Δ z) * ((e j : ℂ))⁻¹
    let transform : α → CVField n := fun x =>
      { hol := (scale x : ℂ) • pullVF (field x).hol
        bar := (scale x : ℂ) • pullVF (field x).bar }
    eval (fun x => (c₀ : ℂ) * f (Δ x)) (w.map transform) y =
      ((c₀ * (w.map scale).prod : ℝ) : ℂ) * eval f (w.map field) (Δ y) := by
  induction w generalizing y with
  | nil => simp [h0]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tail⟩
    · simp [h1]
    · rcases tail with _ | ⟨c, tail'⟩
      · simp only [_root_.List.map_cons, _root_.List.map_nil, _root_.List.prod_cons,
          _root_.List.prod_nil, mul_one, h2]
        let pullVF : VField n → VField n := fun L =>
          VField.ofCoeff fun j z => L.coeff j (Δ z) * ((e j : ℂ))⁻¹
        let pullCVF : CVField n → CVField n := fun Z => ⟨pullVF Z.hol, pullVF Z.bar⟩
        change CVField.ddbar (fun x => (c₀ : ℂ) * (f ∘ Δ) x)
            { hol := (scale a : ℂ) • (pullCVF (field a)).hol
              bar := (scale a : ℂ) • (pullCVF (field a)).bar }
            { hol := (scale b : ℂ) • (pullCVF (field b)).hol
              bar := (scale b : ℂ) • (pullCVF (field b)).bar } y = _
        rw [CVField.ddbar_const_mul, CVField.ddbar_realSmul_left, CVField.ddbar_realSmul_right,
          ddbar_pullback_diag he hΔ f (field a) (field b) y]
        push_cast
        ring
      · let rest := b :: c :: tail'
        let pullVF : VField n → VField n := fun L =>
          VField.ofCoeff fun j z => L.coeff j (Δ z) * ((e j : ℂ))⁻¹
        let pullCVF : CVField n → CVField n := fun Z => ⟨pullVF Z.hol, pullVF Z.bar⟩
        let transform : α → CVField n := fun x =>
          { hol := (scale x : ℂ) • pullVF (field x).hol
            bar := (scale x : ℂ) • pullVF (field x).bar }
        have hfun : eval (fun x => (c₀ : ℂ) * f (Δ x)) (rest.map transform) =
            fun z => ((c₀ * (rest.map scale).prod : ℝ) : ℂ) * (eval f (rest.map field) ∘ Δ) z := by
          funext z
          exact ih z
        change eval (fun x => (c₀ : ℂ) * f (Δ x))
            (transform a :: transform b :: transform c :: tail'.map transform) y =
          ((c₀ * (scale a * (rest.map scale).prod) : ℝ) : ℂ) *
            eval f (field a :: field b :: field c :: tail'.map field) (Δ y)
        rw [hcons, hcons f (field a) (field b) (field c) (tail'.map field)]
        change ({ hol := (scale a : ℂ) • (pullCVF (field a)).hol
                  bar := (scale a : ℂ) • (pullCVF (field a)).bar } : CVField n).apply
            (eval (fun x => (c₀ : ℂ) * f (Δ x)) (rest.map transform)) y = _
        rw [hfun, CVField.realSmul_apply, cvfield_apply_const_mul,
          cvfield_pullback_diag_apply he hΔ (field a) (eval f (rest.map field)) y]
        push_cast
        simp only [rest, _root_.List.map_cons]
        ring

/-- Word-realization specialization of `evalList_ddbar_diag_realSmul_generic` for
`_root_.List (Fin n × Bool)` words (`C84.Word n`), without importing `Catlin.C84`. -/
theorem evalList_ddbar_diag_word_generic {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (c₀ : ℝ) (c : Fin n → ℝ) (X : Fin n → VField n)
    (f : Cn n → ℂ) (w : _root_.List (Fin n × Bool)) (y : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j z => L.coeff j (Δ z) * ((e j : ℂ))⁻¹
    let X' : Fin n → VField n := fun k => (c k : ℂ) • pullVF (X k)
    let realize : (Fin n → VField n) → _root_.List (Fin n × Bool) → _root_.List (CVField n) :=
      fun Y u => u.map fun xb => if xb.2 then CVField.ofBar (Y xb.1) else CVField.ofHol (Y xb.1)
    eval (fun x => (c₀ : ℂ) * f (Δ x)) (realize X' w) y =
      ((c₀ * (w.map fun x => c x.1).prod : ℝ) : ℂ) * eval f (realize X w) (Δ y) := by
  intro pullVF X' realize
  let scale : Fin n × Bool → ℝ := fun x => c x.1
  let field : Fin n × Bool → CVField n :=
    fun xb => if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1)
  have hp0 : pullVF 0 = 0 := by ext z j; simp [pullVF]
  have hmap_realize : realize X' w =
      w.map (fun xb => { hol := (scale xb : ℂ) • pullVF (field xb).hol
                         bar := (scale xb : ℂ) • pullVF (field xb).bar }) := by
    change w.map (fun xb => if xb.2 then CVField.ofBar (X' xb.1) else CVField.ofHol (X' xb.1)) = _
    refine _root_.List.map_congr_left fun xb _ => ?_
    cases hb : xb.2 <;> simp [field, scale, X', hb, CVField.ofHol, CVField.ofBar, hp0]
  have hmap_field : realize X w = w.map field := rfl
  have hprod : (w.map fun x => c x.1).prod = (w.map scale).prod := rfl
  rw [hmap_realize, hmap_field, hprod]
  exact evalList_ddbar_diag_realSmul_generic eval h0 h1 h2 hcons he hΔ scale field c₀ f w y

end DiagonalEquivariance

end Catlin.Standard.Calculus.ChainRule
