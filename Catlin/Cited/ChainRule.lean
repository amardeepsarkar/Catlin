import Catlin.Standard.Calculus.ChainRule

/-!
# Catlin.Cited.ChainRule

Foundational result `found:chain-rule` (Chapter W7a Foundations, Axiom 35.136): Wirtinger chain
rule for a holomorphic map `Φ : ℂᴺ → ℂᴺ` and a `C¹` function `f` on an open set `U ⊇ Φ(V)`
(`V` open), together with ergonomic projections, `C^k` / rectangular / directional / pointwise
variants, and diagonal linear equivariance wrappers for `c87:aux:W7a-dilation-equivariance`.

Proved from Mathlib via `Catlin.Standard.Calculus.ChainRule` (and the shared Wirtinger chain-rule
core in `Catlin.Standard.Holomorphic.WirtingerChain` and `Catlin.Standard.Holomorphic.Pullback`,.3 item 5).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.Standard.Calculus.ChainRule

namespace Catlin.Cited

/-- [found:chain-rule] Chain rule for a holomorphic map `Φ : ℂᴺ → ℂᴺ` and a `C¹` function `f` on
an open set `U` containing `Φ(V)` (`V` open): for every `w ∈ V` and `j : Fin N`,
`∂(f ∘ Φ)/∂w_j (w) = ∑ k, (∂f/∂z_k)(Φ w) * (∂Φ_k/∂w_j)(w)` and
`∂(f ∘ Φ)/∂w̄_j (w) = ∑ k, (∂f/∂z̄_k)(Φ w) * conj ((∂Φ_k/∂w_j)(w))`.
Reference: R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex
Variables*, Ch. I, §1. -/
theorem chainRule {N : ℕ} {V U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ 1 f U) {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dz j (f ∘ Φ) w = ∑ k : Fin N, dz k f (Φ w) * dz j (fun y => Φ y k) w ∧
    dzbar j (f ∘ Φ) w = ∑ k : Fin N, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w) :=
  holomorphic_chainRule_c1 hV hU hΦ hMaps hf hw j

/-! ### Direct projections & holomorphic chain-rule variants -/

/-- Holomorphic Wirtinger chain rule projection for `∂(f ∘ Φ)/∂w_j`. -/
theorem chainRule_dz {N : ℕ} {V U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ 1 f U) {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dz j (f ∘ Φ) w = ∑ k : Fin N, dz k f (Φ w) * dz j (fun y => Φ y k) w :=
  (chainRule hV hU hΦ hMaps hf hw j).1

/-- Antiholomorphic Wirtinger chain rule projection for `∂(f ∘ Φ)/∂w̄_j`. -/
theorem chainRule_dzbar {N : ℕ} {V U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ 1 f U) {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dzbar j (f ∘ Φ) w = ∑ k : Fin N, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w) :=
  (chainRule hV hU hΦ hMaps hf hw j).2

/-- Global-holomorphy (`Differentiable ℂ Φ`) specialization of `Catlin.Cited.chainRule`. -/
theorem chainRule_global {N : ℕ} {V U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : Differentiable ℂ Φ) (hMaps : Set.MapsTo Φ V U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ 1 f U) {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dz j (f ∘ Φ) w = ∑ k : Fin N, dz k f (Φ w) * dz j (fun y => Φ y k) w ∧
    dzbar j (f ∘ Φ) w = ∑ k : Fin N, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w) :=
  chainRule hV hU hΦ.differentiableOn hMaps hf hw j

/-- Arbitrary smoothness (`C^k`, `1 ≤ k : ℕ∞ω`) variant of `Catlin.Cited.chainRule`. -/
theorem chainRule_contDiffOn {N : ℕ} {V U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn N → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {k : ℕ∞ω} (hk : 1 ≤ k) {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    {w : Cn N} (hw : w ∈ V) (j : Fin N) :
    dz j (f ∘ Φ) w = ∑ l : Fin N, dz l f (Φ w) * dz j (fun y => Φ y l) w ∧
    dzbar j (f ∘ Φ) w = ∑ l : Fin N, dzbar l f (Φ w) * conj (dz j (fun y => Φ y l) w) :=
  holomorphic_chainRule_rect hV hU hΦ hMaps hk hf hw j

/-- Rectangular (`ℂᴹ → ℂᴺ`, `C^k` with `1 ≤ k`) variant of `Catlin.Cited.chainRule`. -/
theorem chainRule_rect {M N : ℕ} {V : Set (Cn M)} {U : Set (Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn M → Cn N} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {k : ℕ∞ω} (hk : 1 ≤ k) {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    {w : Cn M} (hw : w ∈ V) (j : Fin M) :
    dz j (f ∘ Φ) w = ∑ l : Fin N, dz l f (Φ w) * dz j (fun y => Φ y l) w ∧
    dzbar j (f ∘ Φ) w = ∑ l : Fin N, dzbar l f (Φ w) * conj (dz j (fun y => Φ y l) w) :=
  holomorphic_chainRule_rect hV hU hΦ hMaps hk hf hw j

/-- Coordinate-free directional variant of `Catlin.Cited.chainRule` on complex normed spaces. -/
theorem chainRule_dir {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {V : Set E} {U : Set E'} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : E → E'} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U)
    {k : ℕ∞ω} (hk : 1 ≤ k) {f : E' → ℂ} (hf : ContDiffOn ℝ k f U)
    {w : E} (hw : w ∈ V) (v : E) :
    dzDir v (f ∘ Φ) w = dzDir (fderiv ℂ Φ w v) f (Φ w) ∧
    dzbarDir v (f ∘ Φ) w = dzbarDir (fderiv ℂ Φ w v) f (Φ w) :=
  holomorphic_chainRule_dir hV hU hΦ hMaps hk hf hw v

/-- Pointwise `DifferentiableAt` variant of `Catlin.Cited.chainRule`. -/
theorem chainRule_differentiableAt {M N : ℕ}
    {Φ : Cn M → Cn N} {f : Cn N → ℂ} {w : Cn M}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) (j : Fin M) :
    dz j (f ∘ Φ) w = ∑ l : Fin N, dz l f (Φ w) * dz j (fun y => Φ y l) w ∧
    dzbar j (f ∘ Φ) w = ∑ l : Fin N, dzbar l f (Φ w) * conj (dz j (fun y => Φ y l) w) :=
  holomorphic_chainRule_differentiableAt hf hΦ j

/-- Real Fréchet derivative (`fderiv ℝ`) composition formula for a holomorphic map `Φ`. -/
theorem chainRule_fderiv {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → E'} {f : E' → F} {w : E}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) :
    fderiv ℝ (f ∘ Φ) w = (fderiv ℝ f (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ) :=
  holomorphic_fderiv_comp hf hΦ

/-- Cauchy–Riemann vanishing `∂̄_{w_j} Φ_l = 0` on `V` for holomorphic `Φ`. -/
theorem chainRule_coord_dzbar_eq_zero {M N : ℕ} {V : Set (Cn M)} (hV : IsOpen V)
    {Φ : Cn M → Cn N} (hΦ : DifferentiableOn ℂ Φ V)
    {w : Cn M} (hw : w ∈ V) (j : Fin M) (l : Fin N) :
    dzbar j (fun y => Φ y l) w = 0 :=
  holomorphic_coord_dzbar_eq_zero hV hΦ hw j l

/-! ### Diagonal linear equivariance wrappers (`c87:aux:W7a-dilation-equivariance`) -/

/-- First-order `∂_{w_j}` diagonal linear chain rule (unconditional in `g`). -/
theorem chainRule_diag_dz {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (g : Cn n → ℂ) (w : Cn n) (j : Fin n) :
    dz j (g ∘ Δ) w = c j * dz j g (Δ w) :=
  dz_comp_of_eq_diagMap_of_ne_zero hc hΔ g w j

/-- First-order `∂_{w̄_j}` diagonal linear chain rule (unconditional in `g`). -/
theorem chainRule_diag_dzbar {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (g : Cn n → ℂ) (w : Cn n) (j : Fin n) :
    dzbar j (g ∘ Δ) w = conj (c j) * dzbar j g (Δ w) :=
  dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ g w j

/-- Mixed second-order `∂_{w_j} ∂_{w̄_k}` diagonal linear chain rule. -/
theorem chainRule_diag_dz_dzbar {n : ℕ} {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z i, Δ z i = c i * z i) (g : Cn n → ℂ) (w : Cn n) (j k : Fin n) :
    dz j (dzbar k (g ∘ Δ)) w = c j * conj (c k) * dz j (dzbar k g) (Δ w) :=
  dz_dzbar_comp_of_eq_diagMap_of_ne_zero hc hΔ g w j k

/-- Higher-order Wirtinger equivariance `D^α D̄^β (g ∘ Δ)(w) = (∏_j e_j^{(α+β)_j}) (D^α D̄^β g)(Δ w)`
under positive real diagonal maps `Δ(z) = (e_k z_k)_k`. -/
theorem chainRule_diag_wirt {n : ℕ} {e : Fin n → ℝ} (he : ∀ k, 0 < e k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (e k : ℂ) * z k)
    (g : Cn n → ℂ) (α β : Fin n → ℕ) (w : Cn n) :
    wirt α β (g ∘ Δ) w =
      ((∏ j : Fin n, e j ^ (α + β) j : ℝ) : ℂ) * wirt α β g (Δ w) :=
  wirt_comp_of_eq_diagReal_pos he hΔ g α β w

/-- Equivariance of `(1,0)` vector-field action under positive real diagonal maps. -/
theorem chainRule_diag_vfield_apply {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (X : VField n) (g : Cn n → ℂ) (w : Cn n) :
    (VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹).apply (g ∘ Δ) w =
      X.apply g (Δ w) :=
  vfield_pullback_diag_apply he hΔ X g w

/-- Equivariance of `(0,1)` conjugate vector-field action under positive real diagonal maps. -/
theorem chainRule_diag_vfield_applyBar {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (X : VField n) (g : Cn n → ℂ) (w : Cn n) :
    (VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹).applyBar (g ∘ Δ) w =
      X.applyBar g (Δ w) :=
  vfield_pullback_diag_applyBar he hΔ X g w

/-- Equivariance of complex vector-field action under positive real diagonal maps. -/
theorem chainRule_diag_cvfield_apply {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (Z : CVField n) (g : Cn n → ℂ) (w : Cn n) :
    let pullVF : VField n → VField n := fun X =>
      VField.ofCoeff fun j y => X.coeff j (Δ y) * ((e j : ℂ))⁻¹
    ({ hol := pullVF Z.hol, bar := pullVF Z.bar } : CVField n).apply (g ∘ Δ) w =
      Z.apply g (Δ w) :=
  cvfield_pullback_diag_apply he hΔ Z g w

/-- Complex Hessian bilinear sum invariance under positive real diagonal maps. -/
theorem chainRule_diag_hessian_sum {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (u x : Fin n → Cn n → ℂ) (w : Cn n) :
    (∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k (f ∘ Δ)) w * (u j (Δ w) / (e j : ℂ)) * (x k (Δ w) / (e k : ℂ))) =
      ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) (Δ w) * u j (Δ w) * x k (Δ w) :=
  diag_hessian_sum he hΔ f u x w

/-- Levi form equivariance under positive real diagonal maps. -/
theorem chainRule_diag_leviAt {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (X Y : VField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    leviAt (f ∘ Δ) w (pullVF X w) (pullVF Y w) = leviAt f (Δ w) (X (Δ w)) (Y (Δ w)) :=
  leviAt_pullback_diag he hΔ f X Y w

/-- `CVField.ddbar` invariance under positive real diagonal maps for general `Z₁, Z₂ : CVField n`. -/
theorem chainRule_diag_ddbar {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (Z₁ Z₂ : CVField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    CVField.ddbar (f ∘ Δ) ⟨pullVF Z₁.hol, pullVF Z₁.bar⟩ ⟨pullVF Z₂.hol, pullVF Z₂.bar⟩ w =
      CVField.ddbar f Z₁ Z₂ (Δ w) :=
  ddbar_pullback_diag he hΔ f Z₁ Z₂ w

/-- `CVField.ddbar` invariance under positive real diagonal maps for pure `(1,0)` / `(0,1)` fields. -/
theorem chainRule_diag_ddbar_ofHol_ofBar {n : ℕ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z j, Δ z j = (e j : ℂ) * z j)
    (f : Cn n → ℂ) (X Y : VField n) (w : Cn n) :
    let pullVF : VField n → VField n := fun L =>
      VField.ofCoeff fun j y => L.coeff j (Δ y) * ((e j : ℂ))⁻¹
    CVField.ddbar (f ∘ Δ) (CVField.ofHol (pullVF X)) (CVField.ofBar (pullVF Y)) w =
      CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (Δ w) :=
  ddbar_pullback_diag_ofHol_ofBar he hΔ f X Y w

/-- Generic list-`∂∂̄` equivariance under positive real diagonal maps and per-entry real scaling. -/
theorem chainRule_diag_evalList_ddbar_generic {n : ℕ} {α : Type*}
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
      ((c₀ * (w.map scale).prod : ℝ) : ℂ) * eval f (w.map field) (Δ y) :=
  evalList_ddbar_diag_realSmul_generic eval h0 h1 h2 hcons he hΔ scale field c₀ f w y

/-- Word-realization specialization of `chainRule_diag_evalList_ddbar_generic` for `C84.Word n`. -/
theorem chainRule_diag_evalList_ddbar_word_generic {n : ℕ}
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
      ((c₀ * (w.map fun x => c x.1).prod : ℝ) : ℂ) * eval f (realize X w) (Δ y) :=
  evalList_ddbar_diag_word_generic eval h0 h1 h2 hcons he hΔ c₀ c X f w y

end Catlin.Cited
