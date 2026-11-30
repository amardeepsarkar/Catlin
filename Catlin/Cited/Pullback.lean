import Catlin.Standard.Holomorphic.Pullback

/-!
# Catlin.Cited.Pullback

Foundational result `found:pullback` (Chapter W7b Foundations, Axiom 35.160): chain rule for
`∂, ∂̄` under holomorphic maps and push-forward identity for vector fields under biholomorphisms
and diagonal linear maps (R. O. Wells, *Differential Analysis on Complex Manifolds*, Ch. II §1).

Proved from Mathlib via `Catlin.Standard.Holomorphic.Pullback` and
`Catlin.Standard.Holomorphic.WirtingerChain` (shared with the overlapping chain-rule and pull-back
leaves.3 item 5).

## Main declarations

* `Catlin.Cited.pullback`: primary `[found:pullback]` theorem covering Parts `(a1)` (biholomorphic
  push-forward on functions and `∂∂̄`), `(a2)` (diagonal linear maps `Δ(z) = (c_k z_k)_k`), and
  `(b)` (pointwise chain rule for arbitrary holomorphic maps, including `∂`, `∂∂̄`, and coordinate
  Wirtinger formulas).
* Ergonomic projections and downstream caller wrappers for `c87:aux:W7b-psc-record`,
  `c87:aux:W7b-naturality`, and `c87:aux:W7b-73-transport`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.Standard.Holomorphic

namespace Catlin.Cited

/-- [found:pullback] Chain rule for `∂, ∂̄` under holomorphic maps and push-forward identity
(R. O. Wells, *Differential Analysis on Complex Manifolds*, Ch. II §1):
1. **(Biholomorphic push-forward)** Let `G : U → U'` be a biholomorphism between open sets of
   `ℂⁿ`, `f ∈ C²(U')`, and `X, Y` complex vector fields. Putting `G⁻¹_* X := dG⁻¹ (X ∘ G)`
   (`CVField.pullback G X`), at every `w ∈ U`:
   `(G⁻¹_* X)(f ∘ G)(w) = (X f)(G w)` and
   `∂∂̄(f ∘ G)(G⁻¹_* X, G⁻¹_* Y)(w) = ∂∂̄f(X, Y)(G w)`.
2. **(Diagonal linear maps)** For a diagonal linear map `Δ(z) = (c₁ z₁, …, cₙ zₙ)` with `c_j > 0`,
   `Δ` is a global biholomorphism of `ℂⁿ` and `(Δ⁻¹_* L)^k(w) = c_k⁻¹ L^k(Δ w)` (likewise for both
   components of `CVField.pullback Δ X`).
3. **(Pointwise chain rule for an arbitrary holomorphic map)** Let `F : U → U'` be holomorphic
   between open sets `U ⊆ ℂᵐ` and `U' ⊆ ℂⁿ` (not necessarily injective, and `dF` possibly
   singular), `f ∈ C²(U')`, and `w ∈ U`. Then for `V, V₁, V₂ ∈ ℂᵐ` with `W := dF(w)V`,
   `W₁ := dF(w)V₁`, `W₂ := dF(w)V₂`:
   `∂(f ∘ F)(w)V = ∂f(F w)W`,
   `∂∂̄(f ∘ F)(w)(V₁, V̄₂) = ∂∂̄f(F w)(W₁, W̄₂)`,
   `∂_{w_j}(f ∘ F)(w) = ∑ k, ∂_{z_k} f(F w) ∂_{w_j} F_k(w)`,
   `∂_{w̄_l} ∂_{w_j}(f ∘ F)(w) = ∑ k, ∑ m', ∂_{z_k} ∂_{z̄_{m'}} f(F w) ∂_{w_j} F_k(w) conj(∂_{w_l} F_{m'}(w))`,
   and `∂_{w_j} F̄_{m'}(w) = 0`. -/
theorem pullback :
    (∀ ⦃n : ℕ⦄ ⦃U U' : Set (Cn n)⦄ ⦃G : Cn n → Cn n⦄,
      IsBiholomorphOn G U U' →
      ∀ ⦃f : Cn n → ℂ⦄, ContDiffOn ℝ 2 f U' →
      ∀ (X Y : CVField n) ⦃w : Cn n⦄, w ∈ U →
        (CVField.pullback G X).apply (f ∘ G) w = X.apply f (G w) ∧
        CVField.ddbar (f ∘ G) (CVField.pullback G X) (CVField.pullback G Y) w =
          CVField.ddbar f X Y (G w)) ∧
    (∀ ⦃n : ℕ⦄ (c : Fin n → ℝ), (∀ j : Fin n, 0 < c j) →
      let Δ : Cn n → Cn n := fun z => Cn.mk fun k => (c k : ℂ) * z k
      IsBiholomorphOn Δ Set.univ Set.univ ∧
      (∀ (L : VField n) (w : Cn n) (k : Fin n),
        (VField.pullback Δ L).coeff k w = (c k : ℂ)⁻¹ * L.coeff k (Δ w)) ∧
      (∀ (X : CVField n) (w : Cn n) (k : Fin n),
        (CVField.pullback Δ X).coeff k w = (c k : ℂ)⁻¹ * X.coeff k (Δ w) ∧
        (CVField.pullback Δ X).coeffBar k w = (c k : ℂ)⁻¹ * X.coeffBar k (Δ w))) ∧
    (∀ ⦃m n : ℕ⦄ ⦃U : Set (Cn m)⦄ ⦃U' : Set (Cn n)⦄ ⦃F : Cn m → Cn n⦄,
      IsOpen U → IsOpen U' → DifferentiableOn ℂ F U → Set.MapsTo F U U' →
      ∀ ⦃f : Cn n → ℂ⦄, ContDiffOn ℝ 2 f U' →
      ∀ ⦃w : Cn m⦄, w ∈ U →
        (∀ V : Cn m, dAt (f ∘ F) w V = dAt f (F w) (fderiv ℂ F w V)) ∧
        (∀ V₁ V₂ : Cn m,
          leviAt (f ∘ F) w V₁ V₂ = leviAt f (F w) (fderiv ℂ F w V₁) (fderiv ℂ F w V₂)) ∧
        (∀ j : Fin m,
          dz j (f ∘ F) w = ∑ k : Fin n, dz k f (F w) * dz j (fun y => F y k) w) ∧
        (∀ l j : Fin m,
          dzbar l (dz j (f ∘ F)) w =
            ∑ k : Fin n, ∑ m' : Fin n,
              dz k (dzbar m' f) (F w) * dz j (fun y => F y k) w *
                conj (dz l (fun y => F y m') w)) ∧
        (∀ (j : Fin m) (m' : Fin n), dz j (fun y => conj (F y m')) w = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n U U' G hBi f hf X Y w hw
    exact ⟨CVField.pullback_apply_contDiffOn hBi X hf hw,
      CVField.pullback_ddbar_contDiffOn hBi X Y hf hw⟩
  · intro n c hc
    refine ⟨isBiholomorphOn_of_eq_diagReal hc fun _ _ => rfl, ?_, ?_⟩
    · intro L w k
      exact VField.pullback_coeff_of_eq_diagReal hc (fun _ _ => rfl) L w k
    · intro X w k
      exact ⟨CVField.pullback_coeff_of_eq_diagReal hc (fun _ _ => rfl) X w k,
        CVField.pullback_coeffBar_of_eq_diagReal hc (fun _ _ => rfl) X w k⟩
  · intro m n U U' F hU hU' hF hMaps f hf w hw
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro V
      exact dAt_comp_holomorphic_on hU hU' hF hMaps hf hw V
    · intro V₁ V₂
      exact leviAt_comp_holomorphic_on hU hU' hF hMaps hf hw V₁ V₂
    · intro j
      exact dz_comp_holomorphic_on hU hU' hF hMaps hf hw j
    · intro l j
      exact dzbar_dz_comp_holomorphic_on hU hU' hF hMaps hf hw l j
    · intro j m'
      exact dz_conj_eq_zero_of_differentiableAt (hF.differentiableAt (hU.mem_nhds hw)) j m'

/-! ## Ergonomic Projections & Downstream Caller Wrappers -/

theorem pullback_apply {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (X : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    (CVField.pullback G X).apply (f ∘ G) w = X.apply f (G w) :=
  (pullback.1 hBi hf X X hw).1

theorem pullback_vf_apply {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (L : VField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    (VField.pullback G L).apply (f ∘ G) w = L.apply f (G w) :=
  VField.pullback_apply hBi L hw
    ((hf.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw))).differentiableAt (by norm_num))

theorem pullback_ddbar {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (X Y : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    CVField.ddbar (f ∘ G) (CVField.pullback G X) (CVField.pullback G Y) w =
      CVField.ddbar f X Y (G w) :=
  (pullback.1 hBi hf X Y hw).2

theorem pullback_d {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (Z : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    CVField.d (f ∘ G) (CVField.pullback G Z) w = CVField.d f Z (G w) :=
  CVField.pullback_d hBi Z hw
    ((hf.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw))).differentiableAt (by norm_num))

theorem pullback_smoothOn {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') {X : CVField n} (hX : X.SmoothOn U') :
    (CVField.pullback G X).SmoothOn U :=
  hX.pullback hBi

theorem pullback_isPure {n : ℕ} (G : Cn n → Cn n) {X : CVField n} (hX : X.IsPure) :
    (CVField.pullback G X).IsPure :=
  hX.pullback G

theorem pullback_vf_eq_of_inv {n : ℕ} {U U' : Set (Cn n)} (hU : IsOpen U) (hU' : IsOpen U')
    {G GInv : Cn n → Cn n} (hG : DifferentiableOn ℂ G U) (hGInv : DifferentiableOn ℂ GInv U')
    (hMaps : Set.MapsTo G U U') (hLeft : ∀ w ∈ U, GInv (G w) = w)
    (hRight : ∀ z ∈ U', G (GInv z) = z) (L : VField n) {w : Cn n} (hw : w ∈ U) :
    VField.pullback G L w = fderiv ℂ GInv (G w) (L (G w)) :=
  VField.pullback_eq_of_inv hU hU' hG hGInv hMaps hLeft hRight L hw

theorem pullback_vf_coeff_of_inv {n : ℕ} {U U' : Set (Cn n)} (hU : IsOpen U) (hU' : IsOpen U')
    {G GInv : Cn n → Cn n} (hG : DifferentiableOn ℂ G U) (hGInv : DifferentiableOn ℂ GInv U')
    (hMaps : Set.MapsTo G U U') (hLeft : ∀ w ∈ U, GInv (G w) = w)
    (hRight : ∀ z ∈ U', G (GInv z) = z) (L : VField n) (l : Fin n) {w : Cn n} (hw : w ∈ U) :
    (VField.pullback G L).coeff l w =
      ∑ j : Fin n, dz j (fun z => GInv z l) (G w) * L.coeff j (G w) :=
  VField.pullback_coeff_of_inv hU hU' hG hGInv hMaps hLeft hRight L l hw

theorem pullback_diag_biholomorph {n : ℕ} (c : Fin n → ℝ) (hc : ∀ j : Fin n, 0 < c j) :
    IsBiholomorphOn (fun z : Cn n => Cn.mk fun k => (c k : ℂ) * z k) Set.univ Set.univ :=
  (pullback.2.1 c hc).1

theorem pullback_of_eq_diagReal_biholomorph {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) :
    IsBiholomorphOn Δ Set.univ Set.univ :=
  isBiholomorphOn_of_eq_diagReal hc hΔ

theorem pullback_of_eq_diagReal_biholomorph_preimage {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j) {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) :
    IsOpen (Δ ⁻¹' U) ∧ IsBiholomorphOn Δ (Δ ⁻¹' U) U :=
  isBiholomorphOn_of_eq_diagReal_preimage hU hc hΔ

theorem pullback_diag_vf {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    (L : VField n) (w : Cn n) :
    VField.pullback (fun z : Cn n => Cn.mk fun k => (c k : ℂ) * z k) L w =
      Cn.mk fun k => (c k : ℂ)⁻¹ * L (Cn.mk fun k => (c k : ℂ) * w k) k :=
  VField.pullback_of_eq_diagReal hc (fun _ _ => rfl) L w

theorem pullback_of_eq_diagReal_vf {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) (L : VField n) (w : Cn n) :
    VField.pullback Δ L w = Cn.mk fun k => (c k : ℂ)⁻¹ * L (Δ w) k :=
  VField.pullback_of_eq_diagReal hc hΔ L w

theorem pullback_of_eq_diagReal_vf_coeff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) (L : VField n) (w : Cn n)
    (k : Fin n) :
    (VField.pullback Δ L).coeff k w = (c k : ℂ)⁻¹ * L.coeff k (Δ w) :=
  VField.pullback_coeff_of_eq_diagReal hc hΔ L w k

theorem pullback_of_eq_diagReal_cvf_coeff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) (X : CVField n) (w : Cn n)
    (k : Fin n) :
    (CVField.pullback Δ X).coeff k w = (c k : ℂ)⁻¹ * X.coeff k (Δ w) :=
  CVField.pullback_coeff_of_eq_diagReal hc hΔ X w k

theorem pullback_of_eq_diagReal_cvf_coeffBar {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k) (X : CVField n) (w : Cn n)
    (k : Fin n) :
    (CVField.pullback Δ X).coeffBar k w = (c k : ℂ)⁻¹ * X.coeffBar k (Δ w) :=
  CVField.pullback_coeffBar_of_eq_diagReal hc hΔ X w k

theorem pullback_wirt_diagReal {n : ℕ} {d : Fin n → ℝ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (α β : Fin n → ℕ)
    {w : Cn n} (hw : Δ w ∈ U) :
    wirt α β (f ∘ Δ) w =
      (∏ j : Fin n, (d j : ℂ) ^ (α j + β j)) * wirt α β f (Δ w) :=
  wirt_comp_of_eq_diagReal hΔ hU hf α β hw

theorem pullback_wirt_const_mul_rpow_diag {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (μ : Fin n → ℝ)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (Real.rpow κ (μ k) : ℂ) * z k)
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (t : ℝ) (α β : Fin n → ℕ) {w : Cn n} (hw : Δ w ∈ U) :
    wirt α β (fun y => (Real.rpow κ (-t) : ℂ) * f (Δ y)) w =
      (Real.rpow κ (-t + ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * μ j) : ℂ) *
        wirt α β f (Δ w) :=
  wirt_const_mul_comp_rpow_diag hκ μ hΔ hU hf t α β hw

theorem pullback_dAt {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (V : Cn m) :
    dAt (f ∘ F) w V = dAt f (F w) (fderiv ℂ F w V) :=
  (pullback.2.2 hU hU' hF hMaps hf hw).1 V

theorem pullback_leviAt {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (V₁ V₂ : Cn m) :
    leviAt (f ∘ F) w V₁ V₂ = leviAt f (F w) (fderiv ℂ F w V₁) (fderiv ℂ F w V₂) :=
  (pullback.2.2 hU hU' hF hMaps hf hw).2.1 V₁ V₂

theorem pullback_leviAt_diag {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (V : Cn m) :
    leviAt (f ∘ F) w V V = leviAt f (F w) (fderiv ℂ F w V) (fderiv ℂ F w V) :=
  pullback_leviAt hU hU' hF hMaps hf hw V V

theorem pullback_dz {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (j : Fin m) :
    dz j (f ∘ F) w = ∑ k : Fin n, dz k f (F w) * dz j (fun y => F y k) w :=
  (pullback.2.2 hU hU' hF hMaps hf hw).2.2.1 j

theorem pullback_dzbar_dz {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (l j : Fin m) :
    dzbar l (dz j (f ∘ F)) w =
      ∑ k : Fin n, ∑ m' : Fin n,
        dz k (dzbar m' f) (F w) * dz j (fun y => F y k) w * conj (dz l (fun y => F y m') w) :=
  (pullback.2.2 hU hU' hF hMaps hf hw).2.2.2.1 l j

theorem pullback_dz_dzbar {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (j l : Fin m) :
    dz j (dzbar l (f ∘ F)) w =
      ∑ k : Fin n, ∑ m' : Fin n,
        dz k (dzbar m' f) (F w) * dz j (fun y => F y k) w * conj (dz l (fun y => F y m') w) :=
  dz_dzbar_comp_holomorphic hU hF hw (hf.contDiffAt (hU'.mem_nhds (hMaps hw))) j l

theorem pullback_evalList_ddbar {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    {V U : Set (Cn n)} {G : Cn n → Cn n} (hBi : IsBiholomorphOn G V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {w : Cn n} (hw : w ∈ V) :
    eval (f ∘ G) (Ls.map (CVField.pullback G)) w = eval f Ls (G w) :=
  evalList_ddbar_pullback_generic eval h0 h1 h2 hcons hBi hf hLs hw

theorem pullback_evalList_ddbar_realSmul {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    (c : ℝ) (f : Cn n → ℂ) (Ls : _root_.List (CVField n)) (a : Fin Ls.length → ℝ) (w : Cn n) :
    let scaledLs : _root_.List (CVField n) :=
      _root_.List.ofFn fun j : Fin Ls.length =>
        { hol := (a j : ℂ) • (Ls.get j).hol
          bar := (a j : ℂ) • (Ls.get j).bar }
    eval (fun y => (c : ℂ) * f y) scaledLs w =
      ((c : ℂ) * ∏ j : Fin Ls.length, (a j : ℂ)) * eval f Ls w :=
  evalList_ddbar_realSmul_generic eval h0 h1 h2 hcons c f Ls a w

end Catlin.Cited
