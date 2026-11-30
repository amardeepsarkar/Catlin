import Catlin.C87.W7a3.ScaledJet
import Catlin.Cited.ChainRule

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-dilation-equivariance] Equivariance of Wirtinger derivatives, pulled-back `(1,0)` and `(0,1)` vector fields, complex Hessian pairings, and iterated list amplitudes under a positive diagonal linear map `Φ(w) = (e_1 w_1, …, e_n w_n)`. -/
theorem dilationEquivariance {n : ℕ} {e : Fin n → ℝ} (he : ∀ j : Fin n, 0 < e j)
    {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hmaps : Set.MapsTo (fun w : Cn n => Cn.mk fun j => (e j : ℂ) * w j) V U) :
    let Φ : Cn n → Cn n := fun w => Cn.mk fun j => (e j : ℂ) * w j
    let pullVF : VField n → VField n := fun X =>
      VField.ofCoeff fun j w => X.coeff j (Φ w) * ((e j : ℂ))⁻¹
    (∀ (α β : Fin n → ℕ), ∀ w ∈ V,
      wirt α β (f ∘ Φ) w = (scaleProd e (α + β) : ℂ) * wirt α β f (Φ w)) ∧
    (∀ (X : VField n) (g : Cn n → ℂ), ∀ w ∈ V,
      (pullVF X).apply (g ∘ Φ) w = X.apply g (Φ w) ∧
      (pullVF X).applyBar (g ∘ Φ) w = X.applyBar g (Φ w)) ∧
    ((∀ (u x : Fin n → Cn n → ℂ), ∀ w ∈ V,
        (∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k (f ∘ Φ)) w * (u j (Φ w) / (e j : ℂ)) * (x k (Φ w) / (e k : ℂ))) =
          ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) (Φ w) * u j (Φ w) * x k (Φ w)) ∧
      (∀ (X Y : VField n), ∀ w ∈ V,
        CVField.ddbar (f ∘ Φ) (CVField.ofHol (pullVF X)) (CVField.ofBar (pullVF Y)) w =
          CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (Φ w)) ∧
      (∀ (Z₁ Z₂ : CVField n), ∀ w ∈ V,
        CVField.ddbar (f ∘ Φ) ⟨pullVF Z₁.hol, pullVF Z₁.bar⟩ ⟨pullVF Z₂.hol, pullVF Z₂.bar⟩ w =
          CVField.ddbar f Z₁ Z₂ (Φ w))) ∧
    (∀ {c₀ : ℝ}, 0 < c₀ → ∀ {c : Fin n → ℝ}, (∀ k : Fin n, 0 < c k) →
      ∀ (X : Fin n → VField n) (w : C84.Word n),
        let X' : Fin n → VField n := fun k => (c k : ℂ) • pullVF (X k)
        ∀ y ∈ V,
          C84.evalListDdbar (fun x => (c₀ : ℂ) * f (Φ x)) (C84.Word.realize X' w) y =
            ((c₀ * (w.map fun x => c x.1).prod : ℝ) : ℂ) *
              C84.evalListDdbar f (C84.Word.realize X w) (Φ y)) := by
  intro Φ pullVF
  have hΦ : ∀ z j, Φ z j = (e j : ℂ) * z j := fun _ _ => rfl
  -- Step 1: Wirtinger chain rule for `Φ(w) = (e_1 w_1, …, e_n w_n)` and iteration for multi-indices `(α, β)`.
  have step1 : ∀ (α β : Fin n → ℕ), ∀ w ∈ V,
      wirt α β (f ∘ Φ) w = (scaleProd e (α + β) : ℂ) * wirt α β f (Φ w) := by
    have _hFirst : ∀ w ∈ V, ∀ j : Fin n,
        dz j (f ∘ Φ) w = (e j : ℂ) * dz j f (Φ w) ∧
        dzbar j (f ∘ Φ) w = (e j : ℂ) * dzbar j f (Φ w) := by
      intro w hw j
      have hec : ∀ k : Fin n, (e k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (he k).ne'
      have hΦ_diff : DifferentiableOn ℂ Φ V := by
        let eCLE := Catlin.Standard.Holomorphic.diagCLE (fun k => (e k : ℂ)) hec
        have heq : Φ = (eCLE : Cn n → Cn n) := by
          funext z
          apply Cn.ext
          intro k
          rfl
        exact heq ▸ eCLE.differentiable.differentiableOn
      have hcr := Catlin.Cited.chainRule hV hU hΦ_diff hmaps (hf.of_le (by simp)) hw j
      have hcoord : ∀ l : Fin n, dz j (fun y => Φ y l) w = if l = j then (e j : ℂ) else 0 := by
        intro l
        have hfun : (fun y : Cn n => Φ y l) = fun y => (e l : ℂ) * y l := rfl
        rw [hfun, dz_const_mul, dz_coord]
        split_ifs with hlj
        · subst hlj; ring
        · simp
      refine ⟨?_, ?_⟩
      · rw [hcr.1]
        simp [hcoord, mul_comm]
      · rw [hcr.2]
        simp [hcoord, apply_ite (starRingEnd ℂ), mul_comm]
    intro α β w _
    exact Catlin.Cited.chainRule_diag_wirt he hΦ f α β w
  -- Step 2: Action of `(Φ^# X)` and `overline{Φ^# X}` on `g ∘ Φ`.
  have step2 : ∀ (X : VField n) (g : Cn n → ℂ), ∀ w ∈ V,
      (pullVF X).apply (g ∘ Φ) w = X.apply g (Φ w) ∧
      (pullVF X).applyBar (g ∘ Φ) w = X.applyBar g (Φ w) := by
    intro X g w _
    exact ⟨Catlin.Cited.chainRule_diag_vfield_apply he hΦ X g w,
      Catlin.Cited.chainRule_diag_vfield_applyBar he hΦ X g w⟩
  -- Step 3: Mixed second derivatives, bilinear Hessian sum, and `CVField.ddbar` terminal pairings.
  have step3 :
      (∀ (u x : Fin n → Cn n → ℂ), ∀ w ∈ V,
        (∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k (f ∘ Φ)) w * (u j (Φ w) / (e j : ℂ)) * (x k (Φ w) / (e k : ℂ))) =
          ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) (Φ w) * u j (Φ w) * x k (Φ w)) ∧
      (∀ (X Y : VField n), ∀ w ∈ V,
        CVField.ddbar (f ∘ Φ) (CVField.ofHol (pullVF X)) (CVField.ofBar (pullVF Y)) w =
          CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (Φ w)) ∧
      (∀ (Z₁ Z₂ : CVField n), ∀ w ∈ V,
        CVField.ddbar (f ∘ Φ) ⟨pullVF Z₁.hol, pullVF Z₁.bar⟩ ⟨pullVF Z₂.hol, pullVF Z₂.bar⟩ w =
          CVField.ddbar f Z₁ Z₂ (Φ w)) := by
    refine ⟨fun u x w _ => Catlin.Cited.chainRule_diag_hessian_sum he hΦ f u x w,
      fun X Y w _ => Catlin.Cited.chainRule_diag_ddbar_ofHol_ofBar he hΦ f X Y w,
      fun Z₁ Z₂ w _ => Catlin.Cited.chainRule_diag_ddbar he hΦ f Z₁ Z₂ w⟩
  -- Step 4: Scaling of `c₀ f ∘ Φ` and weighted vector-field words `X'_k = c_k Φ^# X_k` along `evalListDdbar`.
  have step4 : ∀ {c₀ : ℝ}, 0 < c₀ → ∀ {c : Fin n → ℝ}, (∀ k : Fin n, 0 < c k) →
      ∀ (X : Fin n → VField n) (w : C84.Word n),
        let X' : Fin n → VField n := fun k => (c k : ℂ) • pullVF (X k)
        ∀ y ∈ V,
          C84.evalListDdbar (fun x => (c₀ : ℂ) * f (Φ x)) (C84.Word.realize X' w) y =
            ((c₀ * (w.map fun x => c x.1).prod : ℝ) : ℂ) *
              C84.evalListDdbar f (C84.Word.realize X w) (Φ y) := by
    intro c₀ _ c _ X w X' y _
    exact Catlin.Cited.chainRule_diag_evalList_ddbar_word_generic
      C84.evalListDdbar (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) he hΦ c₀ c X f w y
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C87
