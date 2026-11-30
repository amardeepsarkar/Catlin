import Catlin.C87.W5a.FormalAdjoint
import Catlin.C87.W5a.Hq
import Catlin.Cited.FundamentalLemma

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-- [pde:lem:W5-uniqueness-adjoint] Uniqueness on `closure Ω` of the formal adjoint `ϑ u` for a `(p,q)`-form `u`. -/
theorem formalAdjointUnique {n p q : ℕ} (S : Setting n) {u : PQForm n p q}
    {w₁ w₂ : PQForm n p (q - 1)}
    (hw₁ : IsFormalAdjoint S u w₁) (hw₂ : IsFormalAdjoint S u w₂) :
    Set.EqOn w₁ w₂ (closure S.Ω) := by
  obtain ⟨_, _, _, hw₁c, h₁⟩ := hw₁
  obtain ⟨_, _, _, hw₂c, h₂⟩ := hw₂
  -- Step 1: `(w₁ - w₂, v) = 0` for every smooth `v` supported in `Ω` (subtract the identities).
  have step1 : ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
      ∫ z in S.Ω, S.fiberInner z ((w₁ - w₂) z) (v z) ∂S.dVg = 0 := by
    intro v hv hsupp
    have hv0 : CkOnClosure 0 S.Ω v := hv.ckOnClosure 0
    have hfun : (fun z => S.fiberInner z ((w₁ - w₂) z) (v z)) =
        fun z => S.fiberInner z (w₁ z) (v z) - S.fiberInner z (w₂ z) (v z) := by
      funext z
      exact fiberMetricInner_sub_left (S.G z) (w₁ z) (w₂ z) (v z)
    rw [hfun, MeasureTheory.integral_sub (S.integrableOn_fiberInner_of_ckOnClosure hw₁c hv0)
      (S.integrableOn_fiberInner_of_ckOnClosure hw₂c hv0)]
    have h12 : S.l2Inner w₁ v = S.l2Inner w₂ v := (h₁ v hv hsupp).symm.trans (h₂ v hv hsupp)
    unfold Setting.l2Inner at h12
    rw [h12, sub_self]
  -- Step 2: testing against `v = φ • f` with `φ ∈ C_c^∞(Ω)` and a constant fibre element `f`.
  have step2 : ∀ f : FormFiber n p (q - 1), ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ S.Ω →
      ∫ z in S.Ω, conj (φ z) * S.fiberInner z ((w₁ - w₂) z) f ∂S.dVg = 0 := by
    intro f φ hφ _ hφs
    have hv : SmoothOnClosure S.Ω (fun z => φ z • f) :=
      smoothOnClosure_iff.mpr ⟨Set.univ, fun z => φ z • f, isOpen_univ, Set.subset_univ _,
        (hφ.smul contDiff_const).contDiffOn, fun _ _ => rfl⟩
    have hsupp : SupportedInClosure S.Ω S.Ω (fun z => φ z • f) := by
      have hsub : {z ∈ closure S.Ω | φ z • f ≠ 0} ⊆ Function.support φ := by
        intro z hz hφz
        apply hz.2
        rw [hφz, zero_smul]
      exact (closure_mono hsub).trans hφs
    have h := step1 _ hv hsupp
    simp only [Setting.fiberInner, fiberMetricInner_smul_right] at h ⊢
    exact h
  -- Step 3: the continuous functions `z ↦ ⟨(w₁ - w₂)(z), f⟩_{g_z}` vanish on `Ω`.
  have hdc : ContinuousOn (w₁ - w₂) (closure S.Ω) := hw₁c.continuousOn.sub hw₂c.continuousOn
  have step3 : ∀ f : FormFiber n p (q - 1), ∀ z ∈ S.Ω, S.fiberInner z ((w₁ - w₂) z) f = 0 := by
    intro f
    have hF : ContinuousOn (fun z => S.fiberInner z ((w₁ - w₂) z) f) S.Ω :=
      (S.continuousOn_fiberInner_of_continuousOn (v := fun _ => f) hdc continuousOn_const).mono
        subset_closure
    exact Catlin.Cited.fundamentalLemma_cn_withDensity_conj_mul S.isOpen_Ω
      (S.continuousOn_kappa_closure.mono subset_closure)
      (fun z hz => S.kappa_pos (S.sub_Nhd hz)) hF (fun φ h1 h2 h3 => step2 f φ h1 h2 h3)
  -- Step 4: hence `w₁ = w₂` on `Ω` (positivity of the fibre metric), and on `closure Ω` by
  -- continuity.
  have step4 : Set.EqOn w₁ w₂ S.Ω := by
    intro z hz
    have h0 : fiberMetricInner (S.G z) ((w₁ - w₂) z) ((w₁ - w₂) z) = 0 :=
      step3 ((w₁ - w₂) z) z hz
    have hn : fiberMetricNormSq (S.G z) ((w₁ - w₂) z) = 0 := by
      rw [fiberMetricNormSq, h0, Complex.zero_re]
    have hz0 := (fiberMetricNormSq_eq_zero_iff (S.posDef_G z (S.sub_Nhd hz)) _).mp hn
    rw [Pi.sub_apply] at hz0
    exact sub_eq_zero.mp hz0
  exact step4.of_subset_closure hw₁c.continuousOn hw₂c.continuousOn subset_closure subset_rfl

end Catlin.C87
