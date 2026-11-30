import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.Ord
import Catlin.C87.W6a.TangentCone
import Catlin.C87.W6a.PlaneChart
import Catlin.C87.W6a.AdmissibleCoords
import Catlin.C87.W6a.GoodSet
import Catlin.C87.W6a.AdmissiblePlane
import Catlin.C87.W6a.SliceContact
import Catlin.C87.W6a.Dq
import Catlin.C87.W6a.IdealType

/-!
# Catlin.Sanity.W6a

Non-vacuity and worked computation sanity suite for the 10 definition nodes of `W6a`
(`c87:conv:W6-setting`, `c87:def:W6-order`, `c87:def:W6-tangent-cone`, `c87:def:W6-plane-chart`,
`c87:def:W6-admissible`, `c87:def:W6-good-set`, `c87:def:W6-admissible-plane`,
`c87:def:W6-slice-contact`, `c87:def:Dq`, `c87:def:W6-ideal-type`).

Key verified examples (all proved unconditionally with `0` unproved leaf assumptions):
1. `setting` instantiated on the real half-space `Ω₁ = {z ∈ ℂ¹ : 2 Re(z₀) < 0}` and on the model
   Levi-pseudoconvex hypersurface `Ω₂ = {z ∈ ℂ² : 2 Re(z₀) + ‖z₁‖² < 0}`.
2. `ord` evaluated on `z ↦ z^m` (`m`), `z ↦ conj z` (`1`), `z ↦ 2 Re(z)` (`1`), `z ↦ ‖z‖²` (`2`),
   and the cusp curve `ζ ↦ (ζ², ζ³) ∈ ℂ²` (`2`).
3. `tangentCone`, `planeChart`, `admissibleCoords`, and `tildeD` verified on concrete subspaces,
   germs, and polynomials.
4. End-to-end proof that `Catlin.C87.Dq rHalf1 0 1 = 1` on `Ω₁ ⊆ ℂ¹`, verifying `admissiblePlane`,
   `IsBranchParam`, `sliceContact`, `HasGenericValueOn`, `varietyContact`, and `Catlin.C87.Dq`.
5. Tangential contact ratio `2` along `ζ ↦ (0, ζ)` on `Ω₂ ⊆ ℂ²`, and colength / slice-ideal checks
   for `idealType`, `sliceIdeal`, and `idealMult`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Sanity.W6a

/-! ## 1. Standing boundary setting (`c87:conv:W6-setting`) -/

/-- Continuous `ℝ`-linear functional `z ↦ 2 Re(z₀)` on `ℂ¹`. -/
noncomputable def rHalf1CLM : Cn 1 →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ))

/-- Smooth defining function `r₁(z) = 2 Re(z₀)` of the model half-space in `ℂ¹`. -/
noncomputable def rHalf1 (z : Cn 1) : ℝ := rHalf1CLM z

/-- Model half-space `Ω₁ = {z ∈ ℂ¹ : 2 Re(z₀) < 0}`. -/
def halfSpace1 : Set (Cn 1) := {z : Cn 1 | rHalf1 z < 0}

@[simp] theorem rHalf1_apply (z : Cn 1) : rHalf1 z = 2 * (z 0).re := rfl

private theorem tendsto_neg_inv_succ_complex :
    Filter.Tendsto (fun ν : ℕ => Complex.ofReal (-(((ν + 1 : ℕ) : ℝ)⁻¹)))
      Filter.atTop (𝓝 (0 : ℂ)) := by
  have hinv : Filter.Tendsto (fun ν : ℕ => -(((ν + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (𝓝 (-(0 : ℝ))) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).neg
  rw [neg_zero] at hinv
  have hc := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hinv
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun _ => rfl

/-- Non-vacuity of `Catlin.C87.W6.setting` on the half-space `Ω₁ ⊆ ℂ¹` at `0`. -/
theorem setting_halfSpace1 : setting 1 1 halfSpace1 Set.univ 0 rHalf1 where
  hq_pos := le_rfl
  hq_le := le_rfl
  mem_nhd := Set.mem_univ 0
  mem_frontier := by
    refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun ν => Complex.ofReal (-(((ν + 1 : ℕ) : ℝ)⁻¹)) • Cn.e 0, fun ν => ?_, ?_⟩
      · change rHalf1 (Complex.ofReal (-(((ν + 1 : ℕ) : ℝ)⁻¹)) • Cn.e 0) < 0
        have hpos : (0 : ℝ) < ((ν + 1 : ℕ) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos ν))
        simp only [rHalf1_apply, PiLp.smul_apply, Cn.e_apply, ↓reduceIte, smul_eq_mul, mul_one,
          Complex.ofReal_re]
        linarith
      · simpa using tendsto_neg_inv_succ_complex.smul_const (Cn.e (0 : Fin 1))
    · intro hint
      have h0 : (0 : Cn 1) ∈ halfSpace1 := interior_subset hint
      change rHalf1 0 < 0 at h0
      simp at h0
  isDefiningOn :=
    { isOpen := isOpen_univ
      smooth := rHalf1CLM.contDiff.contDiffOn
      dr_ne := fun z _ h0 => by
        have h2 : fderiv ℝ rHalf1 z (Cn.e 0) = 2 := by
          rw [show rHalf1 = ⇑rHalf1CLM from rfl, rHalf1CLM.fderiv]
          simp [rHalf1CLM, Cn.e]
        rw [h0] at h2
        norm_num at h2
      mem_iff := fun _ _ => Iff.rfl }

/-- Model hypersurface defining function `r₂(z₀, z₁) = 2 Re(z₀) + ‖z₁‖²` on `ℂ²`. -/
noncomputable def rModel2 (z : Cn 2) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 2

/-- Model Siegel half-space / hypersurface domain `Ω₂ = {z ∈ ℂ² : 2 Re(z₀) + ‖z₁‖² < 0}`. -/
def modelDom2 : Set (Cn 2) := {z : Cn 2 | rModel2 z < 0}

/-- Non-vacuity of `Catlin.C87.W6.setting` on the model domain `Ω₂ ⊆ ℂ²` for any `1 ≤ q ≤ 2`. -/
theorem setting_modelDom2 {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    setting 2 q modelDom2 Set.univ 0 rModel2 := by
  let L0 : Cn 2 →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ))
  let Lre1 : Cn 2 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ)
  let Lim1 : Cn 2 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ)
  have hr_eq : rModel2 = fun z : Cn 2 => L0 z + (Lre1 z ^ 2 + Lim1 z ^ 2) := by
    funext z
    simp [rModel2, L0, Lre1, Lim1, Complex.sq_norm, Complex.normSq_apply]
    ring
  refine
    { hq_pos := hq1
      hq_le := hq2
      mem_nhd := Set.mem_univ 0
      mem_frontier := ?_
      isDefiningOn :=
        { isOpen := isOpen_univ
          smooth := ?_
          dr_ne := ?_
          mem_iff := fun _ _ => Iff.rfl } }
  · refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun ν => Complex.ofReal (-(((ν + 1 : ℕ) : ℝ)⁻¹)) • Cn.e (0 : Fin 2), fun ν => ?_, ?_⟩
      · change rModel2 (Complex.ofReal (-(((ν + 1 : ℕ) : ℝ)⁻¹)) • Cn.e (0 : Fin 2)) < 0
        have hpos : (0 : ℝ) < ((ν + 1 : ℕ) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos ν))
        have he10 : ¬ ((1 : Fin 2) = (0 : Fin 2)) := by decide
        simp only [rModel2, PiLp.smul_apply, Cn.e_apply, ↓reduceIte, he10, smul_eq_mul,
          mul_one, mul_zero, Complex.ofReal_re, norm_zero]
        linarith
      · simpa using tendsto_neg_inv_succ_complex.smul_const (Cn.e (0 : Fin 2))
    · intro hint
      have h0 : (0 : Cn 2) ∈ modelDom2 := interior_subset hint
      change rModel2 0 < 0 at h0
      simp [rModel2] at h0
  · rw [hr_eq]
    exact (L0.contDiff.add ((Lre1.contDiff.pow 2).add (Lim1.contDiff.pow 2))).contDiffOn
  · intro z _ h0
    have hd : HasFDerivAt rModel2
        (L0 + (((2 * Lre1 z) • Lre1) + ((2 * Lim1 z) • Lim1))) z := by
      rw [hr_eq]
      have h1 : HasFDerivAt (fun w : Cn 2 => Lre1 w ^ 2) ((2 * Lre1 z) • Lre1) z := by
        simpa [pow_one] using Lre1.hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun w : Cn 2 => Lim1 w ^ 2) ((2 * Lim1 z) • Lim1) z := by
        simpa [pow_one] using Lim1.hasFDerivAt.pow 2
      exact L0.hasFDerivAt.add (h1.add h2)
    have hev : fderiv ℝ rModel2 z (Cn.e 0) = 2 := by
      rw [hd.fderiv]
      have he10 : ¬ ((1 : Fin 2) = (0 : Fin 2)) := by decide
      simp [L0, Lre1, Lim1, Cn.e, he10]
    rw [h0] at hev
    norm_num at hev

/-! ## 2. Wirtinger conjugation helpers and `ord` examples (`c87:def:W6-order`) -/

private theorem dzDir_ev {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    dzDir (1 : ℂ) f =ᶠ[𝓝 x₀] dzDir (1 : ℂ) g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzDir, hx_eq.fderiv_eq]

private theorem dzbarDir_ev {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    dzbarDir (1 : ℂ) f =ᶠ[𝓝 x₀] dzbarDir (1 : ℂ) g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzbarDir, hx_eq.fderiv_eq]

private theorem iterate_dzDir_ev {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ∀ u : ℕ, (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 (0 : ℂ)] (dzDir (1 : ℂ))^[u] g
  | 0 => h
  | u + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact dzDir_ev (iterate_dzDir_ev h u)

private theorem iterate_dzbarDir_ev {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ∀ w : ℕ, (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 (0 : ℂ)] (dzbarDir (1 : ℂ))^[w] g
  | 0 => h
  | w + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact dzbarDir_ev (iterate_dzbarDir_ev h w)

private theorem dzDir_one_conj (F : ℂ → ℂ) (z : ℂ) :
    dzDir (1 : ℂ) (fun w => conj (F w)) z = conj (dzbarDir (1 : ℂ) F z) := by
  by_cases hF : DifferentiableAt ℝ F z
  · have hc : HasFDerivAt (fun w => conj (F w))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F z)) z :=
      Complex.conjCLE.hasFDerivAt.comp z hF.hasFDerivAt
    simp only [dzDir, dzbarDir, hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_div₀, map_one, map_ofNat,
      map_add, Complex.conj_I]
    ring
  · have hnc : ¬ DifferentiableAt ℝ (fun w => conj (F w)) z := by
      intro hd
      apply hF
      have hcc := Complex.conjCLE.differentiableAt.comp z hd
      exact hcc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)
    simp [dzDir, dzbarDir, fderiv_zero_of_not_differentiableAt hF,
      fderiv_zero_of_not_differentiableAt hnc]

private theorem dzbarDir_one_conj (F : ℂ → ℂ) (z : ℂ) :
    dzbarDir (1 : ℂ) (fun w => conj (F w)) z = conj (dzDir (1 : ℂ) F z) := by
  by_cases hF : DifferentiableAt ℝ F z
  · have hc : HasFDerivAt (fun w => conj (F w))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F z)) z :=
      Complex.conjCLE.hasFDerivAt.comp z hF.hasFDerivAt
    simp only [dzDir, dzbarDir, hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_div₀, map_one, map_ofNat,
      map_sub, Complex.conj_I]
    ring
  · have hnc : ¬ DifferentiableAt ℝ (fun w => conj (F w)) z := by
      intro hd
      apply hF
      have hcc := Complex.conjCLE.differentiableAt.comp z hd
      exact hcc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)
    simp [dzDir, dzbarDir, fderiv_zero_of_not_differentiableAt hF,
      fderiv_zero_of_not_differentiableAt hnc]

private theorem iterate_dzDir_conj (u : ℕ) (F : ℂ → ℂ) :
    (dzDir (1 : ℂ))^[u] (fun z => conj (F z)) = fun z => conj ((dzbarDir (1 : ℂ))^[u] F z) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    funext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dzDir_one_conj]

private theorem iterate_dzbarDir_conj (w : ℕ) (F : ℂ → ℂ) :
    (dzbarDir (1 : ℂ))^[w] (fun z => conj (F z)) = fun z => conj ((dzDir (1 : ℂ))^[w] F z) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    funext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dzbarDir_one_conj]

private theorem dzDir_one_eq_deriv_on' {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : Set.EqOn (dzDir (1 : ℂ) f) (deriv f) U := by
  intro z hz
  have hdiff : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  rw [dzDir_of_differentiableAt_complex hdiff, hdiff.hasDerivAt.hasFDerivAt.fderiv]
  simp

private theorem iterate_dzDir_eq_deriv_on' {U : Set ℂ} (hU : IsOpen U) :
    ∀ (u : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      Set.EqOn ((dzDir (1 : ℂ))^[u] f) (deriv^[u] f) U ∧
      DifferentiableOn ℂ (deriv^[u] f) U
  | 0, f, hf => ⟨fun _ _ => rfl, hf⟩
  | u + 1, f, hf => by
    obtain ⟨heq, hdu⟩ := iterate_dzDir_eq_deriv_on' hU u hf
    have hdu' : DifferentiableOn ℂ (deriv (deriv^[u] f)) U :=
      (hdu.analyticOnNhd hU).deriv.differentiableOn
    refine ⟨fun z hz => ?_, by simpa [Function.iterate_succ_apply'] using hdu'⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hnhd : (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 z] deriv^[u] f :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [(dzDir_ev hnhd).self_of_nhds]
    exact dzDir_one_eq_deriv_on' hU hdu hz

/-- For any holomorphic `ψ` on an open neighbourhood `U` of `0 ∈ ℂ` with `ψ 0 = 0`, the real-part
doubling `z ↦ ψ z + conj (ψ z)` has the exact same order of vanishing at `0` as `ψ`. -/
theorem ord_add_conj_of_holo_zero {U : Set ℂ} {ψ : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hψ : DifferentiableOn ℂ ψ U) (hψ0 : ψ 0 = 0) :
    ord (fun z => ψ z + conj (ψ z)) = ord ψ := by
  have hdz_Φ : dzDir (1 : ℂ) (fun z => ψ z + conj (ψ z)) =ᶠ[𝓝 (0 : ℂ)] deriv ψ := by
    refine Filter.eventually_of_mem (hU.mem_nhds h0) fun z hz => ?_
    have hc : DifferentiableAt ℂ ψ z := hψ.differentiableAt (hU.mem_nhds hz)
    have hr1 : DifferentiableAt ℝ ψ z := hc.restrictScalars ℝ
    have hr2 : DifferentiableAt ℝ (fun w => conj (ψ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hr1
    have hadd_fderiv : fderiv ℝ (fun w => ψ w + conj (ψ w)) z =
        fderiv ℝ ψ z + fderiv ℝ (fun w => conj (ψ w)) z :=
      fderiv_add hr1 hr2
    have hsplit : dzDir (1 : ℂ) (fun w => ψ w + conj (ψ w)) z =
        dzDir (1 : ℂ) ψ z + dzDir (1 : ℂ) (fun w => conj (ψ w)) z := by
      simp only [dzDir, hadd_fderiv, add_apply]
      ring
    rw [hsplit, dzDir_one_eq_deriv_on' hU hψ hz, dzDir_one_conj,
      dzbarDir_of_differentiableAt_complex hc 1, map_zero, add_zero]
  have hdzbar_Φ : dzbarDir (1 : ℂ) (fun z => ψ z + conj (ψ z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => conj (deriv ψ z) := by
    refine Filter.eventually_of_mem (hU.mem_nhds h0) fun z hz => ?_
    have hc : DifferentiableAt ℂ ψ z := hψ.differentiableAt (hU.mem_nhds hz)
    have hr1 : DifferentiableAt ℝ ψ z := hc.restrictScalars ℝ
    have hr2 : DifferentiableAt ℝ (fun w => conj (ψ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hr1
    have hadd_fderiv : fderiv ℝ (fun w => ψ w + conj (ψ w)) z =
        fderiv ℝ ψ z + fderiv ℝ (fun w => conj (ψ w)) z :=
      fderiv_add hr1 hr2
    have hsplit : dzbarDir (1 : ℂ) (fun w => ψ w + conj (ψ w)) z =
        dzbarDir (1 : ℂ) ψ z + dzbarDir (1 : ℂ) (fun w => conj (ψ w)) z := by
      simp only [dzbarDir, hadd_fderiv, add_apply]
      ring
    rw [hsplit, dzbarDir_of_differentiableAt_complex hc 1, dzbarDir_one_conj,
      dzDir_one_eq_deriv_on' hU hψ hz, zero_add]
  rw [ord_of_differentiableOn_complex hU h0 hψ, ord_complex_eq, ordScalar]
  congr 1
  ext k
  constructor
  · rintro ⟨u, w, hne, rfl⟩
    cases w with
    | zero =>
      cases u with
      | zero =>
        exfalso
        apply hne
        simp [hψ0]
      | succ u =>
        have h1 : (dzDir (1 : ℂ))^[u + 1] (fun z => ψ z + conj (ψ z)) =ᶠ[𝓝 (0 : ℂ)]
            (dzDir (1 : ℂ))^[u] (deriv ψ) := by
          rw [Function.iterate_succ_apply]
          exact iterate_dzDir_ev hdz_Φ u
        have hderiv_holo : DifferentiableOn ℂ (deriv ψ) U :=
          (hψ.analyticOnNhd hU).deriv.differentiableOn
        have h2 := (iterate_dzDir_eq_deriv_on' hU u hderiv_holo).1 h0
        have hval : (dzDir (1 : ℂ))^[u + 1] (fun z => ψ z + conj (ψ z)) 0 =
            deriv^[u + 1] ψ 0 := by
          rw [h1.self_of_nhds, h2, ← Function.iterate_succ_apply]
        simp only [Function.iterate_zero, id] at hne
        exact ⟨u + 1, by rwa [hval] at hne, by simp⟩
    | succ w =>
      have hderiv_holo : DifferentiableOn ℂ (deriv ψ) U :=
        (hψ.analyticOnNhd hU).deriv.differentiableOn
      have hw1 : (dzbarDir (1 : ℂ))^[w + 1] (fun z => ψ z + conj (ψ z)) =ᶠ[𝓝 (0 : ℂ)]
          fun z => conj (deriv^[w + 1] ψ z) := by
        rw [Function.iterate_succ_apply]
        refine (iterate_dzbarDir_ev hdzbar_Φ w).trans ?_
        rw [iterate_dzbarDir_conj]
        refine Filter.eventually_of_mem (hU.mem_nhds h0) fun z hz => ?_
        have h2 := (iterate_dzDir_eq_deriv_on' hU w hderiv_holo).1 hz
        simp [h2, Function.iterate_succ_apply]
      cases u with
      | zero =>
        have hval : (dzbarDir (1 : ℂ))^[w + 1] (fun z => ψ z + conj (ψ z)) 0 =
            conj (deriv^[w + 1] ψ 0) := hw1.self_of_nhds
        simp only [Function.iterate_zero, id] at hne
        have hne' : deriv^[w + 1] ψ 0 ≠ 0 := by
          intro h0'
          apply hne
          rw [hval, h0', map_zero]
        exact ⟨w + 1, hne', by simp⟩
      | succ u =>
        exfalso
        apply hne
        have hu1 := (iterate_dzDir_ev hw1 (u + 1)).self_of_nhds
        rw [hu1, iterate_dzDir_conj]
        have hd_w : DifferentiableOn ℂ (deriv^[w + 1] ψ) U :=
          (iterate_dzDir_eq_deriv_on' hU (w + 1) hψ).2
        have hbar0 : dzbarDir (1 : ℂ) (deriv^[w + 1] ψ) =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
          Filter.eventually_of_mem (hU.mem_nhds h0) fun z hz =>
            dzbarDir_of_differentiableAt_complex (hd_w.differentiableAt (hU.mem_nhds hz)) 1
        have hbar_u : (dzbarDir (1 : ℂ))^[u + 1] (deriv^[w + 1] ψ) 0 = 0 := by
          rw [Function.iterate_succ_apply]
          have hev := (iterate_dzbarDir_ev hbar0 u).self_of_nhds
          have hz_iter : ∀ m : ℕ, (dzbarDir (1 : ℂ))^[m] (0 : ℂ → ℂ) = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              rw [Function.iterate_succ_apply', ih]
              funext x; simp [dzbarDir]
          rw [hev, hz_iter u]
          rfl
        dsimp only
        rw [hbar_u, map_zero]
  · rintro ⟨u, hne, rfl⟩
    cases u with
    | zero => exact False.elim (hne hψ0)
    | succ u =>
      have h1 : (dzDir (1 : ℂ))^[u + 1] (fun z => ψ z + conj (ψ z)) =ᶠ[𝓝 (0 : ℂ)]
          (dzDir (1 : ℂ))^[u] (deriv ψ) := by
        rw [Function.iterate_succ_apply]
        exact iterate_dzDir_ev hdz_Φ u
      have hderiv_holo : DifferentiableOn ℂ (deriv ψ) U :=
        (hψ.analyticOnNhd hU).deriv.differentiableOn
      have h2 := (iterate_dzDir_eq_deriv_on' hU u hderiv_holo).1 h0
      have hval : (dzDir (1 : ℂ))^[u + 1] (fun z => ψ z + conj (ψ z)) 0 =
          deriv^[u + 1] ψ 0 := by
        rw [h1.self_of_nhds, h2, ← Function.iterate_succ_apply]
      refine ⟨u + 1, 0, ?_, by simp⟩
      simp only [Function.iterate_zero, id]
      rwa [hval]

/-- Sanity check: `ord (z ↦ z^m) = m`. -/
theorem sanity_ord_pow (m : ℕ) : ord (fun z : ℂ => z ^ m) = (m : ℕ∞) :=
  ord_pow m

/-- Sanity check: `ord (z ↦ conj z) = 1`. -/
theorem sanity_ord_conj : ord (fun z : ℂ => conj z) = 1 := by
  apply le_antisymm
  · have h1 : dzbarDir (1 : ℂ) (fun z : ℂ => conj z) 0 ≠ 0 := by
      rw [dzbarDir_one_conj, dzDir_one_eq_deriv_on' (f := fun z : ℂ => z) isOpen_univ
        differentiableOn_id (Set.mem_univ 0)]
      simp
    exact ordScalar_le_of_ne_zero (u := 0) (w := 1) (by simpa using h1)
  · exact one_le_ordScalar_of_eq_zero (by simp)

/-- Sanity check: `ord (z ↦ 2 * z.re) = 1`. -/
theorem sanity_ord_two_re : ord (fun z : ℂ => (2 * z.re : ℝ)) = 1 := by
  have heq : cplx (fun z : ℂ => (2 * z.re : ℝ)) = fun z : ℂ => z + conj z := by
    funext z
    apply Complex.ext
    · simp; ring
    · simp
  change ord (cplx fun z : ℂ => (2 * z.re : ℝ)) = 1
  rw [heq, ord_add_conj_of_holo_zero (ψ := fun z : ℂ => z) isOpen_univ (Set.mem_univ 0)
    differentiableOn_id rfl]
  simpa using ord_pow 1

/-- Sanity check: `ord (z ↦ ‖z‖²) = 2`. -/
theorem sanity_ord_norm_sq : ord (fun z : ℂ => (‖z‖ ^ 2 : ℝ)) = 2 := by
  let F : ℂ → ℂ := fun z => z * conj z
  have hcplx : cplx (fun z : ℂ => (‖z‖ ^ 2 : ℝ)) = F := by
    funext z
    dsimp [cplx, F]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    · simp only [Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hfderiv_F : ∀ z : ℂ, HasFDerivAt F
      (z • (Complex.conjCLE : ℂ →L[ℝ] ℂ) + conj z • ContinuousLinearMap.id ℝ ℂ) z := by
    intro z
    have h := (hasFDerivAt_id z).mul Complex.conjCLE.hasFDerivAt
    exact h
  have hdzbar : dzbarDir (1 : ℂ) F = fun z => z := by
    funext z
    simp only [dzbarDir, (hfderiv_F z).fderiv, add_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, map_one]
    rw [Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdz : dzDir (1 : ℂ) F 0 = 0 := by
    simp [dzDir, (hfderiv_F 0).fderiv]
  change ordScalar (cplx fun z : ℂ => (‖z‖ ^ 2 : ℝ)) = 2
  rw [hcplx]
  apply le_antisymm
  · have h11 : dzDir (1 : ℂ) (dzbarDir (1 : ℂ) F) 0 ≠ 0 := by
      rw [hdzbar, dzDir_one_eq_deriv_on' (f := fun z : ℂ => z) isOpen_univ
        differentiableOn_id (Set.mem_univ 0)]
      simp
    exact ordScalar_le_of_ne_zero (u := 1) (w := 1) (by simpa using h11)
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, le_ordScalar_iff]
    intro u w hlt
    match u, w with
    | 0, 0 => simp [F]
    | 1, 0 => simpa using hdz
    | 0, 1 => simp [hdzbar]
    | u + 2, _ => omega
    | _, w + 2 => omega
    | 1, 1 => omega

/-- Sanity check: the cusp curve `ζ ↦ (ζ², ζ³) ∈ ℂ²` has `ord = 2`. -/
theorem sanity_ord_cusp :
    ord (fun ζ : ℂ => Cn.mk ![ζ ^ 2, ζ ^ 3]) = 2 := by
  rw [ord_cn_eq]
  have h0 : ordScalar (fun ζ : ℂ => (Cn.mk ![ζ ^ 2, ζ ^ 3] : Cn 2) 0) = 2 := by
    change ord (fun ζ : ℂ => ζ ^ 2) = 2
    exact ord_pow 2
  have h1 : ordScalar (fun ζ : ℂ => (Cn.mk ![ζ ^ 2, ζ ^ 3] : Cn 2) 1) = 3 := by
    change ord (fun ζ : ℂ => ζ ^ 3) = 3
    exact ord_pow 3
  apply le_antisymm
  · exact le_trans (iInf_le _ (0 : Fin 2)) (by rw [h0])
  · refine le_iInf fun i => ?_
    fin_cases i
    · change 2 ≤ ordScalar (fun ζ : ℂ => (Cn.mk ![ζ ^ 2, ζ ^ 3] : Cn 2) 0)
      rw [h0]
    · change 2 ≤ ordScalar (fun ζ : ℂ => (Cn.mk ![ζ ^ 2, ζ ^ 3] : Cn 2) 1)
      rw [h1]; decide

/-! ## 3. Tangent cone, plane chart, admissible coordinates, and `tildeD` -/

theorem sanity_tangentCone_stdPlane :
    tangentCone (SetGerm.ofSet (Gr.stdPlane (Nat.le_succ 1) : Set (Cn 2))) =
      (Gr.stdPlane (Nat.le_succ 1) : Set (Cn 2)) :=
  tangentCone_submodule _

theorem sanity_planeChart_one :
    planeChart (n := 2) (q := 1) le_rfl 0 = Gr.top 2 := by
  apply Gr.ext
  change planeSubspace (n := 2) (q := 1) 0 = ⊤
  exact planeSubspace_one (by omega) 0

theorem sanity_admissibleCoords_stdPlane :
    admissibleCoords 1 (SetGerm.ofSet (Gr.stdPlane (Nat.le_succ 1) : Set (Cn 2))) :=
  admissibleCoords_stdPlane (Nat.le_succ 1)

theorem sanity_tildeD_const :
    tildeD (fun _ : Cn 2 => (3 : ℂ)) = fun _ => (3 : ℂ) :=
  tildeD_nonzero_const (by norm_num)

/-! ## 4. End-to-end computation of `Catlin.C87.Dq rHalf1 0 1 = 1` -/

private theorem eq_top_of_gr11 (S : Gr 1 1) : S = Gr.top 1 := by
  apply Gr.ext
  have hfin : Module.finrank ℂ S.subspace = Module.finrank ℂ (Cn 1) := by
    rw [S.finrank_eq]; simp [Cn]
  exact Submodule.eq_top_of_finrank_eq hfin

private theorem span_e0_eq_top :
    Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z = (z 0) • Cn.e (0 : Fin 1) := by
    apply Cn.ext
    intro i
    fin_cases i
    simp [Cn.e]
  rw [hz]
  exact Submodule.smul_mem _ (z 0) (Submodule.subset_span (Set.mem_singleton _))

private theorem coe_top_submodule_eq_univ {n : ℕ} :
    ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n)) = Set.univ :=
  Set.eq_univ_of_forall fun _ => trivial

private theorem e0_ne_zero : (Cn.e (0 : Fin 1) : Cn 1) ≠ 0 := by
  intro h
  have := congrArg (fun v : Cn 1 => v 0) h
  simp [Cn.e] at this

/-- Every branch parametrization `γ` of `(ℂ¹, 0)` has contact ratio `1` with `rHalf1`. -/
theorem branchContactRatio_rHalf1_eq_one {γ : ℂ → Cn 1}
    (hγ : IsBranchParam (⊤ : SetGerm0 1) γ) :
    branchContactRatio (cplx rHalf1) γ = 1 := by
  have htop_span : (⊤ : SetGerm0 1) =
      SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1)) := by
    rw [span_e0_eq_top, coe_top_submodule_eq_univ]
    rfl
  have hγ' : IsBranchParam
      (SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1))) γ := by
    rwa [← htop_span]
  obtain ⟨δ, ψ, hδ, hψ_diff, hψ0, _, heq_nhd⟩ :=
    isBranchParam_span_singleton_factor e0_ne_zero hγ'
  have hord_γ : ord γ = ord ψ := by
    rw [ord_congr_cn heq_nhd, ord_cn_eq]
    have hcoord : (fun t : ℂ => (ψ t • Cn.e (0 : Fin 1)) (0 : Fin 1)) = ψ := by
      funext t; simp [Cn.e]
    apply le_antisymm
    · exact le_trans (iInf_le _ (0 : Fin 1)) (by rw [hcoord]; rfl)
    · refine le_iInf fun i => ?_
      fin_cases i
      change ord ψ ≤ ordScalar (fun t : ℂ => (ψ t • Cn.e (0 : Fin 1)) (0 : Fin 1))
      rw [hcoord]
      rfl
  have hcomp_ev : (cplx rHalf1 ∘ γ) =ᶠ[𝓝 (0 : ℂ)] fun ζ => ψ ζ + conj (ψ ζ) := by
    refine heq_nhd.mono fun ζ hζ => ?_
    simp only [Function.comp, hζ, cplx_apply, rHalf1_apply, PiLp.smul_apply, Cn.e_apply,
      ↓reduceIte, smul_eq_mul, mul_one]
    apply Complex.ext
    · simp; ring
    · simp
  have hord_comp : ord (cplx rHalf1 ∘ γ) = ord ψ := by
    rw [ord_congr_complex hcomp_ev]
    exact ord_add_conj_of_holo_zero (isOpen_disc δ) (zero_mem_disc.mpr hδ) hψ_diff hψ0
  unfold branchContactRatio
  rw [hord_comp, ← hord_γ]
  exact ENNReal.div_self hγ.ord_coe_ne_zero hγ.ord_coe_ne_top

/-- On the half-space `Ω₁ ⊆ ℂ¹`, `sliceContact` equals `1` on every `S ∈ Gr(1, 1)`. -/
theorem sliceContact_rHalf1_eq_one (S : Gr 1 1) :
    sliceContact (q := 1) (cplx rHalf1) (⊤ : SetGerm0 1) S = 1 := by
  have hS : S = Gr.top 1 := eq_top_of_gr11 S
  subst hS
  have htop_line : (⊤ : SetGerm0 1) ⊓ SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) =
      SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) := top_inf_eq _
  rw [sliceContact_of_inter_eq_line (cplx rHalf1) (Gr.top 1) htop_line]
  have htop_germ : (SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) : SetGerm0 1) = ⊤ := by
    change SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 1)) : Set (Cn 1)) = ⊤
    rw [coe_top_submodule_eq_univ]
    rfl
  rw [htop_germ]
  have hγ₀ : IsBranchParam (⊤ : SetGerm0 1) (fun ζ : ℂ => ζ • Cn.e (0 : Fin 1)) := by
    have hray := isBranchParam_linear_ray e0_ne_zero
    rw [span_e0_eq_top, coe_top_submodule_eq_univ] at hray
    exact hray
  rw [componentContact_eq_of_const hγ₀ (fun γ hγ =>
    (branchContactRatio_rHalf1_eq_one hγ).trans (branchContactRatio_rHalf1_eq_one hγ₀).symm)]
  exact branchContactRatio_rHalf1_eq_one hγ₀

/-- Worked end-to-end evaluation of Catlin's `1`-type on `Ω₁ = {2 Re(z₀) < 0} ⊆ ℂ¹`:
`Catlin.C87.Dq rHalf1 0 1 = 1` (matching `D_n(z₀) = 1` from `c87:thm:1.1`). -/
theorem Dq_rHalf1_eq_one : Catlin.C87.Dq rHalf1 0 1 = 1 := by
  rw [Catlin.C87.Dq_self_eq_varietyContact_top le_rfl rHalf1 0, shiftedDefining_zero_base]
  refine varietyContact_eq_of_hasGenericValueOn le_rfl ?_
  refine ⟨Set.univ, isOpen_univ, dense_univ, ?_, fun S _ => sliceContact_rHalf1_eq_one S⟩
  intro S _
  exact admissiblePlane_top_self S

/-! ## 5. Tangential contact order `2` on the model hypersurface in `ℂ²` -/

/-- Along the complex tangent ray `ζ ↦ ζ • e₁` of `rModel2(z₀, z₁) = 2 Re(z₀) + ‖z₁‖²` in `ℂ²`,
the contact ratio equals `2`. -/
theorem branchContactRatio_rModel2_tangent :
    branchContactRatio (cplx rModel2) (fun ζ : ℂ => ζ • Cn.e (1 : Fin 2)) = 2 := by
  let γ : ℂ → Cn 2 := fun ζ => ζ • Cn.e (1 : Fin 2)
  have hord_γ : ord γ = 1 := by
    rw [ord_cn_eq]
    have h0 : ordScalar (fun ζ : ℂ => γ ζ 0) = ⊤ := by
      have heq : (fun ζ : ℂ => γ ζ 0) = 0 := by
        funext ζ
        have hne : ¬ ((0 : Fin 2) = (1 : Fin 2)) := by decide
        simp [γ, Cn.e, hne]
      rw [heq]
      exact ordScalar_zero
    have h1 : ordScalar (fun ζ : ℂ => γ ζ 1) = 1 := by
      have heq : (fun ζ : ℂ => γ ζ 1) = fun ζ : ℂ => ζ ^ 1 := by
        funext ζ
        simp [γ, Cn.e]
      change ord (fun ζ : ℂ => γ ζ 1) = 1
      rw [heq]
      simpa using ord_pow 1
    apply le_antisymm
    · exact le_trans (iInf_le _ (1 : Fin 2)) (by rw [h1])
    · refine le_iInf fun i => ?_
      fin_cases i
      · change 1 ≤ ordScalar (fun ζ : ℂ => γ ζ 0)
        rw [h0]; exact le_top
      · change 1 ≤ ordScalar (fun ζ : ℂ => γ ζ 1)
        rw [h1]
  have hcomp : cplx rModel2 ∘ γ = cplx (fun ζ : ℂ => (‖ζ‖ ^ 2 : ℝ)) := by
    funext ζ
    have hne : ¬ ((0 : Fin 2) = (1 : Fin 2)) := by decide
    simp [Function.comp, γ, rModel2, cplx, Cn.e, hne]
  have hord_comp : ord (cplx rModel2 ∘ γ) = 2 := by
    rw [hcomp, ord_cplx]
    exact sanity_ord_norm_sq
  change ((ord (cplx rModel2 ∘ γ) : ℕ∞) : ℝ≥0∞) / ((ord γ : ℕ∞) : ℝ≥0∞) = 2
  rw [hord_comp, hord_γ]
  simp

/-! ## 6. Ideal invariants (`c87:def:W6-ideal-type`) -/

theorem sanity_idealMult_maxIdeal (n : ℕ) : idealMult (maxIdeal n) = 1 :=
  idealMult_maxIdeal n

theorem sanity_idealMult_top (n : ℕ) : idealMult (⊤ : Ideal (HoloGerm n)) = 0 :=
  idealMult_top n

theorem sanity_sliceIdeal_top {n : ℕ} (I : Ideal (HoloGerm n)) :
    sliceIdeal I ⊤ = I :=
  sliceIdeal_top I

theorem sanity_idealSliceContact_unit_top :
    idealSliceContact (q := 1) (⊤ : Ideal (HoloGerm 1)) (⊤ : SetGerm0 1) (Gr.top 1) = 0 := by
  apply le_antisymm
  · have hmem : (1 : HoloGerm 1) ∈ (⊤ : Ideal (HoloGerm 1)) := Submodule.mem_top
    refine le_trans (iInf₂_le (1 : HoloGerm 1) hmem) ?_
    have h1 : (1 : HoloGerm 1) =
        HoloGerm.ofHoloOn (fun _ : Cn 1 => (1 : ℂ)) isOpen_univ (Set.mem_univ 0)
          (differentiableOn_const 1) := by
      ext1
      rfl
    rw [h1, holoSliceContact_ofHoloOn]
    have htop_line : (⊤ : SetGerm0 1) ⊓ SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) =
        SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) := top_inf_eq _
    rw [sliceContact_of_inter_eq_line _ (Gr.top 1) htop_line]
    refine le_of_eq ?_
    refine iSup₂_eq_bot.mpr fun γ _ => ?_
    have hord0 : ord ((fun _ : Cn 1 => (1 : ℂ)) ∘ γ) = 0 :=
      ordScalar_eq_zero_of_ne_zero (by simp)
    simp [branchContactRatio, hord0]
  · exact zero_le

end Catlin.Sanity.W6a
