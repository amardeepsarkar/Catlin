import Mathlib
import Catlin.Sanity.W2a
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.NF

/-!
# Catlin.Sanity.W2b

Non-vacuity, contrast, and boundary-case checks for both definition modules of chapter `W2b`
(Catlin 1984 §9: proof of Theorem 6.4):

1. `NF` (`Catlin/C84/W2b/NF.lean`, `c84:aux:W2-def-NF`):
   * Positive non-vacuity `W2.NF siegelR1 (weight12.prefixTuple 2)` (`NF(2 Re z_1 + |z_2|²; 1, 2)`)
     together with `W2.NFSetting siegelR1 (weight12.prefixTuple 2)` and `W2.NF.mono`.
   * Negative contrast `¬ W2.NF siegelR1 ((⊥ : Weight 2).prefixTuple 2)` (`¬ NF(…; 1, 1)`).
   * Flat hyperplane `flatR1(z) = 2 Re z_1` on `ℂ²`: `W2.NF flatR1 (weight12.prefixTuple 1)` holds,
     whereas `¬ W2.NF flatR1 (weight12.prefixTuple 2)` (`(1, ∞)` is distinguished at `0`).
   * Degenerate / junk-value checks: `ρ 0 ≠ 0` (`nf_of_eval_zero_ne_zero`), `ρ = 0`
     (`not_nf_zero_fn`), `v = 0` (`nf_zero_right`), and `π = ⊤` (`nf_top_prefixTuple`).
2. `Levels` (`Catlin/C84/W2b/Levels.lean`, `c84:conv:W2-levels`) and `ℂ³` Siegel cylinder
   `r₁(z_1, z_2, z_3) = 2 Re z_1 + |z_2|²` (`n = 3, p = 1, v = 2 < 3`, `weight123 = (1, 2, 3)`):
   * Prefix-length contrast `W2.NF siegelCylR1 (weight123.prefixTuple 2)` vs.
     `¬ W2.NF siegelCylR1 (weight123.prefixTuple 3)` (forbidden weight `(1, 2, ∞)` at `m = 2`).
   * Inhabited codimension-`1` boundary system `siegelCylBS : BoundarySystem 3 Set.univ 0 1 2`
     satisfying `W2.Thm61Hyp weight123 siegelCylBS ∧ W2.Thm61Concl siegelCylBS`.
   * Inhabited `1`-parameter family `siegelCylFamily : ParamFamily 3 1 1 2` satisfying
     `W2.Thm64Hyp weight123 4 3 weight123 siegelCylFamily ∧ W2.Thm64Concl weight123 siegelCylFamily`.
   * `W2.levels` base/vacuous constructors (`levels 1 0`, `levels 1 1`, `levels.base`,
     `levels_iff_unconditional`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C84 Catlin.Sanity.W1a Catlin.Sanity.W2a

namespace Catlin.Sanity.W2b

/-- Helper: if `g` is constant along `t ↦ z + t • v`, then `fderiv ℝ g z v = 0`. -/
private theorem fderiv_apply_eq_zero_of_const_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℂ} {z v : E} (hconst : ∀ t : ℝ, g (z + t • v) = g z) :
    fderiv ℝ g z v = 0 := by
  by_cases hd : DifferentiableAt ℝ g z
  · have hd0 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h1 := (hd0.comp_hasDerivAt (0 : ℝ) hline).deriv
    have h2 : deriv (fun t : ℝ => g (z + t • v)) (0 : ℝ) = 0 := by
      simp only [hconst, deriv_const]
    exact h1.symm.trans h2
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-! ## 1. `NF` on `ℂ²`: Siegel hypersurface, flat hyperplane, and junk regimes -/

theorem nfSetting_siegelR1_12 : W2.NFSetting siegelR1 (weight12.prefixTuple 2) where
  one_le_v := by decide
  v_le_n := le_rfl
  smooth := SmoothNear.of_contDiff contDiff_siegelR1 0
  zero_eq := by simp [siegelR1]
  d_ne_zero := isLocalDefining_siegelR1.dr_ne 0 (Set.mem_univ 0)
  exists_finite_weight := ⟨weight12, weight12_isFinite, rfl⟩

private theorem wirt_unit_z0_cn2 (g : Cn 2 → ℂ) :
    wirt ![1, 0] ![0, 0] g 0 = dz 0 g 0 := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  change wirtDir (fun j => Cn.e j) ![1, 0] ![0, 0] g 0 = dz 0 g 0
  unfold wirtDir
  rw [hfr]
  rfl

private theorem wirt_unit_z1_cn2 (g : Cn 2 → ℂ) :
    wirt ![0, 1] ![0, 0] g 0 = dz 1 g 0 := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  change wirtDir (fun j => Cn.e j) ![0, 1] ![0, 0] g 0 = dz 1 g 0
  unfold wirtDir
  rw [hfr]
  rfl

private theorem wirt_mixed_z1_cn2 (g : Cn 2 → ℂ) :
    wirt ![0, 1] ![0, 1] g 0 = dz 1 (dzbar 1 g) 0 := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  change wirtDir (fun j => Cn.e j) ![0, 1] ![0, 1] g 0 = dz 1 (dzbar 1 g) 0
  unfold wirtDir
  rw [hfr]
  rfl

/-- Positive non-vacuity of `Catlin.C84.W2.NF`: `NF(2 Re z_1 + |z_2|²; 1, 2)` holds on `ℂ²`. -/
theorem nf_siegelR1_12 : W2.NF siegelR1 (weight12.prefixTuple 2) := by
  intro m hm Λbar _ _ hgt hdist
  rcases hdist with ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, _, hvan⟩
  have h0V' : (0 : Cn 2) ∈ V' := hbi.zero_mem_target h0V hΦ0
  have hΨ0 : Ψ 0 = 0 := hbi.inv_zero_eq h0V hΦ0
  have hΨ_diff : DifferentiableAt ℂ Ψ 0 :=
    hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
  have hΦ_diff : DifferentiableAt ℂ Φ 0 :=
    hbi.holo_to.differentiableAt (hbi.isOpen_source.mem_nhds h0V)
  have hΨΦ_id : (fderiv ℂ Ψ 0).comp (fderiv ℂ Φ 0) = ContinuousLinearMap.id ℂ (Cn 2) := by
    have hev : Ψ ∘ Φ =ᶠ[nhds 0] id :=
      Filter.eventually_of_mem (hbi.isOpen_source.mem_nhds h0V) fun z hz => hbi.left_inv z hz
    have hΨ_fd : HasFDerivAt Ψ (fderiv ℂ Ψ 0) (Φ 0) := by
      rw [hΦ0]; exact hΨ_diff.hasFDerivAt
    have hf1 : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℂ Ψ 0).comp (fderiv ℂ Φ 0)) 0 :=
      hΨ_fd.comp 0 hΦ_diff.hasFDerivAt
    have hf2 : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℂ (Cn 2)) 0 :=
      ((ContinuousLinearMap.id ℂ (Cn 2)).hasFDerivAt (x := 0)).congr_of_eventuallyEq hev
    exact hf1.unique hf2
  have hΦΨ_id : (fderiv ℂ Φ 0).comp (fderiv ℂ Ψ 0) = ContinuousLinearMap.id ℂ (Cn 2) := by
    have hev : Φ ∘ Ψ =ᶠ[nhds 0] id :=
      Filter.eventually_of_mem (hbi.isOpen_target.mem_nhds h0V') fun w hw => hbi.right_inv w hw
    have hΦ_fd : HasFDerivAt Φ (fderiv ℂ Φ 0) (Ψ 0) := by
      rw [hΨ0]; exact hΦ_diff.hasFDerivAt
    have hf1 : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℂ Φ 0).comp (fderiv ℂ Ψ 0)) 0 :=
      hΦ_fd.comp 0 hΨ_diff.hasFDerivAt
    have hf2 : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℂ (Cn 2)) 0 :=
      ((ContinuousLinearMap.id ℂ (Cn 2)).hasFDerivAt (x := 0)).congr_of_eventuallyEq hev
    exact hf1.unique hf2
  have hs_diff : DifferentiableAt ℝ (cplx siegelR1) (Ψ 0) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_siegelR1).differentiable (by simp)) (Ψ 0)
  have hs_c2 : ContDiffAt ℝ 2 (cplx siegelR1) (Ψ 0) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_siegelR1).of_le (by decide)).contDiffAt
  have hdAt_coord : ∀ j : Fin 2,
      dz j (cplx siegelR1 ∘ Ψ) 0 = (fderiv ℂ Ψ 0 (Cn.e j)) 0 := by
    intro j
    have hd : dAt (cplx siegelR1 ∘ Ψ) 0 (Cn.e j) = dz j (cplx siegelR1 ∘ Ψ) 0 := by
      simp [dAt_def, Cn.e]
    rw [← hd, dAt_comp_holomorphic hs_diff hΨ_diff (Cn.e j), hΨ0]
    simp [dAt_def, dz_siegelR1]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · change weight12 0 < Λbar 0 at hgt
    rw [weight12_zero] at hgt
    have hgt1 : (1 : WithTop ℝ) < Λbar 1 :=
      lt_of_lt_of_le hgt (Λbar.mono (by decide : (0 : Fin 2) ≤ 1))
    have hr0 : Λbar.recip 0 < 1 := by
      have := (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 0)).mpr hgt
      simpa [Weight.recip] using this
    have hr1 : Λbar.recip 1 < 1 := by
      have := (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 1)).mpr hgt1
      simpa [Weight.recip] using this
    have hdz0 : dz 0 (cplx siegelR1 ∘ Ψ) 0 = 0 := by
      rw [← wirt_unit_z0_cn2]
      refine hvan ![1, 0] ![0, 0] ?_
      simpa [wt, Fin.sum_univ_two] using hr0
    have hdz1 : dz 1 (cplx siegelR1 ∘ Ψ) 0 = 0 := by
      rw [← wirt_unit_z1_cn2]
      refine hvan ![0, 1] ![0, 0] ?_
      simpa [wt, Fin.sum_univ_two] using hr1
    have hv0 : (fderiv ℂ Ψ 0 (Cn.e 0)) 0 = 0 := (hdAt_coord 0).symm.trans hdz0
    have hv1 : (fderiv ℂ Ψ 0 (Cn.e 1)) 0 = 0 := (hdAt_coord 1).symm.trans hdz1
    have hall : ∀ u : Cn 2, (fderiv ℂ Ψ 0 u) 0 = 0 := by
      intro u
      conv_lhs => rw [Cn.eq_sum_smul_e u]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
      simp [hv0, hv1]
    have hid_e0 : fderiv ℂ Ψ 0 (fderiv ℂ Φ 0 (Cn.e 0)) = Cn.e 0 :=
      congrArg (fun L : Cn 2 →L[ℂ] Cn 2 => L (Cn.e 0)) hΨΦ_id
    have h01 := hall (fderiv ℂ Φ 0 (Cn.e 0))
    rw [hid_e0] at h01
    simp [Cn.e] at h01
  · change weight12 1 < Λbar 1 at hgt
    rw [weight12_one] at hgt
    have h12 : (1 : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr (by norm_num)
    have hr1 : Λbar.recip 1 < (2 : ℝ)⁻¹ := by
      have := (wtRecip_lt_wtRecip_iff h12 (Λbar.one_le 1)).mpr hgt
      simpa [Weight.recip] using this
    have hdz1 : dz 1 (cplx siegelR1 ∘ Ψ) 0 = 0 := by
      rw [← wirt_unit_z1_cn2]
      refine hvan ![0, 1] ![0, 0] ?_
      have : wt Λbar.recip ![0, 1] ![0, 0] = Λbar.recip 1 := by simp [wt, Fin.sum_univ_two]
      linarith
    have hv1_0 : (fderiv ℂ Ψ 0 (Cn.e 1)) 0 = 0 := (hdAt_coord 1).symm.trans hdz1
    have hddbar1 : dz 1 (dzbar 1 (cplx siegelR1 ∘ Ψ)) 0 = 0 := by
      rw [← wirt_mixed_z1_cn2]
      refine hvan ![0, 1] ![0, 1] ?_
      have : wt Λbar.recip ![0, 1] ![0, 1] = 2 * Λbar.recip 1 := by
        unfold wt; rw [Fin.sum_univ_two]; dsimp; push_cast; ring
      linarith
    have hlev : leviAt (cplx siegelR1 ∘ Ψ) 0 (Cn.e 1) (Cn.e 1) =
        dz 1 (dzbar 1 (cplx siegelR1 ∘ Ψ)) 0 := by
      simp [leviAt_def, Cn.e]
    have hlev_comp := leviAt_comp_holomorphic hbi.isOpen_target hbi.holo_inv h0V' hs_c2
      (Cn.e 1) (Cn.e 1)
    rw [hlev, hddbar1, hΨ0] at hlev_comp
    change 0 = LeviForm siegelR1 0 (fderiv ℂ Ψ 0 (Cn.e 1)) (fderiv ℂ Ψ 0 (Cn.e 1)) at hlev_comp
    have hmul : (fderiv ℂ Ψ 0 (Cn.e 1)) 1 * conj ((fderiv ℂ Ψ 0 (Cn.e 1)) 1) = 0 := by
      rw [← LeviForm_siegelR1]; exact hlev_comp.symm
    have hv1_1 : (fderiv ℂ Ψ 0 (Cn.e 1)) 1 = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact h
      · have hc := congrArg (starRingEnd ℂ) h
        simp only [Complex.conj_conj, map_zero] at hc
        exact hc
    have hv_zero : fderiv ℂ Ψ 0 (Cn.e 1) = 0 := by
      apply Cn.ext; intro k
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hv1_0, hv1_1]
    have hid_e1 : fderiv ℂ Φ 0 (fderiv ℂ Ψ 0 (Cn.e 1)) = Cn.e 1 :=
      congrArg (fun L : Cn 2 →L[ℂ] Cn 2 => L (Cn.e 1)) hΦΨ_id
    rw [hv_zero, map_zero] at hid_e1
    have h01 := congrArg (fun u : Cn 2 => u 1) hid_e1
    simp [Cn.e] at h01

theorem nf_siegelR1_basePrefix : W2.NF siegelR1 (W2.basePrefixTuple 1) := by
  rw [← W2.basePrefixTuple_eq_prefixTuple le_rfl weight12_isStandard.hasBaseWeights]
  exact nf_siegelR1_12

/-- Negative contrast: `NF(2 Re z_1 + |z_2|²; 1, 1)` is `False` (`weight12 = (1, 2)` is
distinguished and exceeds `1` at `m = 1`). -/
theorem not_nf_siegelR1_bot : ¬ W2.NF siegelR1 ((⊥ : Weight 2).prefixTuple 2) := by
  intro hNF
  refine hNF 1 (by decide) weight12 (fun j hjm => ?_) (fun j hj => ?_) ?_
    weight12_mem_Distinguished_siegelR1
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp [Weight.prefixTuple]
  · have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    rfl
  · rw [Weight.prefixTuple_get_of_lt (v := 2) (⊥ : Weight 2) 1 (by decide), Weight.coe_bot,
      weight12_one]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- Lexicographic monotonicity check: `(1, 2) ≤ (1, 3)` lifts `NF(siegelR1; 1, 2)` to
`NF(siegelR1; 1, 3)`. -/
theorem nf_siegelR1_13 :
    W2.NF siegelR1 (WeightTuple.mk ![1, ((3 : ℝ) : WithTop ℝ)]) := by
  refine nf_siegelR1_12.mono ?_
  rw [WeightTuple.le_iff]
  left
  rw [WeightTuple.lt_iff]
  refine ⟨1, fun j hj => ?_, ?_⟩
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp [Weight.prefixTuple]
  · rw [Weight.prefixTuple_get_of_lt (v := 2) weight12 1 (by decide), weight12_one]
    change ((2 : ℝ) : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ)
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- Flat real hyperplane `ρ(z_1, z_2) = 2 Re z_1` on `ℂ²`. -/
def flatR1 (z : Cn 2) : ℝ := 2 * (z 0).re

/-- Weight `(1, ∞) ∈ Γ_2`. -/
noncomputable def weight1Top : Weight 2 where
  val := ![1, ⊤]
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact le_rfl
    · exact le_top
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · right
      let a0 : Fin 2 → ℕ := ![1, 0]
      refine ⟨a0, by simp [a0], ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp [a0]
    · left; rfl

private theorem dz1_flatR1_eq_zero : dz 1 (cplx flatR1) = 0 := by
  funext z
  have hf1 : fderiv ℝ (cplx flatR1) z (Cn.e 1) = 0 :=
    fderiv_apply_eq_zero_of_const_line fun t => by simp [cplx, flatR1, Cn.e]
  have hf2 : fderiv ℝ (cplx flatR1) z (Complex.I • Cn.e 1) = 0 :=
    fderiv_apply_eq_zero_of_const_line fun t => by simp [cplx, flatR1, Cn.e]
  simp [dz, dzDir, hf1, hf2]

private theorem dzbar1_flatR1_eq_zero : dzbar 1 (cplx flatR1) = 0 := by
  funext z
  have h := conj_dz 1 (cplx flatR1) z
  have hreal : (fun y : Cn 2 => conj (cplx flatR1 y)) = cplx flatR1 := by
    funext y; simp [cplx]
  rw [dz1_flatR1_eq_zero, Pi.zero_apply, map_zero, hreal] at h
  exact h.symm

private theorem iter_dzDir_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) : ∀ k : ℕ, (dzDir v)^[k] (0 : E → ℂ) = 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show dzDir v (0 : E → ℂ) = 0 by
      funext x; simp [dzDir], iter_dzDir_zero v k]

private theorem iter_dzbarDir_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) : ∀ k : ℕ, (dzbarDir v)^[k] (0 : E → ℂ) = 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show dzbarDir v (0 : E → ℂ) = 0 by
      funext x; simp [dzbarDir], iter_dzbarDir_zero v k]

/-- On `flatR1(z) = 2 Re z_1`, `NF(flatR1; 1)` holds (`v = 1`) while `NF(flatR1; 1, 2)` fails
(`v = 2`, witnessed by `(1, ∞)`). -/
theorem flatR1_nf_contrast :
    W2.NF flatR1 (weight12.prefixTuple 1) ∧ ¬ W2.NF flatR1 (weight12.prefixTuple 2) := by
  have hcont : ContDiff ℝ ∞ flatR1 :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff))
  have hdz0 : dz 0 (cplx flatR1) 0 = 1 := by
    have heq : cplx flatR1 = Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar 0) := by
      funext z
      simp [cplx, flatR1, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, Complex.add_conj]
    rw [heq, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, Poly.toFn, Poly.zeval]
  refine ⟨?_, ?_⟩
  · intro m hm Λbar _ _ hgt ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, _, hvan⟩
    have hm0 : m = 0 := Fin.ext (by omega)
    subst hm0
    change weight12 0 < Λbar 0 at hgt
    rw [weight12_zero] at hgt
    have hgt1 : (1 : WithTop ℝ) < Λbar 1 :=
      lt_of_lt_of_le hgt (Λbar.mono (by decide : (0 : Fin 2) ≤ 1))
    have hr0 : Λbar.recip 0 < 1 := by
      have := (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 0)).mpr hgt
      simpa [Weight.recip] using this
    have hr1 : Λbar.recip 1 < 1 := by
      have := (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 1)).mpr hgt1
      simpa [Weight.recip] using this
    have hΨ0 : Ψ 0 = 0 := hbi.inv_zero_eq h0V hΦ0
    have h0V' : (0 : Cn 2) ∈ V' := hbi.zero_mem_target h0V hΦ0
    have hΨ_diff : DifferentiableAt ℂ Ψ 0 :=
      hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
    have hΦ_diff : DifferentiableAt ℂ Φ 0 :=
      hbi.holo_to.differentiableAt (hbi.isOpen_source.mem_nhds h0V)
    have hΨΦ_id : (fderiv ℂ Ψ 0).comp (fderiv ℂ Φ 0) = ContinuousLinearMap.id ℂ (Cn 2) := by
      have hev : Ψ ∘ Φ =ᶠ[nhds 0] id :=
        Filter.eventually_of_mem (hbi.isOpen_source.mem_nhds h0V) fun z hz => hbi.left_inv z hz
      have hΨ_fd : HasFDerivAt Ψ (fderiv ℂ Ψ 0) (Φ 0) := by
        rw [hΦ0]; exact hΨ_diff.hasFDerivAt
      exact (hΨ_fd.comp 0 hΦ_diff.hasFDerivAt).unique
        (((ContinuousLinearMap.id ℂ (Cn 2)).hasFDerivAt (x := 0)).congr_of_eventuallyEq hev)
    have hf_diff : DifferentiableAt ℝ (cplx flatR1) (Ψ 0) :=
      ((Complex.ofRealCLM.contDiff.comp hcont).differentiable (by simp)) (Ψ 0)
    have hv_coord : ∀ j : Fin 2, (fderiv ℂ Ψ 0 (Cn.e j)) 0 = 0 := by
      intro j
      have hd : dAt (cplx flatR1 ∘ Ψ) 0 (Cn.e j) = dz j (cplx flatR1 ∘ Ψ) 0 := by
        simp [dAt_def, Cn.e]
      have hd1 : dz 1 (cplx flatR1) 0 = 0 := congrFun dz1_flatR1_eq_zero 0
      have hlhs : dAt (cplx flatR1 ∘ Ψ) 0 (Cn.e j) = (fderiv ℂ Ψ 0 (Cn.e j)) 0 := by
        rw [dAt_comp_holomorphic hf_diff hΨ_diff (Cn.e j), hΨ0]
        simp [dAt_def, Fin.sum_univ_two, hdz0, hd1]
      rw [← hlhs, hd]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [← wirt_unit_z0_cn2]
        exact hvan ![1, 0] ![0, 0] (by simpa [wt, Fin.sum_univ_two] using hr0)
      · rw [← wirt_unit_z1_cn2]
        exact hvan ![0, 1] ![0, 0] (by simpa [wt, Fin.sum_univ_two] using hr1)
    have hall : ∀ u : Cn 2, (fderiv ℂ Ψ 0 u) 0 = 0 := by
      intro u
      conv_lhs => rw [Cn.eq_sum_smul_e u]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
      simp [hv_coord 0, hv_coord 1]
    have hid_e0 : fderiv ℂ Ψ 0 (fderiv ℂ Φ 0 (Cn.e 0)) = Cn.e 0 :=
      congrArg (fun L : Cn 2 →L[ℂ] Cn 2 => L (Cn.e 0)) hΨΦ_id
    have h01 := hall (fderiv ℂ Φ 0 (Cn.e 0))
    rw [hid_e0] at h01
    simp [Cn.e] at h01
  · intro hNF
    have hdist_top : weight1Top ∈ Distinguished flatR1 0 := by
      refine ⟨Set.univ, Set.univ, id, id, IsBiholomorphismOn.refl isOpen_univ,
        Set.mem_univ 0, rfl, SmoothNear.of_contDiff (Complex.ofRealCLM.contDiff.comp hcont) 0, ?_⟩
      intro α β hwt
      have hwt_eq : wt weight1Top.recip α β = (α 0 : ℝ) + (β 0 : ℝ) := by
        simp [wt, Fin.sum_univ_two, Weight.recip, weight1Top]
      rw [hwt_eq] at hwt
      have ha0 : α 0 = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        have : (0 : ℝ) ≤ (β 0 : ℝ) := Nat.cast_nonneg _
        linarith
      have hb0 : β 0 = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (β 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        have : (0 : ℝ) ≤ (α 0 : ℝ) := Nat.cast_nonneg _
        linarith
      have hfr : List.finRange 2 = [0, 1] := by decide
      change wirtDir (fun j => Cn.e j) α β (cplx flatR1) 0 = 0
      unfold wirtDir
      rw [hfr]
      simp only [_root_.List.foldr_cons, _root_.List.foldr_nil, ha0, hb0, Function.iterate_zero,
        id_eq]
      cases hb1 : β 1 with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        cases ha1 : α 1 with
        | zero => simp [cplx, flatR1]
        | succ k =>
          rw [Function.iterate_succ_apply, show dzDir (Cn.e 1) (cplx flatR1) = 0 from dz1_flatR1_eq_zero,
            iter_dzDir_zero (Cn.e 1) k]
          rfl
      | succ k =>
        rw [Function.iterate_succ_apply,
          show dzbarDir (Cn.e 1) (cplx flatR1) = 0 from dzbar1_flatR1_eq_zero,
          iter_dzbarDir_zero (Cn.e 1) k, iter_dzDir_zero (Cn.e 1) (α 1)]
        rfl
    refine hNF 1 (by decide) weight1Top (fun j hjm => ?_) (fun j hj => ?_) ?_ hdist_top
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      simp [Weight.prefixTuple, weight1Top]
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      rfl
    · rw [Weight.prefixTuple_get_of_lt (v := 2) weight12 1 (by decide), weight12_one]
      exact WithTop.coe_lt_top 2

/-! ## 2. `ℂ³` Siegel cylinder (`n = 3, p = 1, v = 2`): `NF`, `Thm61Hyp`, `Thm64Hyp`, and `levels` -/

/-- Standard finite weight `weight123 = (1, 2, 3) ∈ Γ_{3, 3}`. -/
noncomputable def weight123 : Weight 3 where
  val := ![1, ((2 : ℝ) : WithTop ℝ), ((3 : ℝ) : WithTop ℝ)]
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    right
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · let a0 : Fin 3 → ℕ := ![1, 0, 0]
      refine ⟨a0, by simp [a0], ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp [a0]
    · let a1 : Fin 3 → ℕ := ![0, 2, 0]
      refine ⟨a1, by simp [a1], ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      simp [a1]
    · let a2 : Fin 3 → ℕ := ![0, 0, 3]
      refine ⟨a2, by simp [a2], ?_⟩
      have hIic : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hIic, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [a2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_zero, zero_mul, Nat.cast_ofNat, wtRecip_coe]
      norm_num

theorem weight123_isFinite : weight123.IsFinite := by
  intro i
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [weight123]

theorem weight123_isStandard : IsStandardWeight 1 weight123 := by
  refine ⟨weight123_isFinite, ⟨fun _ => rfl, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
  · have hj : j = 1 := Fin.ext (by omega)
    subst hj; rfl
  · have hj2 : j = 2 := Fin.ext (by have := j.isLt; omega)
    subst hj2; exact le_rfl

/-- Weight `(1, 2, ∞) ∈ Γ_3`. -/
noncomputable def weight12Top : Weight 3 where
  val := ![1, ((2 : ℝ) : WithTop ℝ), ⊤]
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact le_top
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact le_top
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact le_top
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · right
      let a0 : Fin 3 → ℕ := ![1, 0, 0]
      refine ⟨a0, by simp [a0], ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]; simp [a0]
    · right
      let a1 : Fin 3 → ℕ := ![0, 2, 0]
      refine ⟨a1, by simp [a1], ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]; simp [a1]
    · left; rfl

/-- Projection `ℂ³ →L[ℂ] ℂ²` onto `(z_1, z_2)`. -/
noncomputable def proj32CLM : Cn 3 →L[ℂ] Cn 2 :=
  matrixToCLM !![1, 0, 0; 0, 1, 0]

@[simp] private theorem proj32CLM_apply (z : Cn 3) :
    proj32CLM z = Cn.mk ![z 0, z 1] := by
  apply Cn.ext
  intro k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [proj32CLM, matrixToCLM, dotProduct, Fin.sum_univ_three]

/-- Siegel cylinder `r₁(z_1, z_2, z_3) = 2 Re z_1 + |z_2|²` on `ℂ³` (Levi rank `p = 1`). -/
noncomputable def siegelCylR1 (z : Cn 3) : ℝ :=
  siegelR1 (proj32CLM z)

private theorem cplx_siegelCylR1_eq_poly :
    cplx siegelCylR1 = Poly.toFn (Poly.z (0 : Fin 3) + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1) := by
  funext z
  change cplx siegelR1 (proj32CLM z) = _
  rw [proj32CLM_apply, cplx_siegelR1]
  simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

private theorem dz_siegelCylR1 (k : Fin 3) (z : Cn 3) :
    dz k (cplx siegelCylR1) z =
      if k = 0 then 1 else if k = 1 then conj (z 1) else 0 := by
  rw [cplx_siegelCylR1_eq_poly, Poly.dz_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [Poly.z, Poly.zbar, Poly.toFn, Poly.zeval]

private theorem dzbar_siegelCylR1 (k : Fin 3) (z : Cn 3) :
    dzbar k (cplx siegelCylR1) z =
      if k = 0 then 1 else if k = 1 then z 1 else 0 := by
  rw [cplx_siegelCylR1_eq_poly, Poly.dzbar_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [Poly.z, Poly.zbar, Poly.toFn, Poly.zeval]

private theorem dz_dzbar_siegelCylR1 (j k : Fin 3) (z : Cn 3) :
    dz j (dzbar k (cplx siegelCylR1)) z = if j = 1 ∧ k = 1 then 1 else 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have hb : dzbar 0 (cplx siegelCylR1) = fun _ => 1 := by funext w; simp [dzbar_siegelCylR1]
    rw [hb]; simp [dz, dzDir]
  · have hb : dzbar 1 (cplx siegelCylR1) = Poly.toFn (Poly.z (1 : Fin 3)) := by
      funext w; simp [dzbar_siegelCylR1, Poly.toFn, Poly.zeval, Poly.z]
    rw [hb, Poly.dz_toFn]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [Poly.z, Poly.toFn, Poly.zeval]
  · have hb : dzbar 2 (cplx siegelCylR1) = 0 := by funext w; simp [dzbar_siegelCylR1]
    rw [hb]; simp [dz, dzDir]

private theorem LeviForm_siegelCylR1 (z ξ η : Cn 3) :
    LeviForm siegelCylR1 z ξ η = ξ 1 * conj (η 1) := by
  rw [LeviForm_def, Fin.sum_univ_three]
  simp [dz_dzbar_siegelCylR1]

private theorem contDiff_siegelCylR1 : ContDiff ℝ ∞ siegelCylR1 :=
  contDiff_siegelR1.comp (proj32CLM.restrictScalars ℝ).contDiff

private theorem isPshOn_siegelCylR1 : IsPshOn Set.univ siegelCylR1 := by
  refine ⟨(contDiff_siegelCylR1.of_le (by decide)).contDiffOn, fun z _ ξ => ?_⟩
  rw [LeviForm_siegelCylR1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

/-- Prefix-length contrast on `ℂ³`: `NF(siegelCylR1; 1, 2)` holds (`v = 2`), whereas
`NF(siegelCylR1; 1, 2, 3)` fails (`v = 3`, since `(1, 2, ∞)` is distinguished at `m = 2`). -/
theorem siegelCyl_nf_contrast :
    W2.NF siegelCylR1 (weight123.prefixTuple 2) ∧
      ¬ W2.NF siegelCylR1 (weight123.prefixTuple 3) := by
  have hw0 : ∀ g : Cn 3 → ℂ, wirt ![1, 0, 0] ![0, 0, 0] g 0 = dz 0 g 0 := by
    intro g; have hfr : List.finRange 3 = [0, 1, 2] := by decide
    change wirtDir (fun j => Cn.e j) ![1, 0, 0] ![0, 0, 0] g 0 = dz 0 g 0
    unfold wirtDir; rw [hfr]; rfl
  have hw1 : ∀ g : Cn 3 → ℂ, wirt ![0, 1, 0] ![0, 0, 0] g 0 = dz 1 g 0 := by
    intro g; have hfr : List.finRange 3 = [0, 1, 2] := by decide
    change wirtDir (fun j => Cn.e j) ![0, 1, 0] ![0, 0, 0] g 0 = dz 1 g 0
    unfold wirtDir; rw [hfr]; rfl
  have hw2 : ∀ g : Cn 3 → ℂ, wirt ![0, 0, 1] ![0, 0, 0] g 0 = dz 2 g 0 := by
    intro g; have hfr : List.finRange 3 = [0, 1, 2] := by decide
    change wirtDir (fun j => Cn.e j) ![0, 0, 1] ![0, 0, 0] g 0 = dz 2 g 0
    unfold wirtDir; rw [hfr]; rfl
  have hw11 : ∀ g : Cn 3 → ℂ, wirt ![0, 1, 0] ![0, 1, 0] g 0 = dz 1 (dzbar 1 g) 0 := by
    intro g; have hfr : List.finRange 3 = [0, 1, 2] := by decide
    change wirtDir (fun j => Cn.e j) ![0, 1, 0] ![0, 1, 0] g 0 = dz 1 (dzbar 1 g) 0
    unfold wirtDir; rw [hfr]; rfl
  have hw22 : ∀ g : Cn 3 → ℂ, wirt ![0, 0, 1] ![0, 0, 1] g 0 = dz 2 (dzbar 2 g) 0 := by
    intro g; have hfr : List.finRange 3 = [0, 1, 2] := by decide
    change wirtDir (fun j => Cn.e j) ![0, 0, 1] ![0, 0, 1] g 0 = dz 2 (dzbar 2 g) 0
    unfold wirtDir; rw [hfr]; rfl
  refine ⟨?_, ?_⟩
  · intro m hm Λbar _ htail hgt ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, _, hvan⟩
    have h0V' : (0 : Cn 3) ∈ V' := hbi.zero_mem_target h0V hΦ0
    have hΨ0 : Ψ 0 = 0 := hbi.inv_zero_eq h0V hΦ0
    have hΨ_diff : DifferentiableAt ℂ Ψ 0 :=
      hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
    have hΦ_diff : DifferentiableAt ℂ Φ 0 :=
      hbi.holo_to.differentiableAt (hbi.isOpen_source.mem_nhds h0V)
    have hΨΦ_id : (fderiv ℂ Ψ 0).comp (fderiv ℂ Φ 0) = ContinuousLinearMap.id ℂ (Cn 3) := by
      have hev : Ψ ∘ Φ =ᶠ[nhds 0] id :=
        Filter.eventually_of_mem (hbi.isOpen_source.mem_nhds h0V) fun z hz => hbi.left_inv z hz
      have hΨ_fd : HasFDerivAt Ψ (fderiv ℂ Ψ 0) (Φ 0) := by
        rw [hΦ0]; exact hΨ_diff.hasFDerivAt
      exact (hΨ_fd.comp 0 hΦ_diff.hasFDerivAt).unique
        (((ContinuousLinearMap.id ℂ (Cn 3)).hasFDerivAt (x := 0)).congr_of_eventuallyEq hev)
    have hs_diff : DifferentiableAt ℝ (cplx siegelCylR1) (Ψ 0) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_siegelCylR1).differentiable (by simp)) (Ψ 0)
    have hs_c2 : ContDiffAt ℝ 2 (cplx siegelCylR1) (Ψ 0) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_siegelCylR1).of_le (by decide)).contDiffAt
    have hdAt_coord : ∀ j : Fin 3,
        dz j (cplx siegelCylR1 ∘ Ψ) 0 = (fderiv ℂ Ψ 0 (Cn.e j)) 0 := by
      intro j
      have hd : dAt (cplx siegelCylR1 ∘ Ψ) 0 (Cn.e j) = dz j (cplx siegelCylR1 ∘ Ψ) 0 := by
        simp [dAt_def, Cn.e]
      rw [← hd, dAt_comp_holomorphic hs_diff hΨ_diff (Cn.e j), hΨ0]
      simp [dAt_def, dz_siegelCylR1]
    rcases (by omega : m.val = 0 ∨ m.val = 1) with hm0 | hm1
    · have hm_eq : m = 0 := Fin.ext hm0
      subst hm_eq
      change (1 : WithTop ℝ) < Λbar 0 at hgt
      have hgt1 : (1 : WithTop ℝ) < Λbar 1 := lt_of_lt_of_le hgt (Λbar.mono (by decide))
      have hgt2 : (1 : WithTop ℝ) < Λbar 2 := lt_of_lt_of_le hgt (Λbar.mono (by decide))
      have hr0 : Λbar.recip 0 < 1 := by
        simpa [Weight.recip] using
          (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 0)).mpr hgt
      have hr1 : Λbar.recip 1 < 1 := by
        simpa [Weight.recip] using
          (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 1)).mpr hgt1
      have hr2 : Λbar.recip 2 < 1 := by
        simpa [Weight.recip] using
          (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λbar.one_le 2)).mpr hgt2
      have hv0 : (fderiv ℂ Ψ 0 (Cn.e 0)) 0 = 0 := by
        rw [← hdAt_coord 0, ← hw0]
        exact hvan ![1, 0, 0] ![0, 0, 0] (by simpa [wt, Fin.sum_univ_three] using hr0)
      have hv1 : (fderiv ℂ Ψ 0 (Cn.e 1)) 0 = 0 := by
        rw [← hdAt_coord 1, ← hw1]
        exact hvan ![0, 1, 0] ![0, 0, 0] (by simpa [wt, Fin.sum_univ_three] using hr1)
      have hv2 : (fderiv ℂ Ψ 0 (Cn.e 2)) 0 = 0 := by
        rw [← hdAt_coord 2, ← hw2]
        exact hvan ![0, 0, 1] ![0, 0, 0] (by simpa [wt, Fin.sum_univ_three] using hr2)
      have hall : ∀ u : Cn 3, (fderiv ℂ Ψ 0 u) 0 = 0 := by
        intro u
        conv_lhs => rw [Cn.eq_sum_smul_e u]
        rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul]
        simp [hv0, hv1, hv2]
      have hid_e0 : fderiv ℂ Ψ 0 (fderiv ℂ Φ 0 (Cn.e 0)) = Cn.e 0 :=
        congrArg (fun L : Cn 3 →L[ℂ] Cn 3 => L (Cn.e 0)) hΨΦ_id
      have h01 := hall (fderiv ℂ Φ 0 (Cn.e 0))
      rw [hid_e0] at h01
      simp [Cn.e] at h01
    · have hm_eq : m = 1 := Fin.ext hm1
      subst hm_eq
      change ((2 : ℝ) : WithTop ℝ) < Λbar 1 at hgt
      have hgt2 : ((2 : ℝ) : WithTop ℝ) < Λbar 2 := by
        rw [htail 2 (by decide)]; exact hgt
      have h12 : (1 : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr (by norm_num)
      have hr1 : Λbar.recip 1 < (2 : ℝ)⁻¹ := by
        simpa [Weight.recip] using (wtRecip_lt_wtRecip_iff h12 (Λbar.one_le 1)).mpr hgt
      have hr2 : Λbar.recip 2 < (2 : ℝ)⁻¹ := by
        simpa [Weight.recip] using (wtRecip_lt_wtRecip_iff h12 (Λbar.one_le 2)).mpr hgt2
      have hv1_0 : (fderiv ℂ Ψ 0 (Cn.e 1)) 0 = 0 := by
        rw [← hdAt_coord 1, ← hw1]
        refine hvan ![0, 1, 0] ![0, 0, 0] ?_
        have : wt Λbar.recip ![0, 1, 0] ![0, 0, 0] = Λbar.recip 1 := by
          simp [wt, Fin.sum_univ_three]
        linarith
      have hv2_0 : (fderiv ℂ Ψ 0 (Cn.e 2)) 0 = 0 := by
        rw [← hdAt_coord 2, ← hw2]
        refine hvan ![0, 0, 1] ![0, 0, 0] ?_
        have : wt Λbar.recip ![0, 0, 1] ![0, 0, 0] = Λbar.recip 2 := by
          simp [wt, Fin.sum_univ_three]
        linarith
      have hv1_1 : (fderiv ℂ Ψ 0 (Cn.e 1)) 1 = 0 := by
        have hdd : dz 1 (dzbar 1 (cplx siegelCylR1 ∘ Ψ)) 0 = 0 := by
          rw [← hw11]
          refine hvan ![0, 1, 0] ![0, 1, 0] ?_
          have : wt Λbar.recip ![0, 1, 0] ![0, 1, 0] = 2 * Λbar.recip 1 := by
            unfold wt; rw [Fin.sum_univ_three]; dsimp; push_cast; ring
          linarith
        have hlev : leviAt (cplx siegelCylR1 ∘ Ψ) 0 (Cn.e 1) (Cn.e 1) =
            dz 1 (dzbar 1 (cplx siegelCylR1 ∘ Ψ)) 0 := by
          simp [leviAt_def, Cn.e]
        have hcomp := leviAt_comp_holomorphic hbi.isOpen_target hbi.holo_inv h0V' hs_c2
          (Cn.e 1) (Cn.e 1)
        rw [hlev, hdd, hΨ0] at hcomp
        change 0 = LeviForm siegelCylR1 0 (fderiv ℂ Ψ 0 (Cn.e 1)) (fderiv ℂ Ψ 0 (Cn.e 1)) at hcomp
        have hmul : (fderiv ℂ Ψ 0 (Cn.e 1)) 1 * conj ((fderiv ℂ Ψ 0 (Cn.e 1)) 1) = 0 := by
          rw [← LeviForm_siegelCylR1]; exact hcomp.symm
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · have hc := congrArg (starRingEnd ℂ) h
          simp only [Complex.conj_conj, map_zero] at hc
          exact hc
      have hv2_1 : (fderiv ℂ Ψ 0 (Cn.e 2)) 1 = 0 := by
        have hdd : dz 2 (dzbar 2 (cplx siegelCylR1 ∘ Ψ)) 0 = 0 := by
          rw [← hw22]
          refine hvan ![0, 0, 1] ![0, 0, 1] ?_
          have : wt Λbar.recip ![0, 0, 1] ![0, 0, 1] = 2 * Λbar.recip 2 := by
            unfold wt; rw [Fin.sum_univ_three]; dsimp; push_cast; ring
          linarith
        have hlev : leviAt (cplx siegelCylR1 ∘ Ψ) 0 (Cn.e 2) (Cn.e 2) =
            dz 2 (dzbar 2 (cplx siegelCylR1 ∘ Ψ)) 0 := by
          simp [leviAt_def, Cn.e]
        have hcomp := leviAt_comp_holomorphic hbi.isOpen_target hbi.holo_inv h0V' hs_c2
          (Cn.e 2) (Cn.e 2)
        rw [hlev, hdd, hΨ0] at hcomp
        change 0 = LeviForm siegelCylR1 0 (fderiv ℂ Ψ 0 (Cn.e 2)) (fderiv ℂ Ψ 0 (Cn.e 2)) at hcomp
        have hmul : (fderiv ℂ Ψ 0 (Cn.e 2)) 1 * conj ((fderiv ℂ Ψ 0 (Cn.e 2)) 1) = 0 := by
          rw [← LeviForm_siegelCylR1]; exact hcomp.symm
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · have hc := congrArg (starRingEnd ℂ) h
          simp only [Complex.conj_conj, map_zero] at hc
          exact hc
      have hΦΨ_id : (fderiv ℂ Φ 0).comp (fderiv ℂ Ψ 0) = ContinuousLinearMap.id ℂ (Cn 3) := by
        have hev : Φ ∘ Ψ =ᶠ[nhds 0] id :=
          Filter.eventually_of_mem (hbi.isOpen_target.mem_nhds h0V') fun w hw => hbi.right_inv w hw
        have hΦ_fd : HasFDerivAt Φ (fderiv ℂ Φ 0) (Ψ 0) := by
          rw [hΨ0]; exact hΦ_diff.hasFDerivAt
        exact (hΦ_fd.comp 0 hΨ_diff.hasFDerivAt).unique
          (((ContinuousLinearMap.id ℂ (Cn 3)).hasFDerivAt (x := 0)).congr_of_eventuallyEq hev)
      by_cases hc2 : (fderiv ℂ Ψ 0 (Cn.e 2)) 2 = 0
      · have hv2_zero : fderiv ℂ Ψ 0 (Cn.e 2) = 0 := by
          apply Cn.ext; intro k
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
            simp [hv2_0, hv2_1, hc2]
        have hid := congrArg (fun L : Cn 3 →L[ℂ] Cn 3 => L (Cn.e 2)) hΦΨ_id
        dsimp at hid
        rw [hv2_zero, map_zero] at hid
        have := congrArg (fun u : Cn 3 => u 2) hid
        simp [Cn.e] at this
      · let u : Cn 3 :=
          (fderiv ℂ Ψ 0 (Cn.e 2) 2) • (Cn.e 1 : Cn 3) -
            (fderiv ℂ Ψ 0 (Cn.e 1) 2) • (Cn.e 2 : Cn 3)
        have hu_ker : fderiv ℂ Ψ 0 u = 0 := by
          dsimp [u]
          rw [map_sub, map_smul, map_smul]
          apply Cn.ext; intro k
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · simp [hv1_0, hv2_0]
          · simp [hv1_1, hv2_1]
          · simp; ring
        have hid := congrArg (fun L : Cn 3 →L[ℂ] Cn 3 => L u) hΦΨ_id
        dsimp at hid
        rw [hu_ker, map_zero] at hid
        have hu1 := congrArg (fun x : Cn 3 => x 1) hid.symm
        simp [u, Cn.e] at hu1
        exact hc2 hu1
  · intro hNF
    have hdzb2_0 : dzbarDir (Cn.e 2) (cplx siegelCylR1) = 0 := by
      funext z; change dzbar 2 (cplx siegelCylR1) z = 0; simp [dzbar_siegelCylR1]
    have hstep_dir : ∀ (f2 : Cn 2 → ℂ) (a : Fin 2) (a3 : Fin 3), a3.val = a.val →
        dzDir (Cn.e a3) (f2 ∘ proj32CLM) = (dzDir (Cn.e a) f2) ∘ proj32CLM := by
      intro f2 a a3 ha3
      funext z
      by_cases hdf : DifferentiableAt ℝ f2 (proj32CLM z)
      · rw [dzDir_comp_holomorphic hdf proj32CLM.differentiableAt]
        have he : proj32CLM (Cn.e a3) = Cn.e a := by
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · have ha30 : a3 = 0 := Fin.ext ha3; subst ha30
            apply Cn.ext; intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Cn.e]
          · have ha31 : a3 = 1 := Fin.ext ha3; subst ha31
            apply Cn.ext; intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Cn.e]
        simp [proj32CLM.fderiv, he]
      · have hnd : ¬ DifferentiableAt ℝ (f2 ∘ proj32CLM) z := by
          intro hc
          let p0 : Cn 2 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ
          let p1 : Cn 2 →L[ℝ] ℂ := (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ
          let liftFn : Cn 2 → Cn 3 := fun w =>
            (p0 w - z 0) • (Cn.e 0 : Cn 3) + (p1 w - z 1) • (Cn.e 1 : Cn 3) + z
          have hsec : ∀ w : Cn 2, proj32CLM (liftFn w) = w := by
            intro w; apply Cn.ext; intro i
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [liftFn, p0, p1, Cn.e]
          have hzc : liftFn (proj32CLM z) = z := by
            apply Cn.ext; intro i
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
              simp [liftFn, p0, p1, Cn.e]
          have hlift_diff : DifferentiableAt ℝ liftFn (proj32CLM z) :=
            (((p0.differentiableAt.sub (differentiableAt_const _)).smul
              (differentiableAt_const _)).add
              ((p1.differentiableAt.sub (differentiableAt_const _)).smul
                (differentiableAt_const _))).add (differentiableAt_const z)
          have hcomp : ((f2 ∘ proj32CLM) ∘ liftFn) = f2 := by
            funext w; exact congrArg f2 (hsec w)
          have hdf' : DifferentiableAt ℝ ((f2 ∘ proj32CLM) ∘ liftFn) (proj32CLM z) :=
            DifferentiableAt.comp (proj32CLM z) (by rwa [hzc]) hlift_diff
          rw [hcomp] at hdf'
          exact hdf hdf'
        simp only [Function.comp_apply, dzDir, fderiv_zero_of_not_differentiableAt hdf,
          fderiv_zero_of_not_differentiableAt hnd, zero_apply, mul_zero,
          sub_zero]
    have hrel : ∀ (f2 : Cn 2 → ℂ) (a : Fin 2) (a3 : Fin 3), a3.val = a.val →
        ∀ k : ℕ, (dzDir (Cn.e a3))^[k] (f2 ∘ proj32CLM) = ((dzDir (Cn.e a))^[k] f2) ∘ proj32CLM := by
      intro f2 a a3 ha3 k
      induction k generalizing f2 with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep_dir f2 a a3 ha3, ih]
    have hstep_bar : ∀ (f2 : Cn 2 → ℂ) (a : Fin 2) (a3 : Fin 3), a3.val = a.val →
        dzbarDir (Cn.e a3) (f2 ∘ proj32CLM) = (dzbarDir (Cn.e a) f2) ∘ proj32CLM := by
      intro f2 a a3 ha3
      funext z
      have h1 := conj_dzDir (Cn.e a3) (fun y => conj (f2 (proj32CLM y))) z
      have h2 := conj_dzDir (Cn.e a) (fun w => conj (f2 w)) (proj32CLM z)
      simp only [Complex.conj_conj] at h1 h2
      change dzbarDir (Cn.e a3) (fun y => f2 (proj32CLM y)) z =
        dzbarDir (Cn.e a) (fun w => f2 w) (proj32CLM z)
      rw [← h1, ← h2]
      have hc := congrFun (hstep_dir (fun w => conj (f2 w)) a a3 ha3) z
      exact congrArg (starRingEnd ℂ) hc
    have hrel_bar : ∀ (f2 : Cn 2 → ℂ) (a : Fin 2) (a3 : Fin 3), a3.val = a.val →
        ∀ k : ℕ,
          (dzbarDir (Cn.e a3))^[k] (f2 ∘ proj32CLM) = ((dzbarDir (Cn.e a))^[k] f2) ∘ proj32CLM := by
      intro f2 a a3 ha3 k
      induction k generalizing f2 with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep_bar f2 a a3 ha3, ih]
    have hdz2_proj : ∀ f2 : Cn 2 → ℂ, dzDir (Cn.e (2 : Fin 3)) (f2 ∘ proj32CLM) = 0 := by
      intro f2
      funext z
      have hf1 : fderiv ℝ (f2 ∘ proj32CLM) z (Cn.e 2) = 0 :=
        fderiv_apply_eq_zero_of_const_line fun t => by
          change f2 (proj32CLM (z + t • Cn.e 2)) = f2 (proj32CLM z)
          congr 1; apply Cn.ext; intro i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Cn.e]
      have hf2 : fderiv ℝ (f2 ∘ proj32CLM) z (Complex.I • Cn.e 2) = 0 :=
        fderiv_apply_eq_zero_of_const_line fun t => by
          change f2 (proj32CLM (z + t • (Complex.I • Cn.e 2))) = f2 (proj32CLM z)
          congr 1; apply Cn.ext; intro i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Cn.e]
      simp [dzDir, hf1, hf2]
    have hdist : weight12Top ∈ Distinguished siegelCylR1 0 := by
      refine ⟨Set.univ, Set.univ, id, id, IsBiholomorphismOn.refl isOpen_univ, Set.mem_univ 0, rfl,
        SmoothNear.of_contDiff (Complex.ofRealCLM.contDiff.comp contDiff_siegelCylR1) 0, ?_⟩
      intro α β hwt
      have hfr3 : List.finRange 3 = [0, 1, 2] := by decide
      have hfr2 : List.finRange 2 = [0, 1] := by decide
      have hfn : cplx siegelCylR1 = cplx siegelR1 ∘ proj32CLM := rfl
      by_cases h2 : α 2 = 0 ∧ β 2 = 0
      · rcases h2 with ⟨ha2, hb2⟩
        have hwt2 : wt weight12.recip ![α 0, α 1] ![β 0, β 1] < 1 := by
          have heq : wt weight12Top.recip α β = wt weight12.recip ![α 0, α 1] ![β 0, β 1] := by
            simp [wt, Fin.sum_univ_three, Fin.sum_univ_two, Weight.recip, weight12Top, weight12]
          rwa [← heq]
        change wirtDir (fun j => Cn.e j) α β (cplx siegelCylR1) 0 = 0
        unfold wirtDir
        rw [hfr3, hfn]
        simp only [_root_.List.foldr_cons, _root_.List.foldr_nil, ha2, hb2,
          Function.iterate_zero, id_eq]
        rw [hrel_bar (cplx siegelR1) 1 1 rfl (β 1),
          hrel_bar _ 0 0 rfl (β 0),
          hrel _ 1 1 rfl (α 1),
          hrel _ 0 0 rfl (α 0)]
        have h0_proj : proj32CLM 0 = 0 := map_zero proj32CLM
        have hw2d : wirt ![α 0, α 1] ![β 0, β 1] (cplx siegelR1) 0 = 0 :=
          siegelR1_mem_Aclass_weight12.2 ![α 0, α 1] ![β 0, β 1] hwt2
        change (((dzDir (Cn.e (0 : Fin 2)))^[α 0]
          ((dzDir (Cn.e (1 : Fin 2)))^[α 1]
            ((dzbarDir (Cn.e (0 : Fin 2)))^[β 0]
              ((dzbarDir (Cn.e (1 : Fin 2)))^[β 1] (cplx siegelR1))))) (proj32CLM 0)) = 0
        rw [h0_proj]
        unfold wirt wirtDir at hw2d
        simpa [hfr2] using hw2d
      · change wirtDir (fun j => Cn.e j) α β (cplx siegelCylR1) 0 = 0
        unfold wirtDir
        rw [hfr3]
        simp only [_root_.List.foldr_cons, _root_.List.foldr_nil]
        cases hb2 : β 2 with
        | zero =>
          have ha2_pos : 0 < α 2 := by
            by_contra h0
            exact h2 ⟨Nat.eq_zero_of_not_pos h0, hb2⟩
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha2_pos)
          simp only [Function.iterate_zero, id_eq]
          rw [hfn,
            hrel_bar (cplx siegelR1) 1 1 rfl (β 1),
            hrel_bar _ 0 0 rfl (β 0),
            hk, Function.iterate_succ_apply, hdz2_proj _,
            iter_dzDir_zero (Cn.e 2) k, iter_dzDir_zero (Cn.e 1) (α 1),
            iter_dzDir_zero (Cn.e 0) (α 0)]
          rfl
        | succ k =>
          rw [Function.iterate_succ_apply, hdzb2_0, iter_dzbarDir_zero (Cn.e 2) k,
            iter_dzbarDir_zero (Cn.e 1) (β 1), iter_dzbarDir_zero (Cn.e 0) (β 0),
            iter_dzDir_zero (Cn.e 2) (α 2), iter_dzDir_zero (Cn.e 1) (α 1),
            iter_dzDir_zero (Cn.e 0) (α 0)]
          rfl
    refine hNF 2 (by decide) weight12Top (fun j hjm => ?_) (fun j hj => ?_) ?_ hdist
    · rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
      · have he : j = 0 := Fin.ext hj0; subst he; simp [Weight.prefixTuple, weight12Top, weight123]
      · have he : j = 1 := Fin.ext hj1; subst he; simp [Weight.prefixTuple, weight12Top, weight123]
    · have he : j = 2 := Fin.ext (by have := j.isLt; omega)
      subst he; rfl
    · rw [Weight.prefixTuple_get_of_lt (v := 3) weight123 2 (by decide)]
      exact WithTop.coe_lt_top 3

/-- Special `(1,0)` field `L_2 = −z̄_2 ∂_{z_1} + ∂_{z_2}` on `ℂ³`. -/
noncomputable def siegelCylL2 : VField 3 :=
  VField.ofCoeff ![fun z => -conj (z 1), fun _ => 1, fun _ => 0]

private theorem leviRank_siegelCylR1_zero : leviRank siegelCylR1 0 = 1 := by
  have hht_mem : ∀ ξ : Cn 3, ξ ∈ holTangent siegelCylR1 0 ↔ ξ 0 = 0 := by
    intro ξ
    rw [mem_holTangent, dAt_def, Fin.sum_univ_three]
    simp [dz_siegelCylR1]
  have hln_mem : ∀ ξ : Cn 3, ξ ∈ leviNull siegelCylR1 0 ↔ ξ 0 = 0 ∧ ξ 1 = 0 := by
    intro ξ
    rw [mem_leviNull_iff, hht_mem]
    constructor
    · rintro ⟨h0, hall⟩
      have he1 : (Cn.e 1 : Cn 3) ∈ holTangent siegelCylR1 0 := by rw [hht_mem]; simp [Cn.e]
      have h1 := hall (Cn.e 1) he1
      rw [LeviForm_siegelCylR1] at h1
      simp [Cn.e] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun η _ => ?_⟩
      rw [LeviForm_siegelCylR1, h1, zero_mul]
  have hln_span : leviNull siegelCylR1 0 = Submodule.span ℂ ({Cn.e 2} : Set (Cn 3)) := by
    apply le_antisymm
    · intro ξ hξ
      obtain ⟨h0, h1⟩ := (hln_mem ξ).mp hξ
      have hξ_eq : ξ = ξ 2 • (Cn.e 2 : Cn 3) := by
        apply Cn.ext; intro k
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [h0, h1, Cn.e]
      rw [hξ_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, hln_mem]
      simp [Cn.e]
  have he2_ne : (Cn.e 2 : Cn 3) ≠ 0 := by
    intro h; have := congrArg (fun u : Cn 3 => u 2) h; simp [Cn.e] at this
  have hfn_ln : Module.finrank ℂ (leviNull siegelCylR1 0) = 1 := by
    rw [hln_span, finrank_span_singleton he2_ne]
  let f0 : Cn 3 →ₗ[ℂ] ℂ := (EuclideanSpace.proj (0 : Fin 3) : Cn 3 →L[ℂ] ℂ).toLinearMap
  have hker : LinearMap.ker f0 = holTangent siegelCylR1 0 := by
    ext ξ; simp [f0, hht_mem]
  have hrange : LinearMap.range f0 = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨c • (Cn.e 0 : Cn 3), ?_⟩
    simp [f0, Cn.e]
  have hsum := LinearMap.finrank_range_add_finrank_ker f0
  have hfn_c3 : Module.finrank ℂ (Cn 3) = 3 := by simp [Cn, CConvexGromov.Cn]
  have hfn_top : Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1 :=
    Submodule.topEquiv.finrank_eq.trans (Module.finrank_self ℂ)
  rw [hrange, hfn_top, hker, hfn_c3] at hsum
  have hfn_ht : Module.finrank ℂ (holTangent siegelCylR1 0) = 2 := by omega
  rw [leviRank, hfn_ht, hfn_ln]

/-- Codimension-`1` boundary system `ℬ_2` (`n = 3, p = 1, v = 2`) for `siegelCylR1` on `ℂ³`. -/
noncomputable def siegelCylBS : BoundarySystem 3 Set.univ 0 1 2 where
  r := fun k => if k.val = 0 then siegelCylR1 else 0
  L := fun j => if j.val = 1 then siegelCylL2 else 0
  c := fun _ => 3
  w := fun _ => []
  useIm := fun _ => false
  hn := by decide
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def :=
    { isOpen := isOpen_univ
      smooth := contDiff_siegelCylR1.contDiffOn
      dr_ne := fun z _ => by
        rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
        exact ⟨0, by simp [dz_siegelCylR1]⟩ }
  r1_zero := by simp [siegelCylR1, siegelR1]
  rank_eq := leviRank_siegelCylR1_zero
  rk_smooth := fun _ hk1 hkv => by omega
  Lj_smooth := fun j hj1 hjv => by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simp only [Fin.val_one, ↓reduceIte]
    rw [VField.contDiffOn_iff_coeff]
    intro k
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · change ContDiffOn ℝ ∞ (fun z : Cn 3 => -conj (z 1)) Set.univ
      rw [contDiffOn_univ]
      exact (Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).neg
    · exact contDiffOn_const
    · exact contDiffOn_const
  ck_pos := fun _ hk1 hkv => by omega
  bs1_tang := fun j hj1 hjp z _ => by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simp only [Fin.val_one, ↓reduceIte, VField.apply_def, Fin.sum_univ_three]
    simp [siegelCylL2, dz_siegelCylR1]
  bs1_inv := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, zero_add, CVField.ddbar_ofHol_ofBar]
    change LeviForm siegelCylR1 0 (siegelCylL2 0) (siegelCylL2 0) ≠ 0
    rw [LeviForm_siegelCylR1]
    simp [siegelCylL2]
  bs2_a := fun _ hk1 hkv => by omega
  bs2_b := fun _ hk1 hkv => by omega
  bs2_c := fun _ hk1 hkv => by omega
  bs2_d := fun _ hk1 hkv _ _ => by omega
  bs2_e := fun _ hk1 hkv => by omega

/-- Any `(1,0)` field `X` satisfying `𝒯_3(siegelCylBS)` on an open set `U` vanishes in coordinates
`0` and `1` across `U`, so every `3`-word realization vanishes on `∂(cplx siegelCylR1)` on `U`. -/
private theorem evalListD_siegelCyl_eq_zero_of_satisfiesTOn {U : Set (Cn 3)}
    (hU : IsOpen U) {X : VField 3}
    (hT : siegelCylBS.toBoundaryData.SatisfiesTOn 1 2 (by decide) U X)
    (w : Word 3) (hw : ∀ xb ∈ w, xb.1 = (2 : Fin 3)) :
    ∀ z ∈ U,
      evalListD (cplx siegelCylR1) (Word.realizeWith siegelCylBS.L 2 X w) z = 0 := by
  have hX01 : ∀ z ∈ U, X z 0 = 0 ∧ X z 1 = 0 := by
    intro z hz
    have hdd := hT.2.1 1 le_rfl le_rfl z hz
    rw [CVField.ddbar_ofHol_ofBar] at hdd
    change LeviForm siegelCylR1 z (X z) (siegelCylL2 z) = 0 at hdd
    rw [LeviForm_siegelCylR1] at hdd
    have hX1 : X z 1 = 0 := by simpa [siegelCylL2] using hdd
    have hXr := hT.1 z hz
    change X.apply (cplx siegelCylR1) z = 0 at hXr
    rw [VField.apply_def, Fin.sum_univ_three] at hXr
    simp only [dz_siegelCylR1, ↓reduceIte, Fin.isValue, one_ne_zero,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      hX1, mul_zero, zero_mul, add_zero, mul_one] at hXr
    exact ⟨hXr, hX1⟩
  have hletter : ∀ Y ∈ Word.realizeWith siegelCylBS.L 2 X w,
      ∀ z ∈ U, Y.hol z 0 = 0 ∧ Y.hol z 1 = 0 ∧ Y.bar z 0 = 0 ∧ Y.bar z 1 = 0 := by
    intro Y hY z hz
    rcases _root_.List.mem_map.mp hY with ⟨⟨idx, bar⟩, hmem, rfl⟩
    have hidx : idx = 2 := hw (idx, bar) hmem
    subst hidx
    obtain ⟨h0, h1⟩ := hX01 z hz
    cases bar <;> simp [Function.update, CVField.ofHol, CVField.ofBar, h0, h1]
  suffices hLs : ∀ (Ls : _root_.List (CVField 3)),
      (∀ Y ∈ Ls, ∀ z ∈ U, Y.hol z 0 = 0 ∧ Y.hol z 1 = 0 ∧ Y.bar z 0 = 0 ∧ Y.bar z 1 = 0) →
      ∀ z ∈ U, evalListD (cplx siegelCylR1) Ls z = 0 from
    hLs _ hletter
  intro Ls
  induction Ls with
  | nil => intro _ _ _; rfl
  | cons L rest ih =>
    intro hall
    match rest with
    | [] => intro _ _; rfl
    | [Y] =>
      intro z hz
      have happ_zero : ∀ {f : Cn 3 → ℂ}, Set.EqOn f 0 U → ∀ Z : CVField 3, Z.apply f z = 0 := by
        intro f hf Z
        have hev : f =ᶠ[nhds z] 0 := Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hf hw
        have hfderiv : fderiv ℝ f z = 0 :=
          ((hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hev).fderiv
        simp [CVField.apply_def, dz, dzbar, dzDir, dzbarDir, hfderiv]
      have hY0 : Set.EqOn (Y.hol.coeff 0) 0 U :=
        fun w hw => (hall Y (by simp) w hw).1
      have hL0 : Set.EqOn (L.hol.coeff 0) 0 U :=
        fun w hw => (hall L (by simp) w hw).1
      have hY1 : Set.EqOn (Y.hol.coeff 1) 0 U :=
        fun w hw => (hall Y (by simp) w hw).2.1
      have hL1 : Set.EqOn (L.hol.coeff 1) 0 U :=
        fun w hw => (hall L (by simp) w hw).2.1
      have hbr0 : (L.bracket Y).hol z 0 = 0 := by
        change L.apply (Y.hol.coeff 0) z - Y.apply (L.hol.coeff 0) z = 0
        rw [happ_zero hY0 L, happ_zero hL0 Y, sub_self]
      have hbr1 : (L.bracket Y).hol z 1 = 0 := by
        change L.apply (Y.hol.coeff 1) z - Y.apply (L.hol.coeff 1) z = 0
        rw [happ_zero hY1 L, happ_zero hL1 Y, sub_self]
      rw [evalListD_pair]
      simp [CVField.d, dAt_def, Fin.sum_univ_three, dz_siegelCylR1, hbr0, hbr1]
    | Y₁ :: Y₂ :: tail =>
      intro z hz
      rw [evalListD_cons_of_two_le _ L (by simp)]
      have hrest : Set.EqOn (evalListD (cplx siegelCylR1) (Y₁ :: Y₂ :: tail)) 0 U :=
        fun w hw => ih (fun Y hY => hall Y (by simp [hY])) w hw
      have hev : evalListD (cplx siegelCylR1) (Y₁ :: Y₂ :: tail) =ᶠ[nhds z] 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hrest hw
      have hfderiv : fderiv ℝ (evalListD (cplx siegelCylR1) (Y₁ :: Y₂ :: tail)) z = 0 :=
        ((hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hev).fderiv
      simp [CVField.apply_def, dz, dzbar, dzDir, dzbarDir, hfderiv]

private theorem siegelCylBS_mem_HomogeneousSystem :
    siegelCylBS ∈ HomogeneousSystem 1 2 weight123 := by
  have hr1_hom : cplx (siegelCylBS.r 0) ∈ HclassFn weight123.recip (weight123.recip 0) := by
    refine ⟨Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1, ?_, cplx_siegelCylR1_eq_poly⟩
    have hz0 : (Poly.z (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight123.recip 1 := by
      simpa [Hclass, Poly.IsHomog, Poly.z, weight123, Weight.recip] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight123.recip weight123.recip)
          (Sum.inl (0 : Fin 3)))
    have hzb0 : (Poly.zbar (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight123.recip 1 := by
      simpa [Hclass, Poly.IsHomog, Poly.zbar, weight123, Weight.recip] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight123.recip weight123.recip)
          (Sum.inr (0 : Fin 3)))
    have hz1 : (Poly.z (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight123.recip (2 : ℝ)⁻¹ := by
      simpa [Hclass, Poly.IsHomog, Poly.z, weight123, Weight.recip] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight123.recip weight123.recip)
          (Sum.inl (1 : Fin 3)))
    have hzb1 : (Poly.zbar (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight123.recip (2 : ℝ)⁻¹ := by
      simpa [Hclass, Poly.IsHomog, Poly.zbar, weight123, Weight.recip] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight123.recip weight123.recip)
          (Sum.inr (1 : Fin 3)))
    have hprod : Poly.z (1 : Fin 3) * Poly.zbar 1 ∈ Hclass weight123.recip 1 := by
      have := Hclass.mul hz1 hzb1; norm_num at this; exact this
    have hr0 : weight123.recip 0 = 1 := by simp [Weight.recip, weight123]
    rw [hr0]
    exact Hclass.add (Hclass.add hz0 hzb0) hprod
  refine ⟨⟨weight123_isStandard.hasBaseWeights, HclassFn_subset_Aclass _ _ hr1_hom,
    fun _ hk1 hkv => by omega⟩, (isHomogRelativeTo_univ_iff weight123 siegelCylBS).mpr ?_⟩
  refine ⟨hr1_hom, fun _ hk1 hkv => by omega, fun i hi1 hiv j => ?_⟩
  have hi : i = 1 := Fin.ext (by omega)
  subst hi
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · refine ⟨(-1 : ℂ) • Poly.zbar 1, ?_, ?_⟩
    · have hdiff : weight123.recip 0 - weight123.recip 1 = (2 : ℝ)⁻¹ := by
        simp [Weight.recip, weight123]; norm_num
      rw [hdiff]
      refine Hclass.smul (-1 : ℂ) ?_
      simpa [Hclass, Poly.IsHomog, Poly.zbar, weight123, Weight.recip] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight123.recip weight123.recip)
          (Sum.inr (1 : Fin 3)))
    · funext z
      simp [siegelCylBS, siegelCylL2, Poly.toFn, Poly.zeval, Poly.zbar]
  · refine ⟨Poly.zmono (0 : Fin 3 → ℕ) 0, ?_, ?_⟩
    · rw [sub_self, mem_Hclass_iff]
      intro α β hne
      rw [Poly.zcoeff_zmono] at hne
      by_cases h0 : (0 : Fin 3 → ℕ) = α ∧ (0 : Fin 3 → ℕ) = β
      · obtain ⟨rfl, rfl⟩ := h0
        exact wt_zero weight123.recip
      · simp [h0] at hne
    · funext z
      simp [siegelCylBS, siegelCylL2, Poly.toFn, Poly.zeval_mono]
  · refine ⟨0, zero_mem_Hclass _ _,
      by funext z; simp [siegelCylBS, siegelCylL2, Poly.toFn, Poly.zeval]⟩

private theorem commutatorMultitypeV_siegelCylBS :
    commutatorMultitypeV siegelCylBS = weight123.prefixTuple 2 := by
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [commutatorMultitypeV, commutatorEntry, Weight.prefixTuple, weight123]

private theorem commutatorNextEntry_siegelCylBS :
    commutatorNextEntry siegelCylBS = ⊤ := by
  unfold commutatorNextEntry BoundaryData.cStar BoundaryData.cStarENNReal
  split_ifs
  · rw [show sInf _ = (⊤ : ℝ≥0∞) from ?_, ennrealToWithTopReal_top]
    rw [sInf_eq_top]
    rintro t ⟨w, g, _, hadm, hsec, hne, _⟩
    have hw : ∀ xb ∈ w, xb.1 = (2 : Fin 3) := fun xb hxb =>
      Fin.ext (by have := hadm.1.2 xb hxb; omega)
    exact False.elim
      (hne (evalListD_siegelCyl_eq_zero_of_satisfiesTOn g.isOpen_nhd hsec w hw 0 g.mem_nhd))
  · rfl
  · rfl

/-- Non-vacuous inhabitant of `W2.Thm61Hyp` and `W2.Thm61Concl` on `ℂ³` (`p = 1, v = 2 < 3`). -/
theorem siegelCyl_thm61_nonvacuous :
    W2.Thm61Hyp weight123 siegelCylBS ∧ W2.Thm61Concl siegelCylBS := by
  refine ⟨?_, ?_⟩
  · refine
      { hvn_lt := by decide
        std := weight123_isStandard
        inGammaNV := fun i j hi hj => by
          have hi2 : i = 2 := Fin.ext (by have := i.isLt; omega)
          have hj2 : j = 2 := Fin.ext (by have := j.isLt; omega)
          subst hi2; subst hj2; rfl
        homog := siegelCylBS_mem_HomogeneousSystem
        norm := by
          refine ⟨{
            hpv := le_rfl
            hvn := by decide
            f := fun _ => 0
            noPure := fun _ _ => W2.withoutPureTerms_zero
            dep_base := fun _ _ => W2.dependsOnZ_zero _
            dep_rk := fun k hk1 hkv => by omega
            eq_rk := fun k hk1 hkv => by omega
            eq_r1 := fun z => ?_ }⟩
          change cplx siegelCylR1 z = _
          simp [cplx, siegelCylR1, siegelR1, Poly.toFn, Poly.zeval]
        psh := isPshOn_siegelCylR1
        ctype_eq := commutatorMultitypeV_siegelCylBS
        lists_vanish := fun w X _ hadm _ hT => by
          have hw : ∀ xb ∈ w, xb.1 = (2 : Fin 3) := by
            intro xb hxb
            have hr := hadm.1.2 xb hxb
            exact Fin.ext (by omega)
          exact evalListD_siegelCyl_eq_zero_of_satisfiesTOn isOpen_univ hT w hw 0 (Set.mem_univ 0) }
  · refine ⟨fun z => ?_, fun k hk1 hkv => by omega⟩
    change siegelCylR1 z = siegelCylR1 (W2.zHead 2 z)
    unfold siegelCylR1
    congr 1
    apply Cn.ext
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [W2.zHead]

/-- Constant `1`-parameter Siegel cylinder family on `ℂ³ × ℂ¹` (`n = 3, N = 1, p = 1, v = 2`). -/
noncomputable def siegelCylFamily : ParamFamily 3 1 1 2 :=
  ParamFamily.constOfBoundarySystem 1 siegelCylBS

/-- Non-vacuous inhabitant of `W2.Thm64Hyp` and `W2.Thm64Concl` on `ℂ³ × ℂ¹`
(`p = 1, v = 2 < 3, ε = 4, lam = 3`). -/
theorem siegelCyl_thm64_nonvacuous :
    W2.Thm64Hyp weight123 4 3 weight123 siegelCylFamily ∧
      W2.Thm64Concl weight123 siegelCylFamily := by
  refine ⟨?_, ?_⟩
  · refine
      { hvn_lt := by decide
        std := weight123_isStandard
        eps_pos := by norm_num
        homog := ?_
        lam_ge := by simp [Weight.toRealTuple, Weight.recip, weight123]; norm_num
        tail_eq := ⟨fun _ _ => rfl, fun i hi => by
          have hi2 : i = 2 := Fin.ext (by have := i.isLt; omega)
          subst hi2; rfl⟩
        slice_ctype := fun θ => by
          rw [siegelCylFamily, ParamFamily.slice_constOfBoundarySystem]
          exact ⟨commutatorMultitypeV_siegelCylBS,
            by rw [commutatorNextEntry_siegelCylBS]; exact le_top⟩
        norm := ?_
        psh := ?_ }
    · refine ⟨?_, fun k hk1 hkv => by omega, fun k hk1 hkv j => ?_⟩
      · refine ⟨Poly.zParam 0 + Poly.zbarParam 0 + Poly.zParam 1 * Poly.zbarParam 1, ?_, ?_⟩
        · have hz0 : (Poly.zParam 0 : Poly (Fin 3 ⊕ Fin 1)) ∈
              HclassParam (N := 1) weight123.recip 4 1 := by
            simpa [HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt, weight123,
              Weight.recip] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim (paramWt weight123.recip 4) (paramWt weight123.recip 4))
                (Sum.inl (Sum.inl (0 : Fin 3))))
          have hzb0 : (Poly.zbarParam 0 : Poly (Fin 3 ⊕ Fin 1)) ∈
              HclassParam (N := 1) weight123.recip 4 1 := by
            simpa [HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar, paramWt, weight123,
              Weight.recip] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim (paramWt weight123.recip 4) (paramWt weight123.recip 4))
                (Sum.inr (Sum.inl (0 : Fin 3))))
          have hz1 : (Poly.zParam 1 : Poly (Fin 3 ⊕ Fin 1)) ∈
              HclassParam (N := 1) weight123.recip 4 (2 : ℝ)⁻¹ := by
            simpa [HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt, weight123,
              Weight.recip] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim (paramWt weight123.recip 4) (paramWt weight123.recip 4))
                (Sum.inl (Sum.inl (1 : Fin 3))))
          have hzb1 : (Poly.zbarParam 1 : Poly (Fin 3 ⊕ Fin 1)) ∈
              HclassParam (N := 1) weight123.recip 4 (2 : ℝ)⁻¹ := by
            simpa [HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar, paramWt, weight123,
              Weight.recip] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim (paramWt weight123.recip 4) (paramWt weight123.recip 4))
                (Sum.inr (Sum.inl (1 : Fin 3))))
          have hprod : Poly.zParam (N := 1) (1 : Fin 3) * Poly.zbarParam 1 ∈
              HclassParam (N := 1) weight123.recip 4 1 := by
            have := HclassParam.mul hz1 hzb1; norm_num at this; exact this
          have hr0 : weight123.recip ⟨0, siegelCylFamily.hn⟩ = 1 := by
            simp [Weight.recip, weight123]
          rw [hr0]
          exact HclassParam.add (HclassParam.add hz0 hzb0) hprod
        · funext ⟨z, _⟩
          change cplx siegelCylR1 z = _
          rw [cplx_siegelCylR1_eq_poly]
          simp [Poly.toFn, Poly.toFnParam, Poly.zeval, Poly.zParam, Poly.zbarParam,
            Poly.z, Poly.zbar]
      · have hk : k = 1 := Fin.ext (by omega)
        subst hk
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · refine ⟨(-1 : ℂ) • Poly.zbarParam 1, ?_, ?_⟩
          · have hdiff : weight123.recip 0 - weight123.recip 1 = (2 : ℝ)⁻¹ := by
              simp [Weight.recip, weight123]; norm_num
            rw [hdiff]
            refine HclassParam.smul (-1 : ℂ) ?_
            simpa [HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar, paramWt, weight123,
              Weight.recip] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim (paramWt weight123.recip 4) (paramWt weight123.recip 4))
                (Sum.inr (Sum.inl (1 : Fin 3))))
          · funext ⟨z, _⟩
            simp [siegelCylFamily, ParamFamily.constOfBoundarySystem,
              ParamData.constOfBoundaryData, siegelCylBS, siegelCylL2, Poly.toFnParam, Poly.zeval,
              Poly.zbarParam, Poly.zbar]
        · refine ⟨Poly.zmonoParam 0 0 0 0, ?_, ?_⟩
          · rw [sub_self]
            simpa [HclassParam] using
              Poly.isHomog_zmonoParam weight123.recip 4
                (0 : Fin 3 → ℕ) 0 (0 : Fin 1 → ℕ) 0
          · funext ⟨z, _⟩
            simp [siegelCylFamily, ParamFamily.constOfBoundarySystem,
              ParamData.constOfBoundaryData, siegelCylBS, siegelCylL2, Poly.toFnParam_zmonoParam]
        · refine ⟨0, zero_mem_HclassParam weight123.recip 4 _, ?_⟩
          funext ⟨z, _⟩
          simp [siegelCylFamily, ParamFamily.constOfBoundarySystem,
            ParamData.constOfBoundaryData, siegelCylBS, siegelCylL2, Poly.toFnParam, Poly.zeval]
    · refine ⟨{
        hpv := le_rfl
        hvn := by decide
        f := fun _ => 0
        noPure := fun _ _ => W2.withoutPureTerms_zero
        dep_base := fun _ _ => W2.dependsOnZParam_zero _
        eq_rk := fun k hk1 hkv => by omega
        eq_r1 := fun z θ => ?_ }⟩
      change cplx siegelCylR1 z = _
      simp [cplx, siegelCylR1, siegelR1, Poly.toFnParam, Poly.zeval]
    · let projFst : Cn (3 + 1) → Cn 3 := fun y => (paramEquiv.symm y).1
      have hproj_hol : Differentiable ℂ projFst := by
        let L : Cn (3 + 1) →L[ℂ] Cn 3 :=
          (ContinuousLinearMap.fst ℂ (Cn 3) (Cn 1)).comp paramEquiv.symm.toContinuousLinearMap
        exact L.differentiable
      have hproj_c2 : ContDiff ℝ 2 projFst := by
        rw [← contDiffOn_univ]
        exact ((hproj_hol.differentiableOn).contDiffOn_complex isOpen_univ (by decide)).restrict_scalars ℝ
      have hfn : siegelCylFamily.r ⟨0, siegelCylFamily.hn⟩ ∘ paramEquiv.symm =
          siegelCylR1 ∘ projFst := rfl
      refine ⟨?_, fun y _ ξ => ?_⟩
      · rw [hfn, contDiffOn_univ]
        exact (contDiff_siegelCylR1.of_le (by decide)).comp hproj_c2
      · have hrc2 : ContDiffAt ℝ 2 (cplx siegelCylR1) (projFst y) :=
          (Complex.ofRealCLM.contDiff.comp_contDiffOn isPshOn_siegelCylR1.1).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
        have hlev :
            LeviForm (siegelCylFamily.r ⟨0, siegelCylFamily.hn⟩ ∘ paramEquiv.symm) y ξ ξ =
              leviAt (cplx siegelCylR1) (projFst y) (fderiv ℂ projFst y ξ) (fderiv ℂ projFst y ξ) := by
          unfold LeviForm
          exact leviAt_comp_holomorphic isOpen_univ hproj_hol.differentiableOn (Set.mem_univ y)
            hrc2 ξ ξ
        rw [hlev]
        exact isPshOn_siegelCylR1.2 (projFst y) (Set.mem_univ _) (fderiv ℂ projFst y ξ)
  · intro θ
    rw [siegelCylFamily, ParamFamily.slice_constOfBoundarySystem]
    exact siegelCylBS_mem_HomogeneousSystem.1

/-! ## 3. `W2.levels` base/vacuous constructors and `W2.NF` boundary-case checks -/

theorem levels_and_junk_checks :
    (W2.levels 1 0 ∧ W2.levels 1 1) ∧
    (W2.levels 1 2 ↔ W2.Thm61AtRankLevel 1 2) ∧
    (W2.levels 2 5 ↔ W2.Thm64AtRankLevel 2 4 ∧ W2.Thm61AtRankLevel 2 5) ∧
    W2.NF (fun _ : Cn 2 => (1 : ℝ)) ((⊥ : Weight 2).prefixTuple 2) ∧
    ¬ W2.NF (0 : Cn 2 → ℝ) (weight12.prefixTuple 2) ∧
    W2.NF (0 : Cn 2 → ℝ) (WeightTuple.mk ![]) ∧
    W2.NF (0 : Cn 2 → ℝ) ((⊤ : Weight 2).prefixTuple 2) ∧
    (W2.NF siegelR1 (weight12.prefixTuple 2) ↔
      ∀ Λbar ∈ Distinguished siegelR1 0, Λbar.prefixTuple 2 ≤ weight12.prefixTuple 2) := by
  refine ⟨⟨W2.levels_zero 1, W2.levels_of_le_p le_rfl⟩,
    ⟨fun h => h.thm61_curr, W2.levels.base⟩,
    W2.levels_iff_unconditional,
    W2.nf_of_eval_zero_ne_zero one_ne_zero _,
    W2.not_nf_zero_fn (by decide) (by decide) ?_,
    W2.nf_zero_right _ _,
    W2.nf_top_prefixTuple _,
    W2.nf_iff_forall_distinguished_prefixTuple_le _ _ le_rfl⟩
  simp [Weight.prefixTuple, weight12_zero]

end Catlin.Sanity.W2b
