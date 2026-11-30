import Catlin.C87.W8a.LWData
import Catlin.Cited.MeanValue
import Catlin.Standard.Calculus.Taylor

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87.W8

private theorem midxAbs_add {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private theorem wirt_unitMidx_pair {n : ℕ} (a b : Fin n) (f : Cn n → ℂ) :
    wirt (unitMidx a) (unitMidx b) f = dz a (dzbar b f) := by
  rw [wirt_single_bar_eq, wirt_unitMidx_left]

/-- [c87:aux:W8-taylor] Value, first-derivative, and complex-Hessian Lipschitz and pointwise bounds on the unit polydisc from order-`1..3` Wirtinger bounds. -/
theorem taylorBounds {n : ℕ} {f : Cn n → ℝ} (hf : ContDiffOn ℝ 3 f (unitPolydisc n))
    {C_N : ℝ} (hC_N : 1 ≤ C_N)
    (hwirt : ∀ (α β : Fin n → ℕ),
      1 ≤ midxAbs α + midxAbs β → midxAbs α + midxAbs β ≤ 3 →
      ∀ w ∈ unitPolydisc n, ‖wirt α β (cplx f) w‖ ≤ C_N) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * C_N
    ∀ {w w' : Cn n}, w ∈ unitPolydisc n → w' ∈ unitPolydisc n → ∀ s t : Cn n,
      |f w - f w'| ≤ C_H * ‖w - w'‖ ∧
      ‖dReal f w t‖ ≤ C_H * ‖t‖ ∧
      ‖dReal f w t - dReal f w' t‖ ≤ C_H * ‖w - w'‖ * ‖t‖ ∧
      ‖hessian f w s t‖ ≤ C_H * ‖s‖ * ‖t‖ ∧
      ‖hessian f w s t - hessian f w' s t‖ ≤ C_H * ‖w - w'‖ * ‖s‖ * ‖t‖ := by
  intro C_H w w' hw hw' s t
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ v : Cn 0, v = 0 := fun v => Cn.ext fun j => Fin.elim0 j
    have hCH : C_H = 0 := by
      dsimp [C_H]
      simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
    rw [hzero w, hzero w', hzero s, hzero t, hCH]
    simp
  · have hC_N0 : 0 ≤ C_N := le_trans zero_le_one hC_N
    have hr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hr0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hr1
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hn_mul_sqrt : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hr0]
      norm_num
    have hU : IsOpen (unitPolydisc n) := isOpen_unitPolydisc
    have hconv : Convex ℝ (unitPolydisc n) := convex_unitPolydisc
    have hfc : ContDiffOn ℝ 3 (cplx f) (unitPolydisc n) := hf.cplx
    have hdz1 : ∀ j : Fin n, ∀ u ∈ unitPolydisc n, ‖dz j (cplx f) u‖ ≤ C_N := by
      intro j u hu
      rw [← wirt_unitMidx_left]
      exact hwirt (unitMidx j) 0 (by simp) (by simp) u hu
    have hdz2 : ∀ a : Fin n, ∀ u ∈ unitPolydisc n, ∀ j : Fin n,
        ‖dz j (dz a (cplx f)) u‖ ≤ C_N ∧ ‖dzbar j (dz a (cplx f)) u‖ ≤ C_N := by
      intro a u hu j
      have hda : dz a (cplx f) = wirt (unitMidx a) 0 (cplx f) :=
        (wirt_unitMidx_left a (cplx f)).symm
      have hc1 : ((midxAbs (unitMidx a) + midxAbs (0 : Fin n → ℕ) + 1 : ℕ) : ℕ∞ω) ≤ 3 := by
        simp [midxAbs_unitMidx]; norm_num
      constructor
      · rw [hda, dz_wirt_on j (unitMidx a) 0 hfc hU hc1 hu]
        exact hwirt (unitMidx a + unitMidx j) 0 (by simp [midxAbs_add]) (by simp [midxAbs_add]) u hu
      · rw [hda, dzbar_wirt_on j (unitMidx a) 0 hfc hU hc1 hu]
        exact hwirt (unitMidx a) (0 + unitMidx j) (by simp) (by simp) u hu
    have hdz_diff : ∀ a : Fin n, DifferentiableOn ℝ (dz a (cplx f)) (unitPolydisc n) := by
      intro a
      rw [← wirt_unitMidx_left]
      have hcd : ContDiffOn ℝ (1 : ℕ) (wirt (unitMidx a) 0 (cplx f)) (unitPolydisc n) := by
        refine Catlin.Standard.Calculus.wirt_contDiffOn (r := 1) ?_ hU
        exact hfc.of_le (by simp [midxAbs_unitMidx]; norm_num)
      exact hcd.differentiableOn one_ne_zero
    have hdz_lip : ∀ a : Fin n,
        ‖dz a (cplx f) w - dz a (cplx f) w'‖ ≤ 2 * Real.sqrt n * C_N * ‖w - w'‖ := by
      intro a
      exact Catlin.Cited.meanValue_wirtinger_open hU hconv (hdz_diff a)
        (fun j u hu => (hdz2 a u hu j).1) (fun j u hu => (hdz2 a u hu j).2) hw hw'
    have hdzbar2 : ∀ a b : Fin n, ∀ u ∈ unitPolydisc n,
        ‖dz a (dzbar b (cplx f)) u‖ ≤ C_N := by
      intro a b u hu
      rw [← wirt_unitMidx_pair]
      exact hwirt (unitMidx a) (unitMidx b) (by simp) (by simp) u hu
    have hdzbar3 : ∀ a b : Fin n, ∀ u ∈ unitPolydisc n, ∀ j : Fin n,
        ‖dz j (dz a (dzbar b (cplx f))) u‖ ≤ C_N ∧
        ‖dzbar j (dz a (dzbar b (cplx f))) u‖ ≤ C_N := by
      intro a b u hu j
      have hdab : dz a (dzbar b (cplx f)) = wirt (unitMidx a) (unitMidx b) (cplx f) :=
        (wirt_unitMidx_pair a b (cplx f)).symm
      have hc2 : ((midxAbs (unitMidx a) + midxAbs (unitMidx b) + 1 : ℕ) : ℕ∞ω) ≤ 3 := by
        simp [midxAbs_unitMidx]
      constructor
      · rw [hdab, dz_wirt_on j (unitMidx a) (unitMidx b) hfc hU hc2 hu]
        exact hwirt (unitMidx a + unitMidx j) (unitMidx b)
          (by simp [midxAbs_add]) (by simp [midxAbs_add]) u hu
      · rw [hdab, dzbar_wirt_on j (unitMidx a) (unitMidx b) hfc hU hc2 hu]
        exact hwirt (unitMidx a) (unitMidx b + unitMidx j)
          (by simp [midxAbs_add]) (by simp [midxAbs_add]) u hu
    have hdzbar_diff : ∀ a b : Fin n,
        DifferentiableOn ℝ (dz a (dzbar b (cplx f))) (unitPolydisc n) := by
      intro a b
      rw [← wirt_unitMidx_pair]
      have hcd : ContDiffOn ℝ (1 : ℕ) (wirt (unitMidx a) (unitMidx b) (cplx f)) (unitPolydisc n) := by
        refine Catlin.Standard.Calculus.wirt_contDiffOn (r := 1) ?_ hU
        exact hfc.of_le (by simp [midxAbs_unitMidx])
      exact hcd.differentiableOn one_ne_zero
    have hdzbar_lip : ∀ a b : Fin n,
        ‖dz a (dzbar b (cplx f)) w - dz a (dzbar b (cplx f)) w'‖ ≤
          2 * Real.sqrt n * C_N * ‖w - w'‖ := by
      intro a b
      exact Catlin.Cited.meanValue_wirtinger_open hU hconv (hdzbar_diff a b)
        (fun j u hu => (hdzbar3 a b u hu j).1) (fun j u hu => (hdzbar3 a b u hu j).2) hw hw'
    have h1 : |f w - f w'| ≤ C_H * ‖w - w'‖ := by
      have hmv := Catlin.Cited.meanValue_wirtinger_real_open hU hconv
        (hf.differentiableOn (by norm_num)) hdz1 hw hw'
      calc
        |f w - f w'| ≤ 2 * Real.sqrt n * C_N * ‖w - w'‖ := hmv
        _ ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * C_N * ‖w - w'‖ := by
          gcongr
        _ = C_H * ‖w - w'‖ := rfl
    have h2 : ‖dReal f w t‖ ≤ C_H * ‖t‖ := by
      have hd := Catlin.Cited.meanValue_dAt_le (fun a => hdz1 a w hw) t
      calc
        ‖dReal f w t‖ ≤ Real.sqrt n * C_N * ‖t‖ := hd
        _ ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * C_N * ‖t‖ := by
          have : Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by linarith
          gcongr
        _ = C_H * ‖t‖ := rfl
    have h3 : ‖dReal f w t - dReal f w' t‖ ≤ C_H * ‖w - w'‖ * ‖t‖ := by
      have hd := Catlin.Cited.meanValue_dAt_sub_le hdz_lip t
      calc
        ‖dReal f w t - dReal f w' t‖
          ≤ Real.sqrt n * (2 * Real.sqrt n * C_N * ‖w - w'‖) * ‖t‖ := hd
        _ = 2 * (Real.sqrt n * Real.sqrt n) * C_N * ‖w - w'‖ * ‖t‖ := by ring
        _ = 2 * (n : ℝ) * C_N * ‖w - w'‖ * ‖t‖ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * C_N * ‖w - w'‖ * ‖t‖ := by
          gcongr
        _ = C_H * ‖w - w'‖ * ‖t‖ := rfl
    have h4 : ‖hessian f w s t‖ ≤ C_H * ‖s‖ * ‖t‖ := by
      have hl := Catlin.Cited.meanValue_leviAt_le (fun a b => hdzbar2 a b w hw) s t
      calc
        ‖hessian f w s t‖ ≤ (n : ℝ) * C_N * ‖s‖ * ‖t‖ := hl
        _ ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 2)) * C_N * ‖s‖ * ‖t‖ := by
          have : (n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by linarith
          gcongr
        _ = C_H * ‖s‖ * ‖t‖ := rfl
    have h5 : ‖hessian f w s t - hessian f w' s t‖ ≤ C_H * ‖w - w'‖ * ‖s‖ * ‖t‖ := by
      have hl := Catlin.Cited.meanValue_leviAt_sub_le hdzbar_lip s t
      calc
        ‖hessian f w s t - hessian f w' s t‖
          ≤ (n : ℝ) * (2 * Real.sqrt n * C_N * ‖w - w'‖) * ‖s‖ * ‖t‖ := hl
        _ = 2 * ((n : ℝ) * Real.sqrt n) * C_N * ‖w - w'‖ * ‖s‖ * ‖t‖ := by ring
        _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * C_N * ‖w - w'‖ * ‖s‖ * ‖t‖ := by
          rw [hn_mul_sqrt]
        _ = C_H * ‖w - w'‖ * ‖s‖ * ‖t‖ := rfl
    exact ⟨h1, h2, h3, h4, h5⟩

end Catlin.C87.W8
