import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.Standard.DbarTheory.Hormander.LimitSolve

/-!
# Catlin.Cited.W9Hormander

Foundational result `found:W9-hormander` (Chapter W9 Foundations, Hörmander *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., Theorem 4.4.2):

* `Catlin.Cited.w9Hormander`: on any pseudoconvex open set `Ω ⊆ ℂⁿ` (`Catlin.IsPseudoconvex Ω`)
  and plurisubharmonic function `φ : ℂⁿ → [-∞, +∞)` on `Ω` (`Standard.Psh.IsERealPshOn Ω φ`),
  for `0 ≤ p ≤ n`, `0 ≤ q < n`, and any `f ∈ L²_{(p, q + 1)}(Ω, e^{-φ} dλ)` with `∂̄ f = 0`
  distributionally on `Ω`, there exists `u ∈ L²_{(p, q), loc}(Ω)` with `∂̄ u = f`
  distributionally on `Ω` and
  `∫⁻_Ω |u|² (1 + |z|²)^{-2} e^{-φ} dλ ≤ ∫⁻_Ω |f|² e^{-φ} dλ`.
* Downstream adapters (derived cleanly from `w9Hormander` with):
  - `w9Hormander_pred`: `(1 ≤ q ≤ n)` degree `(p, q - 1) → (p, q)` form;
  - `w9Hormander_bounded_unweighted` & `w9Hormander_bounded_unweighted_of_isLeviPseudoconvex`:
    bounded `Ω ⊆ B_D(0)` at `φ = 0` giving `u ∈ L²_{(p, q - 1)}(Ω)` with explicit constant
    `(1 + D²)` (`c83:aux:W9-coercive`);
  - `w9Hormander_zero_deg`: `(0, 0)` scalar solution `θ` for singular `EReal` weights
    (`c83:aux:W9-holo-h`);
  - `w9Hormander_of_isContinuousPSH` & `w9Hormander_of_contDiffOn`: real-valued continuous
    and `C²` plurisubharmonic weight adapters.

Status: `w9Hormander` is proved via
`Catlin.Standard.DbarTheory.Hormander.LimitSolve.hormander_ereal_full` (0 `sorry`, 0 custom axioms).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open MeasureTheory Catlin
open Catlin.Standard.DbarTheory.Hormander

namespace Catlin.Cited

/-- [found:W9-hormander] Hörmander's `L²` existence theorem (Hörmander, *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., Theorem 4.4.2): let `Ω ⊆ ℂⁿ` be a
pseudoconvex open set (`Catlin.IsPseudoconvex Ω`) and `φ : ℂⁿ → EReal` a plurisubharmonic
function on `Ω` (`Standard.Psh.IsERealPshOn Ω φ`). For `0 ≤ p ≤ n`, `0 ≤ q ≤ n - 1` (`q < n`),
and every `f ∈ L²_{(p, q + 1)}(Ω, φ)` (`MemWeightedL2Form Ω φ f`) with `∂̄ f = 0` in the sense
of distributions (`IsDistributionalDbar Ω f 0`), there is `u ∈ L²_{(p, q), loc}(Ω)`
(`MemEuclidL2LocForm Ω u`) with `∂̄ u = f` in the sense of distributions
(`IsDistributionalDbar Ω u f`) and
`∫_Ω |u|² e^{-φ} (1 + |z|²)⁻² dλ ≤ ∫_Ω |f|² e^{-φ} dλ`. -/
theorem w9Hormander {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω φ f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) :=
  Catlin.Standard.DbarTheory.Hormander.LimitSolve.hormander_ereal_full hΩ hφ hp hq hf_l2 hf_dbar

/-! ### Downstream Adapters (`c83:aux:W9-coercive` and `c83:aux:W9-holo-h`) -/

/-- Shifted-degree `(p, q - 1) → (p, q)` form of `w9Hormander` for `1 ≤ q ≤ n`. -/
theorem w9Hormander_pred {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {f : PQForm n p q}
    (hf_l2 : MemWeightedL2Form Ω φ f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p (q - 1),
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbarPred Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
  cases q with
  | zero => omega
  | succ r =>
    have hr : r < n := by omega
    exact w9Hormander hΩ hφ hp hr hf_l2 hf_dbar

/-- Bounded unweighted `(φ = 0)` specialization of `w9Hormander` on `Ω ⊆ Metric.ball 0 D`:
yields a global `L²` solution `u ∈ L²_{(p, q - 1)}(Ω)` with explicit bound
`√(∫_Ω |u|² dλ) ≤ (1 + D²) √(∫_Ω |f|² dλ)` (`c83:aux:W9-coercive`). -/
theorem w9Hormander_bounded_unweighted {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {D : ℝ} (hD : 0 < D) (hΩ_sub : Ω ⊆ Metric.ball 0 D)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {f : PQForm n p q}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p (q - 1),
      AEStronglyMeasurable u (volume.restrict Ω) ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume ∧
      IsDistributionalDbarPred Ω u f ∧
      Real.sqrt (∫ z in Ω, ‖u z‖ ^ 2) ≤ (1 + D ^ 2) * Real.sqrt (∫ z in Ω, ‖f z‖ ^ 2) := by
  have hφ : Standard.Psh.IsERealPshOn Ω (fun _ => (0 : EReal)) :=
    (Standard.Psh.isProperERealPshOn_const_coe Ω 0).isERealPshOn
  have hf_l2 : MemWeightedL2Form Ω (fun _ => (0 : EReal)) f :=
    memWeightedL2Form_zero_iff.mpr ⟨hf_meas, hf_int⟩
  obtain ⟨u, hu_loc, hu_dbar, hle⟩ := w9Hormander_pred hΩ hφ hp hq1 hqn hf_l2 hf_dbar
  obtain ⟨hu_int, hnorm⟩ := integrableOn_of_ball_lintegral_le hΩ.1 hD hΩ_sub hu_loc.1 hf_int hle
  exact ⟨u, hu_loc.1, hu_int, hu_dbar, hnorm⟩

/-- Levi-pseudoconvex bounded unweighted specialization for `Catlin.C83.W9.Setting`
(`c83:aux:W9-coercive`): converts `HasCkBoundary 2 Ω` and `IsLeviPseudoconvex Ω` via
`Standard.Psh.isPseudoconvex_of_isLeviPseudoconvex`. -/
theorem w9Hormander_bounded_unweighted_of_isLeviPseudoconvex {n p q : ℕ} {Ω : Set (Cn n)}
    (hΩ_open : IsOpen Ω) {D : ℝ} (hD : 0 < D) (hΩ_sub : Ω ⊆ Metric.ball 0 D)
    (hCk : CConvexGromov.HasCkBoundary 2 Ω) (hlevi : IsLeviPseudoconvex Ω)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {f : PQForm n p q}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p (q - 1),
      AEStronglyMeasurable u (volume.restrict Ω) ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume ∧
      IsDistributionalDbarPred Ω u f ∧
      Real.sqrt (∫ z in Ω, ‖u z‖ ^ 2) ≤ (1 + D ^ 2) * Real.sqrt (∫ z in Ω, ‖f z‖ ^ 2) := by
  have hpsc : IsPseudoconvex Ω :=
    Standard.Psh.isPseudoconvex_of_isLeviPseudoconvex hΩ_open
      (Metric.isBounded_ball.subset hΩ_sub) hCk hlevi
  exact w9Hormander_bounded_unweighted hpsc hD hΩ_sub hp hq1 hqn hf_meas hf_int hf_dbar

/-- Scalar `(0, 0)` specialization of `w9Hormander` for singular `EReal` weights
(`c83:aux:W9-holo-h` Step 10): given `∂̄ f = 0` for `f ∈ L²_{(0, 1)}(Ω, φ)`, produces
`θ ∈ L²_{loc}(Ω)` with `∫_Ω f_j ψ = -∫_Ω θ ∂̄_j ψ` for every `j : Fin n` and `ψ ∈ C_c^∞(Ω)`
and `∫⁻_Ω |θ|² (1 + |z|²)⁻² e^{-φ} dλ ≤ ∫⁻_Ω |f|² e^{-φ} dλ`. -/
theorem w9Hormander_zero_deg {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    {f : PQForm n 0 1}
    (hf_l2 : MemWeightedL2Form Ω φ f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ θ : Cn n → ℂ,
      AEStronglyMeasurable θ (volume.restrict Ω) ∧
      (∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume) ∧
      (∀ (j : Fin n) (ψ : Cn n → ℂ), CConvexGromov.IsTestFn Ω ψ →
        (∫ z in Ω, PQForm.coeff f default ⟨{j}, Finset.card_singleton j⟩ z * ψ z) =
          -∫ z in Ω, θ z * dzbar j ψ z) ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
  obtain ⟨u, hu_loc, hu_dbar, hle⟩ := w9Hormander hΩ hφ (Nat.zero_le n) hn hf_l2 hf_dbar
  let θ : Cn n → ℂ := PQForm.coeff u default default
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have hproj : Continuous (fun v : FormFiber n 0 0 => FormFiber.coeff v default default) :=
      PiLp.continuous_apply 2 (fun _ => ℂ) (default, default)
    exact hproj.comp_aestronglyMeasurable hu_loc.1
  · intro K hK_comp hK_sub
    have hnorm : (fun z => ‖θ z‖ ^ 2) = fun z => ‖u z‖ ^ 2 := by
      ext z
      rw [norm_zero_zero_form_apply u z]
    rw [hnorm]
    exact hu_loc.2 K hK_comp hK_sub
  · intro j ψ hψ
    let J : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩
    have hd := hu_dbar default J ψ hψ
    have hkos : koszulSign 0 = 1 := by simp [koszulSign]
    have hJ : J.1.attach = {⟨j, Finset.mem_singleton_self j⟩} := by
      ext ⟨x, hx⟩
      simp [J] at hx ⊢
      exact hx
    have hws : wedgeSign J.1 j = 1 := by
      have hempty : ({x ∈ ({j} : Finset (Fin n)) | x < j} : Finset (Fin n)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (by simp)
      simp [wedgeSign, CConvexGromov.wedgeSign, J, hempty]
    have herase : MultiIdx.erase J j (Finset.mem_singleton_self j) = default :=
      Subsingleton.elim _ _
    rw [hd, hkos, one_mul, hJ, Finset.sum_singleton, hws, one_mul, herase]
  · refine le_trans (le_of_eq ?_) hle
    congr 1
    ext z
    rw [norm_zero_zero_form_apply u z]

/-- Real-valued continuous plurisubharmonic weight (`CConvexGromov.IsContinuousPSH Ω φ`) adapter. -/
theorem w9Hormander_of_isContinuousPSH {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → ℝ} (hφ_cont : ContinuousOn φ Ω) (hφ_psh : CConvexGromov.IsContinuousPSH Ω φ)
    (hp : p ≤ n) (hq : q < n)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω (fun z => (φ z : EReal)) f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) := by
  have hφ_er : Standard.Psh.IsERealPshOn Ω (fun z => (φ z : EReal)) :=
    (Standard.Psh.isContinuousPSH_iff_isERealPshOn hφ_cont).mp hφ_psh
  obtain ⟨u, hu_loc, hu_dbar, hle⟩ := w9Hormander hΩ hφ_er hp hq hf_l2 hf_dbar
  refine ⟨u, hu_loc, hu_dbar, ?_⟩
  have h_eq1 : (fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))) =
      fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-(φ z : EReal)) := by
    ext z
    have hnn : 0 ≤ ‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    rw [← EReal.coe_neg, EReal.exp_coe, ENNReal.ofReal_mul hnn]
  have h_eq2 : (fun z => ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z))) =
      fun z => ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
    ext z
    rw [← EReal.coe_neg, EReal.exp_coe, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [h_eq1, h_eq2]
  exact hle

/-- Real-valued `C²` plurisubharmonic weight (`ContDiffOn ℝ 2 φ Ω` with nonnegative complex
Hessian quadratic form) adapter. -/
theorem w9Hormander_of_contDiffOn {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_hess : ∀ z ∈ Ω, ∀ v : Cn n,
      0 ≤ (∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx φ)) z * v j * conj (v k)).re)
    (hp : p ≤ n) (hq : q < n)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω (fun z => (φ z : EReal)) f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) := by
  have hφ_psh : CConvexGromov.IsContinuousPSH Ω φ :=
    (Standard.Psh.isContinuousPSH_iff_hessian_sum_nonneg hΩ.1 hφ_cd).mpr hφ_hess
  exact w9Hormander_of_isContinuousPSH hΩ hφ_cd.continuousOn hφ_psh hp hq hf_l2 hf_dbar

end Catlin.Cited
