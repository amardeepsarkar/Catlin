import Catlin.Standard.DbarTheory.W9Friedrichs

/-!
# Catlin.Cited.W9Friedrichs

Formalization of foundational node `[found:W9-friedrichs]`: Friedrichs' lemma for the maximal `∂̄`
on bounded smoothly bounded domains `Ω ⊆ ℂⁿ` with a smooth Hermitian metric near `closure Ω`,
approximating `φ ∈ Dom(∂̄)` supported a.e. inside a compact subset of an open set `U` in the graph
`L²(Ω)` norm by smooth compactly supported forms `φ_ν ∈ C_c^∞(U)`.

## Main declarations

* `Catlin.Cited.w9Friedrichs`: primary `[found:W9-friedrichs]` theorem.
* `Catlin.Cited.w9Friedrichs_pred`: shifted-degree `(p, q - 1) → (p, q)` version (`q : ℕ`).
* `Catlin.Cited.w9Friedrichs_euclid` / `w9Friedrichs_euclid_pred`: Euclidean `L²(Ω)` versions.
* `Catlin.Cited.w9Friedrichs_setting` / `w9Friedrichs_setting_pred`: `Catlin.C83.W9.Setting`
  adapters tailored directly to `c83:aux:W9-dom` (`Catlin/C83/W9a/DomAdjoint.lean`), including
  `w9Friedrichs_isWeakDbarPred_cutoff` and `w9Friedrichs_setting_l2Inner_eq`.
-/

set_option autoImplicit false

open Catlin
open Catlin.Standard.DbarTheory.W9Friedrichs
open Catlin.Standard.DbarTheory.Hormander
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal

namespace Catlin.Cited

section CoreStatements

variable {n p q s : ℕ}

/-- [found:W9-friedrichs] Friedrichs' lemma for the maximal `∂̄`: let `Ω ⊆ ℂⁿ` be a bounded
open set with `C^∞` boundary, let `G` be a smooth positive-definite Hermitian metric on an open
neighbourhood `Nhd ⊇ closure Ω`, and let `U ⊆ ℂⁿ` be open. If `φ ∈ L²_{(p,s)}(Ω)` has
distributional `∂̄ φ = ψ ∈ L²_{(p,s+1)}(Ω)` and `φ = 0` a.e. outside a compact subset `K ⊆ U`,
then there exist forms `φ_ν ∈ C_c^∞(U)` (whose restrictions to `closure Ω` are smooth) with
`φ_ν → φ` and `∂̄ φ_ν → ψ` in `L²(Ω, dV_g)`. -/
theorem w9Friedrichs
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω)
    {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef)
    {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hφ_l2 : MemMetricL2Form Ω G (w9Density n G) φ)
    (hψ_l2 : MemMetricL2Form Ω G (w9Density n G) ψ)
    (hφ_dbar : IsDistributionalDbar Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p s,
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => metricL2NormSq Ω G (w9Density n G) (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => metricL2NormSq Ω G (w9Density n G) (C87.dbarCoord (φ_ν ν) - ψ))
        atTop (𝓝 0) :=
  w9Friedrichs_of_density hΩ hb hs hNhd hcl hG_smooth hG_pos
    ((contDiffOn_w9Density hNhd hG_smooth hG_pos).mono hcl).continuousOn
    (fun _ hz => w9Density_pos hG_pos (hcl hz)) hU hφ_l2 hψ_l2 hφ_dbar hsupp

/-- Shifted-degree `(p, q - 1) → (p, q)` form of `Catlin.Cited.w9Friedrichs` (`q : ℕ`). -/
theorem w9Friedrichs_pred
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω)
    {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef)
    {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hφ_l2 : MemMetricL2Form Ω G (w9Density n G) φ)
    (hψ_l2 : MemMetricL2Form Ω G (w9Density n G) ψ)
    (hφ_dbar : IsDistributionalDbarPred Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => metricL2NormSq Ω G (w9Density n G) (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => metricL2NormSq Ω G (w9Density n G) (C87.dbarCoordPred (φ_ν ν) - ψ))
        atTop (𝓝 0) :=
  w9Friedrichs_of_density_pred hΩ hb hs hNhd hcl hG_smooth hG_pos
    ((contDiffOn_w9Density hNhd hG_smooth hG_pos).mono hcl).continuousOn
    (fun _ hz => w9Density_pos hG_pos (hcl hz)) hU hφ_l2 hψ_l2 hφ_dbar hsupp

/-- Euclidean `L²(Ω)` variant of `Catlin.Cited.w9Friedrichs`. -/
theorem w9Friedrichs_euclid
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω)
    {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hφ_l2 : MemEuclidL2Form Ω φ) (hψ_l2 : MemEuclidL2Form Ω ψ)
    (hφ_dbar : IsDistributionalDbar Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p s,
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (C87.dbarCoord (φ_ν ν) - ψ)) atTop (𝓝 0) :=
  Standard.DbarTheory.W9Friedrichs.w9Friedrichs_euclid hΩ hb hs hU hφ_l2 hψ_l2 hφ_dbar hsupp

/-- Shifted-degree Euclidean `L²(Ω)` variant of `Catlin.Cited.w9Friedrichs`. -/
theorem w9Friedrichs_euclid_pred
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω)
    {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hφ_l2 : MemEuclidL2Form Ω φ) (hψ_l2 : MemEuclidL2Form Ω ψ)
    (hφ_dbar : IsDistributionalDbarPred Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (C87.dbarCoordPred (φ_ν ν) - ψ)) atTop (𝓝 0) :=
  Standard.DbarTheory.W9Friedrichs.w9Friedrichs_euclid_pred hΩ hb hs hU hφ_l2 hψ_l2 hφ_dbar hsupp

end CoreStatements

/-! ### Downstream Adapters for `Catlin.C83.W9.Setting` (`c83:aux:W9-dom`) -/

section W9SettingAdapters

variable {n p q s : ℕ}

/-- `Catlin.C83.W9.Setting` specialization of `w9Friedrichs` in degree `(p, s) → (p, s + 1)`. -/
theorem w9Friedrichs_setting (S : C83.W9.Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hweak : C83.W9.IsWeakDbar S φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p s,
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U ∧
        C83.W9.SmoothOnClosureW9 S.Ω (φ_ν ν) ∧
        C83.W9.SmoothUpToBoundaryW9 S.Ω U (φ_ν ν) ∧
        C83.W9.VanishesOutsideCompactInClosure S.Ω U (φ_ν ν)) ∧
      Tendsto (fun ν => S.l2NormSq (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => S.l2NormSq (S.dbar (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  obtain ⟨φ_ν, hsupp_ν, hlim1, hlim2⟩ :=
    w9Friedrichs S.isOpen_Ω S.isBounded_Ω S.hasSmoothBoundary_Ω S.isOpen_Nhd
      S.closure_sub_Nhd S.smooth_G S.posDef_G hU hweak.1 hweak.2.1 hweak.2.2 hsupp
  refine ⟨φ_ν, fun ν => ?_, hlim1, ?_⟩
  · refine ⟨(hsupp_ν ν).1, (hsupp_ν ν).2.1, (hsupp_ν ν).2.2,
      smoothOnClosureW9_of_contDiff S.isOpen_Ω (hsupp_ν ν).1,
      smoothUpToBoundaryW9_of_contDiff S.isOpen_Ω hU (hsupp_ν ν).1,
      vanishesOutsideCompactInClosure_of_hasCompactSupport S.Ω U (hsupp_ν ν).2.1
        (hsupp_ν ν).2.2⟩
  · have heq : (fun ν => S.l2NormSq (S.dbar (φ_ν ν) - ψ)) =
        fun ν => metricL2NormSq S.Ω S.G (w9Density n S.G) (C87.dbarCoord (φ_ν ν) - ψ) := by
      funext ν
      rw [setting_dbar_eq_dbarCoord_of_contDiff S (hsupp_ν ν).1]
      rfl
    rw [heq]
    exact hlim2

/-- `Catlin.C83.W9.Setting` specialization of `w9Friedrichs_pred` in degree `(p, q - 1) → (p, q)`
for `c83:aux:W9-dom`. -/
theorem w9Friedrichs_setting_pred (S : C83.W9.Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hweak : C83.W9.IsWeakDbarPred S φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U ∧
        C83.W9.SmoothOnClosureW9 S.Ω (φ_ν ν) ∧
        C83.W9.SmoothUpToBoundaryW9 S.Ω U (φ_ν ν) ∧
        C83.W9.VanishesOutsideCompactInClosure S.Ω U (φ_ν ν)) ∧
      Tendsto (fun ν => S.l2NormSq (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => S.l2NormSq (S.dbarPred (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  obtain ⟨φ_ν, hsupp_ν, hlim1, hlim2⟩ :=
    w9Friedrichs_pred S.isOpen_Ω S.isBounded_Ω S.hasSmoothBoundary_Ω S.isOpen_Nhd
      S.closure_sub_Nhd S.smooth_G S.posDef_G hU hweak.1 hweak.2.1 hweak.2.2 hsupp
  refine ⟨φ_ν, fun ν => ?_, hlim1, ?_⟩
  · refine ⟨(hsupp_ν ν).1, (hsupp_ν ν).2.1, (hsupp_ν ν).2.2,
      smoothOnClosureW9_of_contDiff S.isOpen_Ω (hsupp_ν ν).1,
      smoothUpToBoundaryW9_of_contDiff S.isOpen_Ω hU (hsupp_ν ν).1,
      vanishesOutsideCompactInClosure_of_hasCompactSupport S.Ω U (hsupp_ν ν).2.1
        (hsupp_ν ν).2.2⟩
  · have heq : (fun ν => S.l2NormSq (S.dbarPred (φ_ν ν) - ψ)) =
        fun ν => metricL2NormSq S.Ω S.G (w9Density n S.G) (C87.dbarCoordPred (φ_ν ν) - ψ) := by
      funext ν
      rw [setting_dbarPred_eq_dbarCoordPred_of_contDiff S (hsupp_ν ν).1]
      rfl
    rw [heq]
    exact hlim2

/-- Variant of `w9Friedrichs_setting_pred` taking a.e. vanishing with respect to `S.dVg`. -/
theorem w9Friedrichs_setting_pred_of_dVg (S : C83.W9.Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hweak : C83.W9.IsWeakDbarPred S φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧ φ =ᵐ[S.dVg.restrict (S.Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U ∧
        C83.W9.SmoothOnClosureW9 S.Ω (φ_ν ν) ∧
        C83.W9.SmoothUpToBoundaryW9 S.Ω U (φ_ν ν) ∧
        C83.W9.VanishesOutsideCompactInClosure S.Ω U (φ_ν ν)) ∧
      Tendsto (fun ν => S.l2NormSq (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => S.l2NormSq (S.dbarPred (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK_comp, hK_sub, hφ_dVg⟩ := hsupp
  exact w9Friedrichs_setting_pred S hU hweak
    ⟨K, hK_comp, hK_sub, setting_ae_volume_of_ae_dVg S hK_comp hφ_dVg⟩

/-- Cutoff product rule for `C83.W9.IsWeakDbarPred` (`c83:aux:W9-dom` Step 2): multiplying
`IsWeakDbarPred S v g` by `χ ∈ C_c^∞(U)` yields `IsWeakDbarPred S (χ • v) g_cut` vanishing
outside the compact subset `tsupport χ ⊆ U`. -/
theorem w9Friedrichs_isWeakDbarPred_cutoff (S : C83.W9.Setting n)
    {v : PQForm n p (q - 1)} {g : PQForm n p q} (hweak : C83.W9.IsWeakDbarPred S v g)
    (χ : Cn n → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let v_cut : PQForm n p (q - 1) := fun z => χ z • v z
    let g_cut : PQForm n p q := fun z => χ z • g z +
      (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 χ w * PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) z
    C83.W9.IsWeakDbarPred S v_cut g_cut :=
  setting_isWeakDbarPred_cutoff S hweak χ hχ hχc

/-- Transfer helper for `c83:aux:W9-dom`: if `u, w ∈ L²(S.Ω, S.dVg)` satisfy
`S.l2Inner (S.dbarPred φ) u = S.l2Inner φ w` for every `φ ∈ C_c^∞(U)`, then
`S.l2Inner g u = S.l2Inner v w` for every pair `(v, g)` satisfying `C83.W9.IsWeakDbarPred S v g`
with `v = 0` a.e. outside a compact subset `K ⊆ U`. -/
theorem w9Friedrichs_setting_l2Inner_eq (S : C83.W9.Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w)
    (hsmooth : ∀ φ : PQForm n p (q - 1),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      C83.W9.SmoothOnClosureW9 S.Ω φ →
      C83.W9.SmoothUpToBoundaryW9 S.Ω U φ →
      C83.W9.VanishesOutsideCompactInClosure S.Ω U φ →
      S.l2Inner (S.dbarPred φ) u = S.l2Inner φ w)
    {v : PQForm n p (q - 1)} {g : PQForm n p q}
    (hweak : C83.W9.IsWeakDbarPred S v g)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      v =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0) :
    S.l2Inner g u = S.l2Inner v w := by
  obtain ⟨φ_ν, hφ_ν, hlim_v, hlim_g⟩ := w9Friedrichs_setting_pred S hU hweak hsupp
  have hφ_m : ∀ ν, C83.W9.MemL2Form S (φ_ν ν) := fun ν =>
    setting_memL2Form_of_continuous (hφ_ν ν).1.continuous
  have hdφ_m : ∀ ν, C83.W9.MemL2Form S (S.dbarPred (φ_ν ν)) := fun ν => by
    rw [setting_dbarPred_eq_dbarCoordPred_of_contDiff S (hφ_ν ν).1]
    cases q with
    | zero =>
      rw [C87.dbarCoordPred_zero_deg]
      exact C83.W9.MemL2Form.zero S
    | succ r =>
      exact setting_memL2Form_of_continuous
        (contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ
          (hφ_ν ν).1.contDiffOn)).continuous
  have hl : Tendsto (fun ν => S.l2Inner (S.dbarPred (φ_ν ν)) u) atTop (𝓝 (S.l2Inner g u)) :=
    setting_tendsto_l2Inner_left_of_tendsto_l2NormSq hdφ_m hweak.2.1 hu hlim_g
  have hr : Tendsto (fun ν => S.l2Inner (φ_ν ν) w) atTop (𝓝 (S.l2Inner v w)) :=
    setting_tendsto_l2Inner_left_of_tendsto_l2NormSq hφ_m hweak.1 hw hlim_v
  have heq : (fun ν => S.l2Inner (S.dbarPred (φ_ν ν)) u) = fun ν => S.l2Inner (φ_ν ν) w :=
    funext fun ν =>
      hsmooth (φ_ν ν) (hφ_ν ν).1 (hφ_ν ν).2.1 (hφ_ν ν).2.2.1 (hφ_ν ν).2.2.2.1
        (hφ_ν ν).2.2.2.2.1 (hφ_ν ν).2.2.2.2.2
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

/-- Smoothness inclusion for `C83.W9.Setting`: `C87.SmoothOnClosure S.Ω v` implies
`C83.W9.IsWeakDbar S v (S.dbar v)` and `v ∈ C83.W9.DomDbar S p q`. -/
theorem w9Friedrichs_isWeakDbar_of_c87SmoothOnClosure (S : C83.W9.Setting n) {v : PQForm n p q}
    (hv : C87.SmoothOnClosure S.Ω v) :
    C83.W9.IsWeakDbar S v (S.dbar v) ∧ v ∈ C83.W9.DomDbar S p q :=
  setting_isWeakDbar_of_c87SmoothOnClosure S hv

/-- Shifted-degree smoothness inclusion for `C83.W9.Setting`. -/
theorem w9Friedrichs_isWeakDbarPred_of_c87SmoothOnClosure (S : C83.W9.Setting n)
    {v : PQForm n p (q - 1)} (hv : C87.SmoothOnClosure S.Ω v) :
    C83.W9.IsWeakDbarPred S v (S.dbarPred v) :=
  setting_isWeakDbarPred_of_c87SmoothOnClosure S hv

end W9SettingAdapters

end Catlin.Cited
