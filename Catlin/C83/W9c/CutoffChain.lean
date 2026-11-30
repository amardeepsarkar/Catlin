import Catlin.C83.W9c.AmpObjects

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate BigOperators

namespace Catlin.C83.W9

private theorem contDiff_shellCutoffA (m k : ℕ) :
    ContDiff ℝ ∞ (shellCutoffA m k) := by
  unfold shellCutoffA
  let d := shellCutoffStep m
  have hf1 : ContDiff ℝ ∞ (fun ρ : ℝ => ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d - ρ) / d) :=
    (contDiff_const.sub contDiff_id).div_const d
  have hf2 : ContDiff ℝ ∞ (fun ρ : ℝ => (ρ - (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d) / d) :=
    ((contDiff_id.sub contDiff_const).sub contDiff_const).div_const d
  exact (contDiff_chi0.comp hf1).mul (contDiff_chi0.comp hf2)

private theorem contDiff_shellCutoffB (KS : ℝ) (m k : ℕ) :
    ContDiff ℝ ∞ (shellCutoffB KS m k) := by
  unfold shellCutoffB
  let d := shellCutoffStep m
  have hf : ContDiff ℝ ∞ (fun ρ : ℝ => (ρ - (KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * d) / d) :=
    ((contDiff_id.sub contDiff_const).sub contDiff_const).div_const d
  exact contDiff_chi0.comp hf

private theorem shellCutoffA_eq_one {m k : ℕ} {ρ : ℝ}
    (h1 : (7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m ≤ ρ)
    (h2 : ρ ≤ (9 / 4 : ℝ) + 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) :
    shellCutoffA m k ρ = 1 := by
  have hd : 0 < shellCutoffStep m := shellCutoffStep_pos m
  dsimp only [shellCutoffA]
  rw [chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_one]

private theorem shellCutoffA_support {m k : ℕ} {ρ : ℝ} (hne : shellCutoffA m k ρ ≠ 0) :
    (3 / 2 : ℝ) < ρ ∧ ρ < (5 / 2 : ℝ) := by
  have hd : 0 < shellCutoffStep m := shellCutoffStep_pos m
  have hband := shellCutoffStep_band_lt_quarter m k
  unfold shellCutoffA at hne
  have h1 : chi0 (((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m - ρ) /
      shellCutoffStep m) ≠ 0 := fun h => hne (by simp [h])
  have h2 : chi0 ((ρ - (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) /
      shellCutoffStep m) ≠ 0 := fun h => hne (by simp [h])
  have hlt1 : ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m - ρ) /
      shellCutoffStep m < 1 := by
    by_contra hge
    exact h1 (chi0_eq_zero_of_one_le (le_of_not_gt hge))
  have hlt2 : (ρ - (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) /
      shellCutoffStep m < 1 := by
    by_contra hge
    exact h2 (chi0_eq_zero_of_one_le (le_of_not_gt hge))
  rw [div_lt_one hd] at hlt1 hlt2
  constructor <;> linarith

private theorem shellCutoffB_eq_one {KS : ℝ} {m k : ℕ} {ρ : ℝ}
    (h : ρ ≤ KS - 1 / 2 + 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) :
    shellCutoffB KS m k ρ = 1 := by
  have hd : 0 < shellCutoffStep m := shellCutoffStep_pos m
  unfold shellCutoffB
  exact chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

private theorem shellCutoffB_support {KS : ℝ} {m k : ℕ} {ρ : ℝ}
    (hne : shellCutoffB KS m k ρ ≠ 0) : ρ < KS := by
  have hd : 0 < shellCutoffStep m := shellCutoffStep_pos m
  have hband := shellCutoffStep_band_lt_quarter m k
  unfold shellCutoffB at hne
  have hlt : (ρ - (KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) /
      shellCutoffStep m < 1 := by
    by_contra hge
    exact hne (chi0_eq_zero_of_one_le (le_of_not_gt hge))
  rw [div_lt_one hd] at hlt
  linarith

private theorem contDiff_projPrime_norm_at {n q : ℕ} {u : Cn n} (hu : projPrime q u ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : Cn n => ‖projPrime q v‖) u :=
  ((contDiff_projPrime q n).contDiffAt).norm ℝ hu

private theorem contDiff_projDoublePrime_norm_at {n q : ℕ} {u : Cn n}
    (hu : projDoublePrime q u ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : Cn n => ‖projDoublePrime q v‖) u :=
  ((contDiff_projDoublePrime q n).contDiffAt).norm ℝ hu

private theorem contDiff_shellCutoffZ {n : ℕ} (q : ℕ) {cPrime KS : ℝ}
    (hc' : 0 < cPrime) (hKS : 2 ≤ KS) (m k : ℕ) :
    ContDiff ℝ ∞ (shellCutoffZ (n := n) q cPrime KS m k) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hA_at : ContDiffAt ℝ ∞ (fun v : Cn n => shellCutoffA m k (‖projPrime q v‖ / cPrime)) u := by
    by_cases h0 : projPrime q u = 0
    · let O : Set (Cn n) := {v : Cn n | ‖projPrime q v‖ < (3 / 2 : ℝ) * cPrime}
      have hO_open : IsOpen O :=
        isOpen_lt (contDiff_projPrime q n).continuous.norm continuous_const
      have huO : u ∈ O := by
        change ‖projPrime q u‖ < (3 / 2 : ℝ) * cPrime
        rw [h0, norm_zero]
        positivity
      have hev : (fun v : Cn n => shellCutoffA m k (‖projPrime q v‖ / cPrime)) =ᶠ[nhds u]
          fun _ => (0 : ℝ) := by
        filter_upwards [hO_open.mem_nhds huO] with v hv
        by_contra hne
        have hlt := (shellCutoffA_support hne).1
        rw [lt_div_iff₀ hc'] at hlt
        exact not_lt_of_gt hv hlt
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · exact (contDiff_shellCutoffA m k).contDiffAt.comp u
        ((contDiff_projPrime_norm_at h0).div_const cPrime)
  have hB_at : ContDiffAt ℝ ∞ (fun v : Cn n => shellCutoffB KS m k ‖projDoublePrime q v‖) u := by
    by_cases h0 : projDoublePrime q u = 0
    · let O : Set (Cn n) := {v : Cn n | ‖projDoublePrime q v‖ < 1}
      have hO_open : IsOpen O :=
        isOpen_lt (contDiff_projDoublePrime q n).continuous.norm continuous_const
      have huO : u ∈ O := by
        change ‖projDoublePrime q u‖ < 1
        rw [h0, norm_zero]
        exact zero_lt_one
      have hev : (fun v : Cn n => shellCutoffB KS m k ‖projDoublePrime q v‖) =ᶠ[nhds u]
          fun _ => (1 : ℝ) := by
        filter_upwards [hO_open.mem_nhds huO] with v hv
        have hd : 0 ≤ shellCutoffStep m := (shellCutoffStep_pos m).le
        have hle : ‖projDoublePrime q v‖ ≤
            KS - 1 / 2 + 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m := by
          have h1 : (1 : ℝ) ≤ KS - 1 / 2 := by linarith
          have h2 : 0 ≤ 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m := by positivity
          have hv' : ‖projDoublePrime q v‖ < 1 := hv
          linarith
        exact shellCutoffB_eq_one hle
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev
    · exact (contDiff_shellCutoffB KS m k).contDiffAt.comp u (contDiff_projDoublePrime_norm_at h0)
  exact hA_at.mul hB_at

private theorem support_shellCutoffZ_subset {n : ℕ} (q : ℕ) (hq : q ≤ n) {cPrime KS : ℝ}
    (hc' : 0 < cPrime) (_hKS : 2 ≤ KS) (m k : ℕ) :
    Function.support (shellCutoffZ (n := n) q cPrime KS m k) ⊆
      Metric.ball (0 : Cn n) (constRS cPrime KS) := by
  intro u hu
  rw [Function.mem_support] at hu
  unfold shellCutoffZ at hu
  have hA : shellCutoffA m k (‖projPrime q u‖ / cPrime) ≠ 0 := fun h => hu (by simp [h])
  have hB : shellCutoffB KS m k ‖projDoublePrime q u‖ ≠ 0 := fun h => hu (by simp [h])
  have h1 : ‖projPrime q u‖ < (5 / 2 : ℝ) * cPrime :=
    (div_lt_iff₀ hc').mp (shellCutoffA_support hA).2
  have h2 : ‖projDoublePrime q u‖ < KS := shellCutoffB_support hB
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖u‖ ≤ ‖projPrime q u‖ + ‖projDoublePrime q u‖ :=
        norm_le_projPrime_add_projDoublePrime hq u
    _ < (5 / 2 : ℝ) * cPrime + KS := add_lt_add h1 h2
    _ = constRS cPrime KS := rfl

private theorem tsupport_shellCutoffZ_subset {n : ℕ} (q : ℕ) (hq : q ≤ n) {cPrime KS : ℝ}
    (hc' : 0 < cPrime) (hKS : 2 ≤ KS) (m k : ℕ) :
    tsupport (shellCutoffZ (n := n) q cPrime KS m k) ⊆
      Metric.closedBall (0 : Cn n) (constRS cPrime KS) :=
  closure_minimal
    ((support_shellCutoffZ_subset q hq hc' hKS m k).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

private theorem hasCompactSupport_shellCutoffZ {n : ℕ} (q : ℕ) (hq : q ≤ n) {cPrime KS : ℝ}
    (hc' : 0 < cPrime) (hKS : 2 ≤ KS) (m k : ℕ) :
    HasCompactSupport (shellCutoffZ (n := n) q cPrime KS m k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (constRS cPrime KS))
    ((support_shellCutoffZ_subset q hq hc' hKS m k).trans Metric.ball_subset_closedBall)

private theorem sigmaClassReal_mono_M {n : ℕ} {σ Λ₀ M₁ M₂ : ℝ} {N : ℕ} (hM : M₁ ≤ M₂) :
    sigmaClassReal (n := n) σ Λ₀ M₁ N ⊆ sigmaClassReal (n := n) σ Λ₀ M₂ N := by
  rintro ψ ⟨hn, hσ, hΛ₀, hM₁, hsm, hcs, hsupp, hbd⟩
  refine ⟨hn, hσ, hΛ₀, hM₁.trans_le hM, hsm, hcs, hsupp, fun β hβ y => ?_⟩
  have hσ_pos : 0 < σ := hσ.1
  exact (hbd β hβ y).trans (mul_le_mul_of_nonneg_right hM (by positivity))

private theorem norm_tangentialUnit_le_one {d : ℕ} (i : Fin d) :
    ‖C87.tangentialUnit i‖ ≤ 1 := by
  unfold C87.tangentialUnit
  rw [Prod.norm_def]
  have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : C87.TangentialSpace d)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [h1, norm_zero]
  exact max_le le_rfl zero_le_one

private theorem norm_chartBasisVec_le_one (n : ℕ) (μ : Fin (2 * n)) :
    ‖C87.chartBasisVec n μ‖ ≤ 1 := by
  unfold C87.chartBasisVec
  split_ifs with hμ
  · rw [Prod.norm_def]
    have h1 : ‖(EuclideanSpace.single ⟨μ.val, hμ⟩ (1 : ℝ) :
        C87.TangentialSpace (2 * n - 1))‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    rw [h1, norm_zero]
    exact max_le le_rfl zero_le_one
  · rw [Prod.norm_def, norm_zero, norm_one]
    exact max_le zero_le_one le_rfl

private theorem foldr_dirDeriv_eq_iteratedFDeriv_on {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ds : List E) {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ y ∈ U,
      ds.foldr (fun v g => fun w => fderiv ℝ g w v) f y =
        iteratedFDeriv ℝ ds.length f y (fun i => ds.get i) := by
  induction ds with
  | nil =>
      intro y _
      simp [iteratedFDeriv_zero_apply]
  | cons v tl ih =>
      intro y hy
      have hev : tl.foldr (fun v g => fun w => fderiv ℝ g w v) f =ᶠ[nhds y]
          fun w => iteratedFDeriv ℝ tl.length f w (fun i => tl.get i) := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact ih w hw
      have hfd_eq : fderiv ℝ (tl.foldr (fun v g => fun w => fderiv ℝ g w v) f) y =
          fderiv ℝ (fun w => iteratedFDeriv ℝ tl.length f w (fun i => tl.get i)) y :=
        hev.fderiv_eq
      change fderiv ℝ (tl.foldr (fun v g => fun w => fderiv ℝ g w v) f) y v = _
      rw [hfd_eq]
      have hf_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ tl.length f) y :=
        (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top tl.length))
      have hs := hf_diff.iteratedFDeriv_succ_apply_left' (m := fun i => (v :: tl).get i)
      exact hs.symm

private theorem norm_foldr_dirDeriv_le_iteratedFDeriv_on {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ds : List E) (hds : ∀ v ∈ ds, ‖v‖ ≤ 1)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {y : E} (hy : y ∈ U) :
    ‖ds.foldr (fun v g => fun w => fderiv ℝ g w v) f y‖ ≤
      ‖iteratedFDeriv ℝ ds.length f y‖ := by
  rw [foldr_dirDeriv_eq_iteratedFDeriv_on ds hU hf y hy]
  calc ‖iteratedFDeriv ℝ ds.length f y (fun i => ds.get i)‖
      ≤ ‖iteratedFDeriv ℝ ds.length f y‖ * ∏ i : Fin ds.length, ‖ds.get i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ ds.length f y‖ * 1 := by
        gcongr
        calc ∏ i : Fin ds.length, ‖ds.get i‖
            ≤ ∏ _i : Fin ds.length, (1 : ℝ) := by
              gcongr with i
              exact hds (ds.get i) (List.get_mem _ _)
          _ = 1 := by simp
    _ = ‖iteratedFDeriv ℝ ds.length f y‖ := mul_one _

private noncomputable def tanDirList {d : ℕ} (β : Fin d → ℕ) :
    List (C87.TangentialSpace d × ℝ) :=
  ((List.finRange d).map fun i => List.replicate (β i) (C87.tangentialUnit i)).flatten

private theorem tanDirList_length {d : ℕ} (β : Fin d → ℕ) :
    (tanDirList β).length = tanMultiOrder β := by
  unfold tanDirList tanMultiOrder
  rw [List.length_flatten, List.map_map]
  have hcomp : ((fun l : List (C87.TangentialSpace d × ℝ) => l.length) ∘
      fun i => List.replicate (β i) (C87.tangentialUnit i)) = β := by
    funext i
    simp
  rw [hcomp]
  simp [Fin.univ_def, Finset.sum]

private theorem tanDirList_norm_le_one {d : ℕ} (β : Fin d → ℕ) :
    ∀ v ∈ tanDirList β, ‖v‖ ≤ 1 := by
  intro v hv
  unfold tanDirList at hv
  rw [List.mem_flatten] at hv
  rcases hv with ⟨l, hl, hvl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨i, _, rfl⟩
  rw [List.mem_replicate.mp hvl |>.2]
  exact norm_tangentialUnit_le_one i

private theorem foldr_replicate_tangentialUnit {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) (f : C87.TangentialSpace d × ℝ → F) :
    (List.replicate k (C87.tangentialUnit i)).foldr (fun v g w => fderiv ℝ g w v) f =
      (C87.partialTangential i)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.foldr_cons, Function.iterate_succ_apply']
      rw [ih]
      rfl

private theorem foldr_tanDirList_eq_partialTangentialMidx {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : Fin d → ℕ) (f : C87.TangentialSpace d × ℝ → F) :
    (tanDirList β).foldr (fun v g w => fderiv ℝ g w v) f = partialTangentialMidx β f := by
  unfold tanDirList partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.foldr_append, List.foldr_cons]
      rw [ih, foldr_replicate_tangentialUnit]

private theorem norm_partialTangentialMidx_le_iteratedFDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : Fin d → ℕ) {f : C87.TangentialSpace d × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (y : C87.TangentialSpace d × ℝ) :
    ‖partialTangentialMidx β f y‖ ≤ ‖iteratedFDeriv ℝ (tanMultiOrder β) f y‖ := by
  rw [← foldr_tanDirList_eq_partialTangentialMidx, ← tanDirList_length β]
  exact norm_foldr_dirDeriv_le_iteratedFDeriv_on (tanDirList β) (tanDirList_norm_le_one β)
    isOpen_univ hf.contDiffOn (Set.mem_univ y)

private theorem norm_partialTangentialMidx_partialChart_le_iteratedFDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : Fin (2 * n - 1) → ℕ) (μ : Fin (2 * n)) {f : C87.ChartSpace n → F}
    (hf : ContDiff ℝ ∞ f) (y : C87.ChartSpace n) :
    ‖partialTangentialMidx β (C87.partialChart μ f) y‖ ≤
      ‖iteratedFDeriv ℝ (tanMultiOrder β + 1) f y‖ := by
  let ds := tanDirList β ++ [C87.chartBasisVec n μ]
  have hlen : ds.length = tanMultiOrder β + 1 := by
    simp [ds, tanDirList_length]
  have hfold : ds.foldr (fun v g w => fderiv ℝ g w v) f =
      partialTangentialMidx β (C87.partialChart μ f) := by
    simp only [ds, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [foldr_tanDirList_eq_partialTangentialMidx]
    rfl
  have hds : ∀ v ∈ ds, ‖v‖ ≤ 1 := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact tanDirList_norm_le_one β v h1
    · rw [List.mem_singleton.mp h2]
      exact norm_chartBasisVec_le_one n μ
  rw [← hfold, ← hlen]
  exact norm_foldr_dirDeriv_le_iteratedFDeriv_on ds hds isOpen_univ hf.contDiffOn (Set.mem_univ y)

private theorem norm_partialTangentialList_le_iteratedFDeriv_on {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin d)) {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {b : C87.TangentialSpace d × ℝ → F} (hb : ContDiffOn ℝ ∞ b U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    ‖partialTangentialList w b y‖ ≤ ‖iteratedFDeriv ℝ w.length b y‖ := by
  let ds := w.map C87.tangentialUnit
  have hlen : ds.length = w.length := List.length_map _
  have hfold : ds.foldr (fun v g z => fderiv ℝ g z v) b = partialTangentialList w b := by
    dsimp only [ds]
    clear hlen
    induction w with
    | nil => rfl
    | cons i tl ih =>
        simp only [List.map_cons, List.foldr_cons, partialTangentialList] at ih ⊢
        rw [ih]
        rfl
  have hds : ∀ v ∈ ds, ‖v‖ ≤ 1 := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, _, rfl⟩
    exact norm_tangentialUnit_le_one i
  rw [← hfold, ← hlen]
  exact norm_foldr_dirDeriv_le_iteratedFDeriv_on ds hds hU hb hy

private theorem tsupport_tildeZeta_shellCutoffZeta_subset_chartCompactBall {n p q : ℕ}
    {fs : familyStanding n p q} {m : ℕ} {σ : ℝ} (hσ : small fs σ) (k : ℕ) :
    tsupport (tildeZeta fs.st.stdSys
        (shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k)) ⊆
      chartCompactBall fs.st.stdSys fs.st.R0 := by
  let zeta_k := shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k
  by_cases hk : k ≤ m
  · have hcs : HasCompactSupport zeta_k := by
      have hsub : Function.support zeta_k ⊆ Metric.closedBall (fs.wSigma σ) (fs.RS * σ) :=
        (subset_tsupport zeta_k).trans
          ((tsupport_shellCutoffZeta_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos m hσ.σ_pos k).trans
            (hσ.shellS_subset_ball_RS.trans Metric.ball_subset_closedBall))
      exact HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (fs.wSigma σ) (fs.RS * σ)) hsub
    have hsub_shell : tsupport zeta_k ⊆ fs.shellS σ :=
      tsupport_shellCutoffZeta_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos m hσ.σ_pos k
    have hsub_Uc : tsupport zeta_k ⊆ fs.st.stdSys.Uc := hsub_shell.trans hσ.shellS_subset_Uc
    have himg_comp : IsCompact (fs.st.stdSys.Ψ '' tsupport zeta_k) :=
      hcs.image_of_continuousOn (fs.st.stdSys.smooth_Ψ.continuousOn.mono hsub_Uc)
    have hsupp_sub : Function.support (tildeZeta fs.st.stdSys zeta_k) ⊆
        fs.st.stdSys.Ψ '' tsupport zeta_k := by
      classical
      intro y hy
      rw [Function.mem_support] at hy
      by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
      · have hne : zeta_k (fs.st.stdSys.Ψinv y) ≠ 0 := by simpa [tildeZeta, hyUc] using hy
        exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport zeta_k (Function.mem_support.mpr hne),
          fs.st.stdSys.right_inv hyUc⟩
      · exact absurd (by simp [tildeZeta, hyUc]) hy
    refine (closure_minimal hsupp_sub himg_comp.isClosed).trans (Set.image_mono ?_)
    exact hsub_shell.trans (hσ.shellS_subset_quarter_R1.trans
      (fs.quarter_R1_subset_half_R0.trans Metric.ball_subset_closedBall))
  · have h0 : zeta_k = 0 := by
      funext z
      simp [zeta_k, shellCutoffZeta, hk]
    change tsupport (tildeZeta fs.st.stdSys zeta_k) ⊆ chartCompactBall fs.st.stdSys fs.st.R0
    rw [h0, tildeZeta_zero]
    simp

private theorem norm_iteratedFDeriv_shellCutoffZeta_le {n p q : ℕ}
    {fs : familyStanding n p q} {m : ℕ} {C_Z : ℕ → ℝ}
    (hC_Z_pos : ∀ r : ℕ, 0 < C_Z r)
    (hZ_sm : ∀ k ≤ m, ContDiff ℝ ∞ (shellCutoffZ (n := n) q fs.cPrime fs.KS m k))
    (hZ_der : ∀ k ≤ m, ∀ (r : ℕ) (u : Cn n),
      ‖iteratedFDeriv ℝ r (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) u‖ ≤ C_Z r)
    {σ : ℝ} (hσ_pos : 0 < σ) {k : ℕ} (hk : k ≤ m) (r : ℕ) (z : Cn n) :
    ‖iteratedFDeriv ℝ r (shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k) z‖ ≤
      C_Z r * (σ ^ r)⁻¹ := by
  let L : Cn n →L[ℝ] Cn n := (σ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Cn n)
  let c : Cn n := -((σ⁻¹ : ℝ) • fs.wSigma σ)
  let Zk := shellCutoffZ (n := n) q fs.cPrime fs.KS m k
  let Zk_shift : Cn n → ℝ := fun y => Zk (y + c)
  have hZk_shift_sm : ContDiff ℝ ∞ Zk_shift :=
    (hZ_sm k hk).comp (contDiff_id.add contDiff_const)
  have hfun : shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k = Zk_shift ∘ L := by
    funext w
    change shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k w = Zk (L w + c)
    simp only [shellCutoffZeta, hk, ↓reduceIte, Zk, L, c, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [smul_sub, sub_eq_add_neg]
  have key := L.iteratedFDeriv_comp_right hZk_shift_sm z (i := r) (by simp)
  have hshift : iteratedFDeriv ℝ r Zk_shift (L z) = iteratedFDeriv ℝ r Zk (L z + c) :=
    iteratedFDeriv_comp_add_right r c (L z)
  rw [hfun, key, hshift]
  have hL_norm : ‖L‖ ≤ σ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun v => ?_
    change ‖(σ⁻¹ : ℝ) • v‖ ≤ σ⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
  calc ‖(iteratedFDeriv ℝ r Zk (L z + c)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ r Zk (L z + c)‖ * ∏ _i : Fin r, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C_Z r * (σ ^ r)⁻¹ := by
        have h1 : ‖iteratedFDeriv ℝ r Zk (L z + c)‖ ≤ C_Z r := hZ_der k hk r (L z + c)
        have h2 : ∏ _i : Fin r, ‖L‖ ≤ (σ ^ r)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hL_norm r
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hC_Z_pos r).le

private theorem contDiffOn_partialTangential {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {g : C87.TangentialSpace d × ℝ → F} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (C87.partialTangential i g) U := by
  intro y hy
  exact (((hg.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem contDiffOn_partialChart {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin (2 * n))
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → F} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (C87.partialChart μ g) U := by
  intro y hy
  exact (((hg.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem contDiffOn_iterate_partialTangential {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) (k : ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {g : C87.TangentialSpace d × ℝ → F} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ ((C87.partialTangential i)^[k] g) U := by
  induction k generalizing g with
  | zero => exact hg
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_partialTangential i hU (ih hg)

private theorem partialTangential_eqOn_of_eqOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → F} (heq : Set.EqOn f g U) :
    Set.EqOn (C87.partialTangential i f) (C87.partialTangential i g) U := by
  intro y hy
  have hev : f =ᶠ[nhds y] g := by
    filter_upwards [hU.mem_nhds hy] with w hw
    exact heq hw
  change fderiv ℝ f y (C87.tangentialUnit i) = fderiv ℝ g y (C87.tangentialUnit i)
  rw [hev.fderiv_eq]

private theorem iterate_partialTangential_eqOn_of_eqOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) (k : ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → F} (heq : Set.EqOn f g U) :
    Set.EqOn ((C87.partialTangential i)^[k] f) ((C87.partialTangential i)^[k] g) U := by
  induction k generalizing f g with
  | zero => exact heq
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact partialTangential_eqOn_of_eqOn i hU (ih heq)

private theorem partialTangential_add_on {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    Set.EqOn (C87.partialTangential i (fun y => f y + g y))
      (fun y => C87.partialTangential i f y + C87.partialTangential i g y) U := by
  intro y hy
  have hdf : DifferentiableAt ℝ f y := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g y := (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  change fderiv ℝ (f + g) y (C87.tangentialUnit i) =
    fderiv ℝ f y (C87.tangentialUnit i) + fderiv ℝ g y (C87.tangentialUnit i)
  rw [(hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv]
  rfl

private theorem iterate_partialTangential_add_on {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) (k : ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    Set.EqOn ((C87.partialTangential i)^[k] (fun y => f y + g y))
      (fun y => (C87.partialTangential i)^[k] f y + (C87.partialTangential i)^[k] g y) U := by
  induction k generalizing f g with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      have heq1 := partialTangential_eqOn_of_eqOn i hU (ih hf hg) hy
      have heq2 := partialTangential_add_on i hU
        (contDiffOn_iterate_partialTangential i m hU hf)
        (contDiffOn_iterate_partialTangential i m hU hg) hy
      exact heq1.trans heq2

private theorem partialTangential_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {b ψ : C87.TangentialSpace d × ℝ → ℂ}
    (hb : ContDiffOn ℝ ∞ b U) (hψ : ContDiffOn ℝ ∞ ψ U) (i : Fin d) :
    Set.EqOn (C87.partialTangential i (fun y => b y * ψ y))
      (fun y => C87.partialTangential i b y * ψ y + b y * C87.partialTangential i ψ y) U := by
  intro y hy
  have hdb : DifferentiableAt ℝ b y := (hb.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdψ : DifferentiableAt ℝ ψ y := (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  change fderiv ℝ (b * ψ) y (C87.tangentialUnit i) =
    C87.partialTangential i b y * ψ y + b y * C87.partialTangential i ψ y
  rw [(hdb.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, C87.partialTangential, smul_eq_mul]
  ring

private noncomputable def foldMidxAuxOn {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    (f : C87.TangentialSpace d × ℝ → ℂ) : C87.TangentialSpace d × ℝ → ℂ :=
  l.foldr (fun j g => (C87.partialTangential j)^[α j] g) f

private theorem contDiffOn_foldMidxAuxOn {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (foldMidxAuxOn l α f) U := by
  induction l with
  | nil => exact hf
  | cons j tl ih => exact contDiffOn_iterate_partialTangential j (α j) hU ih

private theorem foldMidxAuxOn_eqOn_of_eqOn {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn f g U) :
    Set.EqOn (foldMidxAuxOn l α f) (foldMidxAuxOn l α g) U := by
  induction l with
  | nil => exact heq
  | cons j tl ih =>
      exact iterate_partialTangential_eqOn_of_eqOn j (α j) hU ih

private theorem foldMidxAuxOn_add_on {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    Set.EqOn (foldMidxAuxOn l α (fun y => f y + g y))
      (fun y => foldMidxAuxOn l α f y + foldMidxAuxOn l α g y) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons j tl ih =>
      intro y hy
      change (C87.partialTangential j)^[α j] (foldMidxAuxOn tl α (fun w => f w + g w)) y =
        (C87.partialTangential j)^[α j] (foldMidxAuxOn tl α f) y +
          (C87.partialTangential j)^[α j] (foldMidxAuxOn tl α g) y
      have h1 := iterate_partialTangential_eqOn_of_eqOn j (α j) hU ih hy
      have h2 := iterate_partialTangential_add_on j (α j) hU
        (contDiffOn_foldMidxAuxOn tl α hU hf) (contDiffOn_foldMidxAuxOn tl α hU hg) hy
      exact h1.trans h2

private theorem foldMidxAuxOn_congr_of_mem {d : ℕ} {l : List (Fin d)} {α₁ α₂ : Fin d → ℕ}
    (h : ∀ j ∈ l, α₁ j = α₂ j) (f : C87.TangentialSpace d × ℝ → ℂ) :
    foldMidxAuxOn l α₁ f = foldMidxAuxOn l α₂ f := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      change (C87.partialTangential j)^[α₁ j] (foldMidxAuxOn tl α₁ f) =
        (C87.partialTangential j)^[α₂ j] (foldMidxAuxOn tl α₂ f)
      rw [h j List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem j hr)]

private theorem map_sum_congr_of_mem_local {d : ℕ} {l : List (Fin d)} {α₁ α₂ : Fin d → ℕ}
    (h : ∀ j ∈ l, α₁ j = α₂ j) :
    (l.map α₁).sum = (l.map α₂).sum := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h j List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem j hr)]

private theorem norm_foldMidxAuxOn_mul_le {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) :
    ∀ (α : Fin d → ℕ) {b ψ : C87.TangentialSpace d × ℝ → ℂ},
      ContDiffOn ℝ ∞ b U → ContDiffOn ℝ ∞ ψ U →
      ∀ {σ B M : ℝ}, σ ∈ Set.Ioc 0 1 → 0 ≤ B → 0 ≤ M →
      (∀ w : List (Fin d), w.length ≤ (l.map α).sum →
        ∀ y ∈ U, ‖partialTangentialList w b y‖ ≤ B) →
      (∀ γ : Fin d → ℕ, (∀ j ∈ l, γ j ≤ α j) →
        ∀ y ∈ U, ‖foldMidxAuxOn l γ ψ y‖ ≤ M * (σ ^ (l.map γ).sum)⁻¹) →
      ∀ y ∈ U,
      ‖foldMidxAuxOn l α (fun z => b z * ψ z) y‖ ≤
        (2 : ℝ) ^ (l.map α).sum * B * M * (σ ^ (l.map α).sum)⁻¹ := by
  induction l using List.reverseRecOn with
  | nil =>
      intro α b ψ _ _ σ B M _ hB _ hbd_b hbd_ψ y hy
      have hb0 := hbd_b [] (by simp) y hy
      have hψ0 := hbd_ψ α (fun _ h => nomatch h) y hy
      simp only [foldMidxAuxOn, List.foldr_nil, List.map_nil, List.sum_nil, pow_zero, inv_one,
        one_mul, mul_one, norm_mul] at hb0 hψ0 ⊢
      exact mul_le_mul hb0 hψ0 (norm_nonneg _) hB
  | append_singleton init i ih_init =>
      have hnot_mem : i ∉ init := by
        rw [List.nodup_append] at hl
        intro him
        exact hl.2.2 i him i (List.mem_singleton_self i) rfl
      have hnd_init : init.Nodup := (List.nodup_append.mp hl).1
      have ih := ih_init hnd_init
      intro α
      suffices hstep : ∀ (k : ℕ) (α' : Fin d → ℕ), α' i = k →
          (∀ j ∈ init, α' j = α j) →
          ∀ {b ψ : C87.TangentialSpace d × ℝ → ℂ},
            ContDiffOn ℝ ∞ b U → ContDiffOn ℝ ∞ ψ U →
            ∀ {σ B M : ℝ}, σ ∈ Set.Ioc 0 1 → 0 ≤ B → 0 ≤ M →
            (∀ w : List (Fin d), w.length ≤ ((init ++ [i]).map α').sum →
              ∀ y ∈ U, ‖partialTangentialList w b y‖ ≤ B) →
            (∀ γ : Fin d → ℕ, (∀ j ∈ init ++ [i], γ j ≤ α' j) →
              ∀ y ∈ U, ‖foldMidxAuxOn (init ++ [i]) γ ψ y‖ ≤
                M * (σ ^ ((init ++ [i]).map γ).sum)⁻¹) →
            ∀ y ∈ U,
            ‖foldMidxAuxOn (init ++ [i]) α' (fun z => b z * ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α').sum * B * M *
                (σ ^ ((init ++ [i]).map α').sum)⁻¹ by
        intro b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y hy
        exact hstep (α i) α rfl (fun _ _ => rfl) hb hψ hσ hB hM hbd_b hbd_ψ y hy
      intro k
      induction k with
      | zero =>
          intro α' hα'0 _ b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y hy
          have hsum_eq : ((init ++ [i]).map α').sum = (init.map α').sum := by
            simp [hα'0]
          have hfold_eq : foldMidxAuxOn (init ++ [i]) α' (fun z => b z * ψ z) =
              foldMidxAuxOn init α' (fun z => b z * ψ z) := by
            simp [foldMidxAuxOn, List.foldr_append, hα'0]
          rw [hsum_eq, hfold_eq]
          refine ih α' hb hψ hσ hB hM (fun w hw z hz => hbd_b w (hsum_eq ▸ hw) z hz)
            (fun γ hγ z hz => ?_) y hy
          classical
          let γ₀ : Fin d → ℕ := Function.update γ i 0
          have hγ₀_init : ∀ j ∈ init, γ₀ j = γ j := fun j hj =>
            Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) 0 γ
          have hγ₀_le : ∀ j ∈ init ++ [i], γ₀ j ≤ α' j := by
            intro j hj
            rcases List.mem_append.mp hj with hj_in | hj_i
            · rw [hγ₀_init j hj_in]
              exact hγ j hj_in
            · rw [List.mem_singleton.mp hj_i]
              simp [γ₀, hα'0]
          have hf_eq : foldMidxAuxOn init γ ψ = foldMidxAuxOn (init ++ [i]) γ₀ ψ := by
            rw [← foldMidxAuxOn_congr_of_mem hγ₀_init ψ]
            simp [foldMidxAuxOn, List.foldr_append, γ₀]
          have hs_eq : (init.map γ).sum = ((init ++ [i]).map γ₀).sum := by
            rw [← map_sum_congr_of_mem_local hγ₀_init]
            simp [γ₀]
          rw [hf_eq, hs_eq]
          exact hbd_ψ γ₀ hγ₀_le z hz
      | succ m ihm =>
          intro α' hα's hα'_init b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y hy
          classical
          let α₀ : Fin d → ℕ := Function.update α' i m
          have hα₀_i : α₀ i = m := Function.update_self i m α'
          have hα₀_init : ∀ j ∈ init, α₀ j = α' j := fun j hj =>
            Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) m α'
          have hsum_succ : ((init ++ [i]).map α').sum = ((init ++ [i]).map α₀).sum + 1 := by
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              hα's, hα₀_i]
            rw [map_sum_congr_of_mem_local hα₀_init]
            omega
          have hsplit : foldMidxAuxOn (init ++ [i]) α' (fun z => b z * ψ z) y =
              foldMidxAuxOn (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y +
                foldMidxAuxOn (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y := by
            have h1 : foldMidxAuxOn (init ++ [i]) α' (fun z => b z * ψ z) =
                foldMidxAuxOn init α'
                  ((C87.partialTangential i)^[m + 1] (fun z => b z * ψ z)) := by
              simp [foldMidxAuxOn, List.foldr_append, hα's]
            have h2 : Set.EqOn ((C87.partialTangential i)^[m + 1] (fun z => b z * ψ z))
                (fun z => (C87.partialTangential i)^[m]
                    (fun w => C87.partialTangential i b w * ψ w) z +
                  (C87.partialTangential i)^[m]
                    (fun w => b w * C87.partialTangential i ψ w) z) U := by
              intro z hz
              rw [Function.iterate_succ_apply]
              have hstep1 := iterate_partialTangential_eqOn_of_eqOn i m hU
                (partialTangential_mul_on hU hb hψ i) hz
              have hstep2 := iterate_partialTangential_add_on i m hU
                ((contDiffOn_partialTangential i hU hb).mul hψ)
                (hb.mul (contDiffOn_partialTangential i hU hψ)) hz
              exact hstep1.trans hstep2
            rw [h1]
            have h3 := foldMidxAuxOn_eqOn_of_eqOn init α' hU h2 hy
            have h4 := foldMidxAuxOn_add_on init α' hU
              (contDiffOn_iterate_partialTangential i m hU
                ((contDiffOn_partialTangential i hU hb).mul hψ))
              (contDiffOn_iterate_partialTangential i m hU
                (hb.mul (contDiffOn_partialTangential i hU hψ))) hy
            have h5 : foldMidxAuxOn init α'
                  ((C87.partialTangential i)^[m] (fun w => C87.partialTangential i b w * ψ w)) =
                foldMidxAuxOn (init ++ [i]) α₀ (fun w => C87.partialTangential i b w * ψ w) := by
              rw [← foldMidxAuxOn_congr_of_mem hα₀_init]
              simp [foldMidxAuxOn, List.foldr_append, hα₀_i]
            have h6 : foldMidxAuxOn init α'
                  ((C87.partialTangential i)^[m] (fun w => b w * C87.partialTangential i ψ w)) =
                foldMidxAuxOn (init ++ [i]) α₀ (fun w => b w * C87.partialTangential i ψ w) := by
              rw [← foldMidxAuxOn_congr_of_mem hα₀_init]
              simp [foldMidxAuxOn, List.foldr_append, hα₀_i]
            rw [h3, h4, h5, h6]
          have ht1 : ‖foldMidxAuxOn (init ++ [i]) α₀
              (fun z => C87.partialTangential i b z * ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
            have hb1 := ihm α₀ hα₀_i (fun j hj => (hα₀_init j hj).trans (hα'_init j hj))
              (contDiffOn_partialTangential i hU hb) hψ hσ hB hM
              (fun w hw z hz => by
                have hpl : partialTangentialList w (C87.partialTangential i b) =
                    partialTangentialList (w ++ [i]) b := by
                  simp [partialTangentialList, List.foldr_append]
                rw [hpl]
                exact hbd_b (w ++ [i])
                  (by rw [List.length_append, List.length_singleton, hsum_succ]; omega) z hz)
              (fun γ hγ z hz => hbd_ψ γ (fun j hj => by
                rcases List.mem_append.mp hj with hj_in | hj_i
                · exact (hγ j hj).trans (by rw [hα₀_init j hj_in])
                · rcases List.mem_singleton.mp hj_i with rfl
                  have := hγ j hj
                  omega) z hz) y hy
            have hσ_pos : 0 < σ := hσ.1
            have hσ_inv_le : (σ ^ ((init ++ [i]).map α₀).sum)⁻¹ ≤
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
              rw [inv_le_inv₀ (pow_pos hσ_pos _) (pow_pos hσ_pos _), pow_succ]
              exact mul_le_of_le_one_right (pow_nonneg hσ_pos.le _) hσ.2
            exact hb1.trans (mul_le_mul_of_nonneg_left hσ_inv_le (by positivity))
          have ht2 : ‖foldMidxAuxOn (init ++ [i]) α₀
              (fun z => b z * C87.partialTangential i ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
            have hσ_pos : 0 < σ := hσ.1
            have hb2 := ihm α₀ hα₀_i (fun j hj => (hα₀_init j hj).trans (hα'_init j hj))
              hb (contDiffOn_partialTangential i hU hψ) hσ hB
              (mul_nonneg hM (inv_nonneg.mpr hσ_pos.le))
              (fun w hw z hz => hbd_b w (by rw [hsum_succ]; omega) z hz)
              (fun γ hγ z hz => by
                let γ₁ : Fin d → ℕ := Function.update γ i (γ i + 1)
                have hγ₁_init : ∀ j ∈ init, γ₁ j = γ j := fun j hj =>
                  Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) _ γ
                have hγ₁_le : ∀ j ∈ init ++ [i], γ₁ j ≤ α' j := by
                  intro j hj
                  rcases List.mem_append.mp hj with hj_in | hj_i
                  · rw [hγ₁_init j hj_in, ← hα₀_init j hj_in]
                    exact hγ j hj
                  · rcases List.mem_singleton.mp hj_i with rfl
                    have := hγ j hj
                    simp only [γ₁, Function.update_self, hα's]
                    rw [hα₀_i] at this
                    omega
                have hf_eq : foldMidxAuxOn (init ++ [i]) γ (C87.partialTangential i ψ) =
                    foldMidxAuxOn (init ++ [i]) γ₁ ψ := by
                  have h1 : foldMidxAuxOn (init ++ [i]) γ (C87.partialTangential i ψ) =
                      foldMidxAuxOn init γ
                        ((C87.partialTangential i)^[γ i] (C87.partialTangential i ψ)) := by
                    simp [foldMidxAuxOn, List.foldr_append]
                  have h2 : foldMidxAuxOn (init ++ [i]) γ₁ ψ =
                      foldMidxAuxOn init γ₁ ((C87.partialTangential i)^[γ i + 1] ψ) := by
                    simp [foldMidxAuxOn, List.foldr_append, γ₁]
                  rw [h1, h2, ← Function.iterate_succ_apply]
                  exact foldMidxAuxOn_congr_of_mem (fun j hj => (hγ₁_init j hj).symm) _
                have hs_eq : ((init ++ [i]).map γ₁).sum = ((init ++ [i]).map γ).sum + 1 := by
                  simp only [List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton, γ₁, Function.update_self]
                  rw [map_sum_congr_of_mem_local hγ₁_init]
                  omega
                rw [hf_eq]
                calc ‖foldMidxAuxOn (init ++ [i]) γ₁ ψ z‖
                    ≤ M * (σ ^ ((init ++ [i]).map γ₁).sum)⁻¹ := hbd_ψ γ₁ hγ₁_le z hz
                  _ = M * σ⁻¹ * (σ ^ ((init ++ [i]).map γ).sum)⁻¹ := by
                      rw [hs_eq, pow_succ, mul_inv]
                      ring) y hy
            calc ‖foldMidxAuxOn (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖
                ≤ (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * (M * σ⁻¹) *
                    (σ ^ ((init ++ [i]).map α₀).sum)⁻¹ := hb2
              _ = (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
                  rw [pow_succ, mul_inv]
                  ring
          rw [hsplit, hsum_succ]
          calc ‖foldMidxAuxOn (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y +
                foldMidxAuxOn (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖
              ≤ ‖foldMidxAuxOn (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y‖ +
                  ‖foldMidxAuxOn (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖ :=
                norm_add_le _ _
            _ ≤ (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ +
                  (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := add_le_add ht1 ht2
            _ = (2 : ℝ) ^ (((init ++ [i]).map α₀).sum + 1) * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
                rw [pow_succ]
                ring

private theorem finRange_map_sum_eq_tanMultiOrder_local {d : ℕ} (β : Fin d → ℕ) :
    ((List.finRange d).map β).sum = tanMultiOrder β := by
  simp [tanMultiOrder, Fin.univ_def, Finset.sum]

private theorem norm_partialTangentialMidx_mul_le_on {d : ℕ} (β : Fin d → ℕ)
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {b ψ : C87.TangentialSpace d × ℝ → ℂ}
    (hb : ContDiffOn ℝ ∞ b U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {σ B M : ℝ} (hσ : σ ∈ Set.Ioc 0 1) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbd_b : ∀ w : List (Fin d), w.length ≤ tanMultiOrder β →
      ∀ y ∈ U, ‖partialTangentialList w b y‖ ≤ B)
    (hbd_ψ : ∀ γ : Fin d → ℕ, tanMultiOrder γ ≤ tanMultiOrder β →
      ∀ y ∈ U, ‖partialTangentialMidx γ ψ y‖ ≤ M * (σ ^ tanMultiOrder γ)⁻¹)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    ‖partialTangentialMidx β (fun z => b z * ψ z) y‖ ≤
      (2 : ℝ) ^ tanMultiOrder β * B * M * (σ ^ tanMultiOrder β)⁻¹ := by
  have hsum : ((List.finRange d).map β).sum = tanMultiOrder β :=
    finRange_map_sum_eq_tanMultiOrder_local β
  have hfold_eq : partialTangentialMidx β (fun z => b z * ψ z) y =
      foldMidxAuxOn (List.finRange d) β (fun z => b z * ψ z) y := rfl
  rw [hfold_eq, ← hsum]
  exact norm_foldMidxAuxOn_mul_le (List.finRange d) (List.nodup_finRange d) hU β hb hψ hσ hB hM
    (fun w hw z hz => hbd_b w (hsum ▸ hw) z hz)
    (fun γ hγ z hz => by
      have hγ_sum : ((List.finRange d).map γ).sum = tanMultiOrder γ :=
        finRange_map_sum_eq_tanMultiOrder_local γ
      have hle : tanMultiOrder γ ≤ tanMultiOrder β :=
        Finset.sum_le_sum fun j _ => hγ j (List.mem_finRange j)
      have hfold_γ : foldMidxAuxOn (List.finRange d) γ ψ z = partialTangentialMidx γ ψ z := rfl
      rw [hfold_γ, hγ_sum]
      exact hbd_ψ γ hle z hz) y hy

private theorem add_mem_sigmaClass_fixed_center {n : ℕ} {σ Λ₀ M₁ M₂ : ℝ} {N : ℕ}
    {x₀' : C87.TangentialSpace (2 * n - 1)} {f g : C87.ChartSpace n → ℂ}
    (hf : f ∈ sigmaClass (n := n) σ Λ₀ M₁ N)
    (hg : g ∈ sigmaClass (n := n) σ Λ₀ M₂ N)
    (hsupp_f : tsupport f ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ)
    (hsupp_g : tsupport g ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ) :
    (fun y => f y + g y) ∈ sigmaClass (n := n) σ Λ₀ (M₁ + M₂) N := by
  rcases hf with ⟨hn, hσ, hΛ₀, hM₁, hsm_f, hcs_f, _, hbd_f⟩
  rcases hg with ⟨_, _, _, hM₂, hsm_g, hcs_g, _, hbd_g⟩
  have hts_add : tsupport (fun y => f y + g y) ⊆ tsupport f ∪ tsupport g := tsupport_add f g
  refine ⟨hn, hσ, hΛ₀, add_pos hM₁ hM₂, hsm_f.add hsm_g, hcs_f.add hcs_g,
    ⟨x₀', hts_add.trans (Set.union_subset hsupp_f hsupp_g)⟩, fun β hβ y => ?_⟩
  rw [partialTangentialMidx_add β hsm_f hsm_g]
  calc ‖partialTangentialMidx β f y + partialTangentialMidx β g y‖
      ≤ ‖partialTangentialMidx β f y‖ + ‖partialTangentialMidx β g y‖ := norm_add_le _ _
    _ ≤ M₁ * (σ ^ tanMultiOrder β)⁻¹ + M₂ * (σ ^ tanMultiOrder β)⁻¹ :=
        add_le_add (hbd_f β hβ y) (hbd_g β hβ y)
    _ = (M₁ + M₂) * (σ ^ tanMultiOrder β)⁻¹ := by ring

private theorem sum_mem_sigmaClass_fixed_center {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {σ Λ₀ M₀ : ℝ} {N : ℕ} {x₀' : C87.TangentialSpace (2 * n - 1)}
    {f : ι → C87.ChartSpace n → ℂ}
    (hf : ∀ i : ι, f i ∈ sigmaClass (n := n) σ Λ₀ M₀ N)
    (hsupp : ∀ i : ι, tsupport (f i) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ) :
    (fun y => ∑ i : ι, f i y) ∈
      sigmaClass (n := n) σ Λ₀ ((Fintype.card ι : ℝ) * M₀) N := by
  have h1 : ∀ (s : Finset ι), s.Nonempty →
      (fun y => ∑ i ∈ s, f i y) ∈
        sigmaClass (n := n) σ Λ₀ ((s.card : ℝ) * M₀) N ∧
      tsupport (fun y => ∑ i ∈ s, f i y) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
    intro s
    refine Finset.cons_induction
      (fun hs => False.elim (Finset.not_nonempty_empty hs))
      (fun a s ha ih _ => ?_) s
    by_cases hs_ne : s.Nonempty
    · have ih' := ih hs_ne
      have hadd := add_mem_sigmaClass_fixed_center (hf a) ih'.1 (hsupp a) ih'.2
      have hsum_eq : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y
        rw [Finset.sum_cons]
      have hcard : ((Finset.cons a s ha).card : ℝ) * M₀ = M₀ + (s.card : ℝ) * M₀ := by
        rw [Finset.card_cons]
        push_cast
        ring
      rw [hsum_eq, hcard]
      refine ⟨hadd, ?_⟩
      exact (tsupport_add _ _).trans (Set.union_subset (hsupp a) ih'.2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simpa using ⟨hf a, hsupp a⟩
  simpa using (h1 Finset.univ Finset.univ_nonempty).1

private theorem tsupport_sum_subset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α → β) (U : Set α)
    (h : ∀ i ∈ s, tsupport (f i) ⊆ U) :
    tsupport (fun x => ∑ i ∈ s, f i x) ⊆ U := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro x hx
      simp [tsupport] at hx
  | @insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (tsupport_add _ _).trans (Set.union_subset (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem exists_partialTangentialList_bound_on_chartCompactBall {n p q : ℕ}
    (st : standing n p q) {b : C87.ChartSpace n → ℂ}
    (hb : ContDiffOn ℝ ∞ b (st.stdSys.Ψ '' st.stdSys.Uc)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
      ∀ y ∈ chartCompactBall st.stdSys st.R0, ‖partialTangentialList w b y‖ ≤ B := by
  have hsub : chartCompactBall st.stdSys st.R0 ⊆ st.stdSys.Ψ '' st.stdSys.Uc :=
    chartCompactBall_subset_image_Uc st
  have hcomp : IsCompact (chartCompactBall st.stdSys st.R0) :=
    standing_isCompact_chartCompactBall st
  have hbd_r : ∀ r : ℕ, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ y ∈ chartCompactBall st.stdSys st.R0, ‖iteratedFDeriv ℝ r b y‖ ≤ B_r := by
    intro r
    have hcont : ContinuousOn (fun y => iteratedFDeriv ℝ r b y)
        (chartCompactBall st.stdSys st.R0) := by
      intro y hy
      exact ((hb.contDiffAt (st.stdSys.isOpen_image.mem_nhds (hsub hy))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨B_r, hB_r⟩ := hcomp.exists_bound_of_continuousOn hcont
    exact ⟨max B_r 0, le_max_right _ _, fun y hy => (hB_r y hy).trans (le_max_left _ _)⟩
  choose B_r hB_r_nn hB_r_bd using hbd_r
  refine ⟨∑ r ∈ Finset.range (N + 1), B_r r,
    Finset.sum_nonneg fun r _ => hB_r_nn r, fun w hw y hy => ?_⟩
  have h1 := norm_partialTangentialList_le_iteratedFDeriv_on w st.stdSys.isOpen_image hb (hsub hy)
  have h2 : ‖iteratedFDeriv ℝ w.length b y‖ ≤ B_r w.length := hB_r_bd w.length y hy
  have h3 : B_r w.length ≤ ∑ r ∈ Finset.range (N + 1), B_r r :=
    Finset.single_le_sum (f := B_r) (s := Finset.range (N + 1)) (a := w.length)
      (fun r _ => hB_r_nn r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
  exact h1.trans (h2.trans h3)

private theorem step7_const_bounds {n p q : ℕ} (fs : familyStanding n p q)
    (ops : NormalAlgebraMatrixData n p q)
    (hops : ops.SmoothOn (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) :
    ∃ K : ℕ → ℝ,
      (∀ N : ℕ, 1 ≤ K N) ∧
      (∀ (N : ℕ),
        (∀ (i : Fin (2 * n - 1)) (a b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w (fun z => ops.A i z a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (i : Fin (2 * n - 1)) (a b : FormIdx n p (q - 1)),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w (fun z => ops.AFlat i z a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w (fun z => ops.D1 i z a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w (fun z => ops.D2 i z a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w
                (fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS1 n p q a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w
                (fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q a b) y‖ ≤
                K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (μ : Fin (2 * n)) (i : Fin (2 * n - 1))
          (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w
                (fun z => ops.D2 i z a b *
                  ((fs.st.stdSys.tildeKappa z *
                    C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ))
                y‖ ≤ K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) ∧
        (∀ (μ : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
          ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
            ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
              ‖partialTangentialList w
                (fun z => ((fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q a b) *
                  ((fs.st.stdSys.tildeKappa z *
                    C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ))
                y‖ ≤ K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N))) := by
  let U_im := fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
  have haFn_cd : ContDiffOn ℝ ∞ (fun z => (fs.st.stdSys.aFn z : ℂ)) U_im :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_aFn
  have hkInv_cd : ∀ μ : Fin (2 * n),
      ContDiffOn ℝ ∞ (fun z => ((fs.st.stdSys.tildeKappa z *
        C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ)) U_im := by
    intro μ
    have hinv : ContDiffOn ℝ ∞ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) U_im :=
      fs.st.stdSys.contDiffOn_tildeKappa.inv fun z hz =>
        (fs.st.stdSys.tildeKappa_pos hz).ne'
    have hpc : ContDiffOn ℝ ∞
        (C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹)) U_im :=
      contDiffOn_partialChart μ fs.st.stdSys.isOpen_image hinv
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (fs.st.stdSys.contDiffOn_tildeKappa.mul hpc)
  have hA_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (i : Fin (2 * n - 1)) (a b : FormIdx n p q) (w : List (Fin (2 * n - 1))),
        w.length ≤ N → ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w (fun z => ops.A i z a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using fun (p' : Fin (2 * n - 1) × FormIdx n p q × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (hops.2.2.2.2.1 p'.1 p'.2.1 p'.2.2) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun i a b w hw y hy => ?_⟩
    exact (hB_i_bd (i, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (i, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have hAFlat_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (i : Fin (2 * n - 1)) (a b : FormIdx n p (q - 1)) (w : List (Fin (2 * n - 1))),
        w.length ≤ N → ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w (fun z => ops.AFlat i z a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using
        fun (p' : Fin (2 * n - 1) × FormIdx n p (q - 1) × FormIdx n p (q - 1)) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (hops.2.2.2.2.2.2.2.2.1 p'.1 p'.2.1 p'.2.2) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun i a b w hw y hy => ?_⟩
    exact (hB_i_bd (i, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (i, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have hD1_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q)
        (w : List (Fin (2 * n - 1))), w.length ≤ N →
        ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w (fun z => ops.D1 i z a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using
        fun (p' : Fin (2 * n - 1) × FormIdx n p (q + 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (hops.1 p'.1 p'.2.1 p'.2.2) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun i a b w hw y hy => ?_⟩
    exact (hB_i_bd (i, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (i, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have hD2_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q)
        (w : List (Fin (2 * n - 1))), w.length ≤ N →
        ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w (fun z => ops.D2 i z a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using
        fun (p' : Fin (2 * n - 1) × FormIdx n p (q - 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (hops.2.2.1 p'.1 p'.2.1 p'.2.2) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun i a b w hw y hy => ?_⟩
    exact (hB_i_bd (i, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (i, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have haS1_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (a : FormIdx n p (q + 1)) (b : FormIdx n p q) (w : List (Fin (2 * n - 1))),
        w.length ≤ N → ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w
            (fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS1 n p q a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using fun (p' : FormIdx n p (q + 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (b := fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS1 n p q p'.1 p'.2)
        (haFn_cd.mul contDiffOn_const) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun a b w hw y hy => ?_⟩
    exact (hB_i_bd (a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have haS2_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q) (w : List (Fin (2 * n - 1))),
        w.length ≤ N → ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w
            (fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q a b) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using fun (p' : FormIdx n p (q - 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (b := fun z => (fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q p'.1 p'.2)
        (haFn_cd.mul contDiffOn_const) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun a b w hw y hy => ?_⟩
    exact (hB_i_bd (a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have hD2k_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (μ : Fin (2 * n)) (i : Fin (2 * n - 1))
        (a : FormIdx n p (q - 1)) (b : FormIdx n p q) (w : List (Fin (2 * n - 1))),
        w.length ≤ N → ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w
            (fun z => ops.D2 i z a b *
              ((fs.st.stdSys.tildeKappa z *
                C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ)) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using
        fun (p' : Fin (2 * n) × Fin (2 * n - 1) × FormIdx n p (q - 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (b := fun z => ops.D2 p'.2.1 z p'.2.2.1 p'.2.2.2 *
          ((fs.st.stdSys.tildeKappa z *
            C87.partialChart p'.1 (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ))
        ((hops.2.2.1 p'.2.1 p'.2.2.1 p'.2.2.2).mul (hkInv_cd p'.1)) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun μ i a b w hw y hy => ?_⟩
    exact (hB_i_bd (μ, i, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (μ, i, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  have haS2k_bd : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (μ : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q)
        (w : List (Fin (2 * n - 1))), w.length ≤ N →
        ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖partialTangentialList w
            (fun z => ((fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q a b) *
              ((fs.st.stdSys.tildeKappa z *
                C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ)) y‖ ≤ B := by
    intro N
    choose B_i hB_i_nn hB_i_bd using
        fun (p' : Fin (2 * n) × FormIdx n p (q - 1) × FormIdx n p q) =>
      exists_partialTangentialList_bound_on_chartCompactBall fs.st
        (b := fun z => ((fs.st.stdSys.aFn z : ℂ) * normalMatrixS2 n p q p'.2.1 p'.2.2) *
          ((fs.st.stdSys.tildeKappa z *
            C87.partialChart p'.1 (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ))
        ((haFn_cd.mul contDiffOn_const).mul (hkInv_cd p'.1)) N
    refine ⟨∑ p', B_i p', Finset.sum_nonneg fun p' _ => hB_i_nn p', fun μ a b w hw y hy => ?_⟩
    exact (hB_i_bd (μ, a, b) w hw y hy).trans
      (Finset.single_le_sum (f := B_i) (s := Finset.univ) (a := (μ, a, b))
        (fun p' _ => hB_i_nn p') (Finset.mem_univ _))
  choose B_A hB_A_nn hB_A using hA_bd
  choose B_AF hB_AF_nn hB_AF using hAFlat_bd
  choose B_D1 hB_D1_nn hB_D1 using hD1_bd
  choose B_D2 hB_D2_nn hB_D2 using hD2_bd
  choose B_S1 hB_S1_nn hB_S1 using haS1_bd
  choose B_S2 hB_S2_nn hB_S2 using haS2_bd
  choose B_D2k hB_D2k_nn hB_D2k using hD2k_bd
  choose B_S2k hB_S2k_nn hB_S2k using haS2k_bd
  let B_tot : ℕ → ℝ := fun N =>
    1 + B_A N + B_AF N + B_D1 N + B_D2 N + B_S1 N + B_S2 N + B_D2k N + B_S2k N
  let K : ℕ → ℝ := fun N => max 1 ((4 * (n : ℝ)) * (2 : ℝ) ^ N * B_tot N)
  have hden_pos : ∀ N : ℕ, 0 < (4 * (n : ℝ)) * (2 : ℝ) ^ N := by
    intro N
    have hn0 : (0 : ℝ) < n := by
      have := fs.two_le_n
      positivity
    positivity
  have hB_le_K : ∀ (N : ℕ) {x : ℝ}, x ≤ B_tot N →
      x ≤ K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N) := by
    intro N x hx
    rw [le_div_iff₀ (hden_pos N)]
    calc x * ((4 * (n : ℝ)) * (2 : ℝ) ^ N)
        ≤ B_tot N * ((4 * (n : ℝ)) * (2 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_right hx (hden_pos N).le
      _ = (4 * (n : ℝ)) * (2 : ℝ) ^ N * B_tot N := by ring
      _ ≤ K N := le_max_right _ _
  refine ⟨K, fun N => le_max_left _ _, fun N => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i a b w hw y hy
    exact (hB_A N i a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_AF_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro i a b w hw y hy
    exact (hB_AF N i a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro i a b w hw y hy
    exact (hB_D1 N i a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro i a b w hw y hy
    exact (hB_D2 N i a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D1_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro a b w hw y hy
    exact (hB_S1 N a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S2_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro a b w hw y hy
    exact (hB_S2 N a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_D2k_nn N; have := hB_S2k_nn N
      linarith))
  · intro μ i a b w hw y hy
    exact (hB_D2k N μ i a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_S2k_nn N
      linarith))
  · intro μ a b w hw y hy
    exact (hB_S2k N μ a b w hw y hy).trans (hB_le_K N (by
      dsimp [B_tot]
      have := hB_A_nn N; have := hB_AF_nn N; have := hB_D1_nn N; have := hB_D2_nn N
      have := hB_S1_nn N; have := hB_S2_nn N; have := hB_D2k_nn N
      linarith))

/-- [c83:aux:W9-cutoff-chain] Existence of the nested shell cutoff chain `ζ₀, …, ζ_m ∈ C_c^∞(S_σ)` with `[0, 1]` values, `ζ_m = 1` on `S^{in}_σ`, `ζ_{k-1} = 1` near `supp ζ_k`, `supp ζ̃_k ⊆ Ψ(B_{R₁/4}) ⊆ {θ = 1}`, `|∇_y ζ̃_k| ≤ M₁ σ⁻¹`, and admissible sequence `M_N > 0` placing `ζ̃_k`, `σ ∂_{y_i} ζ̃_k`, and their fixed chart-coefficient multiples into `𝒞(σ, Λ₀, M_N, N)`. -/
theorem cutoffChain {n p q : ℕ} (fs : familyStanding n p q) (m : ℕ)
    (ops : NormalAlgebraMatrixData n p q)
    (hops : ops.SmoothOn (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) :
    ∃ M : ℕ → ℝ,
      (∀ N : ℕ, 0 < M N) ∧
      ∀ {σ : ℝ}, small fs σ →
        ∃ zeta : ℕ → Cn n → ℝ,
          (∀ k ≤ m, ContDiff ℝ ∞ (zeta k)) ∧
          (∀ k ≤ m, HasCompactSupport (zeta k)) ∧
          (∀ k ≤ m, tsupport (zeta k) ⊆ fs.shellS σ) ∧
          (∀ k z, 0 ≤ zeta k z) ∧
          (∀ k z, zeta k z ≤ 1) ∧
          (∀ k, m < k → zeta k = 0) ∧
          (∀ z ∈ fs.shellSIn σ, zeta m z = 1) ∧
          (∀ k, 1 ≤ k → k ≤ m →
            ∃ U : Set (Cn n), IsOpen U ∧ tsupport (zeta k) ⊆ U ∧
              ∀ z ∈ U, zeta (k - 1) z = 1) ∧
          (∀ k ≤ m,
            tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
              fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4)) ∧
          (∀ theta : C87.ChartSpace n → ℝ,
            (∀ y ∈ fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (fs.st.R1 / 2),
              theta y = 1) →
            ∀ k ≤ m, ∀ y ∈ tsupport (tildeZeta fs.st.stdSys (zeta k)), theta y = 1) ∧
          (∀ k ≤ m, ∀ N : ℕ,
            tildeZeta fs.st.stdSys (zeta k) ∈
              sigmaClassReal σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ (μ : Fin (2 * n)) (N : ℕ),
            (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ∈
              sigmaClassReal σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ y : C87.ChartSpace n,
            Real.sqrt
                (∑ μ : Fin (2 * n),
                  (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2) ≤
              M 1 * σ⁻¹) ∧
          (∀ (N : ℕ) {b : C87.ChartSpace n → ℂ} {B : ℝ},
            0 < B →
            ContDiffOn ℝ ∞ b (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) →
            (∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
              ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
                ‖partialTangentialList w b y‖ ≤ B) →
            ∀ k ≤ m,
              (fun y => b y * (tildeZeta fs.st.stdSys (zeta k) y : ℂ)) ∈
                sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS)
                  ((2 : ℝ) ^ N * B * M N) N ∧
              ∀ μ : Fin (2 * n),
                (fun y =>
                  b y *
                    ((σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)) ∈
                  sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS)
                    ((2 : ℝ) ^ N * B * M N) N) ∧
          (∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
            (fun y =>
              ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
                ops.A i y) ∈
              sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
            (fun y =>
              ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
                ops.AFlat i y) ∈
              sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ N : ℕ,
            (fun y =>
              (σ : ℂ) •
                commSymbol1 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
              sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ N : ℕ,
            (fun y =>
              (σ : ℂ) •
                commSymbol2 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
              sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
          (∀ k ≤ m, ∀ N : ℕ,
            (fun y =>
              ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
                (commSymbol2 fs.st.stdSys ops
                  (fun w =>
                    (fs.st.stdSys.tildeKappa w)⁻¹ *
                      tildeZeta fs.st.stdSys (zeta k) w) y).conjTranspose) ∈
              sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) := by
  -- Step 1: Properties of shellCutoffA and shellCutoffB (d = 1 / (8 * (m + 1)))
  have step1_AB :
      (∀ k ≤ m, ∀ ρ : ℝ,
        ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m ≤ ρ ∧
          ρ ≤ (9 / 4 : ℝ) + 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m →
            shellCutoffA m k ρ = 1) ∧
        (shellCutoffA m k ρ ≠ 0 →
          (3 / 2 : ℝ) < ρ ∧ ρ < (5 / 2 : ℝ))) ∧
      (∀ k ≤ m, ∀ ρ : ℝ,
        (ρ ≤ fs.KS - 1 / 2 + 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m →
          shellCutoffB fs.KS m k ρ = 1) ∧
        (0 ≤ ρ → shellCutoffB fs.KS m k ρ ≠ 0 → ρ < fs.KS)) :=
    ⟨fun _ _ _ => ⟨fun ⟨h1, h2⟩ => shellCutoffA_eq_one h1 h2, shellCutoffA_support⟩,
     fun _ _ _ => ⟨shellCutoffB_eq_one, fun _ => shellCutoffB_support⟩⟩
  -- Step 2 (σ-independent): Z_k = shellCutoffZ (n := n) q fs.cPrime fs.KS m k is C^∞_c with uniform C^r bounds C_Z
  have step2_Z :
      ∃ C_Z : ℕ → ℝ,
        (∀ r : ℕ, 0 < C_Z r) ∧
        (∀ k ≤ m, ContDiff ℝ ∞ (shellCutoffZ (n := n) q fs.cPrime fs.KS m k)) ∧
        (∀ k ≤ m, HasCompactSupport (shellCutoffZ (n := n) q fs.cPrime fs.KS m k)) ∧
        (∀ k ≤ m, ∀ (r : ℕ) (u : Cn n),
          ‖iteratedFDeriv ℝ r (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) u‖ ≤ C_Z r) := by
    have hsm : ∀ k ≤ m, ContDiff ℝ ∞ (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) :=
      fun k _ => contDiff_shellCutoffZ q fs.cPrime_pos fs.two_le_KS m k
    have hcs : ∀ k ≤ m, HasCompactSupport (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) :=
      fun k _ => hasCompactSupport_shellCutoffZ q fs.hq_lt_n.le fs.cPrime_pos fs.two_le_KS m k
    have hbd_k : ∀ k : ℕ, ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Cn n,
        ‖iteratedFDeriv ℝ r (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) u‖ ≤ C := by
      intro k r
      have hsm_k : ContDiff ℝ ∞ (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) :=
        contDiff_shellCutoffZ q fs.cPrime_pos fs.two_le_KS m k
      have hts_k : tsupport (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) ⊆
          Metric.closedBall (0 : Cn n) fs.RS :=
        tsupport_shellCutoffZ_subset q fs.hq_lt_n.le fs.cPrime_pos fs.two_le_KS m k
      let K_ball : Set (Cn n) := Metric.closedBall (0 : Cn n) fs.RS
      have hKc : IsCompact K_ball := isCompact_closedBall 0 fs.RS
      have hcont : ContinuousOn
          (fun u => iteratedFDeriv ℝ r (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) u)
          K_ball :=
        (hsm_k.continuous_iteratedFDeriv (by simp)).continuousOn
      obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont
      refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
      by_cases hu : u ∈ K_ball
      · exact (hB u hu).trans (le_max_left _ _)
      · have hopen : IsOpen (tsupport (shellCutoffZ (n := n) q fs.cPrime fs.KS m k))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        have hu_not : u ∉ tsupport (shellCutoffZ (n := n) q fs.cPrime fs.KS m k) :=
          fun hmem => hu (hts_k hmem)
        have hev : shellCutoffZ (n := n) q fs.cPrime fs.KS m k =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hu_not] with v hv
          exact image_eq_zero_of_notMem_tsupport hv
        rw [(hev.iteratedFDeriv (𝕜 := ℝ) r).eq_of_nhds, iteratedFDeriv_fun_zero]
        simp
    choose C_k hC_k_nn hC_k_bd using hbd_k
    let C_Z : ℕ → ℝ := fun r => 1 + ∑ k ∈ Finset.range (m + 1), C_k k r
    refine ⟨C_Z, fun r => ?_, hsm, hcs, fun k hk r u => ?_⟩
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), C_k j r :=
        Finset.sum_nonneg fun j _ => hC_k_nn j r
      linarith
    · have hkmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle_sum : C_k k r ≤ ∑ j ∈ Finset.range (m + 1), C_k j r :=
        Finset.single_le_sum (fun j _ => hC_k_nn j r) hkmem
      exact (hC_k_bd k r u).trans (by dsimp [C_Z]; linarith)
  obtain ⟨C_Z, hC_Z_pos, hZ_sm, hZ_cs, hZ_der⟩ := step2_Z
  -- Step 5 (σ-independent): uniform C^r bounds on Ψ⁻¹ over chartCompactBall and raw C_tilde
  have step5_base :
      ∃ M_base : ℕ → ℝ,
        (∀ N : ℕ, 0 < M_base N) ∧
        (∀ {σ : ℝ}, small fs σ →
          let zeta := shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ
          (∀ k ≤ m, ∀ N : ℕ, ∀ β : Fin (2 * n - 1) → ℕ, tanMultiOrder β ≤ N →
            ∀ y : C87.ChartSpace n,
              ‖partialTangentialMidx β (tildeZeta fs.st.stdSys (zeta k)) y‖ ≤
                M_base N * (σ ^ tanMultiOrder β)⁻¹) ∧
          (∀ k ≤ m, ∀ (μ : Fin (2 * n)) (N : ℕ), ∀ β : Fin (2 * n - 1) → ℕ,
            tanMultiOrder β ≤ N → ∀ y : C87.ChartSpace n,
              ‖partialTangentialMidx β
                (fun w => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) w) y‖ ≤
                M_base N * (σ ^ tanMultiOrder β)⁻¹) ∧
          (∀ k ≤ m, ∀ y : C87.ChartSpace n,
            Real.sqrt (∑ μ : Fin (2 * n),
              (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2) ≤
                M_base 1 * σ⁻¹)) := by
    have hPsiInv_bd : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧
        ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖iteratedFDeriv ℝ j fs.st.stdSys.Ψinv y‖ ≤ C := by
      intro j
      have hcomp : IsCompact (chartCompactBall fs.st.stdSys fs.st.R0) :=
        standing_isCompact_chartCompactBall fs.st
      have hsub : chartCompactBall fs.st.stdSys fs.st.R0 ⊆
          fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
        chartCompactBall_subset_image_Uc fs.st
      have hcont : ContinuousOn
          (fun y => iteratedFDeriv ℝ j fs.st.stdSys.Ψinv y)
          (chartCompactBall fs.st.stdSys fs.st.R0) := by
        intro y hy
        exact ((fs.st.stdSys.smooth_Ψinv.contDiffAt
          (fs.st.stdSys.isOpen_image.mem_nhds (hsub hy))).continuousAt_iteratedFDeriv
          (by simp)).continuousWithinAt
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
      exact ⟨max B 1, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
    choose C_Ψ hC_Ψ_ge_one hC_Ψ_bd using hPsiInv_bd
    let C_tilde : ℕ → ℝ
      | 0 => 1
      | r + 1 =>
          1 + ∑ c : OrderedFinpartition (r + 1),
            C_Z c.length * ∏ i : Fin c.length, C_Ψ (c.partSize i)
    have hC_tilde_pos : ∀ r : ℕ, 0 < C_tilde r := by
      intro r
      cases r with
      | zero => exact zero_lt_one
      | succ r =>
          dsimp [C_tilde]
          have hsum : 0 ≤ ∑ c : OrderedFinpartition (r + 1),
              C_Z c.length * ∏ i : Fin c.length, C_Ψ (c.partSize i) :=
            Finset.sum_nonneg fun c _ =>
              mul_nonneg (hC_Z_pos c.length).le
                (Finset.prod_nonneg fun i _ => le_trans zero_le_one (hC_Ψ_ge_one _))
          linarith
    let M_base : ℕ → ℝ := fun N =>
      Real.sqrt (2 * (n : ℝ)) * (1 + ∑ r ∈ Finset.range (N + 2), C_tilde r)
    have h2n_ge : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [Real.one_le_sqrt]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.two_le_n
      linarith
    have hM_base_pos : ∀ N : ℕ, 0 < M_base N := by
      intro N
      have hsum : 0 ≤ ∑ r ∈ Finset.range (N + 2), C_tilde r :=
        Finset.sum_nonneg fun r _ => (hC_tilde_pos r).le
      dsimp [M_base]
      exact mul_pos (lt_of_lt_of_le zero_lt_one h2n_ge) (by linarith)
    have hC_tilde_le_M : ∀ (N r : ℕ), r ≤ N + 1 → C_tilde r ≤ M_base N := by
      intro N r hr
      have hmem : r ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by omega)
      have hle_sum : C_tilde r ≤ 1 + ∑ s ∈ Finset.range (N + 2), C_tilde s := by
        have h1 : C_tilde r ≤ ∑ s ∈ Finset.range (N + 2), C_tilde s :=
          Finset.single_le_sum (fun s _ => (hC_tilde_pos s).le) hmem
        linarith
      calc C_tilde r
          ≤ 1 + ∑ s ∈ Finset.range (N + 2), C_tilde s := hle_sum
        _ = 1 * (1 + ∑ s ∈ Finset.range (N + 2), C_tilde s) := (one_mul _).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) * (1 + ∑ s ∈ Finset.range (N + 2), C_tilde s) :=
            mul_le_mul_of_nonneg_right h2n_ge (by
              have : 0 ≤ ∑ s ∈ Finset.range (N + 2), C_tilde s :=
                Finset.sum_nonneg fun s _ => (hC_tilde_pos s).le
              linarith)
    refine ⟨M_base, hM_base_pos, fun {σ} hσ => ?_⟩
    dsimp only
    let zeta := shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ
    have hzeta_sm : ∀ k ≤ m, ContDiff ℝ ∞ (zeta k) := by
      intro k hk
      have haff : ContDiff ℝ ∞ (fun z : Cn n => (σ⁻¹ : ℝ) • (z - fs.wSigma σ)) :=
        ((σ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Cn n)).contDiff.comp (contDiff_id.sub contDiff_const)
      have heq : zeta k = fun z => shellCutoffZ (n := n) q fs.cPrime fs.KS m k
          ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) := by
        funext z
        simp [zeta, shellCutoffZeta, hk]
      rw [heq]
      exact (hZ_sm k hk).comp haff
    have htilde_sm : ∀ k ≤ m, ContDiff ℝ ∞ (tildeZeta fs.st.stdSys (zeta k)) := by
      intro k hk
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
      · have hcomp_on : ContDiffOn ℝ ∞ (fun w => zeta k (fs.st.stdSys.Ψinv w))
            (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) :=
          (hzeta_sm k hk).comp_contDiffOn fs.st.stdSys.smooth_Ψinv
        have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y]
            fun w => zeta k (fs.st.stdSys.Ψinv w) := by
          filter_upwards [fs.st.stdSys.isOpen_image.mem_nhds hyUc] with w hw
          classical
          simp [tildeZeta, hw]
        exact (hcomp_on.contDiffAt (fs.st.stdSys.isOpen_image.mem_nhds hyUc)).congr_of_eventuallyEq hev
      · have hy_not : y ∉ tsupport (tildeZeta fs.st.stdSys (zeta k)) := fun hmem =>
          hyUc (chartCompactBall_subset_image_Uc fs.st
            (tsupport_tildeZeta_shellCutoffZeta_subset_chartCompactBall hσ k hmem))
        have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_not] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    have htilde_der : ∀ k ≤ m, ∀ (r : ℕ) (y : C87.ChartSpace n),
        ‖iteratedFDeriv ℝ r (tildeZeta fs.st.stdSys (zeta k)) y‖ ≤ C_tilde r * (σ ^ r)⁻¹ := by
      intro k hk r y
      have hσ_pos : 0 < σ := hσ.σ_pos
      have hσ_le_one : σ ≤ 1 := hσ.le_one
      by_cases hy_ts : y ∈ tsupport (tildeZeta fs.st.stdSys (zeta k))
      · have hy_cb : y ∈ chartCompactBall fs.st.stdSys fs.st.R0 :=
          tsupport_tildeZeta_shellCutoffZeta_subset_chartCompactBall hσ k hy_ts
        have hy_im : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
          chartCompactBall_subset_image_Uc fs.st hy_cb
        cases r with
        | zero =>
            rw [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one]
            change |tildeZeta fs.st.stdSys (zeta k) y| ≤ 1
            classical
            simp only [tildeZeta, hy_im, ↓reduceIte]
            have hnn := shellCutoffZeta_nonneg q (fs.wSigma σ) fs.cPrime fs.KS m σ k
              (fs.st.stdSys.Ψinv y)
            have hle := shellCutoffZeta_le_one q (fs.wSigma σ) fs.cPrime fs.KS m σ k
              (fs.st.stdSys.Ψinv y)
            exact abs_le.mpr ⟨by linarith, hle⟩
        | succ r =>
            have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y]
                (zeta k) ∘ fs.st.stdSys.Ψinv := by
              filter_upwards [fs.st.stdSys.isOpen_image.mem_nhds hy_im] with w hw
              classical
              simp [tildeZeta, hw]
            rw [(hev.iteratedFDeriv (𝕜 := ℝ) (r + 1)).eq_of_nhds]
            have hcomp_at : iteratedFDeriv ℝ (r + 1) ((zeta k) ∘ fs.st.stdSys.Ψinv) y =
                (ftaylorSeries ℝ (zeta k) (fs.st.stdSys.Ψinv y)).taylorComp
                  (ftaylorSeries ℝ fs.st.stdSys.Ψinv y) (r + 1) :=
              iteratedFDeriv_comp ((hzeta_sm k hk).contDiffAt)
                (fs.st.stdSys.smooth_Ψinv.contDiffAt (fs.st.stdSys.isOpen_image.mem_nhds hy_im))
                (by simp)
            rw [hcomp_at, FormalMultilinearSeries.taylorComp]
            calc ‖∑ c : OrderedFinpartition (r + 1),
                  (ftaylorSeries ℝ (zeta k) (fs.st.stdSys.Ψinv y)).compAlongOrderedFinpartition
                    (ftaylorSeries ℝ fs.st.stdSys.Ψinv y) c‖
                ≤ ∑ c : OrderedFinpartition (r + 1),
                    ‖(ftaylorSeries ℝ (zeta k) (fs.st.stdSys.Ψinv y)).compAlongOrderedFinpartition
                      (ftaylorSeries ℝ fs.st.stdSys.Ψinv y) c‖ := norm_sum_le _ _
              _ ≤ ∑ c : OrderedFinpartition (r + 1),
                    ‖iteratedFDeriv ℝ c.length (zeta k) (fs.st.stdSys.Ψinv y)‖ *
                      ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) fs.st.stdSys.Ψinv y‖ := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  exact c.norm_compAlongOrderedFinpartition_le _ _
              _ ≤ ∑ c : OrderedFinpartition (r + 1),
                    (C_Z c.length * (σ ^ (r + 1))⁻¹) *
                      ∏ i : Fin c.length, C_Ψ (c.partSize i) := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  have hdz := norm_iteratedFDeriv_shellCutoffZeta_le hC_Z_pos hZ_sm hZ_der
                    hσ_pos hk c.length (fs.st.stdSys.Ψinv y)
                  have hpow_le : (σ ^ c.length)⁻¹ ≤ (σ ^ (r + 1))⁻¹ := by
                    rw [inv_le_inv₀ (pow_pos hσ_pos _) (pow_pos hσ_pos _)]
                    exact pow_le_pow_of_le_one hσ_pos.le hσ_le_one c.length_le
                  have hdz' : ‖iteratedFDeriv ℝ c.length (zeta k) (fs.st.stdSys.Ψinv y)‖ ≤
                      C_Z c.length * (σ ^ (r + 1))⁻¹ :=
                    hdz.trans (mul_le_mul_of_nonneg_left hpow_le (hC_Z_pos _).le)
                  have hprod : ∏ i : Fin c.length,
                        ‖iteratedFDeriv ℝ (c.partSize i) fs.st.stdSys.Ψinv y‖ ≤
                      ∏ i : Fin c.length, C_Ψ (c.partSize i) := by
                    gcongr with i
                    exact hC_Ψ_bd (c.partSize i) y hy_cb
                  exact mul_le_mul hdz' hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    (mul_nonneg (hC_Z_pos _).le (inv_nonneg.mpr (pow_nonneg hσ_pos.le _)))
              _ = (∑ c : OrderedFinpartition (r + 1),
                    C_Z c.length * ∏ i : Fin c.length, C_Ψ (c.partSize i)) * (σ ^ (r + 1))⁻¹ := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  ring
              _ ≤ C_tilde (r + 1) * (σ ^ (r + 1))⁻¹ := by
                  dsimp [C_tilde]
                  gcongr
                  linarith
      · have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_ts] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        rw [(hev.iteratedFDeriv (𝕜 := ℝ) r).eq_of_nhds, iteratedFDeriv_fun_zero,
          Pi.zero_apply, norm_zero]
        have hσ_pos' : 0 < σ := hσ.σ_pos
        exact mul_nonneg (hC_tilde_pos r).le (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · intro k hk N β hβ y
      have h1 := norm_partialTangentialMidx_le_iteratedFDeriv β (htilde_sm k hk) y
      have h2 := htilde_der k hk (tanMultiOrder β) y
      have h3 := hC_tilde_le_M N (tanMultiOrder β) (hβ.trans (Nat.le_succ N))
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by have := hσ.σ_pos; positivity)))
    · intro k hk μ N β hβ y
      let L : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ
      have hcomm := clm_comp_partialTangentialMidx L β (contDiff_partialChart μ (htilde_sm k hk))
      have happ : partialTangentialMidx β
          (fun w => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) w) y =
          σ * partialTangentialMidx β
            (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k))) y :=
        congrFun hcomm y
      rw [happ, Real.norm_eq_abs, abs_mul, abs_of_pos hσ.σ_pos]
      have h1 := norm_partialTangentialMidx_partialChart_le_iteratedFDeriv β μ (htilde_sm k hk) y
      have h2 := htilde_der k hk (tanMultiOrder β + 1) y
      have h3 := hC_tilde_le_M N (tanMultiOrder β + 1) (Nat.add_le_add_right hβ 1)
      have h12 : ‖partialTangentialMidx β (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k))) y‖ ≤
          M_base N * (σ ^ (tanMultiOrder β + 1))⁻¹ :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by have := hσ.σ_pos; positivity)))
      calc σ * ‖partialTangentialMidx β (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k))) y‖
          ≤ σ * (M_base N * (σ ^ (tanMultiOrder β + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left h12 hσ.σ_pos.le
        _ = M_base N * (σ ^ tanMultiOrder β)⁻¹ := by
            rw [pow_succ', mul_inv]
            have hσ_ne : σ ≠ 0 := hσ.σ_pos.ne'
            field_simp [hσ_ne]
    · intro k hk y
      have hterm : ∀ μ : Fin (2 * n),
          (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2 ≤
            (C_tilde 1 * σ⁻¹) ^ 2 := by
        intro μ
        have hpc : ‖C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y‖ ≤ C_tilde 1 * σ⁻¹ := by
          have h1 := norm_partialTangentialMidx_partialChart_le_iteratedFDeriv
            (0 : Fin (2 * n - 1) → ℕ) μ (htilde_sm k hk) y
          rw [partialTangentialMidx_zero, tanMultiOrder_zero, zero_add] at h1
          have h2 := htilde_der k hk 1 y
          rw [pow_one] at h2
          exact h1.trans h2
        rw [Real.norm_eq_abs] at hpc
        rw [← sq_abs (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpc 2
      have hsum : ∑ μ : Fin (2 * n),
          (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2 ≤
          (2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) ^ 2 := by
        calc ∑ μ : Fin (2 * n), (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2
            ≤ ∑ _μ : Fin (2 * n), (C_tilde 1 * σ⁻¹) ^ 2 :=
              Finset.sum_le_sum fun μ _ => hterm μ
          _ = (2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
      have hsqrt : Real.sqrt (∑ μ : Fin (2 * n),
          (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2) ≤
          Real.sqrt (2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) := by
        calc Real.sqrt (∑ μ : Fin (2 * n),
              (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2)
            ≤ Real.sqrt ((2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (2 * (n : ℝ)) * Real.sqrt ((C_tilde 1 * σ⁻¹) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) := by
              rw [Real.sqrt_sq (mul_nonneg (hC_tilde_pos 1).le (inv_nonneg.mpr hσ.σ_pos.le))]
      have hC1_le : C_tilde 1 ≤ 1 + ∑ r ∈ Finset.range (1 + 2), C_tilde r := by
        have h1 : C_tilde 1 ≤ ∑ r ∈ Finset.range (1 + 2), C_tilde r :=
          Finset.single_le_sum (f := C_tilde) (s := Finset.range (1 + 2)) (a := 1)
            (fun r _ => (hC_tilde_pos r).le) (Finset.mem_range.mpr (by omega))
        linarith
      calc Real.sqrt (∑ μ : Fin (2 * n),
            (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2)
          ≤ Real.sqrt (2 * (n : ℝ)) * (C_tilde 1 * σ⁻¹) := hsqrt
        _ = (Real.sqrt (2 * (n : ℝ)) * C_tilde 1) * σ⁻¹ := by ring
        _ ≤ M_base 1 * σ⁻¹ := by
            dsimp [M_base]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC1_le (Real.sqrt_nonneg _))
              (inv_nonneg.mpr hσ.σ_pos.le)
  obtain ⟨M_base, hM_base_pos, hM_base_bd⟩ := step5_base
  -- Step 7 (σ-independent): admissible multiplier K N ≥ 1 covering chart coefficients in (15)-(19)
  obtain ⟨K, hK_ge_one, hK_bd⟩ := step7_const_bounds fs ops hops
  let M : ℕ → ℝ := fun N => K N * M_base N
  have hM_pos : ∀ N : ℕ, 0 < M N := fun N =>
    mul_pos (lt_of_lt_of_le zero_lt_one (hK_ge_one N)) (hM_base_pos N)
  refine ⟨M, hM_pos, fun {σ} hσ => ?_⟩
  let zeta : ℕ → Cn n → ℝ := shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ
  refine ⟨zeta, ?_⟩
  -- Step 2 (σ-dependent): smoothness and compact support of zeta
  have step2_zeta :
      (∀ k ≤ m, ContDiff ℝ ∞ (zeta k)) ∧
      (∀ k ≤ m, HasCompactSupport (zeta k)) := by
    have hsm : ∀ k ≤ m, ContDiff ℝ ∞ (zeta k) := by
      intro k hk
      have haff : ContDiff ℝ ∞ (fun z : Cn n => (σ⁻¹ : ℝ) • (z - fs.wSigma σ)) :=
        ((σ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Cn n)).contDiff.comp (contDiff_id.sub contDiff_const)
      have heq : zeta k = fun z => shellCutoffZ (n := n) q fs.cPrime fs.KS m k
          ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) := by
        funext z
        simp [zeta, shellCutoffZeta, hk]
      rw [heq]
      exact (hZ_sm k hk).comp haff
    have hcs : ∀ k ≤ m, HasCompactSupport (zeta k) := by
      intro k hk
      have hsub : Function.support (zeta k) ⊆ Metric.closedBall (fs.wSigma σ) (fs.RS * σ) :=
        (subset_tsupport (zeta k)).trans
          ((tsupport_shellCutoffZeta_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos m hσ.σ_pos k).trans
            (hσ.shellS_subset_ball_RS.trans Metric.ball_subset_closedBall))
      exact HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (fs.wSigma σ) (fs.RS * σ)) hsub
    exact ⟨hsm, hcs⟩
  -- Step 3: shell support, [0, 1] values, truncation above m, = 1 on S^{in}_σ, nestedness
  have step3 :
      (∀ k ≤ m, tsupport (zeta k) ⊆ fs.shellS σ) ∧
      (∀ k z, 0 ≤ zeta k z) ∧
      (∀ k z, zeta k z ≤ 1) ∧
      (∀ k, m < k → zeta k = 0) ∧
      (∀ z ∈ fs.shellSIn σ, zeta m z = 1) ∧
      (∀ k, 1 ≤ k → k ≤ m →
        ∃ U : Set (Cn n), IsOpen U ∧ tsupport (zeta k) ⊆ U ∧ ∀ z ∈ U, zeta (k - 1) z = 1) := by
    refine ⟨fun k _ => tsupport_shellCutoffZeta_subset_shellOuter q (fs.wSigma σ)
        fs.cPrime_pos m hσ.σ_pos k,
      fun k z => shellCutoffZeta_nonneg q (fs.wSigma σ) fs.cPrime fs.KS m σ k z,
      fun k z => shellCutoffZeta_le_one q (fs.wSigma σ) fs.cPrime fs.KS m σ k z,
      fun k hk => ?_,
      fun z hz => shellCutoffZeta_m_eq_one_on_shellInner q (fs.wSigma σ)
        fs.cPrime_pos m hσ.σ_pos hz,
      fun k hk1 hkm => ?_⟩
    · funext z
      simp [zeta, shellCutoffZeta, Nat.not_le_of_gt hk]
    · let d := shellCutoffStep m
      have hd : 0 < d := shellCutoffStep_pos m
      have hc' : 0 < fs.cPrime := fs.cPrime_pos
      have hσ_pos : 0 < σ := hσ.σ_pos
      have hc'σ : 0 < fs.cPrime * σ := mul_pos hc' hσ_pos
      let rL_k : ℝ := ((7 / 4 : ℝ) - (2 * ((m - k : ℕ) : ℝ) + 1) * d) * fs.cPrime * σ
      let rU_k : ℝ := ((9 / 4 : ℝ) + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * fs.cPrime * σ
      let rT_k : ℝ := (fs.KS - 1 / 2 + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * σ
      let Kband : Set (Cn n) :=
        {z | rL_k ≤ ‖projPrime q z - fs.wPrime σ‖ ∧
          ‖projPrime q z - fs.wPrime σ‖ ≤ rU_k ∧
          ‖projDoublePrime q z - fs.wDoublePrime σ‖ ≤ rT_k}
      have hc1 : Continuous fun z : Cn n => ‖projPrime q z - fs.wPrime σ‖ :=
        ((contDiff_projPrime q n).continuous.sub continuous_const).norm
      have hc2 : Continuous fun z : Cn n => ‖projDoublePrime q z - fs.wDoublePrime σ‖ :=
        ((contDiff_projDoublePrime q n).continuous.sub continuous_const).norm
      have hK_closed : IsClosed Kband :=
        (isClosed_le continuous_const hc1).inter
          ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const))
      have hsupp_sub : Function.support (zeta k) ⊆ Kband := by
        intro z hz
        rw [Function.mem_support] at hz
        have hρ1 : ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime =
            ‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ) := by
          have hlin : projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) =
              (σ⁻¹ : ℝ) • (projPrime q z - fs.wPrime σ) := by
            apply Cn.ext
            intro j
            by_cases hjn : j.1 < n
            · simp [projPrime, familyStanding.wPrime, hjn, mul_sub]
            · simp [projPrime, familyStanding.wPrime, hjn]
          rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
          field_simp [hc'.ne', hσ_pos.ne']
        have hρ2 : ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ =
            ‖projDoublePrime q z - fs.wDoublePrime σ‖ / σ := by
          have hlin : projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) =
              (σ⁻¹ : ℝ) • (projDoublePrime q z - fs.wDoublePrime σ) := by
            apply Cn.ext
            intro j
            simp [projDoublePrime, familyStanding.wDoublePrime, mul_sub]
          rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), div_eq_inv_mul]
        have hZ_ne : shellCutoffZ (n := n) q fs.cPrime fs.KS m k
            ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) ≠ 0 := by
          simpa [zeta, shellCutoffZeta, hkm] using hz
        have hA_ne : shellCutoffA m k (‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime) ≠ 0 :=
          fun h => hZ_ne (by simp [shellCutoffZ, h])
        have hB_ne : shellCutoffB fs.KS m k ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ ≠ 0 :=
          fun h => hZ_ne (by simp [shellCutoffZ, h])
        unfold shellCutoffA at hA_ne
        unfold shellCutoffB at hB_ne
        have ha1 : ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d -
            ‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ)) / d < 1 := by
          by_contra hge
          have h0 : chi0 (((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m -
              ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime) /
              shellCutoffStep m) = 0 :=
            chi0_eq_zero_of_one_le (by
              change 1 ≤ ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d -
                ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime) / d
              rw [hρ1]
              exact le_of_not_gt hge)
          exact hA_ne (by simp [h0])
        have ha2 : (‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ) - (9 / 4 : ℝ) -
            2 * ((m - k : ℕ) : ℝ) * d) / d < 1 := by
          by_contra hge
          have h0 : chi0 ((‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime - (9 / 4 : ℝ) -
              2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m) = 0 :=
            chi0_eq_zero_of_one_le (by
              change 1 ≤ (‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime -
                (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d) / d
              rw [hρ1]
              exact le_of_not_gt hge)
          exact hA_ne (by simp [h0])
        have hb1 : (‖projDoublePrime q z - fs.wDoublePrime σ‖ / σ - (fs.KS - 1 / 2) -
            2 * ((m - k : ℕ) : ℝ) * d) / d < 1 := by
          by_contra hge
          have h0 : chi0 ((‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ - (fs.KS - 1 / 2) -
              2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m) = 0 :=
            chi0_eq_zero_of_one_le (by
              change 1 ≤ (‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ -
                (fs.KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * d) / d
              rw [hρ2]
              exact le_of_not_gt hge)
          exact hB_ne h0
        rw [div_lt_one hd] at ha1 ha2 hb1
        refine ⟨?_, ?_, ?_⟩
        · dsimp [rL_k]
          have : (7 / 4 : ℝ) - (2 * ((m - k : ℕ) : ℝ) + 1) * d <
              ‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ) := by linarith
          have hlt := (lt_div_iff₀ hc'σ).mp this
          linarith
        · dsimp [rU_k]
          have : ‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ) <
              (9 / 4 : ℝ) + (2 * ((m - k : ℕ) : ℝ) + 1) * d := by linarith
          have hlt := (div_lt_iff₀ hc'σ).mp this
          linarith
        · dsimp [rT_k]
          have : ‖projDoublePrime q z - fs.wDoublePrime σ‖ / σ <
              fs.KS - 1 / 2 + (2 * ((m - k : ℕ) : ℝ) + 1) * d := by linarith
          exact ((div_lt_iff₀ hσ_pos).mp this).le
      let rL_prev : ℝ := ((7 / 4 : ℝ) - (2 * ((m - (k - 1) : ℕ) : ℝ)) * d) * fs.cPrime * σ
      let rU_prev : ℝ := ((9 / 4 : ℝ) + (2 * ((m - (k - 1) : ℕ) : ℝ)) * d) * fs.cPrime * σ
      let rT_prev : ℝ := (fs.KS - 1 / 2 + (2 * ((m - (k - 1) : ℕ) : ℝ)) * d) * σ
      let U : Set (Cn n) :=
        {z | rL_prev < ‖projPrime q z - fs.wPrime σ‖ ∧
          ‖projPrime q z - fs.wPrime σ‖ < rU_prev ∧
          ‖projDoublePrime q z - fs.wDoublePrime σ‖ < rT_prev}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hc1).inter
          ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))
      have hsub_cast : ((m - (k - 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
        have hnat : m - (k - 1) = m - k + 1 := by omega
        exact_mod_cast hnat
      have hK_sub_U : Kband ⊆ U := by
        rintro z ⟨hz1, hz2, hz3⟩
        refine ⟨?_, ?_, ?_⟩
        · have : rL_prev < rL_k := by
            dsimp [rL_prev, rL_k]
            rw [hsub_cast]
            have hstep : 0 < d * fs.cPrime * σ := by positivity
            linarith
          exact lt_of_lt_of_le this hz1
        · have : rU_k < rU_prev := by
            dsimp [rU_prev, rU_k]
            rw [hsub_cast]
            have hstep : 0 < d * fs.cPrime * σ := by positivity
            linarith
          exact lt_of_le_of_lt hz2 this
        · have : rT_k < rT_prev := by
            dsimp [rT_prev, rT_k]
            rw [hsub_cast]
            have hstep : 0 < d * σ := by positivity
            linarith
          exact lt_of_le_of_lt hz3 this
      refine ⟨U, hU_open, (closure_minimal hsupp_sub hK_closed).trans hK_sub_U, fun z hzU => ?_⟩
      rcases hzU with ⟨hz1, hz2, hz3⟩
      have hkm1 : k - 1 ≤ m := le_trans (Nat.sub_le k 1) hkm
      have hρ1 : ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime =
          ‖projPrime q z - fs.wPrime σ‖ / (fs.cPrime * σ) := by
        have hlin : projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) =
            (σ⁻¹ : ℝ) • (projPrime q z - fs.wPrime σ) := by
          apply Cn.ext
          intro j
          by_cases hjn : j.1 < n
          · simp [projPrime, familyStanding.wPrime, hjn, mul_sub]
          · simp [projPrime, familyStanding.wPrime, hjn]
        rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
        field_simp [hc'.ne', hσ_pos.ne']
      have hρ2 : ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ =
          ‖projDoublePrime q z - fs.wDoublePrime σ‖ / σ := by
        have hlin : projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ)) =
            (σ⁻¹ : ℝ) • (projDoublePrime q z - fs.wDoublePrime σ) := by
          apply Cn.ext
          intro j
          simp [projDoublePrime, familyStanding.wDoublePrime, mul_sub]
        rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), div_eq_inv_mul]
      have hb1 : (7 / 4 : ℝ) - 2 * ((m - (k - 1) : ℕ) : ℝ) * d ≤
          ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime := by
        rw [hρ1, le_div_iff₀ hc'σ]
        exact (by dsimp [rL_prev] at hz1; linarith)
      have hb2 : ‖projPrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ / fs.cPrime ≤
          (9 / 4 : ℝ) + 2 * ((m - (k - 1) : ℕ) : ℝ) * d := by
        rw [hρ1, div_le_iff₀ hc'σ]
        exact (by dsimp [rU_prev] at hz2; linarith)
      have hb3 : ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - fs.wSigma σ))‖ ≤
          fs.KS - 1 / 2 + 2 * ((m - (k - 1) : ℕ) : ℝ) * d := by
        rw [hρ2, div_le_iff₀ hσ_pos]
        exact (by dsimp [rT_prev] at hz3; linarith)
      unfold zeta shellCutoffZeta shellCutoffZ
      simp only [hkm1, ↓reduceIte]
      rw [shellCutoffA_eq_one hb1 hb2, shellCutoffB_eq_one hb3, mul_one]
  -- Step 4: scaling bound for iterated derivatives of zeta
  have step4 :
      ∀ k ≤ m, ∀ (r : ℕ) (z : Cn n),
        ‖iteratedFDeriv ℝ r (zeta k) z‖ ≤ C_Z r * (σ ^ r)⁻¹ := by
    intro k hk r z
    have hσ_pos : 0 < σ := hσ.σ_pos
    let L : Cn n →L[ℝ] Cn n := (σ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Cn n)
    let c : Cn n := -((σ⁻¹ : ℝ) • fs.wSigma σ)
    let Zk := shellCutoffZ (n := n) q fs.cPrime fs.KS m k
    let Zk_shift : Cn n → ℝ := fun y => Zk (y + c)
    have hZk_shift_sm : ContDiff ℝ ∞ Zk_shift :=
      (hZ_sm k hk).comp (contDiff_id.add contDiff_const)
    have hfun : zeta k = Zk_shift ∘ L := by
      funext w
      change shellCutoffZeta q (fs.wSigma σ) fs.cPrime fs.KS m σ k w =
        Zk (L w + c)
      simp only [shellCutoffZeta, hk, ↓reduceIte, Zk, L, c, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [smul_sub, sub_eq_add_neg]
    have key := L.iteratedFDeriv_comp_right hZk_shift_sm z (i := r) (by simp)
    have hshift : iteratedFDeriv ℝ r Zk_shift (L z) = iteratedFDeriv ℝ r Zk (L z + c) :=
      iteratedFDeriv_comp_add_right r c (L z)
    rw [hfun, key, hshift]
    have hL_norm : ‖L‖ ≤ σ⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun v => ?_
      change ‖(σ⁻¹ : ℝ) • v‖ ≤ σ⁻¹ * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
    calc ‖(iteratedFDeriv ℝ r Zk (L z + c)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ r Zk (L z + c)‖ * ∏ _i : Fin r, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ C_Z r * (σ ^ r)⁻¹ := by
          have h1 : ‖iteratedFDeriv ℝ r Zk (L z + c)‖ ≤ C_Z r := hZ_der k hk r (L z + c)
          have h2 : ∏ _i : Fin r, ‖L‖ ≤ (σ ^ r)⁻¹ := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hL_norm r
          exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hC_Z_pos r).le
  -- Step 5 & 6: geometry of tildeZeta support, theta = 1, and sigmaClassReal membership
  have step6_geom :
      (∀ k ≤ m,
        tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
          fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4)) ∧
      (∀ theta : C87.ChartSpace n → ℝ,
        (∀ y ∈ fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (fs.st.R1 / 2), theta y = 1) →
        ∀ k ≤ m, ∀ y ∈ tsupport (tildeZeta fs.st.stdSys (zeta k)), theta y = 1) ∧
      (∀ k ≤ m,
        ContDiff ℝ ∞ (tildeZeta fs.st.stdSys (zeta k)) ∧
        HasCompactSupport (tildeZeta fs.st.stdSys (zeta k)) ∧
        tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
          Metric.ball (fs.st.stdSys.Ψ (fs.wSigma σ)).1
            (constLambda0 fs.st.LPsi fs.RS * σ) ×ˢ Set.univ) := by
    have hsub_shell : ∀ k ≤ m,
        tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆ fs.st.stdSys.Ψ '' fs.shellS σ := by
      intro k hk
      let K_set : Set (Cn n) := tsupport (zeta k)
      have hK_comp : IsCompact K_set := step2_zeta.2 k hk
      have hK_sub_shell : K_set ⊆ fs.shellS σ := step3.1 k hk
      have hK_sub_Uc : K_set ⊆ fs.st.stdSys.Uc := hK_sub_shell.trans hσ.shellS_subset_Uc
      have himg_comp : IsCompact (fs.st.stdSys.Ψ '' K_set) :=
        hK_comp.image_of_continuousOn (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_sub_Uc)
      have hsupp_sub : Function.support (tildeZeta fs.st.stdSys (zeta k)) ⊆
          fs.st.stdSys.Ψ '' K_set := by
        classical
        intro y hy
        rw [Function.mem_support] at hy
        by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
        · have hne : zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by
            simpa [tildeZeta, hyUc] using hy
          exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport (zeta k) (Function.mem_support.mpr hne),
            fs.st.stdSys.right_inv hyUc⟩
        · exact absurd (by simp [tildeZeta, hyUc]) hy
      exact (closure_minimal hsupp_sub himg_comp.isClosed).trans (Set.image_mono hK_sub_shell)
    have hsub_R1 : ∀ k ≤ m,
        tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
          fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4) :=
      fun k hk => (hsub_shell k hk).trans (Set.image_mono hσ.shellS_subset_quarter_R1)
    refine ⟨hsub_R1, fun theta htheta k hk y hy => ?_, fun k hk => ⟨?_, ?_, ?_⟩⟩
    · apply htheta
      exact (Set.image_mono ((Metric.ball_subset_ball (by linarith [fs.st.R1_pos])).trans
        Metric.ball_subset_closedBall)) (hsub_R1 k hk hy)
    · rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
      · have hcomp_on : ContDiffOn ℝ ∞ (fun w => zeta k (fs.st.stdSys.Ψinv w))
            (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) :=
          (step2_zeta.1 k hk).comp_contDiffOn fs.st.stdSys.smooth_Ψinv
        have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y]
            fun w => zeta k (fs.st.stdSys.Ψinv w) := by
          filter_upwards [fs.st.stdSys.isOpen_image.mem_nhds hyUc] with w hw
          classical
          simp [tildeZeta, hw]
        exact (hcomp_on.contDiffAt (fs.st.stdSys.isOpen_image.mem_nhds hyUc)).congr_of_eventuallyEq hev
      · have hy_not : y ∉ tsupport (tildeZeta fs.st.stdSys (zeta k)) := by
          intro hmem
          exact hyUc ((hsub_shell k hk).trans (Set.image_mono hσ.shellS_subset_Uc) hmem)
        have hev : tildeZeta fs.st.stdSys (zeta k) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_not] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hK_sub : tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
          fs.st.stdSys.Ψ '' tsupport (zeta k) := by
        have hK_comp : IsCompact (tsupport (zeta k)) := step2_zeta.2 k hk
        have hK_Uc : tsupport (zeta k) ⊆ fs.st.stdSys.Uc :=
          (step3.1 k hk).trans hσ.shellS_subset_Uc
        have himg_comp : IsCompact (fs.st.stdSys.Ψ '' tsupport (zeta k)) :=
          hK_comp.image_of_continuousOn (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_Uc)
        have hsupp_sub : Function.support (tildeZeta fs.st.stdSys (zeta k)) ⊆
            fs.st.stdSys.Ψ '' tsupport (zeta k) := by
          classical
          intro y hy
          rw [Function.mem_support] at hy
          by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
          · have hne : zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by simpa [tildeZeta, hyUc] using hy
            exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport (zeta k) (Function.mem_support.mpr hne),
              fs.st.stdSys.right_inv hyUc⟩
          · exact absurd (by simp [tildeZeta, hyUc]) hy
        exact closure_minimal hsupp_sub himg_comp.isClosed
      have hcomp_img : IsCompact (fs.st.stdSys.Ψ '' tsupport (zeta k)) :=
        (step2_zeta.2 k hk).image_of_continuousOn
          (fs.st.stdSys.smooth_Ψ.continuousOn.mono ((step3.1 k hk).trans hσ.shellS_subset_Uc))
      exact HasCompactSupport.of_support_subset_isCompact hcomp_img
        ((subset_tsupport _).trans hK_sub)
    · have hclosed_sub : Metric.closedBall (fs.wSigma σ) (fs.RS * σ) ⊆ fs.st.stdSys.Uc :=
        (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right fs.RS_lt_KStar hσ.σ_pos)).trans
          (hσ.ball_KStar_subset_quarter_R1.trans fs.quarter_R1_subset_Uc)
      have himg_ball : fs.st.stdSys.Ψ '' Metric.ball (fs.wSigma σ) (fs.RS * σ) ⊆
          Metric.ball (fs.st.stdSys.Ψ (fs.wSigma σ)) (fs.st.LPsi * (fs.RS * σ)) :=
        fs.st.ball_image_sub (fs.wSigma σ) (fs.RS * σ) (mul_pos fs.RS_pos hσ.σ_pos) hclosed_sub
      have hts_ball : tsupport (tildeZeta fs.st.stdSys (zeta k)) ⊆
          Metric.ball (fs.st.stdSys.Ψ (fs.wSigma σ)) (constLambda0 fs.st.LPsi fs.RS * σ) := by
        refine (hsub_shell k hk).trans ((Set.image_mono hσ.shellS_subset_ball_RS).trans ?_)
        refine himg_ball.trans (Metric.ball_subset_ball ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_constLambda0 _ _) hσ.σ_pos.le
      intro y hy
      have hyb := hts_ball hy
      rw [Metric.mem_ball, Prod.dist_eq] at hyb
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hyb, trivial⟩
  have step5_sigmaClass :
      (∀ k ≤ m, ∀ N : ℕ,
        tildeZeta fs.st.stdSys (zeta k) ∈
          sigmaClassReal σ (constLambda0 fs.st.LPsi fs.RS) (M_base N) N) ∧
      (∀ k ≤ m, ∀ (μ : Fin (2 * n)) (N : ℕ),
        (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ∈
          sigmaClassReal σ (constLambda0 fs.st.LPsi fs.RS) (M_base N) N) := by
    have hbd_pair := hM_base_bd hσ
    refine ⟨fun k hk N => ?_, fun k hk μ N => ?_⟩
    · refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_base_pos N,
        (step6_geom.2.2 k hk).1, (step6_geom.2.2 k hk).2.1,
        ⟨(fs.st.stdSys.Ψ (fs.wSigma σ)).1, (step6_geom.2.2 k hk).2.2⟩,
        fun β hβ y => hbd_pair.1 k hk N β hβ y⟩
    · have hsm_pc : ContDiff ℝ ∞
          (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) :=
        contDiff_const.mul (contDiff_partialChart μ (step6_geom.2.2 k hk).1)
      have hts_sub : tsupport (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ⊆
          tsupport (tildeZeta fs.st.stdSys (zeta k)) := by
        refine (closure_mono fun y hy => ?_).trans (tsupport_partialChart_subset μ _)
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [h0])
      have hcs_pc : HasCompactSupport
          (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) :=
        HasCompactSupport.of_support_subset_isCompact (step6_geom.2.2 k hk).2.1
          ((subset_tsupport _).trans hts_sub)
      refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_base_pos N,
        hsm_pc, hcs_pc,
        ⟨(fs.st.stdSys.Ψ (fs.wSigma σ)).1, hts_sub.trans (step6_geom.2.2 k hk).2.2⟩,
        fun β hβ y => hbd_pair.2.1 k hk μ N β hβ y⟩
  -- Step 7a: local Leibniz rule for smooth b on Ψ(Uc) bounded on chartCompactBall (14)
  have step7_leibniz :
      ∀ (N : ℕ) {b : C87.ChartSpace n → ℂ} {B : ℝ},
        0 < B →
        ContDiffOn ℝ ∞ b (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) →
        (∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
          ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
            ‖partialTangentialList w b y‖ ≤ B) →
        ∀ k ≤ m,
          (fun y => b y * (tildeZeta fs.st.stdSys (zeta k) y : ℂ)) ∈
            sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS)
              ((2 : ℝ) ^ N * B * M_base N) N ∧
          ∀ μ : Fin (2 * n),
            (fun y =>
              b y * ((σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)) ∈
              sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS)
                ((2 : ℝ) ^ N * B * M_base N) N := by
    intro N b B hB hb hbd k hk
    let O_ball : Set (C87.ChartSpace n) :=
      fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R0 / 2)
    have hO_open : IsOpen O_ball :=
      isOpen_stdSys_image_of_subset fs.st Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans fs.st.closedBall_half_R0_sub_Uc)
    have hO_cb : O_ball ⊆ chartCompactBall fs.st.stdSys fs.st.R0 :=
      Set.image_mono Metric.ball_subset_closedBall
    have hO_Uc : O_ball ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
      hO_cb.trans (chartCompactBall_subset_image_Uc fs.st)
    have hmul_mem : ∀ {ψ : C87.ChartSpace n → ℝ},
        ψ ∈ sigmaClassReal σ (constLambda0 fs.st.LPsi fs.RS) (M_base N) N →
        tsupport ψ ⊆ fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4) →
        (fun y => b y * (ψ y : ℂ)) ∈
          sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS)
            ((2 : ℝ) ^ N * B * M_base N) N := by
      intro ψ hψ_mem hψ_ts
      have hψ_c : (fun y => (ψ y : ℂ)) ∈
          sigmaClass (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M_base N) N :=
        ofReal_mem_sigmaClass hψ_mem
      rcases hψ_c with ⟨hn, hσ_Ioc, hΛ₀, hM_pos, hsm_ψ, hcs_ψ, ⟨x₀', hsupp_ψ⟩, hbd_ψ⟩
      have hts_O : tsupport (fun y => (ψ y : ℂ)) ⊆ O_ball := by
        have hts_eq : tsupport (fun y => (ψ y : ℂ)) = tsupport ψ := by
          have hs : Function.support (fun y => (ψ y : ℂ)) = Function.support ψ := by
            ext y
            simp
          simp [tsupport, hs]
        rw [hts_eq]
        exact hψ_ts.trans (Set.image_mono fs.quarter_R1_subset_half_R0)
      have hts_sub : tsupport (fun y => b y * (ψ y : ℂ)) ⊆ tsupport (fun y => (ψ y : ℂ)) := by
        refine closure_mono fun y hy => ?_
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [h0])
      have hsm_prod : ContDiff ℝ ∞ (fun y => b y * (ψ y : ℂ)) := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy_ts : y ∈ tsupport (fun w => (ψ w : ℂ))
        · have hyO : y ∈ O_ball := hts_O hy_ts
          have hcd_on : ContDiffOn ℝ ∞ (fun w => b w * (ψ w : ℂ)) O_ball :=
            (hb.mono hO_Uc).mul hsm_ψ.contDiffOn
          exact hcd_on.contDiffAt (hO_open.mem_nhds hyO)
        · have hev : (fun w => b w * (ψ w : ℂ)) =ᶠ[nhds y] fun _ => (0 : ℂ) := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_ts] with w hw
            have h0 : (ψ w : ℂ) = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => (ψ z : ℂ)) hw
            simp [h0]
          exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
      have hcs_prod : HasCompactSupport (fun y => b y * (ψ y : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact hcs_ψ ((subset_tsupport _).trans hts_sub)
      refine ⟨hn, hσ_Ioc, hΛ₀, by positivity, hsm_prod, hcs_prod, ⟨x₀', hts_sub.trans hsupp_ψ⟩,
        fun β hβ y => ?_⟩
      by_cases hy_ts : y ∈ tsupport (fun w => (ψ w : ℂ))
      · have hyO : y ∈ O_ball := hts_O hy_ts
        have h1 := norm_partialTangentialMidx_mul_le_on β hO_open (hb.mono hO_Uc) hsm_ψ.contDiffOn
          hσ_Ioc hB.le hM_pos.le
          (fun w hw z hz => hbd w (hw.trans hβ) z (hO_cb hz))
          (fun γ hγ z _ => hbd_ψ γ (hγ.trans hβ) z) hyO
        have hpow : (2 : ℝ) ^ tanMultiOrder β ≤ (2 : ℝ) ^ N :=
          pow_le_pow_right₀ (by norm_num) hβ
        have hσ_pos : 0 < σ := hσ_Ioc.1
        calc ‖partialTangentialMidx β (fun z => b z * (ψ z : ℂ)) y‖
            ≤ (2 : ℝ) ^ tanMultiOrder β * B * M_base N * (σ ^ tanMultiOrder β)⁻¹ := h1
          _ ≤ (2 : ℝ) ^ N * B * M_base N * (σ ^ tanMultiOrder β)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpow hB.le) hM_pos.le)
                (by positivity)
      · have hy_not : y ∉ tsupport (partialTangentialMidx β (fun z => b z * (ψ z : ℂ))) :=
          fun hmem => hy_ts (hts_sub (tsupport_partialTangentialMidx_subset β _ hmem))
        rw [image_eq_zero_of_notMem_tsupport hy_not, norm_zero]
        have hσ_pos : 0 < σ := hσ_Ioc.1
        positivity
    refine ⟨hmul_mem (step5_sigmaClass.1 k hk N) (step6_geom.1 k hk), fun μ => ?_⟩
    have hts_pc : tsupport (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ⊆
        fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4) := by
      refine ((closure_mono fun y hy => ?_).trans (tsupport_partialChart_subset μ _)).trans
        (step6_geom.1 k hk)
      rw [Function.mem_support] at hy ⊢
      exact fun h0 => hy (by simp [h0])
    exact hmul_mem (step5_sigmaClass.2 k hk μ N) hts_pc
  -- Step 7b: matrix-valued chart-coefficient bounds (15)-(19)
  have step7_mats :
      (∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
        (fun y =>
          ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
            ops.A i y) ∈
          sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
      (∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
        (fun y =>
          ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
            ops.AFlat i y) ∈
          sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
      (∀ k ≤ m, ∀ N : ℕ,
        (fun y =>
          (σ : ℂ) •
            commSymbol1 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
          sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
      (∀ k ≤ m, ∀ N : ℕ,
        (fun y =>
          (σ : ℂ) •
            commSymbol2 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
          sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) ∧
      (∀ k ≤ m, ∀ N : ℕ,
        (fun y =>
          ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
            (commSymbol2 fs.st.stdSys ops
              (fun w =>
                (fs.st.stdSys.tildeKappa w)⁻¹ *
                  tildeZeta fs.st.stdSys (zeta k) w) y).conjTranspose) ∈
          sigmaClassMatrix (n := n) σ (constLambda0 fs.st.LPsi fs.RS) (M N) N) := by
    let Λ₀ : ℝ := constLambda0 fs.st.LPsi fs.RS
    let x₀' : C87.TangentialSpace (2 * n - 1) := (fs.st.stdSys.Ψ (fs.wSigma σ)).1
    let U_im : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    have haFn_cd : ContDiffOn ℝ ∞ (fun z => (fs.st.stdSys.aFn z : ℂ)) U_im :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_aFn
    have hkInv_cd : ∀ μ : Fin (2 * n),
        ContDiffOn ℝ ∞ (fun z => ((fs.st.stdSys.tildeKappa z *
          C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) z : ℝ) : ℂ)) U_im := by
      intro μ
      have hinv : ContDiffOn ℝ ∞ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) U_im :=
        fs.st.stdSys.contDiffOn_tildeKappa.inv fun z hz =>
          (fs.st.stdSys.tildeKappa_pos hz).ne'
      have hpc : ContDiffOn ℝ ∞
          (C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹)) U_im :=
        contDiffOn_partialChart μ fs.st.stdSys.isOpen_image hinv
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (fs.st.stdSys.contDiffOn_tildeKappa.mul hpc)
    have hpt_eq_pc : ∀ (i : Fin (2 * n - 1)) (g : C87.ChartSpace n → ℝ) (y : C87.ChartSpace n),
        C87.partialTangential i g y =
          C87.partialChart ⟨i.val, by omega⟩ g y := by
      intro i g y
      simp [C87.partialTangential, C87.partialChart, C87.chartBasisVec, i.isLt, C87.tangentialUnit]
    have hpn_eq_pc : ∀ (g : C87.ChartSpace n → ℝ) (y : C87.ChartSpace n),
        C87.partialNormal g y =
          C87.partialChart ⟨2 * n - 1, by have := fs.two_le_n; omega⟩ g y := by
      intro g y
      simp [C87.partialNormal, C87.partialChart, C87.chartBasisVec]
    have hden_pos : ∀ N : ℕ, 0 < (4 * (n : ℝ)) * (2 : ℝ) ^ N := by
      intro N
      have := fs.two_le_n
      positivity
    have hscale_eq : ∀ N : ℕ,
        (2 : ℝ) ^ N * (K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N)) * M_base N =
          M N / (4 * (n : ℝ)) := by
      intro N
      have hn_ne : (n : ℝ) ≠ 0 := by
        have := fs.two_le_n
        positivity
      dsimp [M]
      field_simp [hn_ne]
    have hdiv_le : ∀ N : ℕ, M N / (4 * (n : ℝ)) ≤ M N := by
      intro N
      have hge1 : (1 : ℝ) ≤ 4 * (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.two_le_n
        linarith
      exact div_le_self (hM_pos N).le hge1
    have h2n_div_le : ∀ N : ℕ, (2 * (n : ℝ)) * (M N / (4 * (n : ℝ))) ≤ M N := by
      intro N
      have hn_ne : (n : ℝ) ≠ 0 := by
        have := fs.two_le_n
        positivity
      have heq : (2 * (n : ℝ)) * (M N / (4 * (n : ℝ))) = M N / 2 := by
        field_simp [hn_ne]
        ring
      rw [heq]
      exact div_le_self (hM_pos N).le (by norm_num)
    have h4n_div_eq : ∀ N : ℕ, (4 * (n : ℝ)) * (M N / (4 * (n : ℝ))) = M N := by
      intro N
      have hn_ne : (n : ℝ) ≠ 0 := by
        have := fs.two_le_n
        positivity
      field_simp [hn_ne]
    have hB_pos : ∀ N : ℕ, 0 < K N / ((4 * (n : ℝ)) * (2 : ℝ) ^ N) := by
      intro N
      exact div_pos (lt_of_lt_of_le zero_lt_one (hK_ge_one N)) (hden_pos N)
    have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by have := fs.two_le_n; omega⟩⟩
    have hcard_tan : (Fintype.card (Fin (2 * n - 1)) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Fintype.card_fin]
      have hn1 : 1 ≤ 2 * n := by have := fs.two_le_n; omega
      rw [Nat.cast_sub hn1]
      push_cast
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk i N
      refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_pos N, fun a b => ?_⟩
      have hmul : (fun y => (((σ * C87.partialTangential i
          (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) • ops.A i y) a b) =
          fun y => ops.A i y a b *
            ((σ * C87.partialChart ⟨i.val, by omega⟩
              (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) := by
        funext y
        simp only [Matrix.smul_apply, smul_eq_mul, hpt_eq_pc]
        ring
      rw [hmul]
      have hmem := (step7_leibniz N (hB_pos N) (hops.2.2.2.2.1 i a b)
        ((hK_bd N).1 i a b) k hk).2 ⟨i.val, by omega⟩
      rw [hscale_eq N] at hmem
      exact sigmaClass_mono_M (hdiv_le N) hmem
    · intro k hk i N
      refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_pos N, fun a b => ?_⟩
      have hmul : (fun y => (((σ * C87.partialTangential i
          (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) • ops.AFlat i y) a b) =
          fun y => ops.AFlat i y a b *
            ((σ * C87.partialChart ⟨i.val, by omega⟩
              (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) := by
        funext y
        simp only [Matrix.smul_apply, smul_eq_mul, hpt_eq_pc]
        ring
      rw [hmul]
      have hmem := (step7_leibniz N (hB_pos N) (hops.2.2.2.2.2.2.2.2.1 i a b)
        ((hK_bd N).2.1 i a b) k hk).2 ⟨i.val, by omega⟩
      rw [hscale_eq N] at hmem
      exact sigmaClass_mono_M (hdiv_le N) hmem
    · intro k hk N
      refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_pos N, fun a b => ?_⟩
      let μ_n : Fin (2 * n) := ⟨2 * n - 1, by have := fs.two_le_n; omega⟩
      let f0 : C87.ChartSpace n → ℂ := fun y =>
        ((fs.st.stdSys.aFn y : ℂ) * normalMatrixS1 n p q a b) *
          ((σ * C87.partialChart μ_n (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)
      let fi : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
        ops.D1 i y a b *
          ((σ * C87.partialChart ⟨i.val, by omega⟩
            (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)
      have hentry : (fun y => ((σ : ℂ) •
          commSymbol1 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) a b) =
          fun y => f0 y + ∑ i : Fin (2 * n - 1), fi i y := by
        funext y
        simp only [Matrix.smul_apply, smul_eq_mul, commSymbol1, Matrix.add_apply,
          Matrix.sum_apply, f0, fi, hpn_eq_pc, hpt_eq_pc]
        push_cast
        rw [mul_add, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by dsimp [μ_n]; ring)
          (Finset.sum_congr rfl fun i _ => by ring)
      have hf0 : f0 ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
        have hm := (step7_leibniz N (hB_pos N) (haFn_cd.mul contDiffOn_const)
          ((hK_bd N).2.2.2.2.1 a b) k hk).2 μ_n
        rwa [hscale_eq N] at hm
      have hfi : ∀ i : Fin (2 * n - 1),
          fi i ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
        intro i
        have hm := (step7_leibniz N (hB_pos N) (hops.1 i a b)
          ((hK_bd N).2.2.1 i a b) k hk).2 ⟨i.val, by omega⟩
        rwa [hscale_eq N] at hm
      have hsupp0 : tsupport f0 ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
        refine (closure_mono fun y hy => ?_).trans ((tsupport_partialChart_subset μ_n _).trans
          (step6_geom.2.2 k hk).2.2)
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [f0, h0])
      have hsuppi : ∀ i : Fin (2 * n - 1),
          tsupport (fi i) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
        intro i
        refine (closure_mono fun y hy => ?_).trans
          ((tsupport_partialChart_subset ⟨i.val, by omega⟩ _).trans
            (step6_geom.2.2 k hk).2.2)
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [fi, h0])
      have hsum := sum_mem_sigmaClass_fixed_center hfi hsuppi
      have hsupp_sum : tsupport (fun y => ∑ i : Fin (2 * n - 1), fi i y) ⊆
          Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
        tsupport_sum_subset Finset.univ fi _ fun i _ => hsuppi i
      have hadd := add_mem_sigmaClass_fixed_center hf0 hsum hsupp0 hsupp_sum
      have hM_eq : M N / (4 * (n : ℝ)) + (Fintype.card (Fin (2 * n - 1)) : ℝ) *
          (M N / (4 * (n : ℝ))) = (2 * (n : ℝ)) * (M N / (4 * (n : ℝ))) := by
        rw [hcard_tan]
        ring
      rw [hentry]
      rw [hM_eq] at hadd
      exact sigmaClass_mono_M (h2n_div_le N) hadd
    · intro k hk N
      refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_pos N, fun a b => ?_⟩
      let μ_n : Fin (2 * n) := ⟨2 * n - 1, by have := fs.two_le_n; omega⟩
      let f0 : C87.ChartSpace n → ℂ := fun y =>
        ((fs.st.stdSys.aFn y : ℂ) * normalMatrixS2 n p q a b) *
          ((σ * C87.partialChart μ_n (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)
      let fi : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
        ops.D2 i y a b *
          ((σ * C87.partialChart ⟨i.val, by omega⟩
            (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ)
      have hentry : (fun y => ((σ : ℂ) •
          commSymbol2 fs.st.stdSys ops (tildeZeta fs.st.stdSys (zeta k)) y) a b) =
          fun y => f0 y + ∑ i : Fin (2 * n - 1), fi i y := by
        funext y
        simp only [Matrix.smul_apply, smul_eq_mul, commSymbol2, Matrix.add_apply,
          Matrix.sum_apply, f0, fi, hpn_eq_pc, hpt_eq_pc]
        push_cast
        rw [mul_add, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by dsimp [μ_n]; ring)
          (Finset.sum_congr rfl fun i _ => by ring)
      have hf0 : f0 ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
        have hm := (step7_leibniz N (hB_pos N) (haFn_cd.mul contDiffOn_const)
          ((hK_bd N).2.2.2.2.2.1 a b) k hk).2 μ_n
        rwa [hscale_eq N] at hm
      have hfi : ∀ i : Fin (2 * n - 1),
          fi i ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
        intro i
        have hm := (step7_leibniz N (hB_pos N) (hops.2.2.1 i a b)
          ((hK_bd N).2.2.2.1 i a b) k hk).2 ⟨i.val, by omega⟩
        rwa [hscale_eq N] at hm
      have hsupp0 : tsupport f0 ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
        refine (closure_mono fun y hy => ?_).trans ((tsupport_partialChart_subset μ_n _).trans
          (step6_geom.2.2 k hk).2.2)
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [f0, h0])
      have hsuppi : ∀ i : Fin (2 * n - 1),
          tsupport (fi i) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
        intro i
        refine (closure_mono fun y hy => ?_).trans
          ((tsupport_partialChart_subset ⟨i.val, by omega⟩ _).trans
            (step6_geom.2.2 k hk).2.2)
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by simp [fi, h0])
      have hsum := sum_mem_sigmaClass_fixed_center hfi hsuppi
      have hsupp_sum : tsupport (fun y => ∑ i : Fin (2 * n - 1), fi i y) ⊆
          Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
        tsupport_sum_subset Finset.univ fi _ fun i _ => hsuppi i
      have hadd := add_mem_sigmaClass_fixed_center hf0 hsum hsupp0 hsupp_sum
      have hM_eq : M N / (4 * (n : ℝ)) + (Fintype.card (Fin (2 * n - 1)) : ℝ) *
          (M N / (4 * (n : ℝ))) = (2 * (n : ℝ)) * (M N / (4 * (n : ℝ))) := by
        rw [hcard_tan]
        ring
      rw [hentry]
      rw [hM_eq] at hadd
      exact sigmaClass_mono_M (h2n_div_le N) hadd
    · intro k hk N
      let ψ := tildeZeta fs.st.stdSys (zeta k)
      let φ : C87.ChartSpace n → ℝ := fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * ψ w
      have hκ_pc : ∀ (μ : Fin (2 * n)) (y : C87.ChartSpace n),
          (fs.st.stdSys.tildeKappa y * σ) * C87.partialChart μ φ y =
            σ * (fs.st.stdSys.tildeKappa y *
              C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) y) * ψ y +
            σ * C87.partialChart μ ψ y := by
        intro μ y
        by_cases hy_ts : y ∈ tsupport ψ
        · have hy_im : y ∈ U_im :=
            chartCompactBall_subset_image_Uc fs.st
              ((step6_geom.1 k hk).trans (Set.image_mono
                (fs.quarter_R1_subset_half_R0.trans Metric.ball_subset_closedBall)) hy_ts)
          have hinv_cd : ContDiffOn ℝ ∞ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) U_im :=
            fs.st.stdSys.contDiffOn_tildeKappa.inv fun z hz =>
              (fs.st.stdSys.tildeKappa_pos hz).ne'
          have hdk : DifferentiableAt ℝ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) y :=
            (hinv_cd.contDiffAt (fs.st.stdSys.isOpen_image.mem_nhds hy_im)).differentiableAt (by simp)
          have hdψ : DifferentiableAt ℝ ψ y :=
            (step6_geom.2.2 k hk).1.differentiable (by simp) y
          have hfd : C87.partialChart μ φ y =
              C87.partialChart μ (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) y * ψ y +
                (fs.st.stdSys.tildeKappa y)⁻¹ * C87.partialChart μ ψ y := by
            change fderiv ℝ ((fun u => (fs.st.stdSys.tildeKappa u)⁻¹) * ψ) y
                (C87.chartBasisVec n μ) = _
            rw [(hdk.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv]
            simp only [add_apply, smul_apply, C87.partialChart, smul_eq_mul]
            ring
          have hkne : fs.st.stdSys.tildeKappa y ≠ 0 :=
            (fs.st.stdSys.tildeKappa_pos hy_im).ne'
          rw [hfd]
          field_simp [hkne]
        · have hev0 : φ =ᶠ[nhds y] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_ts] with w hw
            have h0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
            simp [φ, h0]
          have hpcφ : C87.partialChart μ φ y = 0 := by
            change fderiv ℝ φ y (C87.chartBasisVec n μ) = 0
            rw [hev0.fderiv_eq]
            simp
          have hpcψ : C87.partialChart μ ψ y = 0 :=
            image_eq_zero_of_notMem_tsupport
              (fun hmem => hy_ts (tsupport_partialChart_subset μ ψ hmem))
          have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_ts
          rw [hpcφ, hpcψ, hψ0]
          ring
      have hmat_pre : (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
            commSymbol2 fs.st.stdSys ops φ y) ∈
          sigmaClassMatrix (n := n) σ Λ₀ (M N) N := by
        refine ⟨fs.st.S.hn, hσ.mem_Ioc_one, one_le_constLambda0 _ _, hM_pos N, fun a b => ?_⟩
        let μ_n : Fin (2 * n) := ⟨2 * n - 1, by have := fs.two_le_n; omega⟩
        let g0 : C87.ChartSpace n → ℂ := fun y =>
          (σ : ℂ) * (((fs.st.stdSys.aFn y : ℂ) * normalMatrixS2 n p q a b *
            ((fs.st.stdSys.tildeKappa y * C87.partialChart μ_n
              (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) y : ℝ) : ℂ)) * (ψ y : ℂ))
        let f0 : C87.ChartSpace n → ℂ := fun y =>
          ((fs.st.stdSys.aFn y : ℂ) * normalMatrixS2 n p q a b) *
            ((σ * C87.partialChart μ_n ψ y : ℝ) : ℂ)
        let gi : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
          (σ : ℂ) * ((ops.D2 i y a b *
            ((fs.st.stdSys.tildeKappa y * C87.partialChart ⟨i.val, by omega⟩
              (fun u => (fs.st.stdSys.tildeKappa u)⁻¹) y : ℝ) : ℂ)) * (ψ y : ℂ))
        let fi : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
          ops.D2 i y a b * ((σ * C87.partialChart ⟨i.val, by omega⟩ ψ y : ℝ) : ℂ)
        have hentry : (fun y => (((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
            commSymbol2 fs.st.stdSys ops φ y) a b) =
            fun y => (g0 y + f0 y) +
              ((∑ i : Fin (2 * n - 1), gi i y) + ∑ i : Fin (2 * n - 1), fi i y) := by
          funext y
          simp only [Matrix.smul_apply, smul_eq_mul, commSymbol2, Matrix.add_apply,
            Matrix.sum_apply, g0, f0, gi, fi, hpn_eq_pc, hpt_eq_pc]
          have hnorm : ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
              (((fs.st.stdSys.aFn y * C87.partialChart μ_n φ y : ℝ) : ℂ) *
                normalMatrixS2 n p q a b) = g0 y + f0 y := by
            have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hκ_pc μ_n y)
            have hC : ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
                ((fs.st.stdSys.aFn y * C87.partialChart μ_n φ y : ℝ) : ℂ) =
                (fs.st.stdSys.aFn y : ℂ) *
                  (((fs.st.stdSys.tildeKappa y * σ) * C87.partialChart μ_n φ y : ℝ) : ℂ) := by
              push_cast
              ring
            dsimp [g0, f0]
            rw [← mul_assoc, hC, h1]
            push_cast
            ring
          have htan : ∀ i : Fin (2 * n - 1),
              ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
                (((C87.partialChart ⟨i.val, by omega⟩ φ y : ℝ) : ℂ) * ops.D2 i y a b) =
                gi i y + fi i y := by
            intro i
            have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hκ_pc ⟨i.val, by omega⟩ y)
            have hC : ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
                ((C87.partialChart ⟨i.val, by omega⟩ φ y : ℝ) : ℂ) =
                (((fs.st.stdSys.tildeKappa y * σ) *
                  C87.partialChart ⟨i.val, by omega⟩ φ y : ℝ) : ℂ) := by
              push_cast
              rfl
            dsimp [gi, fi]
            rw [← mul_assoc, hC, h1]
            push_cast
            ring
          rw [mul_add, hnorm, Finset.mul_sum]
          have hsum_eq : (∑ i : Fin (2 * n - 1),
              ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
                (((C87.partialChart ⟨i.val, by omega⟩ φ y : ℝ) : ℂ) * ops.D2 i y a b)) =
              (∑ i : Fin (2 * n - 1), gi i y) + ∑ i : Fin (2 * n - 1), fi i y := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => htan i
          rw [hsum_eq]
        have hσ_norm_le : ‖(σ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hσ.σ_pos.le]
          exact hσ.le_one
        have hg0 : g0 ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
          have hm := (step7_leibniz N (hB_pos N)
            ((haFn_cd.mul
              (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => normalMatrixS2 n p q a b) U_im)).mul
              (hkInv_cd μ_n))
            ((hK_bd N).2.2.2.2.2.2.2 μ_n a b) k hk).1
          rw [hscale_eq N] at hm
          simpa [g0, one_mul] using const_mul_mem_sigmaClass hm (σ : ℂ) zero_lt_one hσ_norm_le
        have hf0 : f0 ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
          have hm := (step7_leibniz N (hB_pos N)
            (haFn_cd.mul
              (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => normalMatrixS2 n p q a b) U_im))
            ((hK_bd N).2.2.2.2.2.1 a b) k hk).2 μ_n
          rwa [hscale_eq N] at hm
        have hgi : ∀ i : Fin (2 * n - 1),
            gi i ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
          intro i
          have hm := (step7_leibniz N (hB_pos N)
            ((hops.2.2.1 i a b).mul (hkInv_cd ⟨i.val, by omega⟩))
            ((hK_bd N).2.2.2.2.2.2.1 ⟨i.val, by omega⟩ i a b) k hk).1
          rw [hscale_eq N] at hm
          simpa [gi, one_mul] using const_mul_mem_sigmaClass hm (σ : ℂ) zero_lt_one hσ_norm_le
        have hfi : ∀ i : Fin (2 * n - 1),
            fi i ∈ sigmaClass (n := n) σ Λ₀ (M N / (4 * (n : ℝ))) N := by
          intro i
          have hm := (step7_leibniz N (hB_pos N) (hops.2.2.1 i a b)
            ((hK_bd N).2.2.2.1 i a b) k hk).2 ⟨i.val, by omega⟩
          rwa [hscale_eq N] at hm
        have hsupp_g0 : tsupport g0 ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
          refine (closure_mono fun y hy => ?_).trans (step6_geom.2.2 k hk).2.2
          rw [Function.mem_support] at hy ⊢
          exact fun h0 => hy (by simp [g0, ψ, h0])
        have hsupp_f0 : tsupport f0 ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
          refine (closure_mono fun y hy => ?_).trans ((tsupport_partialChart_subset μ_n _).trans
            (step6_geom.2.2 k hk).2.2)
          rw [Function.mem_support] at hy ⊢
          exact fun h0 => hy (by simp [f0, ψ, h0])
        have hsupp_gi : ∀ i : Fin (2 * n - 1),
            tsupport (gi i) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
          intro i
          refine (closure_mono fun y hy => ?_).trans (step6_geom.2.2 k hk).2.2
          rw [Function.mem_support] at hy ⊢
          exact fun h0 => hy (by simp [gi, ψ, h0])
        have hsupp_fi : ∀ i : Fin (2 * n - 1),
            tsupport (fi i) ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ := by
          intro i
          refine (closure_mono fun y hy => ?_).trans
            ((tsupport_partialChart_subset ⟨i.val, by omega⟩ _).trans
              (step6_geom.2.2 k hk).2.2)
          rw [Function.mem_support] at hy ⊢
          exact fun h0 => hy (by simp [fi, ψ, h0])
        have hsum_gi := sum_mem_sigmaClass_fixed_center hgi hsupp_gi
        have hsum_fi := sum_mem_sigmaClass_fixed_center hfi hsupp_fi
        have hsupp_g0f0 : tsupport (fun y => g0 y + f0 y) ⊆
            Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
          (tsupport_add _ _).trans (Set.union_subset hsupp_g0 hsupp_f0)
        have hsupp_sgi : tsupport (fun y => ∑ i : Fin (2 * n - 1), gi i y) ⊆
            Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
          tsupport_sum_subset Finset.univ gi _ fun i _ => hsupp_gi i
        have hsupp_sfi : tsupport (fun y => ∑ i : Fin (2 * n - 1), fi i y) ⊆
            Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
          tsupport_sum_subset Finset.univ fi _ fun i _ => hsupp_fi i
        have hsupp_sgf : tsupport (fun y =>
            (∑ i : Fin (2 * n - 1), gi i y) + ∑ i : Fin (2 * n - 1), fi i y) ⊆
            Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ :=
          (tsupport_add _ _).trans (Set.union_subset hsupp_sgi hsupp_sfi)
        have hadd1 := add_mem_sigmaClass_fixed_center hg0 hf0 hsupp_g0 hsupp_f0
        have hadd2 := add_mem_sigmaClass_fixed_center hsum_gi hsum_fi hsupp_sgi hsupp_sfi
        have hadd_all := add_mem_sigmaClass_fixed_center hadd1 hadd2 hsupp_g0f0 hsupp_sgf
        have hM_eq : (M N / (4 * (n : ℝ)) + M N / (4 * (n : ℝ))) +
            ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (M N / (4 * (n : ℝ))) +
              (Fintype.card (Fin (2 * n - 1)) : ℝ) * (M N / (4 * (n : ℝ)))) = M N := by
          rw [hcard_tan]
          calc (M N / (4 * (n : ℝ)) + M N / (4 * (n : ℝ))) +
                ((2 * (n : ℝ) - 1) * (M N / (4 * (n : ℝ))) +
                  (2 * (n : ℝ) - 1) * (M N / (4 * (n : ℝ))))
              = (4 * (n : ℝ)) * (M N / (4 * (n : ℝ))) := by ring
            _ = M N := h4n_div_eq N
        rw [hentry]
        rwa [hM_eq] at hadd_all
      have hconj := conjTranspose_mem_sigmaClassMatrix hmat_pre
      have heq_conj : (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
          (commSymbol2 fs.st.stdSys ops φ y).conjTranspose) =
          fun y => (((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
            commSymbol2 fs.st.stdSys ops φ y).conjTranspose := by
        funext y
        rw [Matrix.conjTranspose_smul]
        simp
      rw [heq_conj]
      exact hconj
  refine ⟨step2_zeta.1, step2_zeta.2, step3.1, step3.2.1, step3.2.2.1, step3.2.2.2.1,
    step3.2.2.2.2.1, step3.2.2.2.2.2, step6_geom.1, step6_geom.2.1, ?_, ?_, ?_, ?_,
    step7_mats.1, step7_mats.2.1, step7_mats.2.2.1, step7_mats.2.2.2.1, step7_mats.2.2.2.2⟩
  · intro k hk N
    have hle : M_base N ≤ M N :=
      le_mul_of_one_le_left (hM_base_pos N).le (hK_ge_one N)
    exact sigmaClassReal_mono_M hle (step5_sigmaClass.1 k hk N)
  · intro k hk μ N
    have hle : M_base N ≤ M N :=
      le_mul_of_one_le_left (hM_base_pos N).le (hK_ge_one N)
    exact sigmaClassReal_mono_M hle (step5_sigmaClass.2 k hk μ N)
  · intro k hk y
    have hle : M_base 1 ≤ M 1 :=
      le_mul_of_one_le_left (hM_base_pos 1).le (hK_ge_one 1)
    exact (hM_base_bd hσ |>.2.2 k hk y).trans
      (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hσ.σ_pos.le))
  · intro N b B hB hb hbd k hk
    have hle : (2 : ℝ) ^ N * B * M_base N ≤ (2 : ℝ) ^ N * B * M N := by
      have hMle : M_base N ≤ M N :=
        le_mul_of_one_le_left (hM_base_pos N).le (hK_ge_one N)
      exact mul_le_mul_of_nonneg_left hMle (by positivity)
    have hpair := step7_leibniz N hB hb hbd k hk
    exact ⟨sigmaClass_mono_M hle hpair.1, fun μ => sigmaClass_mono_M hle (hpair.2 μ)⟩

end Catlin.C83.W9
