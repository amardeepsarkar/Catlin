import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.Ord
import Catlin.C87.W6a.OrdProps
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Polynomials.HarmonicHomogeneous

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-! ### Helper lemmas for `polarLaplacian` -/

section Helpers

private theorem one_le_n_of_isDefiningOn {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (hr : IsDefiningOn Ω U_dom r) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  apply hr.dr_ne 0 h0_U
  ext v
  have hv0 : v = 0 := Subsingleton.elim v 0
  simp [hv0]

private theorem r_zero_of_isDefiningOn {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (h0_bΩ : (0 : Cn n) ∈ frontier Ω)
    (hr : IsDefiningOn Ω U_dom r) : r 0 = 0 :=
  setting.r_eq_zero ⟨le_rfl, one_le_n_of_isDefiningOn h0_U hr, h0_U, h0_bΩ, hr⟩

/-- Boundary-shift lemma directly from `IsDefiningOn` at `0 ∈ frontier Ω ∩ U_dom`. -/
private theorem boundaryShift_r_zero {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (h0_bΩ : (0 : Cn n) ∈ frontier Ω)
    (hr : IsDefiningOn Ω U_dom r) :
    ∃ (e_hat : Cn n) (ρ₁ c₁ : ℝ),
      ‖e_hat‖ = 1 ∧ 0 < ρ₁ ∧ 0 < c₁ ∧
      ∀ z ∈ Metric.ball (0 : Cn n) ρ₁,
        ∃ s : ℝ, |s| ≤ |r z| / c₁ ∧ z + s • e_hat ∈ U_dom ∧ r (z + s • e_hat) = 0 := by
  have hr0 : r 0 = 0 := r_zero_of_isDefiningOn h0_U h0_bΩ hr
  have step1 :
      ∃ (e_hat : Cn n) (c₁ ρ'₁ s₀ : ℝ),
        ‖e_hat‖ = 1 ∧ 0 < c₁ ∧ 0 < ρ'₁ ∧ 0 < s₀ ∧
        ∀ z ∈ Metric.ball (0 : Cn n) ρ'₁, ∀ s : ℝ, |s| ≤ s₀ →
          z + s • e_hat ∈ U_dom ∧
          HasDerivAt (fun t : ℝ => r (z + t • e_hat))
            (fderiv ℝ r (z + s • e_hat) e_hat) s ∧
          c₁ ≤ fderiv ℝ r (z + s • e_hat) e_hat := by
    obtain ⟨v₀, hv₀⟩ : ∃ v : Cn n, fderiv ℝ r 0 v ≠ 0 := by
      by_contra hall
      exact hr.dr_ne 0 h0_U (ContinuousLinearMap.ext fun v => by_contra fun hv => hall ⟨v, hv⟩)
    let v₁ : Cn n := if 0 < fderiv ℝ r 0 v₀ then v₀ else -v₀
    have hv₁_pos : 0 < fderiv ℝ r 0 v₁ := by
      dsimp [v₁]
      split_ifs with hpos
      · exact hpos
      · rw [map_neg, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt hpos) hv₀
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv₁_pos
      exact lt_irrefl 0 hv₁_pos
    let e_hat : Cn n := (‖v₁‖⁻¹ : ℝ) • v₁
    have he_norm : ‖e_hat‖ = 1 := by
      dsimp [e_hat]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
    have hdr_e : 0 < fderiv ℝ r 0 e_hat := by
      dsimp [e_hat]
      rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₁_ne)) hv₁_pos
    let c₁ : ℝ := fderiv ℝ r 0 e_hat / 2
    have hc₁ : 0 < c₁ := half_pos hdr_e
    have hcd0 : ContDiffAt ℝ ∞ r 0 :=
      hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0_U)
    have hcont_fd : ContinuousAt (fderiv ℝ r) 0 :=
      hcd0.continuousAt_fderiv (by simp)
    have hcont_eval : ContinuousAt (fun w : Cn n => fderiv ℝ r w e_hat) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ e_hat).continuous.continuousAt.comp hcont_fd
    have hev_dr : ∀ᶠ w in 𝓝 (0 : Cn n), c₁ < fderiv ℝ r w e_hat :=
      hcont_eval.eventually (Ioi_mem_nhds (by dsimp [c₁]; linarith))
    have hev_U : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ U_dom :=
      hr.isOpen.mem_nhds h0_U
    obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp (hev_U.and hev_dr)
    refine ⟨e_hat, c₁, R / 2, R / 2, he_norm, hc₁, half_pos hR_pos, half_pos hR_pos, ?_⟩
    intro z hz s hs
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hw_dist : dist (z + s • e_hat) 0 < R := by
      rw [dist_zero_right]
      calc ‖z + s • e_hat‖
          ≤ ‖z‖ + ‖s • e_hat‖ := norm_add_le z (s • e_hat)
        _ = ‖z‖ + |s| * ‖e_hat‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖z‖ + |s| := by rw [he_norm, mul_one]
        _ < R / 2 + R / 2 := add_lt_add_of_lt_of_le hz hs
        _ = R := add_halves R
    obtain ⟨hwU, hwc₁⟩ := hR hw_dist
    have hdiff : DifferentiableAt ℝ r (z + s • e_hat) :=
      (hr.smooth.contDiffAt (hr.isOpen.mem_nhds hwU)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => z + t • e_hat) e_hat s := by
      simpa using ((hasDerivAt_id s).smul_const e_hat).const_add z
    exact ⟨hwU, hdiff.hasFDerivAt.comp_hasDerivAt s hline, hwc₁.le⟩
  obtain ⟨e_hat, c₁, ρ'₁, s₀, he_norm, hc₁, hρ'₁, hs₀, hstep1⟩ := step1
  have hr_cont : ContinuousAt r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0_U)).continuousAt
  have hev_r : ∀ᶠ z in 𝓝 (0 : Cn n), |r z| < c₁ * s₀ :=
    hr_cont.abs.eventually (Iio_mem_nhds (by simp [hr0, mul_pos hc₁ hs₀]))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_r
  refine ⟨e_hat, min ρ'₁ δ, c₁, he_norm, lt_min hρ'₁ hδ_pos, hc₁, fun z hz => ?_⟩
  have hz_ρ'₁ : z ∈ Metric.ball (0 : Cn n) ρ'₁ :=
    Metric.ball_subset_ball (min_le_left ρ'₁ δ) hz
  have hrz_lt : |r z| < c₁ * s₀ :=
    hδ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right ρ'₁ δ))
  let φ : ℝ → ℝ := fun t => r (z + t • e_hat)
  let φ' : ℝ → ℝ := fun t => fderiv ℝ r (z + t • e_hat) e_hat
  have hφ0 : φ 0 = r z := by simp [φ]
  have hφ_deriv : ∀ t ∈ Set.Icc (-s₀) s₀, HasDerivAt φ (φ' t) t ∧ c₁ ≤ φ' t := fun t ht =>
    ⟨(hstep1 z hz_ρ'₁ t (abs_le.mpr ht)).2.1, (hstep1 z hz_ρ'₁ t (abs_le.mpr ht)).2.2⟩
  have hφ_cont : ContinuousOn φ (Set.Icc (-s₀) s₀) :=
    fun t ht => (hφ_deriv t ht).1.continuousAt.continuousWithinAt
  have hmvt : ∀ a ∈ Set.Icc (-s₀) s₀, ∀ b ∈ Set.Icc (-s₀) s₀, a ≤ b →
      c₁ * (b - a) ≤ φ b - φ a := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsub : Set.Icc a b ⊆ Set.Icc (-s₀) s₀ := Set.Icc_subset_Icc ha.1 hb.2
      obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope φ φ' hlt (hφ_cont.mono hsub)
          (fun t ht => (hφ_deriv t (hsub (Set.Ioo_subset_Icc_self ht))).1)
      have hc₁_ξ : c₁ ≤ φ' ξ := (hφ_deriv ξ (hsub (Set.Ioo_subset_Icc_self hξ))).2
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hc₁_ξ
      exact hc₁_ξ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-s₀) s₀ := ⟨by linarith, hs₀.le⟩
  have hneg_mem : -s₀ ∈ Set.Icc (-s₀) s₀ := ⟨le_rfl, by linarith⟩
  have hpos_mem : s₀ ∈ Set.Icc (-s₀) s₀ := ⟨by linarith, le_rfl⟩
  have h_at_neg : c₁ * (0 - (-s₀)) ≤ φ 0 - φ (-s₀) :=
    hmvt (-s₀) hneg_mem 0 h0_mem (by linarith)
  have h_at_pos : c₁ * (s₀ - 0) ≤ φ s₀ - φ 0 :=
    hmvt 0 h0_mem s₀ hpos_mem hs₀.le
  have hφ_neg : φ (-s₀) < 0 := by linarith [hφ0, (abs_lt.mp hrz_lt).2, h_at_neg]
  have hφ_pos : 0 < φ s₀ := by linarith [hφ0, (abs_lt.mp hrz_lt).1, h_at_pos]
  obtain ⟨s, hs_mem, hs_zero⟩ :=
    intermediate_value_Icc (by linarith : -s₀ ≤ s₀) hφ_cont ⟨hφ_neg.le, hφ_pos.le⟩
  have hcs : c₁ * |s| ≤ |r z| := by
    rcases le_or_gt 0 s with hs_nonneg | hs_neg
    · have h1 := hmvt 0 h0_mem s hs_mem hs_nonneg
      rw [abs_of_nonneg hs_nonneg]
      linarith [hφ0, hs_zero, neg_le_abs (r z)]
    · have h1 := hmvt s hs_mem 0 h0_mem hs_neg.le
      rw [abs_of_neg hs_neg]
      linarith [hφ0, hs_zero, le_abs_self (r z)]
  have hzU : z + s • e_hat ∈ U_dom := (hstep1 z hz_ρ'₁ s (abs_le.mpr hs_mem)).1
  exact ⟨s, (le_div_iff₀ hc₁).mpr (by linarith), hzU, hs_zero⟩

/-! ### Order and smoothness helpers -/

private theorem smoothNear_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (h : SmoothNear f x) : SmoothNear (fun y => conj (f y)) x := by
  obtain ⟨U, hU, hx, hfU⟩ := h
  exact ⟨U, hU, hx, Complex.conjCLE.contDiff.comp_contDiffOn hfU⟩

private theorem ord_conj_ge {f : ℂ → ℂ} (hf : SmoothNear f 0) {k : ℕ}
    (hk : (k : ℕ∞) ≤ ord f) : (k : ℕ∞) ≤ ord (fun ζ => conj (f ζ)) := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := (ordProps.1 hf k).mp hk
  refine (ordProps.1 (smoothNear_conj hf) k).mpr ⟨C, δ, hC, hδ, fun t ht => ?_⟩
  simpa [Complex.norm_conj] using hb t ht

private theorem ord_add_ge {f g : ℂ → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) {k : ℕ}
    (hkf : (k : ℕ∞) ≤ ord f) (hkg : (k : ℕ∞) ≤ ord g) :
    (k : ℕ∞) ≤ ord (fun t => f t + g t) :=
  (le_min hkf hkg).trans (ordProps.2.2.1 hf hg)

private theorem ord_neg_ge {f : ℂ → ℂ} (hf : SmoothNear f 0) {k : ℕ}
    (hk : (k : ℕ∞) ≤ ord f) : (k : ℕ∞) ≤ ord (fun t => -f t) := by
  have heq : (fun t => -f t) = fun t => (-1 : ℂ) * f t := by funext t; ring
  rw [heq]
  exact hk.trans (ordProps.2.2.2.1 hf ⟨Set.univ, isOpen_univ, Set.mem_univ 0, contDiffOn_const⟩).1

private theorem ord_sub_ge {f g : ℂ → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) {k : ℕ}
    (hkf : (k : ℕ∞) ≤ ord f) (hkg : (k : ℕ∞) ≤ ord g) :
    (k : ℕ∞) ≤ ord (fun t => f t - g t) := by
  have heq : (fun t => f t - g t) = fun t => f t + -g t := by funext t; ring
  rw [heq]
  exact ord_add_ge hf (SmoothNear.neg hg) hkf (ord_neg_ge hg hkg)

private theorem ord_finset_sum_ge {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hsm : ∀ i ∈ s, SmoothNear (F i) 0) {k : ℕ} (hk : ∀ i ∈ s, (k : ℕ∞) ≤ ord (F i)) :
    SmoothNear (fun t => ∑ i ∈ s, F i t) 0 ∧ (k : ℕ∞) ≤ ord (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ 0, contDiffOn_const⟩, ?_⟩
    change (k : ℕ∞) ≤ ord (0 : ℂ → ℂ)
    rw [ord_zero_complex]
    exact le_top
  | insert a s ha ih =>
    have ha_sm := hsm a (Finset.mem_insert_self a s)
    have ha_k := hk a (Finset.mem_insert_self a s)
    obtain ⟨hs_sm, hs_k⟩ := ih (fun i hi => hsm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
      funext t; exact Finset.sum_insert ha
    rw [heq]
    exact ⟨SmoothNear.add ha_sm hs_sm, ord_add_ge ha_sm hs_sm ha_k hs_k⟩

private theorem ord_real_sq_norm_ge {d : ℕ} {E : ℂ → Cn d}
    (hE_sm : ∀ j : Fin d, SmoothNear (fun ζ => E ζ j) 0)
    {p : ℕ} (hp : (p : ℕ∞) ≤ ord E) :
    SmoothNear (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) 0 ∧
      ((2 * p : ℕ) : ℕ∞) ≤ ord (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ => ∑ j : Fin d, E ζ j * conj (E ζ j) := by
    funext ζ
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hsm : SmoothNear (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) 0 := by
    rw [heq]
    exact (ord_finset_sum_ge (s := Finset.univ)
      (F := fun j ζ => E ζ j * conj (E ζ j))
      (fun j _ => SmoothNear.mul (hE_sm j) (smoothNear_conj (hE_sm j)))
      (k := 0) (fun _ _ => zero_le)).1
  refine ⟨hsm, ?_⟩
  rw [ordProps.1 hsm (2 * p)]
  have hex : ∀ j : Fin d, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖E t j‖ ≤ C * ‖t‖ ^ p := by
    intro j
    have hpj : (p : ℕ∞) ≤ ord (fun t => E t j) := by
      rw [ord_cn_eq] at hp
      exact hp.trans (iInf_le _ j)
    obtain ⟨C, δ, hC, hδ, hb⟩ := (ordProps.1 (hE_sm j) p).mp hpj
    exact ⟨C, hC, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht => hb t ht⟩
  choose C _ hev using hex
  have hall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j : Fin d, ‖E t j‖ ≤ C j * ‖t‖ ^ p :=
    Filter.eventually_all.mpr hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨(∑ j : Fin d, C j ^ 2) + 1, δ, by positivity, hδ, fun t ht => ?_⟩
  have hb := hball (show dist t 0 < δ from ht)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  calc ∑ j : Fin d, ‖E t j‖ ^ 2
      ≤ ∑ j : Fin d, (C j * ‖t‖ ^ p) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact sq_le_sq' (by linarith [norm_nonneg (E t j), hb j]) (hb j)
    _ = (∑ j : Fin d, C j ^ 2) * ‖t‖ ^ (2 * p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ((∑ j : Fin d, C j ^ 2) + 1) * ‖t‖ ^ (2 * p) := by
        gcongr
        linarith

/-! ### 1D Holomorphic Taylor Polynomial up to degree `m'` -/

private theorem iterate_deriv_pow (a : ℕ) :
    ∀ (u : ℕ) (ζ : ℂ), deriv^[u] (fun w : ℂ => w ^ a) ζ = (a.descFactorial u : ℂ) * ζ ^ (a - u)
  | 0, ζ => by simp
  | u + 1, ζ => by
    rw [Function.iterate_succ_apply']
    have hfun : deriv^[u] (fun w : ℂ => w ^ a) =
        fun w : ℂ => (a.descFactorial u : ℂ) * w ^ (a - u) :=
      funext (iterate_deriv_pow a u)
    rw [hfun]
    have hd : HasDerivAt (fun w : ℂ => (a.descFactorial u : ℂ) * w ^ (a - u))
        ((a.descFactorial u : ℂ) * (((a - u : ℕ) : ℂ) * ζ ^ (a - u - 1))) ζ :=
      (hasDerivAt_pow (a - u) ζ).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

private theorem iterate_deriv_pow_zero (a u : ℕ) :
    deriv^[u] (fun w : ℂ => w ^ a) 0 = if u = a then (a.factorial : ℂ) else 0 := by
  rw [iterate_deriv_pow]
  rcases lt_trichotomy u a with hlt | rfl | hgt
  · have hne : u ≠ a := hlt.ne
    have hsub : a - u ≠ 0 := by omega
    simp [hne, zero_pow hsub]
  · simp [Nat.descFactorial_self]
  · have hne : u ≠ a := hgt.ne'
    have hdesc : a.descFactorial u = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
    simp [hne, hdesc]

private noncomputable def holoTaylorCoeff (f : ℂ → ℂ) (a : ℕ) : ℂ :=
  deriv^[a] f 0 / (a.factorial : ℂ)

private noncomputable def holoTaylorPoly (f : ℂ → ℂ) (m' : ℕ) (ζ : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (m' + 1), holoTaylorCoeff f a * ζ ^ a

private theorem holoTaylorPoly_differentiable (f : ℂ → ℂ) (m' : ℕ) :
    Differentiable ℂ (holoTaylorPoly f m') := by
  intro ζ
  unfold holoTaylorPoly
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact (differentiableAt_id.pow a).const_mul _

private theorem holoTaylorCoeff_eq_zero_of_lt_ord {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (disc δ)) {k : ℕ} (hk : (k : ℕ∞) ≤ ord f) {a : ℕ}
    (ha : a < k) : holoTaylorCoeff f a = 0 := by
  unfold holoTaylorCoeff
  have hda : deriv^[a] f 0 = 0 := by
    by_contra hne
    have hord := ord_of_differentiableOn_complex (isOpen_disc δ) (zero_mem_disc.mpr hδ) hf
    have hle : ord f ≤ (a : ℕ∞) := by
      rw [hord]
      exact sInf_le ⟨a, hne, rfl⟩
    have hka : (k : ℕ∞) ≤ (a : ℕ∞) := hk.trans hle
    have hka' : k ≤ a := by exact_mod_cast hka
    omega
  simp [hda]

private theorem holoTaylorPoly_eq_sum_Icc {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (disc δ)) {k : ℕ} (hk : (k : ℕ∞) ≤ ord f) (m' : ℕ) (ζ : ℂ) :
    holoTaylorPoly f m' ζ = ∑ a ∈ Finset.Icc k m', holoTaylorCoeff f a * ζ ^ a := by
  unfold holoTaylorPoly
  rw [← Finset.sum_subset (s₁ := Finset.Icc k m') (s₂ := Finset.range (m' + 1))
    (fun a ha => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ha).2; omega))]
  intro a ha hnot
  have ham : a ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hak : a < k := by
    by_contra hge
    exact hnot (Finset.mem_Icc.mpr ⟨Nat.le_of_not_lt hge, ham⟩)
  rw [holoTaylorCoeff_eq_zero_of_lt_ord hδ hf hk hak, zero_mul]

private theorem iterate_deriv_add_on {U : Set ℂ} (hU : IsOpen U) :
    ∀ (u : ℕ) {f g : ℂ → ℂ}, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      Set.EqOn (deriv^[u] (fun z => f z + g z)) (fun z => deriv^[u] f z + deriv^[u] g z) U ∧
      DifferentiableOn ℂ (deriv^[u] f) U ∧ DifferentiableOn ℂ (deriv^[u] g) U
  | 0, f, g, hf, hg => ⟨fun _ _ => rfl, hf, hg⟩
  | u + 1, f, g, hf, hg => by
    obtain ⟨heq, hdf, hdg⟩ := iterate_deriv_add_on hU u hf hg
    have hdf' : DifferentiableOn ℂ (deriv (deriv^[u] f)) U :=
      (hdf.analyticOnNhd hU).deriv.differentiableOn
    have hdg' : DifferentiableOn ℂ (deriv (deriv^[u] g)) U :=
      (hdg.analyticOnNhd hU).deriv.differentiableOn
    refine ⟨fun z hz => ?_, by simpa [Function.iterate_succ_apply'] using hdf',
      by simpa [Function.iterate_succ_apply'] using hdg'⟩
    simp only [Function.iterate_succ_apply']
    have hnhd : deriv^[u] (fun w => f w + g w) =ᶠ[𝓝 z] fun w => deriv^[u] f w + deriv^[u] g w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [hnhd.deriv_eq]
    have hd1 := (hdf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hd2 := (hdg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    exact (hd1.add hd2).deriv

private theorem iterate_deriv_const_mul_on {U : Set ℂ} (hU : IsOpen U) (c : ℂ) :
    ∀ (u : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      Set.EqOn (deriv^[u] (fun z => c * f z)) (fun z => c * deriv^[u] f z) U
  | 0, _, _ => fun _ _ => rfl
  | u + 1, f, hf => by
    intro z hz
    have heq := iterate_deriv_const_mul_on hU c u hf
    have hdf : DifferentiableOn ℂ (deriv^[u] f) U :=
      (iterate_deriv_add_on hU u hf hf).2.1
    simp only [Function.iterate_succ_apply']
    have hnhd : deriv^[u] (fun w => c * f w) =ᶠ[𝓝 z] fun w => c * deriv^[u] f w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [hnhd.deriv_eq]
    exact ((hdf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.const_mul c).deriv

private theorem iterate_deriv_finset_sum_univ {ι : Type*} (s : Finset ι) (u : ℕ)
    {F : ι → ℂ → ℂ} (hF : ∀ i ∈ s, Differentiable ℂ (F i)) (z : ℂ) :
    deriv^[u] (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, deriv^[u] (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear hF
    induction u generalizing z with
    | zero => rfl
    | succ u ih =>
      rw [Function.iterate_succ_apply']
      have h0 : deriv^[u] (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := funext ih
      rw [h0]
      simp
  | insert a s ha ih =>
    have ha_d : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a s)
    have hs_d : Differentiable ℂ (fun w => ∑ i ∈ s, F i w) := fun w =>
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi) w
    have hsum : (fun w => ∑ i ∈ insert a s, F i w) = fun w => F a w + ∑ i ∈ s, F i w := by
      funext w; exact Finset.sum_insert ha
    have heq := (iterate_deriv_add_on isOpen_univ u ha_d.differentiableOn hs_d.differentiableOn).1
      (Set.mem_univ z)
    dsimp only at heq
    rw [hsum, heq, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem ord_sub_holoTaylorPoly_ge {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (disc δ)) (m' : ℕ) :
    ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => f ζ - holoTaylorPoly f m' ζ) := by
  have hdiff_sub : DifferentiableOn ℂ (fun ζ => f ζ - holoTaylorPoly f m' ζ) (disc δ) :=
    hf.sub (holoTaylorPoly_differentiable f m').differentiableOn
  rw [ord_of_differentiableOn_complex (isOpen_disc δ) (zero_mem_disc.mpr hδ) hdiff_sub]
  refine le_sInf ?_
  rintro _ ⟨u, hu_ne, rfl⟩
  by_contra hnotle
  have hlt : u < m' + 1 := by
    have : (u : ℕ∞) < ((m' + 1 : ℕ) : ℕ∞) := lt_of_not_ge hnotle
    exact_mod_cast this
  have hP_val : deriv^[u] (holoTaylorPoly f m') 0 = deriv^[u] f 0 := by
    have hsum_d := iterate_deriv_finset_sum_univ (Finset.range (m' + 1)) u
      (F := fun a (w : ℂ) => holoTaylorCoeff f a * w ^ a)
      (fun a _ w => ((differentiableAt_id : DifferentiableAt ℂ (fun x : ℂ => x) w).pow a).const_mul _)
      0
    change deriv^[u] (fun w => ∑ a ∈ Finset.range (m' + 1), holoTaylorCoeff f a * w ^ a) 0 = _
    rw [hsum_d]
    have hterm : ∀ a ∈ Finset.range (m' + 1),
        deriv^[u] (fun w => holoTaylorCoeff f a * w ^ a) 0 =
          if u = a then deriv^[u] f 0 else 0 := by
      intro a _
      have hpow_d : DifferentiableOn ℂ (fun w : ℂ => w ^ a) Set.univ := fun w _ =>
        (differentiableAt_id.pow a).differentiableWithinAt
      rw [iterate_deriv_const_mul_on isOpen_univ (holoTaylorCoeff f a) u hpow_d (Set.mem_univ 0)]
      dsimp only
      rw [iterate_deriv_pow_zero a u]
      split_ifs with hua
      · subst hua
        unfold holoTaylorCoeff
        have hfac : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        rw [div_mul_cancel₀ _ hfac]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [hlt]
  have hsub_eq : (fun ζ => f ζ - holoTaylorPoly f m' ζ) =
      fun ζ => f ζ + (-1 : ℂ) * holoTaylorPoly f m' ζ := by
    funext ζ; ring
  have hd_neg : DifferentiableOn ℂ (fun ζ => (-1 : ℂ) * holoTaylorPoly f m' ζ) (disc δ) :=
    (holoTaylorPoly_differentiable f m').differentiableOn.const_mul (-1)
  have hadd := (iterate_deriv_add_on (isOpen_disc δ) u hf hd_neg).1 (zero_mem_disc.mpr hδ)
  have hcm := iterate_deriv_const_mul_on isOpen_univ (-1 : ℂ) u
    (holoTaylorPoly_differentiable f m').differentiableOn (Set.mem_univ 0)
  dsimp only at hadd hcm
  apply hu_ne
  rw [hsub_eq, hadd, hcm, hP_val]
  ring

/-! ### Monomial Wirtinger derivatives and trigonometric negativity -/

private theorem dzDir_pow_aux (b : ℕ) (x : ℂ) :
    dzDir (1 : ℂ) (fun t : ℂ => t ^ b) x = (b : ℂ) * x ^ (b - 1) := by
  rw [dzDir_of_differentiableAt_complex (by fun_prop) 1, (hasDerivAt_pow b x).hasFDerivAt.fderiv]
  simp

private theorem dzbar_mono_aux (a b : ℕ) :
    dzbarDir (1 : ℂ) (fun t : ℂ => t ^ a * conj (t ^ b)) =
      fun t => (b : ℂ) * (t ^ a * conj (t ^ (b - 1))) := by
  funext x
  have hA : DifferentiableAt ℂ (fun t : ℂ => t ^ a) x := by fun_prop
  have hB : DifferentiableAt ℂ (fun t : ℂ => t ^ b) x := by fun_prop
  have hBc : DifferentiableAt ℝ (fun t : ℂ => conj (t ^ b)) x :=
    Complex.conjCLE.differentiableAt.comp x (hB.restrictScalars ℝ)
  have h := dzbarDir_mul (hA.restrictScalars ℝ) hBc (1 : ℂ)
  have hc : dzbarDir (1 : ℂ) (fun t : ℂ => conj (t ^ b)) x =
      conj ((b : ℂ) * x ^ (b - 1)) := by
    rw [← dzDir_pow_aux]
    exact (conj_dzDir (1 : ℂ) (fun t : ℂ => t ^ b) x).symm
  rw [h, hc, dzbarDir_of_differentiableAt_complex hA]
  simp only [map_mul, map_natCast, map_pow]
  ring

private theorem dz_mono_aux (a b : ℕ) :
    dzDir (1 : ℂ) (fun t : ℂ => t ^ a * conj (t ^ b)) =
      fun t => (a : ℂ) * (t ^ (a - 1) * conj (t ^ b)) := by
  funext x
  have hA : DifferentiableAt ℂ (fun t : ℂ => t ^ a) x := by fun_prop
  have hB : DifferentiableAt ℂ (fun t : ℂ => t ^ b) x := by fun_prop
  have hBc : DifferentiableAt ℝ (fun t : ℂ => conj (t ^ b)) x :=
    Complex.conjCLE.differentiableAt.comp x (hB.restrictScalars ℝ)
  have h := dzDir_mul (hA.restrictScalars ℝ) hBc (1 : ℂ)
  have hc : dzDir (1 : ℂ) (fun t : ℂ => conj (t ^ b)) x = 0 := by
    have h' := conj_dzbarDir (1 : ℂ) (fun t : ℂ => t ^ b) x
    rw [dzbarDir_of_differentiableAt_complex hB, map_zero] at h'
    exact h'.symm
  rw [h, hc, dzDir_pow_aux]
  ring

private theorem iter_dzbar_mono_aux (c : ℂ) (a b : ℕ) : ∀ w : ℕ,
    (dzbarDir (1 : ℂ))^[w] (fun t => c * (t ^ a * conj (t ^ b))) =
      fun t => c * (b.descFactorial w : ℂ) * (t ^ a * conj (t ^ (b - w)))
  | 0 => by funext t; simp
  | w + 1 => by
    rw [Function.iterate_succ_apply', iter_dzbar_mono_aux c a b w]
    funext x
    rw [show (fun t => c * (b.descFactorial w : ℂ) * (t ^ a * conj (t ^ (b - w)))) =
        (c * (b.descFactorial w : ℂ)) • (fun t => t ^ a * conj (t ^ (b - w))) from rfl,
      dzbarDir_smul_fn, dzbar_mono_aux, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

private theorem iter_dz_mono_aux (c : ℂ) (a b : ℕ) : ∀ u : ℕ,
    (dzDir (1 : ℂ))^[u] (fun t => c * (t ^ a * conj (t ^ b))) =
      fun t => c * (a.descFactorial u : ℂ) * (t ^ (a - u) * conj (t ^ b))
  | 0 => by funext t; simp
  | u + 1 => by
    rw [Function.iterate_succ_apply', iter_dz_mono_aux c a b u]
    funext x
    rw [show (fun t => c * (a.descFactorial u : ℂ) * (t ^ (a - u) * conj (t ^ b))) =
        (c * (a.descFactorial u : ℂ)) • (fun t => t ^ (a - u) * conj (t ^ b)) from rfl,
      dzDir_smul_fn, dz_mono_aux, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

private theorem mono_iter_dz_dzbar_zero (c : ℂ) (x y u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun t : ℂ => c * (t ^ x * conj t ^ y))) 0 =
      if x = u ∧ y = w then c * (y.factorial : ℂ) * (x.factorial : ℂ) else 0 := by
  have heq : (fun t : ℂ => c * (t ^ x * conj t ^ y)) =
      fun t => c * (t ^ x * conj (t ^ y)) := by
    funext t; simp [map_pow]
  rw [heq, iter_dzbar_mono_aux, iter_dz_mono_aux]
  by_cases h : x = u ∧ y = w
  · obtain ⟨rfl, rfl⟩ := h
    simp [Nat.descFactorial_self]
  · simp only [h, ↓reduceIte]
    rcases ne_or_eq x u with hxu | rfl
    · rcases lt_or_gt_of_ne hxu with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (by omega : x - u ≠ 0)]
    · have hyw : y ≠ w := fun he => h ⟨rfl, he⟩
      rcases lt_or_gt_of_ne hyw with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (by omega : y - w ≠ 0)]

private theorem dzDir_dzbarDir_zpow_conj_pow (a b : ℕ) (ζ : ℂ) :
    dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w : ℂ => w ^ a * conj w ^ b)) ζ =
      (a : ℂ) * (b : ℂ) * ζ ^ (a - 1) * conj ζ ^ (b - 1) := by
  have hc2 : ContDiffAt ℝ 2 (fun w : ℂ => w ^ a * conj w ^ b) ζ := by
    have hid : ContDiff ℝ ∞ (fun w : ℂ => w) := contDiff_id
    have h1 : ContDiff ℝ ∞ (fun w : ℂ => w ^ a) := hid.pow a
    have h2 : ContDiff ℝ ∞ (fun w : ℂ => conj w ^ b) :=
      (Complex.conjCLE.contDiff.comp hid).pow b
    exact (h1.mul h2).contDiffAt.of_le (by simp)
  have h1 := laplacian_complex_eq_four_mul_dzDir_dzbarDir hc2
  have h2 := laplacian_zpow_conj_pow a b ζ
  rw [h1] at h2
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  linear_combination h2 / 4

private theorem integral_exp_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hik : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have harg : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ))) θ :=
        (Complex.hasDerivAt_exp _).comp θ harg
      simpa [F, hik] using hexp.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hexp0 : Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    change F (2 * Real.pi) - F 0 = 0
    simp only [F, hexp2pi, hexp0, sub_self]

private theorem exists_neg_of_trigPoly {ι : Type*} (S : Finset ι) (k : ι → ℤ) (coeff : ι → ℂ)
    (hk_pos : ∀ i ∈ S, 1 ≤ k i) (hk_inj : ∀ i ∈ S, ∀ j ∈ S, k i = k j → i = j)
    (hnonzero : ∃ i ∈ S, coeff i ≠ 0) :
    ∃ θ₀ : ℝ,
      (∑ i ∈ S, 2 * (coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ₀ : ℂ))).re) < 0 := by
  classical
  let Ψ : ℝ → ℝ := fun θ => ∑ i ∈ S, 2 * (coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))).re
  have hΨ_cont : Continuous Ψ := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))))
  have hΨ_complex : ∀ θ : ℝ, (Ψ θ : ℂ) =
      ∑ i ∈ S, (coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ)) +
        conj (coeff i) * Complex.exp (Complex.I * ((-k i : ℤ) : ℂ) * (θ : ℂ))) := by
    intro θ
    simp only [Ψ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconj : conj (Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))) =
        Complex.exp (Complex.I * ((-k i : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
      ring
    have hre : ((2 * (coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))).re : ℝ) : ℂ) =
        coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ)) +
          conj (coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))) := by
      rw [← Complex.add_conj]
    rw [hre, map_mul, hconj]
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ = 0 := by
    rw [← Complex.ofReal_eq_zero, ← intervalIntegral.integral_ofReal]
    simp_rw [hΨ_complex]
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_eq_zero fun i hi => ?_
      have h1 : IntervalIntegrable
          (fun θ : ℝ => coeff i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun θ : ℝ => conj (coeff i) * Complex.exp (Complex.I * ((-k i : ℤ) : ℂ) * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi (k i),
        integral_exp_int_mul_two_pi (-k i)]
      have hne1 : k i ≠ 0 := by linarith [hk_pos i hi]
      have hne2 : -k i ≠ 0 := by linarith [hk_pos i hi]
      simp [hne1, hne2]
    · exact ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).add
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  obtain ⟨i₀, hi₀, hc₀⟩ := hnonzero
  have hnot_nonneg : ¬ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ Ψ θ := by
    intro hall
    have hzero_on : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Ψ θ = 0 := by
      intro θ hθ
      by_contra hne
      have hlt : 0 < Ψ θ := lt_of_le_of_ne (hall θ hθ) (Ne.symm hne)
      have hpos := intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
        hΨ_cont.continuousOn (fun x hx => hall x (Set.Ioc_subset_Icc_self hx)) ⟨θ, hθ, hlt⟩
      linarith
    have hint_zero_mode :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Ψ θ : ℂ) * Complex.exp (Complex.I * ((-k i₀ : ℤ) : ℂ) * (θ : ℂ)) = 0 := by
      have hcongr : Set.EqOn
          (fun θ : ℝ => (Ψ θ : ℂ) * Complex.exp (Complex.I * ((-k i₀ : ℤ) : ℂ) * (θ : ℂ)))
          0 (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
        intro θ hθ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        simp [hzero_on θ hθ]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    have hint_mode_val :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Ψ θ : ℂ) * Complex.exp (Complex.I * ((-k i₀ : ℤ) : ℂ) * (θ : ℂ)) =
          ((2 * Real.pi : ℝ) : ℂ) * coeff i₀ := by
      have hexp_mul : ∀ (m : ℤ) (θ : ℝ),
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((-k i₀ : ℤ) : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * ((m - k i₀ : ℤ) : ℂ) * (θ : ℂ)) := by
        intro m θ
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hfun : (fun θ : ℝ =>
          (Ψ θ : ℂ) * Complex.exp (Complex.I * ((-k i₀ : ℤ) : ℂ) * (θ : ℂ))) =
          fun θ : ℝ => ∑ i ∈ S,
            (coeff i * Complex.exp (Complex.I * ((k i - k i₀ : ℤ) : ℂ) * (θ : ℂ)) +
              conj (coeff i) * Complex.exp (Complex.I * ((-k i - k i₀ : ℤ) : ℂ) * (θ : ℂ))) := by
        funext θ
        rw [hΨ_complex, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, mul_assoc (coeff i), mul_assoc (conj (coeff i)),
          hexp_mul (k i) θ, hexp_mul (-k i) θ]
      rw [hfun, intervalIntegral.integral_finsetSum fun i _ => ?_]
      · rw [Finset.sum_eq_single i₀]
        · have h1 : IntervalIntegrable
              (fun θ : ℝ => coeff i₀ * Complex.exp (Complex.I * ((k i₀ - k i₀ : ℤ) : ℂ) * (θ : ℂ)))
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
          have h2 : IntervalIntegrable
              (fun θ : ℝ => conj (coeff i₀) * Complex.exp (Complex.I * ((-k i₀ - k i₀ : ℤ) : ℂ) * (θ : ℂ)))
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi (k i₀ - k i₀),
            integral_exp_int_mul_two_pi (-k i₀ - k i₀)]
          have hneg : -k i₀ - k i₀ ≠ 0 := by linarith [hk_pos i₀ hi₀]
          simp [hneg, mul_comm]
        · intro i hi hii₀
          have h1 : IntervalIntegrable
              (fun θ : ℝ => coeff i * Complex.exp (Complex.I * ((k i - k i₀ : ℤ) : ℂ) * (θ : ℂ)))
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
          have h2 : IntervalIntegrable
              (fun θ : ℝ => conj (coeff i) * Complex.exp (Complex.I * ((-k i - k i₀ : ℤ) : ℂ) * (θ : ℂ)))
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi (k i - k i₀),
            integral_exp_int_mul_two_pi (-k i - k i₀)]
          have hne1 : k i - k i₀ ≠ 0 := fun h => hii₀ (hk_inj i hi i₀ hi₀ (sub_eq_zero.mp h))
          have hne2 : -k i - k i₀ ≠ 0 := by linarith [hk_pos i hi, hk_pos i₀ hi₀]
          simp [hne1, hne2]
        · intro hnot; exact False.elim (hnot hi₀)
      · exact ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have hprod0 : ((2 * Real.pi : ℝ) : ℂ) * coeff i₀ = 0 := hint_mode_val.symm.trans hint_zero_mode
    have h2pi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hc₀ ((mul_eq_zero.mp hprod0).resolve_left h2pi0)
  push Not at hnot_nonneg
  obtain ⟨θ₀, _, hθ₀⟩ := hnot_nonneg
  exact ⟨θ₀, hθ₀⟩

/-! ### Chain rule, normal projection, and local Lipschitz/Levi bounds -/

private theorem fderiv_complex_apply_one_eq_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {η : ℂ → F} {ζ : ℂ} (hη : DifferentiableAt ℂ η ζ) :
    fderiv ℂ η ζ 1 = deriv η ζ := by
  have hfd : HasFDerivAt η (ContinuousLinearMap.toSpanSingleton ℂ (deriv η ζ)) ζ :=
    hη.hasDerivAt.hasFDerivAt
  rw [hfd.fderiv]
  simp

private theorem dzDir_comp_holo_real {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {V : Set (Cn n)} (hV : IsOpen V) {η : ℂ → Cn n} (hη : DifferentiableOn ℂ η U)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ ∞ r V) {ζ : ℂ} (hζ : ζ ∈ U) (hηζ : η ζ ∈ V) :
    dzDir (1 : ℂ) (cplx (r ∘ η)) ζ = dAt (cplx r) (η ζ) (deriv η ζ) := by
  have hη_at : DifferentiableAt ℂ η ζ := hη.differentiableAt (hU.mem_nhds hζ)
  have hr_at : DifferentiableAt ℝ (cplx r) (η ζ) :=
    ((hr.cplx).contDiffAt (hV.mem_nhds hηζ)).differentiableAt (by simp)
  change dzDir (1 : ℂ) (cplx r ∘ η) ζ = _
  rw [dzDir_comp_holomorphic hr_at hη_at 1, fderiv_complex_apply_one_eq_deriv hη_at, dAt_eq_dzDir]

private theorem dzDir_cn1_comp {f : Cn 1 → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f (cn1OfC ζ)) :
    dzDir (1 : ℂ) (fun w : ℂ => f (cn1OfC w)) ζ = dz 0 f (cn1OfC ζ) := by
  let L : ℂ →L[ℝ] Cn 1 := cn1RealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hL1 : L 1 = Cn.e 0 := cn1OfC_one
  have hLI : L Complex.I = Complex.I • Cn.e 0 := cn1OfC_I
  have hfderiv : ∀ v : ℂ, fderiv ℝ (fun w : ℂ => f (cn1OfC w)) ζ v = fderiv ℝ f (cn1OfC ζ) (L v) := by
    intro v
    have hd : HasFDerivAt (fun w : ℂ => f (cn1OfC w)) ((fderiv ℝ f (cn1OfC ζ)).comp L) ζ :=
      hf.hasFDerivAt.comp ζ L.hasFDerivAt
    rw [hd.fderiv]
    rfl
  simp only [dzDir, smul_eq_mul, mul_one, hfderiv, hL1, hLI]
  rfl

private theorem dzbar_comp_proj0 {g : ℂ → ℂ} {z : Cn 1} (hg : DifferentiableAt ℝ g (z 0)) :
    dzbar 0 (fun w : Cn 1 => g (w 0)) z = dzbarDir (1 : ℂ) g (z 0) := by
  let πC : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
  let π : Cn 1 →L[ℝ] ℂ := πC.restrictScalars ℝ
  have hπ1 : π (Cn.e 0) = 1 := by simp [π, πC, Cn.e]
  have hπI : π (Complex.I • Cn.e 0) = Complex.I := by
    change πC (Complex.I • Cn.e 0) = Complex.I
    rw [map_smul, smul_eq_mul]
    simp [πC, Cn.e]
  have hfderiv : ∀ v : Cn 1, fderiv ℝ (fun w : Cn 1 => g (w 0)) z v = fderiv ℝ g (z 0) (π v) := by
    intro v
    have hd : HasFDerivAt (fun w : Cn 1 => g (w 0)) ((fderiv ℝ g (z 0)).comp π) z :=
      hg.hasFDerivAt.comp z π.hasFDerivAt
    rw [hd.fderiv]
    rfl
  change dzbarDir (Cn.e 0) (fun w : Cn 1 => g (w 0)) z = _
  simp only [dzbarDir, hfderiv, hπ1, hπI, smul_eq_mul, mul_one]

private theorem dzDir_dzbarDir_comp_holo_real {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {V : Set (Cn n)} (hV : IsOpen V) {η : ℂ → Cn n} (hη : DifferentiableOn ℂ η U)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ ∞ r V) {ζ : ℂ} (hζ : ζ ∈ U) (hηζ : η ζ ∈ V) :
    dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) ζ =
      leviAt (cplx r) (η ζ) (deriv η ζ) (deriv η ζ) := by
  let πC : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
  let W : Set ℂ := U ∩ η ⁻¹' V
  have hWo : IsOpen W := hη.continuousOn.isOpen_inter_preimage hU hV
  have hζW : ζ ∈ W := ⟨hζ, hηζ⟩
  have hW_sub : W ⊆ U := Set.inter_subset_left
  have hηW : DifferentiableOn ℂ η W := hη.mono hW_sub
  have hg_cd : ContDiffOn ℝ ∞ (cplx (r ∘ η)) W :=
    (hr.cplx).comp ((hηW.contDiffOn hWo).restrict_scalars ℝ) fun _ hw => hw.2
  let W1 : Set (Cn 1) := πC ⁻¹' W
  have hW1o : IsOpen W1 := hWo.preimage πC.continuous
  have hζW1 : cn1OfC ζ ∈ W1 := by simpa [W1, πC] using hζW
  have hF_holo : DifferentiableOn ℂ (η ∘ πC) W1 :=
    hηW.comp πC.differentiable.differentiableOn (fun _ hw => hw)
  have hF_cd : ContDiffOn ℝ ∞ (fun w : Cn 1 => cplx (r ∘ η) (w 0)) W1 :=
    hg_cd.comp ((πC.restrictScalars ℝ).contDiff.contDiffOn) (fun _ hw => hw)
  have hdzbar_cd : ContDiffOn ℝ ∞ (dzbar 0 (fun w : Cn 1 => cplx (r ∘ η) (w 0))) W1 :=
    hF_cd.dzbar hW1o 0
  have hdzbar_diff : DifferentiableAt ℝ (dzbar 0 (fun w : Cn 1 => cplx (r ∘ η) (w 0))) (cn1OfC ζ) :=
    (hdzbar_cd.contDiffAt (hW1o.mem_nhds hζW1)).differentiableAt (by simp)
  have hev : dzbarDir (1 : ℂ) (cplx (r ∘ η)) =ᶠ[𝓝 ζ]
      fun y => dzbar 0 (fun w : Cn 1 => cplx (r ∘ η) (w 0)) (cn1OfC y) := by
    filter_upwards [hWo.mem_nhds hζW] with y hy
    have hdy : DifferentiableAt ℝ (cplx (r ∘ η)) y :=
      (hg_cd.contDiffAt (hWo.mem_nhds hy)).differentiableAt (by simp)
    simpa [cn1OfC_apply] using (dzbar_comp_proj0 (z := cn1OfC y) hdy).symm
  have hfd_eq : fderiv ℝ (dzbarDir (1 : ℂ) (cplx (r ∘ η))) ζ =
      fderiv ℝ (fun y => dzbar 0 (fun w : Cn 1 => cplx (r ∘ η) (w 0)) (cn1OfC y)) ζ :=
    hev.fderiv_eq
  have h1 : dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) ζ =
      dz 0 (dzbar 0 (cplx r ∘ (η ∘ πC))) (cn1OfC ζ) := by
    have hstep1 : dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) ζ =
        dzDir (1 : ℂ) (fun y => dzbar 0 (fun w : Cn 1 => cplx (r ∘ η) (w 0)) (cn1OfC y)) ζ := by
      simp only [dzDir, hfd_eq]
    rw [hstep1, dzDir_cn1_comp hdzbar_diff]
    rfl
  have hlevi_eq : dz 0 (dzbar 0 (cplx r ∘ (η ∘ πC))) (cn1OfC ζ) =
      leviAt (cplx r ∘ (η ∘ πC)) (cn1OfC ζ) (Cn.e 0) (Cn.e 0) := by
    simp [leviAt_def, Cn.e]
  have hr_c2 : ContDiffAt ℝ 2 (cplx r) (η ζ) :=
    ((hr.cplx).contDiffAt (hV.mem_nhds hηζ)).of_le (by simp)
  have hfderiv_eq : fderiv ℂ (η ∘ πC) (cn1OfC ζ) (Cn.e 0) = deriv η ζ := by
    have hη_at : DifferentiableAt ℂ η ζ := hη.differentiableAt (hU.mem_nhds hζ)
    have hπ_at : DifferentiableAt ℂ πC (cn1OfC ζ) := πC.differentiableAt
    have hcomp := fderiv_comp (cn1OfC ζ) (by simpa [πC] using hη_at) hπ_at
    rw [hcomp, ContinuousLinearMap.comp_apply, πC.fderiv]
    have hπe : πC (Cn.e 0) = 1 := by simp [πC, Cn.e]
    rw [hπe]
    change fderiv ℂ η ζ 1 = deriv η ζ
    exact fderiv_complex_apply_one_eq_deriv hη_at
  rw [h1, hlevi_eq, leviAt_comp_holomorphic hW1o hF_holo hζW1 hr_c2 (Cn.e 0) (Cn.e 0), hfderiv_eq]
  simp [πC]

private theorem exists_bound_and_lipschitz_on_closedBall {n : ℕ} {U_dom : Set (Cn n)}
    (hU : IsOpen U_dom) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U_dom)
    {R₀ : ℝ} (_hR₀ : 0 < R₀) (hsub : Metric.closedBall (0 : Cn n) R₀ ⊆ U_dom) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ Metric.closedBall (0 : Cn n) R₀, ‖f z‖ ≤ C) ∧
      (∀ x ∈ Metric.closedBall (0 : Cn n) R₀, ∀ y ∈ Metric.closedBall (0 : Cn n) R₀,
        ‖f x - f y‖ ≤ C * ‖x - y‖) := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Cn n) R₀).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hf_fd : ContDiffOn ℝ ∞ (fderiv ℝ f) U_dom := hf.fderiv_of_isOpen hU (by simp)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Cn n) R₀).exists_bound_of_continuousOn
    (hf_fd.continuousOn.mono hsub)
  refine ⟨max (max M₁ M₂) 1, by positivity, ?_, ?_⟩
  · intro z hz
    exact (hM₁ z hz).trans ((le_max_left M₁ M₂).trans (le_max_left _ 1))
  · intro x hx y hy
    have hdiff : ∀ w ∈ Metric.closedBall (0 : Cn n) R₀, DifferentiableAt ℝ f w := fun w hw =>
      (hf.contDiffAt (hU.mem_nhds (hsub hw))).differentiableAt (by simp)
    have hbd : ∀ w ∈ Metric.closedBall (0 : Cn n) R₀, ‖fderiv ℝ f w‖ ≤ max (max M₁ M₂) 1 :=
      fun w hw => (hM₂ w hw).trans ((le_max_right M₁ M₂).trans (le_max_left _ 1))
    exact (convex_closedBall (0 : Cn n) R₀).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbd hy hx

private noncomputable def gradR {n : ℕ} (r : Cn n → ℝ) (p : Cn n) : Cn n :=
  Cn.mk fun j => conj (dz j (cplx r) p)

private noncomputable def normalVec {n : ℕ} (r : Cn n → ℝ) (p : Cn n) : Cn n :=
  (((‖gradR r p‖ ^ 2 : ℝ) : ℂ)⁻¹) • gradR r p

private theorem dAt_gradR {n : ℕ} (r : Cn n → ℝ) (p : Cn n) :
    dAt (cplx r) p (gradR r p) = ((‖gradR r p‖ ^ 2 : ℝ) : ℂ) := by
  rw [dAt_def, EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gradR, Cn.mk_apply, Complex.norm_conj, ← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private theorem gradR_ne_zero {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsDefiningOn Ω U_dom r) {p : Cn n} (hp : p ∈ U_dom) :
    gradR r p ≠ 0 := by
  intro h0
  have hdz0 : ∀ j : Fin n, dz j (cplx r) p = 0 := by
    intro j
    have hj := congrArg (fun v : Cn n => v j) h0
    simp only [gradR, Cn.mk_apply, PiLp.zero_apply, map_eq_zero] at hj
    exact hj
  have hdzbar0 : ∀ j : Fin n, dzbar j (cplx r) p = 0 := by
    intro j
    rw [dzbar_cplx, hdz0 j, map_zero]
  have hr_diff : DifferentiableAt ℝ r p :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds hp)).differentiableAt (by simp)
  apply hr.dr_ne p hp
  ext ξ
  change fderiv ℝ r p ξ = 0
  rw [← Complex.ofReal_eq_zero]
  have hfd : (fderiv ℝ r p ξ : ℂ) = fderiv ℝ (cplx r) p ξ := by
    have hc : HasFDerivAt (cplx r) (Complex.ofRealCLM.comp (fderiv ℝ r p)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hr_diff.hasFDerivAt
    rw [hc.fderiv]
    rfl
  rw [hfd, ← dzDir_add_dzbarDir ξ (cplx r) p, dzDir_eq_sum, dzbarDir_eq_sum]
  simp [hdz0, hdzbar0]

private theorem dAt_normalVec {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsDefiningOn Ω U_dom r) {p : Cn n} (hp : p ∈ U_dom) :
    dAt (cplx r) p (normalVec r p) = 1 := by
  have hne : gradR r p ≠ 0 := gradR_ne_zero hr hp
  have hnorm_ne : ((‖gradR r p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hd : dAt (cplx r) p (normalVec r p) =
      (((‖gradR r p‖ ^ 2 : ℝ) : ℂ)⁻¹) * dAt (cplx r) p (gradR r p) := by
    simp only [normalVec, dAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hd, dAt_gradR, inv_mul_cancel₀ hnorm_ne]

private theorem norm_normalVec {n : ℕ} (r : Cn n → ℝ) (p : Cn n) (h : gradR r p ≠ 0) :
    ‖normalVec r p‖ = ‖gradR r p‖⁻¹ := by
  have hpos : 0 < ‖gradR r p‖ := norm_pos_iff.mpr h
  rw [normalVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  field_simp [hpos.ne']

private theorem continuousOn_gradR {n : ℕ} {U_dom : Set (Cn n)} (hU : IsOpen U_dom)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ ∞ r U_dom) :
    ContinuousOn (gradR r) U_dom := by
  have hc : ∀ j : Fin n, ContinuousOn (fun p => conj (dz j (cplx r) p)) U_dom := fun j =>
    Complex.conjCLE.continuous.comp_continuousOn ((hr.cplx.dz hU j).continuousOn)
  have heq : gradR r = fun p => ∑ j : Fin n, conj (dz j (cplx r) p) • (Cn.e j : Cn n) := by
    funext p
    conv_lhs => rw [Cn.eq_sum_smul_e (gradR r p)]
    rfl
  rw [heq]
  exact continuousOn_finsetSum _ fun j _ => (hc j).smul continuousOn_const

private theorem norm_coord_le_norm {n : ℕ} (ξ : Cn n) (j : Fin n) : ‖ξ j‖ ≤ ‖ξ‖ := by
  have hsq : ‖ξ j‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖ξ i‖) (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem leviAt_expand_sub {n : ℕ} (f : Cn n → ℂ) (p v N : Cn n) (β : ℂ) :
    leviAt f p (v - β • N) (v - β • N) =
      leviAt f p v v - conj β * leviAt f p v N - β * leviAt f p N v +
        ((‖β‖ ^ 2 : ℝ) : ℂ) * leviAt f p N N := by
  have hconj : β * conj β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  simp only [leviAt_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul]
  have hsum : ∀ j k : Fin n,
      dz j (dzbar k f) p * (v j - β * N j) * (conj (v k) - conj β * conj (N k)) =
        dz j (dzbar k f) p * v j * conj (v k) -
        conj β * (dz j (dzbar k f) p * v j * conj (N k)) -
        β * (dz j (dzbar k f) p * N j * conj (v k)) +
        (β * conj β) * (dz j (dzbar k f) p * N j * conj (N k)) := fun j k => by ring
  simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hconj]

private theorem norm_leviAt_le {n : ℕ} {f : Cn n → ℂ} {p : Cn n} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j k : Fin n, ‖dz j (dzbar k f) p‖ ≤ C) (ξ η : Cn n) :
    ‖leviAt f p ξ η‖ ≤ ((n * n : ℕ) : ℝ) * C * ‖ξ‖ * ‖η‖ := by
  rw [leviAt_def]
  calc ‖∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) p * ξ j * conj (η k)‖
      ≤ ∑ j : Fin n, ‖∑ k : Fin n, dz j (dzbar k f) p * ξ j * conj (η k)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ‖dz j (dzbar k f) p * ξ j * conj (η k)‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, C * ‖ξ‖ * ‖η‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hf j k) (norm_coord_le_norm ξ j) (norm_nonneg _) hC)
          (norm_coord_le_norm η k) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
    _ = ((n * n : ℕ) : ℝ) * C * ‖ξ‖ * ‖η‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem norm_leviAt_sub_le {n : ℕ} {f : Cn n → ℂ} {p z : Cn n} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j k : Fin n, ‖dz j (dzbar k f) p - dz j (dzbar k f) z‖ ≤ C * ‖p - z‖) (v : Cn n) :
    ‖leviAt f p v v - leviAt f z v v‖ ≤ ((n * n : ℕ) : ℝ) * C * ‖p - z‖ * ‖v‖ ^ 2 := by
  have heq : leviAt f p v v - leviAt f z v v =
      ∑ j : Fin n, ∑ k : Fin n, (dz j (dzbar k f) p - dz j (dzbar k f) z) * v j * conj (v k) := by
    simp only [leviAt_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  calc ‖∑ j : Fin n, ∑ k : Fin n, (dz j (dzbar k f) p - dz j (dzbar k f) z) * v j * conj (v k)‖
      ≤ ∑ j : Fin n, ∑ k : Fin n,
          ‖(dz j (dzbar k f) p - dz j (dzbar k f) z) * v j * conj (v k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, C * ‖p - z‖ * ‖v‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hf j k) (norm_coord_le_norm v j) (norm_nonneg _)
          (mul_nonneg hC (norm_nonneg _))) (norm_coord_le_norm v k) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
    _ = ((n * n : ℕ) : ℝ) * C * ‖p - z‖ * ‖v‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem iter_dz_dzbar_sum_univ {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (u w : ℕ) (z : ℂ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun t => ∑ i ∈ s, F i t)) z =
      ∑ i ∈ s, (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (F i)) z :=
  wirtDir_sum_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) s
    (F := F) (U := Set.univ) (k := (⊤ : ℕ∞))
    (fun i hi => (hF i hi).contDiffOn) isOpen_univ (by simp) (Set.mem_univ z)

private theorem iter_dz_dzbar_add_univ {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (u w : ℕ) (z : ℂ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (f + g)) z =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) z +
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) z :=
  wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
    hf.contDiffOn hg.contDiffOn isOpen_univ (by simp) (Set.mem_univ z)

private theorem dzDir_dzbarDir_add_on {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) :
    dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (f + g)) z =
      dzDir (1 : ℂ) (dzbarDir (1 : ℂ) f) z + dzDir (1 : ℂ) (dzbarDir (1 : ℂ) g) z :=
  wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 1) (fun _ => 1)
    hf hg hU (by simp) hz

private theorem step13_real_bound
    {m' μ : ℕ} (hm'2 : 2 ≤ m') (hmu1 : 1 ≤ μ)
    {ρ c_star C_rem C_L C_r c₁ C_v C_β C_N d_pz v_norm N_norm β_norm
      levi_p levi_z dL_re c1_re c2_re LNN_re : ℝ}
    (hρpos : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC_L : 0 ≤ C_L) (hC_r : 0 ≤ C_r) (hc₁ : 0 < c₁) (hC_v : 0 ≤ C_v)
    (hC_β : 0 ≤ C_β) (hC_N : 0 ≤ C_N)
    (hv_nn : 0 ≤ v_norm) (hN_nn : 0 ≤ N_norm) (hβ_nn : 0 ≤ β_norm)
    (h_dpz : d_pz ≤ (C_r / c₁) * ρ ^ m')
    (h_v : v_norm ≤ C_v * ρ ^ (μ - 1))
    (h_N : N_norm ≤ C_N)
    (h_β : β_norm ≤ C_β * ρ ^ (m' - 1))
    (hlevi_pos : 0 ≤ levi_p)
    (hre_exp : levi_p = levi_z + dL_re - c1_re - c2_re + β_norm ^ 2 * LNN_re)
    (hz_re : levi_z ≤ -c_star * ρ ^ (m' - 2) + C_rem * ρ ^ (m' - 1))
    (hdL : dL_re ≤ C_L * d_pz * v_norm ^ 2)
    (hc1 : -c1_re ≤ β_norm * (C_L * v_norm * N_norm))
    (hc2 : -c2_re ≤ β_norm * (C_L * N_norm * v_norm))
    (hNN : LNN_re ≤ C_L * N_norm * N_norm) :
    0 ≤ ρ ^ (m' - 2) * (-c_star +
      (C_rem + C_L * (C_r / c₁) * C_v ^ 2 + 2 * C_β * C_L * C_v * C_N +
        C_β ^ 2 * C_L * C_N ^ 2) * ρ) := by
  have hρnn : 0 ≤ ρ := hρpos.le
  have ht_diff : dL_re ≤ C_L * (C_r / c₁) * C_v ^ 2 * ρ ^ (m' - 1) := by
    have hpow : ρ ^ (m' + 2 * (μ - 1)) ≤ ρ ^ (m' - 1) :=
      pow_le_pow_of_le_one hρnn hρ1 (by omega)
    calc dL_re ≤ C_L * d_pz * v_norm ^ 2 := hdL
      _ ≤ C_L * ((C_r / c₁) * ρ ^ m') * (C_v * ρ ^ (μ - 1)) ^ 2 := by gcongr
      _ = C_L * (C_r / c₁) * C_v ^ 2 * ρ ^ (m' + 2 * (μ - 1)) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ C_L * (C_r / c₁) * C_v ^ 2 * ρ ^ (m' - 1) := by gcongr
  have ht_cross1 : -c1_re ≤ C_β * C_L * C_v * C_N * ρ ^ (m' - 1) := by
    have hpow : ρ ^ ((m' - 1) + (μ - 1)) ≤ ρ ^ (m' - 1) :=
      pow_le_pow_of_le_one hρnn hρ1 (by omega)
    calc -c1_re ≤ β_norm * (C_L * v_norm * N_norm) := hc1
      _ ≤ (C_β * ρ ^ (m' - 1)) * (C_L * (C_v * ρ ^ (μ - 1)) * C_N) := by gcongr
      _ = C_β * C_L * C_v * C_N * ρ ^ ((m' - 1) + (μ - 1)) := by rw [pow_add]; ring
      _ ≤ C_β * C_L * C_v * C_N * ρ ^ (m' - 1) := by gcongr
  have ht_cross2 : -c2_re ≤ C_β * C_L * C_v * C_N * ρ ^ (m' - 1) := by
    have hpow : ρ ^ ((m' - 1) + (μ - 1)) ≤ ρ ^ (m' - 1) :=
      pow_le_pow_of_le_one hρnn hρ1 (by omega)
    calc -c2_re ≤ β_norm * (C_L * N_norm * v_norm) := hc2
      _ ≤ (C_β * ρ ^ (m' - 1)) * (C_L * C_N * (C_v * ρ ^ (μ - 1))) := by gcongr
      _ = C_β * C_L * C_v * C_N * ρ ^ ((m' - 1) + (μ - 1)) := by rw [pow_add]; ring
      _ ≤ C_β * C_L * C_v * C_N * ρ ^ (m' - 1) := by gcongr
  have ht_quad : β_norm ^ 2 * LNN_re ≤ C_β ^ 2 * C_L * C_N ^ 2 * ρ ^ (m' - 1) := by
    have hpow : ρ ^ (2 * (m' - 1)) ≤ ρ ^ (m' - 1) :=
      pow_le_pow_of_le_one hρnn hρ1 (by omega)
    calc β_norm ^ 2 * LNN_re ≤ β_norm ^ 2 * (C_L * N_norm * N_norm) := by gcongr
      _ ≤ (C_β * ρ ^ (m' - 1)) ^ 2 * (C_L * C_N * C_N) := by gcongr
      _ = C_β ^ 2 * C_L * C_N ^ 2 * ρ ^ (2 * (m' - 1)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ C_β ^ 2 * C_L * C_N ^ 2 * ρ ^ (m' - 1) := by gcongr
  have hpow_split : ρ ^ (m' - 1) = ρ ^ (m' - 2) * ρ := by
    have hexp : m' - 1 = (m' - 2) + 1 := by omega
    rw [hexp, pow_succ]
  have hcomb : 0 ≤ -c_star * ρ ^ (m' - 2) +
      (C_rem + C_L * (C_r / c₁) * C_v ^ 2 + 2 * C_β * C_L * C_v * C_N +
        C_β ^ 2 * C_L * C_N ^ 2) * ρ ^ (m' - 1) := by
    have hsum_err :
        -c_star * ρ ^ (m' - 2) +
          (C_rem + C_L * (C_r / c₁) * C_v ^ 2 + 2 * C_β * C_L * C_v * C_N +
            C_β ^ 2 * C_L * C_N ^ 2) * ρ ^ (m' - 1) =
          (-c_star * ρ ^ (m' - 2) + C_rem * ρ ^ (m' - 1)) +
            C_L * (C_r / c₁) * C_v ^ 2 * ρ ^ (m' - 1) +
            C_β * C_L * C_v * C_N * ρ ^ (m' - 1) +
            C_β * C_L * C_v * C_N * ρ ^ (m' - 1) +
            C_β ^ 2 * C_L * C_N ^ 2 * ρ ^ (m' - 1) := by ring
    rw [hsum_err]
    linarith [hlevi_pos, hre_exp, hz_re, ht_diff, ht_cross1, ht_cross2, ht_quad]
  rw [hpow_split] at hcomb
  linarith

end Helpers

/-- [c87:aux:W6-polar-laplacian] Polar Laplacian lower bound `ord(r ∘ η) > D · ord(η)` on Levi-pseudoconvex boundaries under polynomial Taylor decomposition. -/
theorem polarLaplacian {n d K : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (h0_bΩ : (0 : Cn n) ∈ frontier Ω)
    (hr : IsDefiningOn Ω U_dom r) (hlevi : IsLeviPseudoconvexNear r 0)
    {h₀ : Poly (Fin n)} (hh₀_holo : Poly.IsHolomorphic h₀)
    {F₀ G₀ : Fin d → Poly (Fin n)}
    (hF₀_holo : ∀ j : Fin d, Poly.IsHolomorphic (F₀ j))
    (hG₀_holo : ∀ j : Fin d, Poly.IsHolomorphic (G₀ j))
    (hG₀_zero : (Cn.mk fun j => Poly.toFn (G₀ j) 0) = 0)
    {C_R : ℝ}
    (hR :
      let h₀_fn : Cn n → ℂ := Poly.toFn h₀
      let F₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (F₀ j) z
      let G₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (G₀ j) z
      let R : Cn n → ℝ := fun z => r z - 2 * (h₀_fn z).re - ‖F₀_fn z‖ ^ 2 + ‖G₀_fn z‖ ^ 2
      ∀ᶠ z in 𝓝 (0 : Cn n), |R z| ≤ C_R * ‖z‖ ^ (2 * K + 1))
    (U₀ : Cn d ≃ₗᵢ[ℂ] Cn d)
    {D : ℝ} (hD_ge : 1 ≤ D) (hK_gt : D < ((2 * K + 1 : ℕ) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {η : ℂ → Cn n}
    (hη_holo : DifferentiableOn ℂ η (disc δ))
    (hη_zero : η 0 = 0)
    {μ : ℕ} (hμ : ord η = (μ : ℕ∞))
    (hh₀_eta : ∀ ζ ∈ disc δ, Poly.toFn h₀ (η ζ) = 0)
    {p : ℕ} (hp_gt : D * (μ : ℝ) < ((2 * p : ℕ) : ℝ))
    (hFG_ord :
      let F₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (F₀ j) z
      let G₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (G₀ j) z
      (p : ℕ∞) ≤ ord (fun ζ : ℂ => F₀_fn (η ζ) - U₀ (G₀_fn (η ζ)))) :
    ENNReal.ofReal (D * (μ : ℝ)) < ((ord (r ∘ η) : ℕ∞) : ℝ≥0∞) := by
  let _ := hh₀_holo
  let h₀_fn : Cn n → ℂ := Poly.toFn h₀
  let F₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (F₀ j) z
  let G₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (G₀ j) z
  let R : Cn n → ℝ := fun z => r z - 2 * (h₀_fn z).re - ‖F₀_fn z‖ ^ 2 + ‖G₀_fn z‖ ^ 2
  have h1_n : 1 ≤ n := one_le_n_of_isDefiningOn h0_U hr
  have h1_mu : 1 ≤ μ := by
    have h1 := one_le_ordVec_of_eq_zero hη_zero
    rw [hμ] at h1
    exact_mod_cast h1
  have h1_p : 1 ≤ p := by
    have hDmu : 1 ≤ D * (μ : ℝ) := by
      have hmu_r : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h1_mu
      nlinarith
    have h2p : (1 : ℝ) < ((2 * p : ℕ) : ℝ) := lt_of_le_of_lt hDmu hp_gt
    have h2p_nat : 1 < 2 * p := by exact_mod_cast h2p
    omega
  have hη_cd : ContDiffOn ℝ ∞ η (disc δ) := (hη_holo.contDiffOn (isOpen_disc δ)).restrict_scalars ℝ
  have hη_at0 : DifferentiableAt ℂ η 0 :=
    hη_holo.differentiableAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))
  have hη_tendsto : Filter.Tendsto η (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := by
    have hc := hη_at0.continuousAt.tendsto
    rwa [hη_zero] at hc
  have hrη_sm : SmoothNear (cplx (r ∘ η)) 0 := by
    have hW : IsOpen (disc δ ∩ η ⁻¹' U_dom) :=
      hη_cd.continuousOn.isOpen_inter_preimage (isOpen_disc δ) hr.isOpen
    have h0W : (0 : ℂ) ∈ disc δ ∩ η ⁻¹' U_dom := ⟨zero_mem_disc.mpr hδ, by simpa [hη_zero] using h0_U⟩
    refine ⟨_, hW, h0W, ?_⟩
    exact (hr.smooth.cplx).comp (hη_cd.mono Set.inter_subset_left) fun _ hx => hx.2
  have hF₀_diff : Differentiable ℂ F₀_fn := by
    intro z
    rw [differentiableAt_complex_cn_iff]
    intro j
    exact (hF₀_holo j).differentiable_toFn z
  have hG₀_diff : Differentiable ℂ G₀_fn := by
    intro z
    rw [differentiableAt_complex_cn_iff]
    intro j
    exact (hG₀_holo j).differentiable_toFn z
  by_contra hnot
  push Not at hnot
  have hnot_top : ord (r ∘ η) ≠ ⊤ := by
    intro htop
    rw [htop] at hnot
    simp at hnot
  obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.mp hnot_top
  have hm'_eq : ord (r ∘ η) = (m' : ℕ∞) := hm'.symm
  have hm'_le : (m' : ℝ) ≤ D * (μ : ℝ) := by
    have hle_enn : ENNReal.ofReal (m' : ℝ) ≤ ENNReal.ofReal (D * (μ : ℝ)) := by
      simpa [hm'_eq] using hnot
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  -- Step 1: E := (F₀ - U₀ G₀) ∘ η and g := U₀ G₀ ∘ η
  let E : ℂ → Cn d := fun ζ => F₀_fn (η ζ) - U₀ (G₀_fn (η ζ))
  let g : ℂ → Cn d := fun ζ => U₀ (G₀_fn (η ζ))
  have hE_holo : DifferentiableOn ℂ E (disc δ) :=
    (hF₀_diff.comp_differentiableOn hη_holo).sub
      (U₀.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
        (hG₀_diff.comp_differentiableOn hη_holo))
  have hg_holo : DifferentiableOn ℂ g (disc δ) :=
    U₀.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
      (hG₀_diff.comp_differentiableOn hη_holo)
  have hE_coord_holo : ∀ j : Fin d, DifferentiableOn ℂ (fun ζ => E ζ j) (disc δ) := fun j =>
    (EuclideanSpace.proj j : Cn d →L[ℂ] ℂ).differentiable.comp_differentiableOn hE_holo
  have hg_coord_holo : ∀ j : Fin d, DifferentiableOn ℂ (fun ζ => g ζ j) (disc δ) := fun j =>
    (EuclideanSpace.proj j : Cn d →L[ℂ] ℂ).differentiable.comp_differentiableOn hg_holo
  have hE_sm : ∀ j : Fin d, SmoothNear (fun ζ => E ζ j) 0 := fun j =>
    ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ,
      ((hE_coord_holo j).contDiffOn (isOpen_disc δ)).restrict_scalars ℝ⟩
  have hg_sm : ∀ j : Fin d, SmoothNear (fun ζ => g ζ j) 0 := fun j =>
    ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ,
      ((hg_coord_holo j).contDiffOn (isOpen_disc δ)).restrict_scalars ℝ⟩
  have hstep1_E : (p : ℕ∞) ≤ ord E := hFG_ord
  have hstep1_g : (μ : ℕ∞) ≤ ord g := by
    rw [ord_cn_eq]
    refine le_iInf fun j => ?_
    let Gmap : Cn n → ℂ := fun z => (U₀ (G₀_fn z)) j
    have hGmap_diff : Differentiable ℂ Gmap :=
      ((EuclideanSpace.proj j : Cn d →L[ℂ] ℂ).comp
        U₀.toContinuousLinearEquiv.toContinuousLinearMap).differentiable.comp hG₀_diff
    have hGmap_sm : ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ∞ Gmap V :=
      ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
        hGmap_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl⟩
    have hGmap_0 : Gmap 0 = 0 := by
      dsimp [Gmap, G₀_fn]
      rw [hG₀_zero, map_zero]
      rfl
    have hcomp := (ordProps.2.2.2.2.2
      ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hη_holo⟩ hη_zero).1 hGmap_sm hGmap_0
    rw [← hμ]
    exact hcomp
  -- Step 2: r ∘ η = 2 Re ⟨E, g⟩ + ‖E‖^2 + R ∘ η on disc δ
  have hstep2 : ∀ ζ ∈ disc δ,
      r (η ζ) = 2 * (∑ j : Fin d, E ζ j * conj (g ζ j)).re + ‖E ζ‖ ^ 2 + R (η ζ) := by
    intro ζ hζ
    have hF_eq : F₀_fn (η ζ) = g ζ + E ζ := by simp [E, g]
    have hG_norm : ‖G₀_fn (η ζ)‖ = ‖g ζ‖ := (U₀.norm_map _).symm
    have hdiff_sq : ‖F₀_fn (η ζ)‖ ^ 2 - ‖G₀_fn (η ζ)‖ ^ 2 =
        2 * (∑ j : Fin d, E ζ j * conj (g ζ j)).re + ‖E ζ‖ ^ 2 := by
      rw [hF_eq, hG_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin d,
          ‖g ζ j + E ζ j‖ ^ 2 - ‖g ζ j‖ ^ 2 =
            2 * (E ζ j * conj (g ζ j)).re + ‖E ζ j‖ ^ 2 := by
        intro j
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
        have hre : (g ζ j * conj (E ζ j)).re = (E ζ j * conj (g ζ j)).re := by
          simp [Complex.mul_re]
          ring
        linarith
      simp_rw [← Finset.sum_sub_distrib, PiLp.add_apply, hterm, Finset.sum_add_distrib,
        ← Finset.mul_sum, Complex.re_sum]
    have hh0_re : (h₀_fn (η ζ)).re = 0 := by
      dsimp [h₀_fn]
      rw [hh₀_eta ζ hζ, Complex.zero_re]
    dsimp [R]
    linarith
  -- Step 3: orders of ‖E‖^2 and R ∘ η are ≥ m' + 1
  have hstep3_E : SmoothNear (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) 0 ∧
      ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => ((‖E ζ‖ ^ 2 : ℝ) : ℂ)) := by
    obtain ⟨hsm, hord⟩ := ord_real_sq_norm_ge hE_sm hstep1_E
    have hle : m' + 1 ≤ 2 * p := by
      have hlt : (m' : ℝ) < ((2 * p : ℕ) : ℝ) := lt_of_le_of_lt hm'_le hp_gt
      have hlt_nat : m' < 2 * p := by exact_mod_cast hlt
      omega
    exact ⟨hsm, (Nat.cast_le.mpr hle).trans hord⟩
  have hstep3_R : SmoothNear (cplx (R ∘ η)) 0 ∧
      ((m' + 1 : ℕ) : ℕ∞) ≤ ord (cplx (R ∘ η)) := by
    have hR_cd : ContDiffOn ℝ ∞ R U_dom := by
      have hh0_cd : ContDiff ℝ ∞ (fun z : Cn n => 2 * (h₀_fn z).re) :=
        contDiff_const.mul (Complex.reCLM.contDiff.comp (Poly.contDiff_toFn h₀))
      have hF_cd : ContDiff ℝ ∞ (fun z : Cn n => ‖F₀_fn z‖ ^ 2) := by
        have hF_re : ContDiff ℝ ∞ F₀_fn :=
          contDiff_iff_contDiffAt.mpr fun _ =>
            ((hF₀_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl).contDiffAt
              Filter.univ_mem)
        simpa [real_inner_self_eq_norm_sq] using (hF_re.inner ℝ hF_re)
      have hG_cd : ContDiff ℝ ∞ (fun z : Cn n => ‖G₀_fn z‖ ^ 2) := by
        have hG_re : ContDiff ℝ ∞ G₀_fn :=
          contDiff_iff_contDiffAt.mpr fun _ =>
            ((hG₀_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl).contDiffAt
              Filter.univ_mem)
        simpa [real_inner_self_eq_norm_sq] using (hG_re.inner ℝ hG_re)
      exact ((hr.smooth.sub hh0_cd.contDiffOn).sub hF_cd.contDiffOn).add hG_cd.contDiffOn
    have hRη_sm : SmoothNear (cplx (R ∘ η)) 0 := by
      have hW : IsOpen (disc δ ∩ η ⁻¹' U_dom) :=
        hη_cd.continuousOn.isOpen_inter_preimage (isOpen_disc δ) hr.isOpen
      have h0W : (0 : ℂ) ∈ disc δ ∩ η ⁻¹' U_dom := ⟨zero_mem_disc.mpr hδ, by simpa [hη_zero] using h0_U⟩
      refine ⟨_, hW, h0W, ?_⟩
      exact (hR_cd.cplx).comp (hη_cd.mono Set.inter_subset_left) fun _ hx => hx.2
    refine ⟨hRη_sm, ?_⟩
    have hη_bd := (ordProps.2.2.2.2.2
      ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hη_holo⟩ hη_zero).2 μ (by rw [hμ])
    obtain ⟨Cη, δη, hCη, hδη, hbη⟩ := hη_bd
    have hev_R : ∀ᶠ t in 𝓝 (0 : ℂ), |R (η t)| ≤ C_R * ‖η t‖ ^ (2 * K + 1) :=
      hη_tendsto.eventually hR
    obtain ⟨δR, hδR, hballR⟩ := Metric.eventually_nhds_iff.mp hev_R
    have hord_K : (((2 * K + 1) * μ : ℕ) : ℕ∞) ≤ ord (cplx (R ∘ η)) := by
      rw [ordProps.1 hRη_sm ((2 * K + 1) * μ)]
      refine ⟨max C_R 1 * Cη ^ (2 * K + 1), min δR δη, by positivity, lt_min hδR hδη,
        fun t ht => ?_⟩
      have ht' : ‖t‖ < min δR δη := by simpa [disc] using ht
      have htR : dist t 0 < δR := by
        rw [dist_zero_right]; exact ht'.trans_le (min_le_left _ _)
      have htη : t ∈ disc δη := by
        simp only [disc, Metric.mem_ball, dist_zero_right]
        exact ht'.trans_le (min_le_right _ _)
      have h1 : |R (η t)| ≤ max C_R 1 * ‖η t‖ ^ (2 * K + 1) :=
        (hballR htR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have h2 : ‖η t‖ ^ (2 * K + 1) ≤ (Cη * ‖t‖ ^ μ) ^ (2 * K + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hbη t htη) _
      calc ‖cplx (R ∘ η) t‖ = |R (η t)| := by simp [cplx]
        _ ≤ max C_R 1 * ‖η t‖ ^ (2 * K + 1) := h1
        _ ≤ max C_R 1 * (Cη * ‖t‖ ^ μ) ^ (2 * K + 1) := by
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (max C_R 1 * Cη ^ (2 * K + 1)) * ‖t‖ ^ ((2 * K + 1) * μ) := by
          rw [mul_pow, ← pow_mul]
          ring
    have hle_K : m' + 1 ≤ (2 * K + 1) * μ := by
      have hmu_pos_r : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast h1_mu
      have hlt_r : (m' : ℝ) < (((2 * K + 1) * μ : ℕ) : ℝ) := by
        calc (m' : ℝ) ≤ D * (μ : ℝ) := hm'_le
          _ < ((2 * K + 1 : ℕ) : ℝ) * (μ : ℝ) := mul_lt_mul_of_pos_right hK_gt hmu_pos_r
          _ = (((2 * K + 1) * μ : ℕ) : ℝ) := by push_cast; ring
      have hlt_nat : m' < (2 * K + 1) * μ := by exact_mod_cast hlt_r
      omega
    exact (Nat.cast_le.mpr hle_K).trans hord_K
  -- Step 4: degree-m' polynomial P_m and remainder order ≥ m' + 1
  let e_coef : Fin d → ℕ → ℂ := fun j a => holoTaylorCoeff (fun ζ => E ζ j) a
  let g_coef : Fin d → ℕ → ℂ := fun j b => holoTaylorCoeff (fun ζ => g ζ j) b
  let PE : Fin d → ℂ → ℂ := fun j => holoTaylorPoly (fun ζ => E ζ j) m'
  let Pg : Fin d → ℂ → ℂ := fun j => holoTaylorPoly (fun ζ => g ζ j) m'
  let c_coef : ℕ → ℕ → ℂ := fun a b => ∑ j : Fin d, e_coef j a * conj (g_coef j b)
  let S_all : Finset (ℕ × ℕ) := Finset.Icc p m' ×ˢ Finset.Icc μ m'
  let S_lt : Finset (ℕ × ℕ) := S_all.filter (fun ab => ab.1 + ab.2 < m')
  let S_eq : Finset (ℕ × ℕ) := S_all.filter (fun ab => ab.1 + ab.2 = m')
  let S_gt : Finset (ℕ × ℕ) := S_all.filter (fun ab => m' < ab.1 + ab.2)
  let term : ℕ × ℕ → ℂ → ℂ := fun ab ζ =>
    c_coef ab.1 ab.2 * (ζ ^ ab.1 * conj ζ ^ ab.2) +
      conj (c_coef ab.1 ab.2) * (ζ ^ ab.2 * conj ζ ^ ab.1)
  let Q_lt : ℂ → ℂ := fun ζ => ∑ ab ∈ S_lt, term ab ζ
  let P_m : ℂ → ℂ := fun ζ => ∑ ab ∈ S_eq, term ab ζ
  let Q_gt : ℂ → ℂ := fun ζ => ∑ ab ∈ S_gt, term ab ζ
  have hid : ContDiff ℝ ∞ (fun w : ℂ => w) := contDiff_id
  have hterm_cd : ∀ ab : ℕ × ℕ, ContDiff ℝ ∞ (term ab) := fun ab =>
    (contDiff_const.mul ((hid.pow ab.1).mul ((Complex.conjCLE.contDiff.comp hid).pow ab.2))).add
      (contDiff_const.mul ((hid.pow ab.2).mul ((Complex.conjCLE.contDiff.comp hid).pow ab.1)))
  have hterm_sm : ∀ ab : ℕ × ℕ, SmoothNear (term ab) 0 := fun ab =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0, (hterm_cd ab).contDiffOn⟩
  have hterm_ord : ∀ ab : ℕ × ℕ, ((ab.1 + ab.2 : ℕ) : ℕ∞) ≤ ord (term ab) := by
    intro ab
    rw [ordProps.1 (hterm_sm ab) (ab.1 + ab.2)]
    refine ⟨2 * ‖c_coef ab.1 ab.2‖ + 1, 1, by positivity, one_pos, fun ζ _ => ?_⟩
    calc ‖term ab ζ‖
        ≤ ‖c_coef ab.1 ab.2 * (ζ ^ ab.1 * conj ζ ^ ab.2)‖ +
            ‖conj (c_coef ab.1 ab.2) * (ζ ^ ab.2 * conj ζ ^ ab.1)‖ := norm_add_le _ _
      _ = ‖c_coef ab.1 ab.2‖ * ‖ζ‖ ^ (ab.1 + ab.2) +
            ‖c_coef ab.1 ab.2‖ * ‖ζ‖ ^ (ab.2 + ab.1) := by
          simp only [norm_mul, norm_pow, Complex.norm_conj, pow_add]
      _ = (2 * ‖c_coef ab.1 ab.2‖) * ‖ζ‖ ^ (ab.1 + ab.2) := by
          rw [add_comm ab.2 ab.1]; ring
      _ ≤ (2 * ‖c_coef ab.1 ab.2‖ + 1) * ‖ζ‖ ^ (ab.1 + ab.2) := by gcongr; linarith
  have hQ_all_eq : ∀ ζ : ℂ,
      (∑ j : Fin d, (PE j ζ * conj (Pg j ζ) + conj (PE j ζ) * Pg j ζ)) =
        Q_lt ζ + P_m ζ + Q_gt ζ := by
    intro ζ
    have hPE_eq : ∀ j : Fin d, PE j ζ = ∑ a ∈ Finset.Icc p m', e_coef j a * ζ ^ a := by
      intro j
      have hpj : (p : ℕ∞) ≤ ord (fun t => E t j) := by
        rw [ord_cn_eq] at hstep1_E
        exact hstep1_E.trans (iInf_le _ j)
      exact holoTaylorPoly_eq_sum_Icc hδ (hE_coord_holo j) hpj m' ζ
    have hPg_eq : ∀ j : Fin d, Pg j ζ = ∑ b ∈ Finset.Icc μ m', g_coef j b * ζ ^ b := by
      intro j
      have hmuj : (μ : ℕ∞) ≤ ord (fun t => g t j) := by
        rw [ord_cn_eq] at hstep1_g
        exact hstep1_g.trans (iInf_le _ j)
      exact holoTaylorPoly_eq_sum_Icc hδ (hg_coord_holo j) hmuj m' ζ
    have hsum_j :
        (∑ j : Fin d, (PE j ζ * conj (Pg j ζ) + conj (PE j ζ) * Pg j ζ)) =
          ∑ ab ∈ S_all, term ab ζ := by
      have hexp : ∀ j : Fin d,
          PE j ζ * conj (Pg j ζ) + conj (PE j ζ) * Pg j ζ =
            ∑ a ∈ Finset.Icc p m', ∑ b ∈ Finset.Icc μ m',
              ((e_coef j a * conj (g_coef j b)) * (ζ ^ a * conj ζ ^ b) +
                conj (e_coef j a * conj (g_coef j b)) * (ζ ^ b * conj ζ ^ a)) := by
        intro j
        have h1 : PE j ζ * conj (Pg j ζ) =
            ∑ a ∈ Finset.Icc p m', ∑ b ∈ Finset.Icc μ m',
              (e_coef j a * conj (g_coef j b)) * (ζ ^ a * conj ζ ^ b) := by
          rw [hPE_eq j, hPg_eq j, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [map_mul, map_pow]
          ring
        have h2 : conj (PE j ζ) * Pg j ζ =
            ∑ a ∈ Finset.Icc p m', ∑ b ∈ Finset.Icc μ m',
              conj (e_coef j a * conj (g_coef j b)) * (ζ ^ b * conj ζ ^ a) := by
          rw [hPE_eq j, hPg_eq j, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [map_mul, map_pow, Complex.conj_conj]
          ring
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hcomm2 :
          (∑ x ∈ Finset.Icc p m', ∑ j : Fin d, ∑ b ∈ Finset.Icc μ m',
            ((e_coef j x * conj (g_coef j b)) * (ζ ^ x * conj ζ ^ b) +
              conj (e_coef j x * conj (g_coef j b)) * (ζ ^ b * conj ζ ^ x))) =
          ∑ a ∈ Finset.Icc p m', ∑ b ∈ Finset.Icc μ m', term (a, b) ζ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
        rfl
      rw [hcomm2, ← Finset.sum_product']
    rw [hsum_j]
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not S_all (fun ab => ab.1 + ab.2 < m')
      (fun ab => term ab ζ)).symm
    have hnot1 : S_all.filter (fun ab => ¬ ab.1 + ab.2 < m') =
        S_eq ∪ S_gt := by
      ext ab
      simp only [S_eq, S_gt, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h, hnot⟩
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
        · exact Or.inl ⟨h, heq.symm⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, heq⟩ | ⟨h, hlt⟩) <;> exact ⟨h, by omega⟩
    have hdisj : Disjoint S_eq S_gt := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [S_eq, S_gt, Finset.mem_filter] at h1 h2
      omega
    rw [hsplit1, hnot1, Finset.sum_union hdisj, add_assoc]
  have hQ_gt_ord : SmoothNear Q_gt 0 ∧ ((m' + 1 : ℕ) : ℕ∞) ≤ ord Q_gt := by
    refine ord_finset_sum_ge S_gt (fun ab _ => hterm_sm ab) fun ab hab => ?_
    have hlt : m' + 1 ≤ ab.1 + ab.2 := (Finset.mem_filter.mp hab).2
    exact (Nat.cast_le.mpr hlt).trans (hterm_ord ab)
  have hP_m_ord : SmoothNear P_m 0 ∧ (m' : ℕ∞) ≤ ord P_m := by
    refine ord_finset_sum_ge S_eq (fun ab _ => hterm_sm ab) fun ab hab => ?_
    have heq : ab.1 + ab.2 = m' := (Finset.mem_filter.mp hab).2
    simpa [heq] using hterm_ord ab
  have hQ_lt_sm : SmoothNear Q_lt 0 :=
    (ord_finset_sum_ge S_lt (fun ab _ => hterm_sm ab) (k := 0) (fun _ _ => zero_le)).1
  have hrem_taylor_ord : SmoothNear (fun ζ => cplx (r ∘ η) ζ - (Q_lt ζ + P_m ζ)) 0 ∧
      ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => cplx (r ∘ η) ζ - (Q_lt ζ + P_m ζ)) := by
    let E_diff : Fin d → ℂ → ℂ := fun j ζ =>
      (E ζ j - PE j ζ) * conj (g ζ j) + PE j ζ * conj (g ζ j - Pg j ζ)
    have hE_diff_ord : ∀ j : Fin d, SmoothNear (E_diff j) 0 ∧ ((m' + 1 : ℕ) : ℕ∞) ≤ ord (E_diff j) := by
      intro j
      have hdE_sm : SmoothNear (fun ζ => E ζ j - PE j ζ) 0 :=
        SmoothNear.sub (hE_sm j) ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
          ((holoTaylorPoly_differentiable _ _).differentiableOn.contDiffOn isOpen_univ).restrict_scalars ℝ⟩
      have hdE_ord : ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => E ζ j - PE j ζ) :=
        ord_sub_holoTaylorPoly_ge hδ (hE_coord_holo j) m'
      have hdg_sm : SmoothNear (fun ζ => g ζ j - Pg j ζ) 0 :=
        SmoothNear.sub (hg_sm j) ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
          ((holoTaylorPoly_differentiable _ _).differentiableOn.contDiffOn isOpen_univ).restrict_scalars ℝ⟩
      have hdg_ord : ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => g ζ j - Pg j ζ) :=
        ord_sub_holoTaylorPoly_ge hδ (hg_coord_holo j) m'
      have hPE_sm : SmoothNear (PE j) 0 := ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
        ((holoTaylorPoly_differentiable _ _).differentiableOn.contDiffOn isOpen_univ).restrict_scalars ℝ⟩
      have ht1_sm := SmoothNear.mul hdE_sm (smoothNear_conj (hg_sm j))
      have ht1_ord : ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => (E ζ j - PE j ζ) * conj (g ζ j)) := by
        have hm := (ordProps.2.2.2.1 hdE_sm (smoothNear_conj (hg_sm j))).1
        simpa [mul_comm] using hdE_ord.trans hm
      have ht2_sm := SmoothNear.mul hPE_sm (smoothNear_conj hdg_sm)
      have ht2_ord : ((m' + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => PE j ζ * conj (g ζ j - Pg j ζ)) := by
        have hm := (ordProps.2.2.2.1 (smoothNear_conj hdg_sm) hPE_sm).1
        exact (ord_conj_ge hdg_sm hdg_ord).trans hm
      exact ⟨SmoothNear.add ht1_sm ht2_sm, ord_add_ge ht1_sm ht2_sm ht1_ord ht2_ord⟩
    have hsum_diff := ord_finset_sum_ge (Finset.univ : Finset (Fin d))
      (F := fun j ζ => E_diff j ζ + conj (E_diff j ζ))
      (fun j _ => SmoothNear.add (hE_diff_ord j).1 (smoothNear_conj (hE_diff_ord j).1))
      (fun j _ => ord_add_ge (hE_diff_ord j).1 (smoothNear_conj (hE_diff_ord j).1)
        (hE_diff_ord j).2 (ord_conj_ge (hE_diff_ord j).1 (hE_diff_ord j).2))
    let rhs : ℂ → ℂ := fun ζ =>
      Q_gt ζ + (∑ j : Fin d, (E_diff j ζ + conj (E_diff j ζ))) +
        ((‖E ζ‖ ^ 2 : ℝ) : ℂ) + cplx (R ∘ η) ζ
    have hrhs_sm : SmoothNear rhs 0 :=
      ((hQ_gt_ord.1.add hsum_diff.1).add hstep3_E.1).add hstep3_R.1
    have hrhs_ord : ((m' + 1 : ℕ) : ℕ∞) ≤ ord rhs :=
      ord_add_ge ((hQ_gt_ord.1.add hsum_diff.1).add hstep3_E.1) hstep3_R.1
        (ord_add_ge (hQ_gt_ord.1.add hsum_diff.1) hstep3_E.1
          (ord_add_ge hQ_gt_ord.1 hsum_diff.1 hQ_gt_ord.2 hsum_diff.2) hstep3_E.2)
        hstep3_R.2
    have hcongr : (fun ζ => cplx (r ∘ η) ζ - (Q_lt ζ + P_m ζ)) =ᶠ[𝓝 (0 : ℂ)] rhs := by
      filter_upwards [(isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ)] with ζ hζ
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) (hstep2 ζ hζ)
      have hre2 : ((2 * (∑ j : Fin d, E ζ j * conj (g ζ j)).re : ℝ) : ℂ) =
          ∑ j : Fin d, (E ζ j * conj (g ζ j) + conj (E ζ j) * g ζ j) := by
        rw [Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.add_conj]
        simp [map_mul]
      have hdiff_id : ∀ j : Fin d,
          (E ζ j * conj (g ζ j) + conj (E ζ j) * g ζ j) -
            (PE j ζ * conj (Pg j ζ) + conj (PE j ζ) * Pg j ζ) =
            E_diff j ζ + conj (E_diff j ζ) := by
        intro j
        simp only [E_diff, map_add, map_mul, map_sub, Complex.conj_conj]
        ring
      have hQ := hQ_all_eq ζ
      dsimp [rhs, cplx]
      rw [h2, Complex.ofReal_add, Complex.ofReal_add, hre2]
      calc (∑ j : Fin d, (E ζ j * conj (g ζ j) + conj (E ζ j) * g ζ j)) +
              ((‖E ζ‖ ^ 2 : ℝ) : ℂ) + (R (η ζ) : ℂ) - (Q_lt ζ + P_m ζ)
          = Q_gt ζ + ((∑ j : Fin d, (E ζ j * conj (g ζ j) + conj (E ζ j) * g ζ j)) -
              (∑ j : Fin d, (PE j ζ * conj (Pg j ζ) + conj (PE j ζ) * Pg j ζ))) +
              ((‖E ζ‖ ^ 2 : ℝ) : ℂ) + (R (η ζ) : ℂ) := by
              rw [hQ]; ring
        _ = Q_gt ζ + (∑ j : Fin d, (E_diff j ζ + conj (E_diff j ζ))) +
              ((‖E ζ‖ ^ 2 : ℝ) : ℂ) + (R (η ζ) : ℂ) := by
              rw [← Finset.sum_sub_distrib]
              simp_rw [hdiff_id]
    refine ⟨SmoothNear.sub hrη_sm (SmoothNear.add hQ_lt_sm hP_m_ord.1), ?_⟩
    rw [ord_congr_complex hcongr]
    exact hrhs_ord
  have hQ_lt_zero : ∀ ab ∈ S_lt, c_coef ab.1 ab.2 = 0 := by
    have hQ_lt_ord : (m' : ℕ∞) ≤ ord Q_lt := by
      have heq_Q : Q_lt = fun ζ =>
          (cplx (r ∘ η) ζ - P_m ζ) - (cplx (r ∘ η) ζ - (Q_lt ζ + P_m ζ)) := by
        funext ζ; ring
      rw [heq_Q]
      have h1 : (m' : ℕ∞) ≤ ord (fun ζ => cplx (r ∘ η) ζ - P_m ζ) :=
        ord_sub_ge hrη_sm hP_m_ord.1 (by rw [ord_cplx, hm'_eq]) hP_m_ord.2
      have h2 : (m' : ℕ∞) ≤ ord (fun ζ => cplx (r ∘ η) ζ - (Q_lt ζ + P_m ζ)) :=
        (Nat.cast_le.mpr (Nat.le_succ m')).trans hrem_taylor_ord.2
      exact ord_sub_ge (SmoothNear.sub hrη_sm hP_m_ord.1) hrem_taylor_ord.1 h1 h2
    intro ab hab
    have hab_all := (Finset.mem_filter.mp hab).1
    have hab_lt : ab.1 + ab.2 < m' := (Finset.mem_filter.mp hab).2
    have hab1_ge : p ≤ ab.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hab_all).1).1
    have hab_gt : ab.2 < ab.1 := by
      have hlt_r : (m' : ℝ) < ((2 * p : ℕ) : ℝ) := lt_of_le_of_lt hm'_le hp_gt
      have hlt_nat : m' < 2 * p := by exact_mod_cast hlt_r
      omega
    have hvan : (dzDir (1 : ℂ))^[ab.1] ((dzbarDir (1 : ℂ))^[ab.2] Q_lt) 0 = 0 :=
      (le_ordScalar_iff.mp (by rw [← ord_complex_eq]; exact hQ_lt_ord)) ab.1 ab.2 hab_lt
    have hsum_wirt :
        (dzDir (1 : ℂ))^[ab.1] ((dzbarDir (1 : ℂ))^[ab.2] Q_lt) 0 =
          ∑ xy ∈ S_lt,
            (dzDir (1 : ℂ))^[ab.1] ((dzbarDir (1 : ℂ))^[ab.2] (term xy)) 0 :=
      iter_dz_dzbar_sum_univ S_lt term (fun xy _ => hterm_cd xy) ab.1 ab.2 0
    have hterm_val : ∀ xy ∈ S_lt,
        (dzDir (1 : ℂ))^[ab.1] ((dzbarDir (1 : ℂ))^[ab.2] (term xy)) 0 =
          if xy = ab then c_coef ab.1 ab.2 * (ab.2.factorial : ℂ) * (ab.1.factorial : ℂ) else 0 := by
      intro xy hxy
      have hxy_all := (Finset.mem_filter.mp hxy).1
      have hxy_lt : xy.1 + xy.2 < m' := (Finset.mem_filter.mp hxy).2
      have hxy1_ge : p ≤ xy.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hxy_all).1).1
      have hxy_gt : xy.2 < xy.1 := by
        have hlt_r : (m' : ℝ) < ((2 * p : ℕ) : ℝ) := lt_of_le_of_lt hm'_le hp_gt
        have hlt_nat : m' < 2 * p := by exact_mod_cast hlt_r
        omega
      have hc2_1 : ContDiff ℝ ∞ (fun ζ : ℂ => c_coef xy.1 xy.2 * (ζ ^ xy.1 * conj ζ ^ xy.2)) :=
        contDiff_const.mul ((hid.pow xy.1).mul ((Complex.conjCLE.contDiff.comp hid).pow xy.2))
      have hc2_2 : ContDiff ℝ ∞ (fun ζ : ℂ => conj (c_coef xy.1 xy.2) * (ζ ^ xy.2 * conj ζ ^ xy.1)) :=
        contDiff_const.mul ((hid.pow xy.2).mul ((Complex.conjCLE.contDiff.comp hid).pow xy.1))
      have hadd := iter_dz_dzbar_add_univ hc2_1 hc2_2 ab.1 ab.2 0
      have hterm_split : term xy =
          (fun ζ => c_coef xy.1 xy.2 * (ζ ^ xy.1 * conj ζ ^ xy.2)) +
          (fun ζ => conj (c_coef xy.1 xy.2) * (ζ ^ xy.2 * conj ζ ^ xy.1)) := rfl
      rw [hterm_split, hadd, mono_iter_dz_dzbar_zero, mono_iter_dz_dzbar_zero]
      have hne_swap : ¬ (xy.2 = ab.1 ∧ xy.1 = ab.2) := by omega
      simp only [hne_swap, ↓reduceIte, add_zero]
      by_cases heq : xy = ab
      · subst heq; simp
      · have hne1 : ¬ (xy.1 = ab.1 ∧ xy.2 = ab.2) := fun ⟨h1, h2⟩ => heq (Prod.ext h1 h2)
        simp [heq, hne1]
    rw [hsum_wirt, Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq'] at hvan
    simp only [hab, ↓reduceIte] at hvan
    have hfac1 : (ab.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (ab.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hvan).resolve_right hfac1)).resolve_right hfac2
  have hQ_lt_fn_zero : Q_lt = 0 := by
    funext ζ
    simp only [Q_lt, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ab hab => ?_
    simp [term, hQ_lt_zero ab hab]
  let rem : ℂ → ℂ := fun ζ => cplx (r ∘ η) ζ - P_m ζ
  have hrem_ord : SmoothNear rem 0 ∧ ((m' + 1 : ℕ) : ℕ∞) ≤ ord rem := by
    simpa [rem, hQ_lt_fn_zero] using hrem_taylor_ord
  -- Step 5: arithmetic on S_eq
  have hstep5 : (∀ ab ∈ S_eq, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ 1 ≤ (ab.1 : ℤ) - (ab.2 : ℤ)) ∧
      2 ≤ m' ∧
      (∀ ab₁ ∈ S_eq, ∀ ab₂ ∈ S_eq, (ab₁.1 : ℤ) - (ab₁.2 : ℤ) = (ab₂.1 : ℤ) - (ab₂.2 : ℤ) → ab₁ = ab₂) := by
    have hmem : ∀ ab ∈ S_eq, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ 1 ≤ (ab.1 : ℤ) - (ab.2 : ℤ) := by
      intro ab hab
      have hab_all := (Finset.mem_filter.mp hab).1
      have hab_eq : ab.1 + ab.2 = m' := (Finset.mem_filter.mp hab).2
      have ha_ge : p ≤ ab.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hab_all).1).1
      have hb_ge : μ ≤ ab.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hab_all).2).1
      have hlt_nat : m' < 2 * p := by
        have hlt_r : (m' : ℝ) < ((2 * p : ℕ) : ℝ) := lt_of_le_of_lt hm'_le hp_gt
        exact_mod_cast hlt_r
      refine ⟨by omega, by omega, by omega⟩
    have hinj : ∀ ab₁ ∈ S_eq, ∀ ab₂ ∈ S_eq,
        (ab₁.1 : ℤ) - (ab₁.2 : ℤ) = (ab₂.1 : ℤ) - (ab₂.2 : ℤ) → ab₁ = ab₂ := by
      intro ab₁ h1 ab₂ h2 hdiff
      have he1 : ab₁.1 + ab₁.2 = m' := (Finset.mem_filter.mp h1).2
      have he2 : ab₂.1 + ab₂.2 = m' := (Finset.mem_filter.mp h2).2
      ext <;> omega
    have hm2 : 2 ≤ m' := by
      by_contra hm_lt
      have hSeq_emp : S_eq = ∅ := by
        ext ab
        simp only [Finset.notMem_empty, iff_false]
        intro hab
        obtain ⟨h1, h2, _⟩ := hmem ab hab
        have heq : ab.1 + ab.2 = m' := (Finset.mem_filter.mp hab).2
        omega
      have hPm0 : P_m = 0 := by funext ζ; simp [P_m, hSeq_emp]
      have hrem_eq : rem = cplx (r ∘ η) := by funext ζ; simp [rem, hPm0]
      have hcontr : ((m' + 1 : ℕ) : ℕ∞) ≤ (m' : ℕ∞) := by
        rw [← hm'_eq, ← ord_cplx, ← hrem_eq]
        exact hrem_ord.2
      have hcontr' : m' + 1 ≤ m' := by exact_mod_cast hcontr
      omega
    exact ⟨hmem, hm2, hinj⟩
  obtain ⟨hS_eq_mem, hm'_ge2, hS_eq_inj⟩ := hstep5
  -- Step 6: some c_coef a b ≠ 0 in S_eq
  have hstep6 : ∃ ab ∈ S_eq, c_coef ab.1 ab.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hPm0 : P_m = 0 := by
      funext ζ
      simp only [P_m, Pi.zero_apply]
      refine Finset.sum_eq_zero fun ab hab => ?_
      simp [term, hall ab hab]
    have hrem_eq : rem = cplx (r ∘ η) := by funext ζ; simp [rem, hPm0]
    have hcontr : ((m' + 1 : ℕ) : ℕ∞) ≤ (m' : ℕ∞) := by
      rw [← hm'_eq, ← ord_cplx, ← hrem_eq]
      exact hrem_ord.2
    have hcontr' : m' + 1 ≤ m' := by exact_mod_cast hcontr
    omega
  -- Step 7: ∂_ζ ∂_{ζ̄} P_m(ρ e^{iθ}) = ρ^{m'-2} Ψ(θ) and ∃ θ₀, Ψ(θ₀) < 0
  let Ψ : ℝ → ℝ := fun θ => ∑ ab ∈ S_eq,
    2 * (((ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2) *
      Complex.exp (Complex.I * (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ))).re
  have hstep7_eval : ∀ (ρ θ : ℝ),
      dzDir (1 : ℂ) (dzbarDir (1 : ℂ) P_m) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ((ρ ^ (m' - 2) * Ψ θ : ℝ) : ℂ) := by
    intro ρ θ
    let ζ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hsum_wirt :
        dzDir (1 : ℂ) (dzbarDir (1 : ℂ) P_m) ζ =
          ∑ ab ∈ S_eq, dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (term ab)) ζ :=
      iter_dz_dzbar_sum_univ S_eq term (fun xy _ => hterm_cd xy) 1 1 ζ
    rw [hsum_wirt]
    simp only [Ψ, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    obtain ⟨ha1, hb1, _⟩ := hS_eq_mem ab hab
    have hab_eq : ab.1 + ab.2 = m' := (Finset.mem_filter.mp hab).2
    have hcd1 : ContDiff ℝ ∞ (fun w : ℂ => c_coef ab.1 ab.2 * (w ^ ab.1 * conj w ^ ab.2)) :=
      contDiff_const.mul ((hid.pow ab.1).mul ((Complex.conjCLE.contDiff.comp hid).pow ab.2))
    have hcd2 : ContDiff ℝ ∞ (fun w : ℂ => conj (c_coef ab.1 ab.2) * (w ^ ab.2 * conj w ^ ab.1)) :=
      contDiff_const.mul ((hid.pow ab.2).mul ((Complex.conjCLE.contDiff.comp hid).pow ab.1))
    have hadd := dzDir_dzbarDir_add_on isOpen_univ hcd1.contDiffOn hcd2.contDiffOn (Set.mem_univ ζ)
    have hcm1 := wirtDir_const_mul (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 1) (fun _ => 1)
      (c_coef ab.1 ab.2) (fun w : ℂ => w ^ ab.1 * conj w ^ ab.2)
    have hcm2 := wirtDir_const_mul (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 1) (fun _ => 1)
      (conj (c_coef ab.1 ab.2)) (fun w : ℂ => w ^ ab.2 * conj w ^ ab.1)
    change dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (term ab)) ζ = _
    have hsplit : term ab =
        (fun w : ℂ => c_coef ab.1 ab.2 * (w ^ ab.1 * conj w ^ ab.2)) +
        (fun w : ℂ => conj (c_coef ab.1 ab.2) * (w ^ ab.2 * conj w ^ ab.1)) := rfl
    rw [hsplit, hadd]
    change dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => c_coef ab.1 ab.2 * (w ^ ab.1 * conj w ^ ab.2))) ζ +
        dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => conj (c_coef ab.1 ab.2) * (w ^ ab.2 * conj w ^ ab.1))) ζ = _
    rw [show dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => c_coef ab.1 ab.2 * (w ^ ab.1 * conj w ^ ab.2))) ζ =
        c_coef ab.1 ab.2 * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => w ^ ab.1 * conj w ^ ab.2)) ζ from
      congrFun hcm1 ζ]
    rw [show dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => conj (c_coef ab.1 ab.2) * (w ^ ab.2 * conj w ^ ab.1))) ζ =
        conj (c_coef ab.1 ab.2) * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w => w ^ ab.2 * conj w ^ ab.1)) ζ from
      congrFun hcm2 ζ]
    rw [dzDir_dzbarDir_zpow_conj_pow, dzDir_dzbarDir_zpow_conj_pow]
    have hpow_exp : ∀ (x y : ℕ), x + y = m' - 2 →
        ζ ^ x * conj ζ ^ y = ((ρ ^ (m' - 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro x y hxy
      have hconjζ : conj ζ = (ρ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
        simp only [ζ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      rw [hconjζ, mul_pow, mul_pow]
      have hexp1 : (Complex.exp (Complex.I * (θ : ℂ))) ^ x = Complex.exp ((x : ℂ) * (Complex.I * (θ : ℂ))) :=
        (Complex.exp_nat_mul _ x).symm
      have hexp2 : (Complex.exp (-Complex.I * (θ : ℂ))) ^ y = Complex.exp ((y : ℂ) * (-Complex.I * (θ : ℂ))) :=
        (Complex.exp_nat_mul _ y).symm
      rw [hexp1, hexp2]
      calc (ρ : ℂ) ^ x * Complex.exp ((x : ℂ) * (Complex.I * (θ : ℂ))) *
              ((ρ : ℂ) ^ y * Complex.exp ((y : ℂ) * (-Complex.I * (θ : ℂ))))
          = ((ρ : ℂ) ^ x * (ρ : ℂ) ^ y) *
              (Complex.exp ((x : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp ((y : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
        _ = ((ρ ^ (m' - 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [← pow_add, hxy, ← Complex.exp_add]
            push_cast
            congr 2
            ring
    have hdeg1 : (ab.1 - 1) + (ab.2 - 1) = m' - 2 := by omega
    have hdeg2 : (ab.2 - 1) + (ab.1 - 1) = m' - 2 := by omega
    have hsub1 : ((ab.1 - 1 : ℕ) : ℤ) - ((ab.2 - 1 : ℕ) : ℤ) = (ab.1 : ℤ) - (ab.2 : ℤ) := by omega
    have hsub2 : ((ab.2 - 1 : ℕ) : ℤ) - ((ab.1 - 1 : ℕ) : ℤ) = -((ab.1 : ℤ) - (ab.2 : ℤ)) := by omega
    have hz1 := hpow_exp (ab.1 - 1) (ab.2 - 1) hdeg1
    have hz2 := hpow_exp (ab.2 - 1) (ab.1 - 1) hdeg2
    rw [hsub1] at hz1
    rw [hsub2] at hz2
    have hconj_exp :
        Complex.exp (Complex.I * ((-((ab.1 : ℤ) - (ab.2 : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) =
          conj (Complex.exp (Complex.I * (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
      ring
    rw [show c_coef ab.1 ab.2 * ((ab.1 : ℂ) * (ab.2 : ℂ) * ζ ^ (ab.1 - 1) * conj ζ ^ (ab.2 - 1)) =
        ((ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2) * (ζ ^ (ab.1 - 1) * conj ζ ^ (ab.2 - 1)) by ring]
    rw [show conj (c_coef ab.1 ab.2) * ((ab.2 : ℂ) * (ab.1 : ℂ) * ζ ^ (ab.2 - 1) * conj ζ ^ (ab.1 - 1)) =
        conj ((ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2) * (ζ ^ (ab.2 - 1) * conj ζ ^ (ab.1 - 1)) by
      simp only [map_mul, map_natCast]; ring]
    rw [hz1, hz2, hconj_exp]
    have hre_c :
        ((2 * ((ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2 *
            Complex.exp (Complex.I * (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ))).re : ℝ) : ℂ) =
          (ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2 *
            Complex.exp (Complex.I * (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) +
          conj ((ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2) *
            conj (Complex.exp (Complex.I * (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← map_mul, ← Complex.add_conj]
    rw [Complex.ofReal_mul, hre_c]
    ring
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Ψ θ₀ < 0 := by
    obtain ⟨ab₀, hab₀, hc₀⟩ := hstep6
    obtain ⟨ha1, hb1, _⟩ := hS_eq_mem ab₀ hab₀
    have hcoeff0 : (ab₀.1 : ℂ) * (ab₀.2 : ℂ) * c_coef ab₀.1 ab₀.2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) hc₀ <;> exact_mod_cast (by omega : _ ≠ 0)
    exact exists_neg_of_trigPoly S_eq (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ))
      (fun ab => (ab.1 : ℂ) * (ab.2 : ℂ) * c_coef ab.1 ab.2)
      (fun ab hab => (hS_eq_mem ab hab).2.2) hS_eq_inj ⟨ab₀, hab₀, hcoeff0⟩
  let c_star : ℝ := -Ψ θ₀
  have hc_star : 0 < c_star := by dsimp [c_star]; linarith
  -- Step 8: ∂_ζ ∂_{ζ̄}(r ∘ η)(ρ e^{iθ₀}) = -c_* ρ^{m'-2} + O(ρ^{m'-1})
  let u₀ : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ₀
  let ζ_fn : ℝ → ℂ := fun ρ => (ρ : ℂ) * u₀
  have hζ_norm : ∀ {ρ : ℝ}, 0 ≤ ρ → ‖ζ_fn ρ‖ = ρ := fun hρ => by
    simp [ζ_fn, Complex.norm_real, Real.norm_of_nonneg hρ, hu₀_norm]
  have hζ_tendsto : Filter.Tendsto ζ_fn (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Filter.Tendsto ζ_fn (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * u₀)) :=
      (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
    simpa [ζ_fn] using hc.mono_left nhdsWithin_le_nhds
  obtain ⟨C_rem, δ_rem, hC_rem, hδ_rem, hrem_bd⟩ :=
    (ordProps.2.1 hrem_ord.1 (m' + 1) hrem_ord.2).2 (by omega)
  have hstep8 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) (ζ_fn ρ)).re ≤
        -c_star * ρ ^ (m' - 2) + C_rem * ρ ^ (m' - 1) := by
    obtain ⟨U_rem, hU_rem_o, h0_rem, hrem_cd⟩ := hrem_ord.1
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ disc δ_rem :=
      hζ_tendsto (Metric.ball_mem_nhds 0 hδ_rem)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ U_rem :=
      hζ_tendsto (hU_rem_o.mem_nhds h0_rem)
    have e3 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    filter_upwards [e1, e2, e3] with ρ hρ1 hρ2 hρ3
    have hsplit_wirt :
        dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) (ζ_fn ρ) =
          dzDir (1 : ℂ) (dzbarDir (1 : ℂ) P_m) (ζ_fn ρ) +
            dzDir (1 : ℂ) (dzbarDir (1 : ℂ) rem) (ζ_fn ρ) := by
      have hPm_cd : ContDiffOn ℝ ∞ P_m U_rem :=
        (ContDiff.sum fun xy _ => hterm_cd xy).contDiffOn
      have hsum_fn : cplx (r ∘ η) = P_m + rem := by
        funext ζ
        change cplx (r ∘ η) ζ = P_m ζ + rem ζ
        dsimp [rem]
        ring
      rw [hsum_fn]
      exact dzDir_dzbarDir_add_on hU_rem_o hPm_cd hrem_cd hρ2
    rw [hsplit_wirt, Complex.add_re, hstep7_eval ρ θ₀]
    have hrem_re : (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) rem) (ζ_fn ρ)).re ≤ C_rem * ρ ^ (m' - 1) := by
      calc (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) rem) (ζ_fn ρ)).re
          ≤ ‖dzDir (1 : ℂ) (dzbarDir (1 : ℂ) rem) (ζ_fn ρ)‖ := Complex.re_le_norm _
        _ ≤ C_rem * ‖ζ_fn ρ‖ ^ (m' + 1 - 2) := hrem_bd (ζ_fn ρ) hρ1
        _ = C_rem * ρ ^ (m' - 1) := by rw [hζ_norm hρ3.le, show m' + 1 - 2 = m' - 1 by omega]
    have hΨ_eq : ((ρ ^ (m' - 2) * Ψ θ₀ : ℝ) : ℂ).re = -c_star * ρ ^ (m' - 2) := by
      rw [Complex.ofReal_re]
      dsimp [c_star]
      ring
    rw [hΨ_eq]
    linarith
  -- Step 9: chain rule for ∂(r ∘ η) and ∂∂̄(r ∘ η)
  let z_fn : ℝ → Cn n := fun ρ => η (ζ_fn ρ)
  let v_fn : ℝ → Cn n := fun ρ => deriv η (ζ_fn ρ)
  have hz_tendsto : Filter.Tendsto z_fn (𝓝[>] (0 : ℝ)) (𝓝 (0 : Cn n)) :=
    hη_tendsto.comp hζ_tendsto
  have hstep9 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      dzDir (1 : ℂ) (cplx (r ∘ η)) (ζ_fn ρ) = dAt (cplx r) (z_fn ρ) (v_fn ρ) ∧
      dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx (r ∘ η))) (ζ_fn ρ) =
        leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ) := by
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ disc δ :=
      hζ_tendsto (Metric.ball_mem_nhds 0 hδ)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), z_fn ρ ∈ U_dom :=
      hz_tendsto (hr.isOpen.mem_nhds h0_U)
    filter_upwards [e1, e2] with ρ hρ1 hρ2
    exact ⟨dzDir_comp_holo_real (isOpen_disc δ) hr.isOpen hη_holo hr.smooth hρ1 hρ2,
      dzDir_dzbarDir_comp_holo_real (isOpen_disc δ) hr.isOpen hη_holo hr.smooth hρ1 hρ2⟩
  -- Step 10: bounds on v_ρ, r(z_ρ), ∂(r ∘ η), and boundary shift p_ρ
  obtain ⟨e_hat, ρ₁, c₁, he_norm, hρ₁, hc₁, hshift⟩ := boundaryShift_r_zero h0_U h0_bΩ hr
  have hv_bound : ∃ C_v : ℝ, 0 < C_v ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ‖v_fn ρ‖ ≤ C_v * ρ ^ (μ - 1) := by
    have hex : ∀ j : Fin n, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), ‖dzDir (1 : ℂ) (fun w => η w j) t‖ ≤ C * ‖t‖ ^ (μ - 1) := by
      intro j
      have hηj_sm : SmoothNear (fun w => η w j) 0 :=
        ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ,
          ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
            hη_cd⟩
      have hμj : (μ : ℕ∞) ≤ ord (fun w => η w j) := by
        rw [← hμ, ord_cn_eq]
        exact iInf_le _ j
      obtain ⟨C, δj, hC, hδj, hbj⟩ := (ordProps.2.1 hηj_sm μ hμj).1 h1_mu
      exact ⟨C, hC, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδj) fun t ht => hbj t ht⟩
    choose C hC hev using hex
    have hall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j : Fin n,
        ‖dzDir (1 : ℂ) (fun w => η w j) t‖ ≤ C j * ‖t‖ ^ (μ - 1) :=
      Filter.eventually_all.mpr hev
    refine ⟨(∑ j : Fin n, C j) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hC j).le) one_pos, ?_⟩
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ disc δ :=
      hζ_tendsto (Metric.ball_mem_nhds 0 hδ)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin n,
        ‖dzDir (1 : ℂ) (fun w => η w j) (ζ_fn ρ)‖ ≤ C j * ‖ζ_fn ρ‖ ^ (μ - 1) :=
      hζ_tendsto.eventually hall
    have e3 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    filter_upwards [e1, e2, e3] with ρ hρ1 hρ2 hρ3
    have hcoord_eq : ∀ j : Fin n, v_fn ρ j = dzDir (1 : ℂ) (fun w => η w j) (ζ_fn ρ) := by
      intro j
      have hη_at : DifferentiableAt ℂ η (ζ_fn ρ) :=
        hη_holo.differentiableAt ((isOpen_disc δ).mem_nhds hρ1)
      have hηj_at : DifferentiableAt ℂ (fun w => η w j) (ζ_fn ρ) :=
        (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt.comp (ζ_fn ρ) hη_at
      rw [dzDir_of_differentiableAt_complex hηj_at,
        fderiv_complex_apply_one_eq_deriv hηj_at]
      have hd : HasDerivAt (fun w => η w j) (deriv η (ζ_fn ρ) j) (ζ_fn ρ) :=
        ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt (ζ_fn ρ)
          hη_at.hasDerivAt)
      exact hd.deriv.symm
    calc ‖v_fn ρ‖ = ‖∑ j : Fin n, v_fn ρ j • (Cn.e j : Cn n)‖ := by
          conv_lhs => rw [Cn.eq_sum_smul_e (v_fn ρ)]
      _ ≤ ∑ j : Fin n, ‖v_fn ρ j • (Cn.e j : Cn n)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖v_fn ρ j‖ := by simp [norm_smul, Cn.e]
      _ ≤ ∑ j : Fin n, C j * ρ ^ (μ - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hcoord_eq j]
          refine (hρ2 j).trans_eq ?_
          rw [hζ_norm hρ3.le]
      _ = (∑ j : Fin n, C j) * ρ ^ (μ - 1) := by rw [Finset.sum_mul]
      _ ≤ ((∑ j : Fin n, C j) + 1) * ρ ^ (μ - 1) := by gcongr; linarith
  obtain ⟨C_v, hC_v, hv_ev⟩ := hv_bound
  obtain ⟨C_r, δ_r, hC_r, hδ_r, hr_bd⟩ :=
    (ordProps.1 hrη_sm m').mp (by rw [ord_cplx, hm'_eq])
  obtain ⟨C_dr, δ_dr, hC_dr, hδ_dr, hdr_bd⟩ :=
    (ordProps.2.1 hrη_sm m' (by rw [ord_cplx, hm'_eq])).1 (by omega : 1 ≤ m')
  classical
  let s_fn : ℝ → ℝ := fun ρ =>
    if hz : z_fn ρ ∈ Metric.ball (0 : Cn n) ρ₁ then Classical.choose (hshift (z_fn ρ) hz) else 0
  let p_fn : ℝ → Cn n := fun ρ => z_fn ρ + s_fn ρ • e_hat
  have hp_ev : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      |r (z_fn ρ)| ≤ C_r * ρ ^ m' ∧
      ‖dAt (cplx r) (z_fn ρ) (v_fn ρ)‖ ≤ C_dr * ρ ^ (m' - 1) ∧
      p_fn ρ ∈ U_dom ∧ r (p_fn ρ) = 0 ∧
      ‖p_fn ρ - z_fn ρ‖ ≤ (C_r / c₁) * ρ ^ m' := by
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ disc δ_r :=
      hζ_tendsto (Metric.ball_mem_nhds 0 hδ_r)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ζ_fn ρ ∈ disc δ_dr :=
      hζ_tendsto (Metric.ball_mem_nhds 0 hδ_dr)
    have e3 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), z_fn ρ ∈ Metric.ball (0 : Cn n) ρ₁ :=
      hz_tendsto (Metric.ball_mem_nhds 0 hρ₁)
    have e4 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    filter_upwards [e1, e2, e3, e4, hstep9] with ρ hρr hρdr hρball hρpos ⟨h9_1, _⟩
    have hr_est : |r (z_fn ρ)| ≤ C_r * ρ ^ m' := by
      simpa [cplx, z_fn, hζ_norm hρpos.le] using hr_bd (ζ_fn ρ) hρr
    have hdr_est : ‖dAt (cplx r) (z_fn ρ) (v_fn ρ)‖ ≤ C_dr * ρ ^ (m' - 1) := by
      rw [← h9_1]
      simpa [hζ_norm hρpos.le] using hdr_bd (ζ_fn ρ) hρdr
    have hs_spec := Classical.choose_spec (hshift (z_fn ρ) hρball)
    have hs_eq : s_fn ρ = Classical.choose (hshift (z_fn ρ) hρball) := by
      dsimp [s_fn]
      split_ifs
      rfl
    have hp_sub : p_fn ρ - z_fn ρ = s_fn ρ • e_hat := by simp [p_fn]
    have hp_norm : ‖p_fn ρ - z_fn ρ‖ ≤ (C_r / c₁) * ρ ^ m' := by
      rw [hp_sub, norm_smul, Real.norm_eq_abs, he_norm, mul_one, hs_eq]
      calc |Classical.choose (hshift (z_fn ρ) hρball)|
          ≤ |r (z_fn ρ)| / c₁ := hs_spec.1
        _ ≤ (C_r * ρ ^ m') / c₁ := div_le_div_of_nonneg_right hr_est hc₁.le
        _ = (C_r / c₁) * ρ ^ m' := by ring
    refine ⟨hr_est, hdr_est, ?_, ?_, hp_norm⟩
    · simpa [p_fn, hs_eq] using hs_spec.2.1
    · simpa [p_fn, hs_eq] using hs_spec.2.2
  have hp_tendsto : Filter.Tendsto p_fn (𝓝[>] (0 : ℝ)) (𝓝 (0 : Cn n)) := by
    have hpow_lim : Filter.Tendsto (fun ρ : ℝ => (C_r / c₁) * ρ ^ m') (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Filter.Tendsto (fun ρ : ℝ => (C_r / c₁) * ρ ^ m') (𝓝 (0 : ℝ)) (𝓝 0) := by
        have ht := (by fun_prop : Continuous fun ρ : ℝ => (C_r / c₁) * ρ ^ m').tendsto 0
        simpa [zero_pow (by omega : m' ≠ 0)] using ht
      exact hc.mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds]
    intro ε hε
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), dist (z_fn ρ) 0 < ε / 2 :=
      (Metric.tendsto_nhds.mp hz_tendsto) (ε / 2) (half_pos hε)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (C_r / c₁) * ρ ^ m' < ε / 2 :=
      hpow_lim (Iio_mem_nhds (half_pos hε))
    filter_upwards [e1, e2, hp_ev] with ρ h1 h2 ⟨_, _, _, _, hdist⟩
    rw [dist_zero_right] at h1 ⊢
    calc ‖p_fn ρ‖ = ‖(p_fn ρ - z_fn ρ) + z_fn ρ‖ := by congr 1; abel
      _ ≤ ‖p_fn ρ - z_fn ρ‖ + ‖z_fn ρ‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdist.trans h2.le) h1
      _ = ε := add_halves ε
  -- Step 11: normal projection v^T and Levi pseudoconvexity
  obtain ⟨U_levi, hU_levi_o, h0_levi, hlevi_on⟩ := hlevi
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hr.isOpen 0 h0_U
  have hgrad0_pos : 0 < ‖gradR r 0‖ := norm_pos_iff.mpr (gradR_ne_zero hr h0_U)
  have hgrad_cont : ContinuousAt (gradR r) 0 :=
    (continuousOn_gradR hr.isOpen hr.smooth).continuousAt (hr.isOpen.mem_nhds h0_U)
  have hev_grad : ∀ᶠ p in 𝓝 (0 : Cn n), ‖gradR r 0‖ / 2 < ‖gradR r p‖ :=
    hgrad_cont.norm.eventually (Ioi_mem_nhds (half_lt_self hgrad0_pos))
  obtain ⟨R_N, hR_N_pos, hR_N_ball⟩ := Metric.eventually_nhds_iff.mp hev_grad
  let R₁ : ℝ := min (R₀ / 2) (R_N / 2)
  have hR₁_pos : 0 < R₁ := lt_min (half_pos hR₀_pos) (half_pos hR_N_pos)
  have hR₁_sub : Metric.closedBall (0 : Cn n) R₁ ⊆ U_dom := fun z hz => by
    apply hR₀_sub
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀_pos))
  let C_N : ℝ := (‖gradR r 0‖ / 2)⁻¹
  have hC_N : 0 < C_N := inv_pos.mpr (half_pos hgrad0_pos)
  have hN_bound : ∀ p ∈ Metric.closedBall (0 : Cn n) R₁, ‖normalVec r p‖ ≤ C_N := by
    intro p hp
    have hp_U : p ∈ U_dom := hR₁_sub hp
    have hp_RN : dist p 0 < R_N := by
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      rw [dist_zero_right]
      exact hp.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR_N_pos))
    have hlow : ‖gradR r 0‖ / 2 < ‖gradR r p‖ := hR_N_ball hp_RN
    rw [norm_normalVec r p (gradR_ne_zero hr hp_U)]
    exact inv_anti₀ (half_pos hgrad0_pos) hlow.le
  let N_fn : ℝ → Cn n := fun ρ => normalVec r (p_fn ρ)
  let β_fn : ℝ → ℂ := fun ρ => dAt (cplx r) (p_fn ρ) (v_fn ρ)
  let vT_fn : ℝ → Cn n := fun ρ => v_fn ρ - β_fn ρ • N_fn ρ
  have hstep11 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      p_fn ρ ∈ Metric.closedBall (0 : Cn n) R₁ ∧
      z_fn ρ ∈ Metric.closedBall (0 : Cn n) R₁ ∧
      ‖N_fn ρ‖ ≤ C_N ∧
      0 ≤ (leviAt (cplx r) (p_fn ρ) (vT_fn ρ) (vT_fn ρ)).re := by
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), p_fn ρ ∈ Metric.closedBall (0 : Cn n) R₁ :=
      hp_tendsto (Metric.closedBall_mem_nhds 0 hR₁_pos)
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), z_fn ρ ∈ Metric.closedBall (0 : Cn n) R₁ :=
      hz_tendsto (Metric.closedBall_mem_nhds 0 hR₁_pos)
    have e3 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), p_fn ρ ∈ U_levi :=
      hp_tendsto (hU_levi_o.mem_nhds h0_levi)
    filter_upwards [e1, e2, e3, hp_ev] with ρ hp1 hz1 hp_levi ⟨_, _, hpU, hpr0, _⟩
    have hvT_mem : vT_fn ρ ∈ holTangent r (p_fn ρ) := by
      rw [mem_holTangent]
      have hd_sub : ∀ ξ₁ ξ₂ : Cn n,
          dAt (cplx r) (p_fn ρ) (ξ₁ - ξ₂) =
            dAt (cplx r) (p_fn ρ) ξ₁ - dAt (cplx r) (p_fn ρ) ξ₂ := fun ξ₁ ξ₂ => by
        simp [dAt_def, mul_sub, Finset.sum_sub_distrib]
      have hd_smul : ∀ (c : ℂ) (ξ : Cn n),
          dAt (cplx r) (p_fn ρ) (c • ξ) = c * dAt (cplx r) (p_fn ρ) ξ := fun c ξ => by
        simp only [dAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp [vT_fn, N_fn, β_fn]
      rw [hd_sub, hd_smul, dAt_normalVec hr hpU, mul_one, sub_self]
    exact ⟨hp1, hz1, hN_bound (p_fn ρ) hp1, hlevi_on (p_fn ρ) hp_levi hpr0 (vT_fn ρ) hvT_mem⟩
  -- Step 12: Lipschitz bound on ∂r and |β_ρ| ≤ C_β ρ^{m'-1}
  have hdz_bd : ∀ j : Fin n, ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ Metric.closedBall (0 : Cn n) R₁, ‖dz j (cplx r) z‖ ≤ C) ∧
      (∀ x ∈ Metric.closedBall (0 : Cn n) R₁, ∀ y ∈ Metric.closedBall (0 : Cn n) R₁,
        ‖dz j (cplx r) x - dz j (cplx r) y‖ ≤ C * ‖x - y‖) := fun j =>
    exists_bound_and_lipschitz_on_closedBall hr.isOpen (hr.smooth.cplx.dz hr.isOpen j)
      hR₁_pos hR₁_sub
  choose C_dz hC_dz_pos _ hC_dz_lip using hdz_bd
  let C_grad : ℝ := (∑ j : Fin n, C_dz j) + 1
  have hC_grad : 0 < C_grad := by
    have : 0 ≤ ∑ j : Fin n, C_dz j := Finset.sum_nonneg fun j _ => (hC_dz_pos j).le
    linarith
  let C_β : ℝ := C_dr + C_grad * (C_r / c₁) * C_v
  have hC_β : 0 < C_β := by positivity
  have hstep12 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ‖β_fn ρ‖ ≤ C_β * ρ ^ (m' - 1) := by
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ ≤ 1 :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (Iic_mem_nhds one_pos)) fun ρ hρ => hρ
    filter_upwards [e1, e2, hv_ev, hp_ev, hstep11] with ρ hρpos hρ1 hv ⟨_, hdr, _, _, hpdist⟩
        ⟨hp1, hz1, _, _⟩
    have hdiff_dAt : ‖dAt (cplx r) (p_fn ρ) (v_fn ρ) - dAt (cplx r) (z_fn ρ) (v_fn ρ)‖ ≤
        C_grad * ‖p_fn ρ - z_fn ρ‖ * ‖v_fn ρ‖ := by
      have heq : dAt (cplx r) (p_fn ρ) (v_fn ρ) - dAt (cplx r) (z_fn ρ) (v_fn ρ) =
          ∑ j : Fin n, (dz j (cplx r) (p_fn ρ) - dz j (cplx r) (z_fn ρ)) * v_fn ρ j := by
        simp only [dAt_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc ‖∑ j : Fin n, (dz j (cplx r) (p_fn ρ) - dz j (cplx r) (z_fn ρ)) * v_fn ρ j‖
          ≤ ∑ j : Fin n, ‖(dz j (cplx r) (p_fn ρ) - dz j (cplx r) (z_fn ρ)) * v_fn ρ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin n, (C_dz j * ‖p_fn ρ - z_fn ρ‖) * ‖v_fn ρ‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hC_dz_lip j (p_fn ρ) hp1 (z_fn ρ) hz1)
              (norm_coord_le_norm (v_fn ρ) j) (norm_nonneg _)
              (mul_nonneg (hC_dz_pos j).le (norm_nonneg _))
        _ = (∑ j : Fin n, C_dz j) * ‖p_fn ρ - z_fn ρ‖ * ‖v_fn ρ‖ := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C_grad * ‖p_fn ρ - z_fn ρ‖ * ‖v_fn ρ‖ := by
            gcongr; dsimp [C_grad]; linarith
    have hpow_le : ρ ^ (m' + (μ - 1)) ≤ ρ ^ (m' - 1) :=
      pow_le_pow_of_le_one hρpos.le hρ1 (by omega)
    have htri : ‖β_fn ρ‖ ≤ ‖dAt (cplx r) (z_fn ρ) (v_fn ρ)‖ +
        ‖dAt (cplx r) (p_fn ρ) (v_fn ρ) - dAt (cplx r) (z_fn ρ) (v_fn ρ)‖ := by
      have h := norm_add_le (dAt (cplx r) (z_fn ρ) (v_fn ρ))
        (dAt (cplx r) (p_fn ρ) (v_fn ρ) - dAt (cplx r) (z_fn ρ) (v_fn ρ))
      simpa [β_fn] using h
    calc ‖β_fn ρ‖
        ≤ C_dr * ρ ^ (m' - 1) + C_grad * ((C_r / c₁) * ρ ^ m') * (C_v * ρ ^ (μ - 1)) := by
          refine htri.trans (add_le_add hdr (hdiff_dAt.trans ?_))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpdist hC_grad.le) hv
            (norm_nonneg _) (by positivity)
      _ = C_dr * ρ ^ (m' - 1) + C_grad * (C_r / c₁) * C_v * ρ ^ (m' + (μ - 1)) := by
          rw [pow_add]; ring
      _ ≤ C_dr * ρ ^ (m' - 1) + C_grad * (C_r / c₁) * C_v * ρ ^ (m' - 1) := by
          gcongr
      _ = C_β * ρ ^ (m' - 1) := by dsimp [C_β]; ring
  -- Step 13: sesquilinear expansion and error bound on L_r(p_ρ; v^T)
  have hhess_bd : ∀ j k : Fin n, ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ Metric.closedBall (0 : Cn n) R₁, ‖dz j (dzbar k (cplx r)) z‖ ≤ C) ∧
      (∀ x ∈ Metric.closedBall (0 : Cn n) R₁, ∀ y ∈ Metric.closedBall (0 : Cn n) R₁,
        ‖dz j (dzbar k (cplx r)) x - dz j (dzbar k (cplx r)) y‖ ≤ C * ‖x - y‖) := fun j k =>
    exists_bound_and_lipschitz_on_closedBall hr.isOpen
      ((hr.smooth.cplx.dzbar hr.isOpen k).dz hr.isOpen j) hR₁_pos hR₁_sub
  choose C_h hC_h_pos hC_h_bd hC_h_lip using hhess_bd
  let C_H : ℝ := (∑ j : Fin n, ∑ k : Fin n, C_h j k) + 1
  have hC_H : 0 < C_H := by
    have : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, C_h j k :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hC_h_pos j k).le
    linarith
  have hC_h_le_H : ∀ j k : Fin n, C_h j k ≤ C_H := fun j k => by
    have h1 : C_h j k ≤ ∑ k' : Fin n, C_h j k' :=
      Finset.single_le_sum (fun k' _ => (hC_h_pos j k').le) (Finset.mem_univ k)
    have h2 : (∑ k' : Fin n, C_h j k') ≤ ∑ j' : Fin n, ∑ k' : Fin n, C_h j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => (hC_h_pos j' k').le)
        (Finset.mem_univ j)
    linarith [h1.trans h2]
  let C_L : ℝ := ((n * n : ℕ) : ℝ) * C_H
  have hC_L : 0 < C_L := by positivity
  let C_err : ℝ := C_rem + C_L * (C_r / c₁) * C_v ^ 2 + 2 * C_β * C_L * C_v * C_N +
    C_β ^ 2 * C_L * C_N ^ 2
  have hC_err : 0 < C_err := by positivity
  have hstep13 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ρ ^ (m' - 2) * (-c_star + C_err * ρ) := by
    have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ ≤ 1 :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (Iic_mem_nhds one_pos)) fun ρ hρ => hρ
    filter_upwards [e1, e2, hstep8, hstep9, hv_ev, hp_ev, hstep11, hstep12] with
        ρ hρpos hρ1 h8 ⟨_, h9_2⟩ hv ⟨_, _, _, _, hpdist⟩ ⟨hp1, hz1, hN_bd, hlevi_pos⟩ hβ
    have hL_bd_p : ∀ ξ η : Cn n, ‖leviAt (cplx r) (p_fn ρ) ξ η‖ ≤ C_L * ‖ξ‖ * ‖η‖ :=
      fun ξ η => norm_leviAt_le hC_H.le (fun j k => (hC_h_bd j k (p_fn ρ) hp1).trans (hC_h_le_H j k)) ξ η
    have hL_diff : ‖leviAt (cplx r) (p_fn ρ) (v_fn ρ) (v_fn ρ) -
        leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ)‖ ≤
        C_L * ‖p_fn ρ - z_fn ρ‖ * ‖v_fn ρ‖ ^ 2 :=
      norm_leviAt_sub_le hC_H.le (fun j k => (hC_h_lip j k (p_fn ρ) hp1 (z_fn ρ) hz1).trans
        (mul_le_mul_of_nonneg_right (hC_h_le_H j k) (norm_nonneg _))) (v_fn ρ)
    have hexp := leviAt_expand_sub (cplx r) (p_fn ρ) (v_fn ρ) (N_fn ρ) (β_fn ρ)
    have hre_exp : (leviAt (cplx r) (p_fn ρ) (vT_fn ρ) (vT_fn ρ)).re =
        (leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ)).re +
        (leviAt (cplx r) (p_fn ρ) (v_fn ρ) (v_fn ρ) -
          leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ)).re -
        (conj (β_fn ρ) * leviAt (cplx r) (p_fn ρ) (v_fn ρ) (N_fn ρ)).re -
        (β_fn ρ * leviAt (cplx r) (p_fn ρ) (N_fn ρ) (v_fn ρ)).re +
        ‖β_fn ρ‖ ^ 2 * (leviAt (cplx r) (p_fn ρ) (N_fn ρ) (N_fn ρ)).re := by
      change (leviAt (cplx r) (p_fn ρ) (v_fn ρ - β_fn ρ • N_fn ρ) (v_fn ρ - β_fn ρ • N_fn ρ)).re = _
      rw [hexp]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hz_re : (leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ)).re ≤
        -c_star * ρ ^ (m' - 2) + C_rem * ρ ^ (m' - 1) := by
      rw [← h9_2]; exact h8
    have hdL : (leviAt (cplx r) (p_fn ρ) (v_fn ρ) (v_fn ρ) -
        leviAt (cplx r) (z_fn ρ) (v_fn ρ) (v_fn ρ)).re ≤
        C_L * ‖p_fn ρ - z_fn ρ‖ * ‖v_fn ρ‖ ^ 2 :=
      (Complex.re_le_norm _).trans hL_diff
    have hc1 : -(conj (β_fn ρ) * leviAt (cplx r) (p_fn ρ) (v_fn ρ) (N_fn ρ)).re ≤
        ‖β_fn ρ‖ * (C_L * ‖v_fn ρ‖ * ‖N_fn ρ‖) :=
      (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans_eq
        (by rw [norm_mul, Complex.norm_conj])).trans
        (mul_le_mul_of_nonneg_left (hL_bd_p (v_fn ρ) (N_fn ρ)) (norm_nonneg _))
    have hc2 : -(β_fn ρ * leviAt (cplx r) (p_fn ρ) (N_fn ρ) (v_fn ρ)).re ≤
        ‖β_fn ρ‖ * (C_L * ‖N_fn ρ‖ * ‖v_fn ρ‖) :=
      (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans_eq
        (norm_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (hL_bd_p (N_fn ρ) (v_fn ρ)) (norm_nonneg _))
    have hNN : (leviAt (cplx r) (p_fn ρ) (N_fn ρ) (N_fn ρ)).re ≤
        C_L * ‖N_fn ρ‖ * ‖N_fn ρ‖ :=
      (Complex.re_le_norm _).trans (hL_bd_p (N_fn ρ) (N_fn ρ))
    exact step13_real_bound hm'_ge2 h1_mu hρpos hρ1 hC_L.le hC_r.le hc₁ hC_v.le hC_β.le hC_N.le
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hpdist hv hN_bd hβ hlevi_pos hre_exp hz_re hdL hc1 hc2 hNN
  -- Step 14: contradiction for small ρ > 0
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ ∧ C_err * ρ < c_star := by
    have hlim : Filter.Tendsto (fun ρ : ℝ => C_err * ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Filter.Tendsto (fun ρ : ℝ => C_err * ρ) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have ht := (by fun_prop : Continuous fun ρ : ℝ => C_err * ρ).tendsto 0
        simpa using ht
      exact hc.mono_left nhdsWithin_le_nhds
    exact Filter.Eventually.and self_mem_nhdsWithin (hlim (Iio_mem_nhds hc_star))
  obtain ⟨ρ, h13, hρpos, hρsmall⟩ := (hstep13.and hsmall).exists
  have hneg : ρ ^ (m' - 2) * (-c_star + C_err * ρ) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hρpos _) (by linarith)
  linarith

end Catlin.C87.W6
