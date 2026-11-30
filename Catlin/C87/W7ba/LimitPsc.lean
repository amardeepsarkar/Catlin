import Catlin.C87.W7ba.Standing
import Catlin.Cited.Ivt
import Catlin.Standard.Calculus.MeanValue

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Filter Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- Horizontal slice perturbation replacing `(p j₀).re` by `t`. -/
private noncomputable def replaceRe0 {n : ℕ} (j₀ : Fin n) (p : Cn n) (t : ℝ) : Cn n :=
  Cn.mk fun j => if j = j₀ then ⟨t, (p j₀).im⟩ else p j

private lemma replaceRe0_apply_self {n : ℕ} (j₀ : Fin n) (p : Cn n) (t : ℝ) :
    replaceRe0 j₀ p t j₀ = ⟨t, (p j₀).im⟩ := by
  simp [replaceRe0]

private lemma replaceRe0_apply_ne {n : ℕ} {j₀ j : Fin n} (hj : j ≠ j₀) (p : Cn n) (t : ℝ) :
    replaceRe0 j₀ p t j = p j := by
  simp [replaceRe0, hj]

private lemma replaceRe0_self {n : ℕ} (j₀ : Fin n) (p : Cn n) :
    replaceRe0 j₀ p (p j₀).re = p := by
  apply Cn.ext
  intro j
  by_cases hj : j = j₀
  · subst hj
    apply Complex.ext <;> simp [replaceRe0]
  · simp [replaceRe0, hj]

private lemma replaceRe0_eq_add_smul {n : ℕ} (j₀ : Fin n) (p : Cn n) (t : ℝ) :
    replaceRe0 j₀ p t = replaceRe0 j₀ p 0 + t • (Cn.e j₀ : Cn n) := by
  apply Cn.ext
  intro j
  change replaceRe0 j₀ p t j = replaceRe0 j₀ p 0 j + (t : ℂ) * (Cn.e j₀ : Cn n) j
  by_cases hj : j = j₀
  · subst hj
    simp only [replaceRe0, Cn.mk_apply, ↓reduceIte, Cn.e_apply]
    apply Complex.ext <;> simp
  · simp [replaceRe0, hj]

private lemma hasDerivAt_replaceRe0 {n : ℕ} (j₀ : Fin n) (p : Cn n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => replaceRe0 j₀ p s) (Cn.e j₀) t := by
  have h1 : HasDerivAt (fun s : ℝ => replaceRe0 j₀ p 0 + s • (Cn.e j₀ : Cn n)) (Cn.e j₀) t := by
    simpa using ((hasDerivAt_id t).smul_const (Cn.e j₀ : Cn n)).const_add (replaceRe0 j₀ p 0)
  simpa only [← replaceRe0_eq_add_smul] using h1

private lemma replaceRe0_sub_eq {n : ℕ} (j₀ : Fin n) (p : Cn n) (t : ℝ) :
    replaceRe0 j₀ p t - p = (t - (p j₀).re) • (Cn.e j₀ : Cn n) := by
  apply Cn.ext
  intro j
  change replaceRe0 j₀ p t j - p j = ((t - (p j₀).re : ℝ) : ℂ) * (Cn.e j₀ : Cn n) j
  by_cases hj : j = j₀
  · subst hj
    simp only [replaceRe0, Cn.mk_apply, ↓reduceIte, Cn.e_apply]
    apply Complex.ext <;> simp
  · simp [replaceRe0, hj]

private lemma norm_complex_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Complex.norm_real]

private lemma norm_wirt_sub_le_fullCTnormScalar {n : ℕ}
    {f g : Cn n → ℝ}
    (hf : ContDiffOn ℝ (2 : ℕ) f (unitPolydisc n))
    (hg : ContDiffOn ℝ (2 : ℕ) g (unitPolydisc n))
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ 2)
    {z : Cn n} (hz : z ∈ closedPolydiscR n (1 / 2)) :
    ‖wirt α β (cplx f) z - wirt α β (cplx g) z‖ ≤
      fullCTnormScalar 2 (closedPolydiscR n (1 / 2)) (cplx (f - g)) := by
  let K : Set (Cn n) := closedPolydiscR n (1 / 2)
  have hK_sub : K ⊆ unitPolydisc n := fun _ hw j => lt_of_le_of_lt (hw j) (by norm_num)
  have hfc : ContDiffOn ℝ (2 : ℕ) (cplx f) (unitPolydisc n) := hf.cplx
  have hgc : ContDiffOn ℝ (2 : ℕ) (cplx g) (unitPolydisc n) := hg.cplx
  have hsub_eq : cplx (f - g) = fun w => cplx f w - cplx g w := by
    funext w
    simp [cplx]
  have hsub_cd : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (cplx (f - g)) (unitPolydisc n) := by
    rw [hsub_eq]
    exact (hfc.sub hgc).of_le (by exact_mod_cast hαβ)
  have hbdd : BddAbove ((fun w => ‖wirt α β (cplx (f - g)) w‖) '' K) :=
    bddAbove_wirt_image_of_contDiffOn (isCompact_closedPolydiscR (1 / 2))
      isOpen_unitPolydisc hK_sub hsub_cd
  have hle_sup : ‖wirt α β (cplx (f - g)) z‖ ≤
      sSup ((fun w => ‖wirt α β (cplx (f - g)) w‖) '' K) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun w => ‖wirt α β (cplx (f - g)) w‖) '' K) :=
    (norm_nonneg _).trans hle_sup
  have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n 2 :=
    Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
  have h1 : Real.toNNReal (sSup ((fun w => ‖wirt α β (cplx (f - g)) w‖) '' K)) ≤
      (Catlin.Standard.Calculus.biMidxLe n 2).sup fun p =>
        Real.toNNReal (sSup ((fun w => ‖wirt p.1 p.2 (cplx (f - g)) w‖) '' K)) :=
    Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      Real.toNNReal (sSup ((fun w => ‖wirt p.1 p.2 (cplx (f - g)) w‖) '' K))) hmem
  have hcoe : (Real.toNNReal (sSup ((fun w => ‖wirt α β (cplx (f - g)) w‖) '' K)) : ℝ) ≤
      fullCTnormScalar 2 K (cplx (f - g)) := by
    exact_mod_cast h1
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  have hbound : ‖wirt α β (cplx (f - g)) z‖ ≤ fullCTnormScalar 2 K (cplx (f - g)) :=
    hle_sup.trans hcoe
  have hw : wirt α β (cplx (f - g)) z = wirt α β (cplx f) z - wirt α β (cplx g) z := by
    rw [hsub_eq]
    exact Catlin.Standard.Calculus.wirt_sub (hfc.of_le (by exact_mod_cast hαβ))
      (hgc.of_le (by exact_mod_cast hαβ)) isOpen_unitPolydisc (hK_sub hz)
  rwa [hw] at hbound

private lemma fderiv_e_eq_two_re_dz {n : ℕ} {f : Cn n → ℝ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (j : Fin n) :
    fderiv ℝ f z (Cn.e j) = 2 * (dz j (cplx f) z).re := by
  rw [Catlin.Standard.Calculus.MeanValue.fderiv_real_apply_eq_two_re_dAt hf (Cn.e j), dAt_eq_dzDir]
  rfl

private lemma wirt_unitMidx_unitMidx {n : ℕ} (a b : Fin n) (φ : Cn n → ℂ) :
    wirt (unitMidx a) (unitMidx b) φ = dz a (dzbar b φ) := by
  rw [wirt_single_bar_eq, wirt_unitMidx_left]

private lemma tendsto_wirt_along {n : ℕ} {s : ℕ → Cn n → ℝ} {S : Cn n → ℝ}
    (hs_c2 : ∀ k : ℕ, ContDiffOn ℝ (2 : ℕ) (s k) (unitPolydisc n))
    (hS_c2 : ContDiffOn ℝ (2 : ℕ) S (unitPolydisc n))
    (hconv : Tendsto
      (fun k : ℕ => fullCTnormScalar 2 (closedPolydiscR n (1 / 2)) (cplx (s k - S)))
      atTop (nhds 0))
    {p_seq : ℕ → Cn n} {p : Cn n} (hp_mem : p ∈ unitPolydisc n)
    (hp_lim : Tendsto p_seq atTop (nhds p))
    {k₀ : ℕ} (hp_K : ∀ k ≥ k₀, p_seq k ∈ closedPolydiscR n (1 / 2))
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ 2) :
    Tendsto (fun k => wirt α β (cplx (s k)) (p_seq k)) atTop (nhds (wirt α β (cplx S) p)) := by
  have hcd : ContDiffOn ℝ (0 : ℕ) (wirt α β (cplx S)) (unitPolydisc n) :=
    Catlin.Standard.Calculus.wirt_contDiffOn (r := 0)
      (hS_c2.cplx.of_le (by exact_mod_cast (by simpa using hαβ : 0 + (midxAbs α + midxAbs β) ≤ 2)))
      isOpen_unitPolydisc
  have hcontAt : ContinuousAt (wirt α β (cplx S)) p :=
    hcd.continuousOn.continuousAt (isOpen_unitPolydisc.mem_nhds hp_mem)
  have hS_lim : Tendsto (fun k => ‖wirt α β (cplx S) (p_seq k) - wirt α β (cplx S) p‖)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k => wirt α β (cplx S) (p_seq k)) atTop (nhds (wirt α β (cplx S) p)) :=
      hcontAt.tendsto.comp hp_lim
    simpa using (h1.sub_const (wirt α β (cplx S) p)).norm
  have hrhs : Tendsto (fun k =>
      fullCTnormScalar 2 (closedPolydiscR n (1 / 2)) (cplx (s k - S)) +
        ‖wirt α β (cplx S) (p_seq k) - wirt α β (cplx S) p‖) atTop (nhds 0) := by
    simpa using hconv.add hS_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs
  refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
  calc ‖wirt α β (cplx (s k)) (p_seq k) - wirt α β (cplx S) p‖
      = ‖(wirt α β (cplx (s k)) (p_seq k) - wirt α β (cplx S) (p_seq k)) +
          (wirt α β (cplx S) (p_seq k) - wirt α β (cplx S) p)‖ := by ring_nf
    _ ≤ ‖wirt α β (cplx (s k)) (p_seq k) - wirt α β (cplx S) (p_seq k)‖ +
          ‖wirt α β (cplx S) (p_seq k) - wirt α β (cplx S) p‖ := norm_add_le _ _
    _ ≤ fullCTnormScalar 2 (closedPolydiscR n (1 / 2)) (cplx (s k - S)) +
          ‖wirt α β (cplx S) (p_seq k) - wirt α β (cplx S) p‖ :=
        add_le_add
          (norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 α β hαβ (hp_K k hk)) le_rfl

/-- [c87:aux:W7b-limit-psc] If `s^k → S` in `C^2(P̄_{1/2})` with `s^k(0) = 0`, `∂_{w_1} s^k(0) = 1`, and each `s^k` Levi pseudoconvex on `P_1`, then `{S = 0}` satisfies the Levi pseudoconvexity condition on an open cylinder `Q_* = {|x_1| < 2 r_*, |y_1| < r_*, |w'| < r_*}` (`r_* ∈ (0, 1/4)`). -/
theorem limitPsc {n : ℕ} (hn : 0 < n) {s : ℕ → Cn n → ℝ} {S : Cn n → ℝ}
    (hs_c2 : ∀ k : ℕ, ContDiffOn ℝ (2 : ℕ) (s k) (unitPolydisc n))
    (hS_c2 : ContDiffOn ℝ (2 : ℕ) S (unitPolydisc n))
    (hconv : Tendsto
      (fun k : ℕ => fullCTnormScalar 2 (closedPolydiscR n (1 / 2)) (cplx (s k - S)))
      atTop (nhds 0))
    (hs_zero : ∀ k : ℕ, s k 0 = 0)
    (hs_dz0 : ∀ k : ℕ, dz ⟨0, hn⟩ (cplx (s k)) 0 = 1)
    (hs_psc : ∀ k : ℕ, LeviPscOn (s k) (unitPolydisc n)) :
    ∃ r_star ∈ Set.Ioo (0 : ℝ) (1 / 4),
      let Q_star : Set (Cn n) :=
        {p : Cn n |
          |(p ⟨0, hn⟩).re| < 2 * r_star ∧
          |(p ⟨0, hn⟩).im| < r_star ∧
          ∀ j : Fin n, 1 ≤ j.val → ‖p j‖ < r_star}
      IsOpen Q_star ∧
      0 ∈ Q_star ∧
      Q_star ⊆ unitPolydisc n ∧
      ∀ p ∈ Q_star, S p = 0 →
        ∀ V : Cn n, dAt (cplx S) p V = 0 → 0 ≤ (leviAt (cplx S) p V V).re := by
  let j₀ : Fin n := ⟨0, hn⟩
  let K : Set (Cn n) := closedPolydiscR n (1 / 2)
  let err : ℕ → ℝ := fun k => fullCTnormScalar 2 K (cplx (s k - S))
  have hK_sub : K ⊆ unitPolydisc n := fun _ hw j => lt_of_le_of_lt (hw j) (by norm_num)
  have step1 : ∃ r_star ∈ Set.Ioo (0 : ℝ) (1 / 4),
      let Q_bar : Set (Cn n) :=
        {p : Cn n |
          |(p j₀).re| ≤ 2 * r_star ∧
          |(p j₀).im| ≤ r_star ∧
          ∀ j : Fin n, 1 ≤ j.val → ‖p j‖ ≤ r_star}
      Q_bar ⊆ K ∧
      (∀ p ∈ Q_bar, (3 / 2 : ℝ) ≤ fderiv ℝ S p (Cn.e j₀)) ∧
      (∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ p ∈ Q_bar, (1 : ℝ) ≤ fderiv ℝ (s k) p (Cn.e j₀)) := by
    have h0K : (0 : Cn n) ∈ K := zero_mem_closedPolydiscR (by norm_num)
    have hS0 : S 0 = 0 := by
      have hbd : ∀ k, |S 0| ≤ err k := fun k => by
        have h := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 0 0 (by simp) h0K
        simp only [wirt_zero, cplx_apply, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, hs_zero k, zero_sub, abs_neg] at h
        exact h
      exact abs_eq_zero.mp
        (le_antisymm (ge_of_tendsto hconv (Eventually.of_forall hbd)) (abs_nonneg _))
    have _ := hS0
    have hdz0_S : dz j₀ (cplx S) 0 = 1 := by
      have hbd : ∀ k, ‖1 - dz j₀ (cplx S) 0‖ ≤ err k := fun k => by
        have h := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 (unitMidx j₀) 0 (by simp) h0K
        simp_rw [wirt_unitMidx_left] at h
        rw [hs_dz0 k] at h
        exact h
      have hle : ‖1 - dz j₀ (cplx S) 0‖ ≤ 0 :=
        ge_of_tendsto hconv (Eventually.of_forall hbd)
      have h0 : 1 - dz j₀ (cplx S) 0 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      exact (sub_eq_zero.mp h0).symm
    have hS0_diff : DifferentiableAt ℝ S 0 :=
      (hS_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)
    have hS0_dx : fderiv ℝ S 0 (Cn.e j₀) = 2 := by
      rw [fderiv_e_eq_two_re_dz hS0_diff j₀, hdz0_S]
      norm_num
    have hS_fderiv_cont : ContinuousOn (fderiv ℝ S) (unitPolydisc n) :=
      ((hS_c2.of_le (by norm_num)).continuousOn_fderivWithin
        isOpen_unitPolydisc.uniqueDiffOn le_rfl).congr
        fun x hx => (fderivWithin_of_isOpen isOpen_unitPolydisc hx).symm
    have hdx_contAt : ContinuousAt (fun z => fderiv ℝ S z (Cn.e j₀)) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (Cn.e j₀)).continuous.comp_continuousOn
        hS_fderiv_cont).continuousAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdx_contAt (1 / 2) (by norm_num)
    let r_star : ℝ := min (1 / 8) (δ / (6 * (Real.sqrt n + 1)))
    have hr_pos : 0 < r_star := by
      refine lt_min (by norm_num) (div_pos hδ_pos (by positivity))
    have hr_le_18 : r_star ≤ 1 / 8 := min_le_left _ _
    have hr_mem : r_star ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨hr_pos, lt_of_le_of_lt hr_le_18 (by norm_num)⟩
    let Q_bar : Set (Cn n) :=
      {p : Cn n |
        |(p j₀).re| ≤ 2 * r_star ∧
        |(p j₀).im| ≤ r_star ∧
        ∀ j : Fin n, 1 ≤ j.val → ‖p j‖ ≤ r_star}
    have hQ_bar_coord : ∀ p ∈ Q_bar, ∀ j : Fin n, ‖p j‖ ≤ 3 * r_star := by
      intro p hp j
      by_cases hj : j.val = 0
      · have hj0 : j = j₀ := Fin.ext hj
        rw [hj0]
        calc ‖p j₀‖ ≤ |(p j₀).re| + |(p j₀).im| := norm_complex_le_abs_re_add_abs_im (p j₀)
          _ ≤ 2 * r_star + r_star := add_le_add hp.1 hp.2.1
          _ = 3 * r_star := by ring
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj
        exact (hp.2.2 j hj1).trans (by linarith)
    have hQ_bar_K : Q_bar ⊆ K := by
      intro p hp j
      exact (hQ_bar_coord p hp j).trans (by linarith)
    have hQ_bar_ball : ∀ p ∈ Q_bar, dist p 0 < δ := by
      intro p hp
      rw [dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * (3 * r_star)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ j : Fin n, ‖p j‖ ^ 2
            ≤ ∑ _ : Fin n, (3 * r_star) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hQ_bar_coord p hp j) 2
          _ = (n : ℝ) * (3 * r_star) ^ 2 := by simp
      have hnorm_le : ‖p‖ ≤ Real.sqrt (n : ℝ) * (3 * r_star) := by
        have hnn : 0 ≤ Real.sqrt (n : ℝ) * (3 * r_star) := by positivity
        nlinarith [norm_nonneg p]
      have hr_le_δ : r_star ≤ δ / (6 * (Real.sqrt n + 1)) := min_le_right _ _
      calc ‖p‖ ≤ Real.sqrt (n : ℝ) * (3 * r_star) := hnorm_le
        _ ≤ (Real.sqrt (n : ℝ) + 1) * (3 * (δ / (6 * (Real.sqrt n + 1)))) := by
            refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = δ / 2 := by
            have hpos : (Real.sqrt (n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hpos]
            ring
        _ < δ := half_lt_self hδ_pos
    have hS_deriv : ∀ p ∈ Q_bar, (3 / 2 : ℝ) ≤ fderiv ℝ S p (Cn.e j₀) := by
      intro p hp
      have hdist := hδ (hQ_bar_ball p hp)
      rw [hS0_dx, Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hconv (1 / 4) (by norm_num)
    have hs_deriv : ∀ k ≥ k₁, ∀ p ∈ Q_bar, (1 : ℝ) ≤ fderiv ℝ (s k) p (Cn.e j₀) := by
      intro k hk p hp
      have hpK : p ∈ K := hQ_bar_K hp
      have hpU : p ∈ unitPolydisc n := hK_sub hpK
      have hsk_diff : DifferentiableAt ℝ (s k) p :=
        ((hs_c2 k).differentiableOn (by norm_num)).differentiableAt (isOpen_unitPolydisc.mem_nhds hpU)
      have hS_diff : DifferentiableAt ℝ S p :=
        (hS_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_unitPolydisc.mem_nhds hpU)
      have herr_le : err k < 1 / 4 := by
        have hk' := hk₁ k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (fullCTnormScalar_nonneg _ _ _)] at hk'
        exact hk'
      have hdz_sub : ‖dz j₀ (cplx (s k)) p - dz j₀ (cplx S) p‖ ≤ err k := by
        have h := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 (unitMidx j₀) 0 (by simp) hpK
        simp_rw [wirt_unitMidx_left] at h
        exact h
      have hdx_sub : |fderiv ℝ (s k) p (Cn.e j₀) - fderiv ℝ S p (Cn.e j₀)| ≤ 2 * err k := by
        rw [fderiv_e_eq_two_re_dz hsk_diff j₀, fderiv_e_eq_two_re_dz hS_diff j₀, ← mul_sub,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
        exact mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans hdz_sub) (by norm_num)
      linarith [(abs_le.mp hdx_sub).1, hS_deriv p hp]
    exact ⟨r_star, hr_mem, hQ_bar_K, hS_deriv, k₁, hs_deriv⟩
  rcases step1 with ⟨r_star, hr_mem, hQ_bar_K, hS_deriv, k₁, hs_deriv⟩
  let Q_bar : Set (Cn n) :=
    {p : Cn n |
      |(p j₀).re| ≤ 2 * r_star ∧
      |(p j₀).im| ≤ r_star ∧
      ∀ j : Fin n, 1 ≤ j.val → ‖p j‖ ≤ r_star}
  let Q_star : Set (Cn n) :=
    {p : Cn n |
      |(p ⟨0, hn⟩).re| < 2 * r_star ∧
      |(p ⟨0, hn⟩).im| < r_star ∧
      ∀ j : Fin n, 1 ≤ j.val → ‖p j‖ < r_star}
  have hQ_sub_bar : Q_star ⊆ Q_bar := by
    intro p hp
    exact ⟨hp.1.le, hp.2.1.le, fun j hj => (hp.2.2 j hj).le⟩
  have hQ_open : IsOpen Q_star := by
    have heq : Q_star =
        {p : Cn n | |(p j₀).re| < 2 * r_star} ∩
        ({p : Cn n | |(p j₀).im| < r_star} ∩
          ⋂ j : {j : Fin n // 1 ≤ j.val}, {p : Cn n | ‖p j.1‖ < r_star}) := by
      ext p
      simp [Q_star, j₀]
    rw [heq]
    have hproj : ∀ j : Fin n, Continuous fun p : Cn n => p j := fun j =>
      (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).continuous
    refine (isOpen_lt (Complex.continuous_re.comp (hproj j₀)).abs continuous_const).inter ?_
    refine (isOpen_lt (Complex.continuous_im.comp (hproj j₀)).abs continuous_const).inter ?_
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hproj j.1).norm continuous_const
  have hQ_zero : (0 : Cn n) ∈ Q_star := by
    refine ⟨?_, ?_, fun j _ => ?_⟩ <;> simp [hr_mem.1]
  have hQ_sub : Q_star ⊆ unitPolydisc n := hQ_sub_bar.trans (hQ_bar_K.trans hK_sub)
  refine ⟨r_star, hr_mem, hQ_open, hQ_zero, hQ_sub, ?_⟩
  intro p hp hSp V hSV
  have hslice_bar : ∀ t ∈ Set.Icc (-2 * r_star) (2 * r_star), replaceRe0 j₀ p t ∈ Q_bar := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [replaceRe0_apply_self]
      simpa using abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    · rw [replaceRe0_apply_self]
      exact hp.2.1.le
    · intro j hj
      have hjne : j ≠ j₀ := fun h => by
        have h0 : j.val = 0 := congrArg Fin.val h
        omega
      rw [replaceRe0_apply_ne hjne]
      exact (hp.2.2 j hj).le
  have hslice_U : ∀ t ∈ Set.Icc (-2 * r_star) (2 * r_star),
      replaceRe0 j₀ p t ∈ unitPolydisc n := fun t ht =>
    hK_sub (hQ_bar_K (hslice_bar t ht))
  have hx_mem : (p j₀).re ∈ Set.Ioo (-2 * r_star) (2 * r_star) := by
    have h := abs_lt.mp hp.1
    exact ⟨by linarith [h.1], h.2⟩
  have hS_deriv_t : ∀ t ∈ Set.Icc (-2 * r_star) (2 * r_star),
      HasDerivAt (fun u : ℝ => S (replaceRe0 j₀ p u))
        (fderiv ℝ S (replaceRe0 j₀ p t) (Cn.e j₀)) t := by
    intro t ht
    have hSd : DifferentiableAt ℝ S (replaceRe0 j₀ p t) :=
      (hS_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_unitPolydisc.mem_nhds (hslice_U t ht))
    exact hSd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_replaceRe0 j₀ p t)
  have step2 : ∃ (k₀ : ℕ) (x_seq : ℕ → ℝ),
      k₁ ≤ k₀ ∧
      (∀ k ≥ k₀, x_seq k ∈ Set.Ioo (-2 * r_star) (2 * r_star) ∧
        s k (replaceRe0 j₀ p (x_seq k)) = 0) ∧
      Tendsto x_seq atTop (nhds (p j₀).re) := by
    have hS_pos : 0 < S (replaceRe0 j₀ p (2 * r_star)) := by
      have hfence := Catlin.Standard.Calculus.MeanValue.mul_sub_le_sub_of_le_hasDerivAt_Icc
        (a := (p j₀).re) (b := 2 * r_star) (c := (3 / 2 : ℝ))
        (φ := fun u => S (replaceRe0 j₀ p u))
        (φ' := fun u => fderiv ℝ S (replaceRe0 j₀ p u) (Cn.e j₀))
        (fun t ht => hS_deriv_t t ⟨hx_mem.1.le.trans ht.1, ht.2⟩)
        (fun t ht => hS_deriv _ (hslice_bar t ⟨hx_mem.1.le.trans ht.1, ht.2.le⟩))
        (2 * r_star) ⟨hx_mem.2.le, le_rfl⟩
      rw [replaceRe0_self, hSp, sub_zero] at hfence
      linarith [hx_mem.2]
    have hS_neg : S (replaceRe0 j₀ p (-2 * r_star)) < 0 := by
      have hfence := Catlin.Standard.Calculus.MeanValue.mul_sub_le_sub_of_le_hasDerivAt_Icc
        (a := -2 * r_star) (b := (p j₀).re) (c := (3 / 2 : ℝ))
        (φ := fun u => S (replaceRe0 j₀ p u))
        (φ' := fun u => fderiv ℝ S (replaceRe0 j₀ p u) (Cn.e j₀))
        (fun t ht => hS_deriv_t t ⟨ht.1, ht.2.trans hx_mem.2.le⟩)
        (fun t ht => hS_deriv _ (hslice_bar t ⟨ht.1, ht.2.le.trans hx_mem.2.le⟩))
        (p j₀).re ⟨hx_mem.1.le, le_rfl⟩
      rw [replaceRe0_self, hSp, zero_sub] at hfence
      linarith [hx_mem.1]
    let η : ℝ := min (S (replaceRe0 j₀ p (2 * r_star))) (-S (replaceRe0 j₀ p (-2 * r_star)))
    have hη_pos : 0 < η := lt_min hS_pos (neg_pos.mpr hS_neg)
    obtain ⟨k_η, hk_η⟩ := Metric.tendsto_atTop.mp hconv η hη_pos
    let k₀ : ℕ := max k₁ k_η
    have hs_deriv_t : ∀ k ≥ k₀, ∀ t ∈ Set.Icc (-2 * r_star) (2 * r_star),
        HasDerivAt (fun u : ℝ => s k (replaceRe0 j₀ p u))
          (fderiv ℝ (s k) (replaceRe0 j₀ p t) (Cn.e j₀)) t := by
      intro k _ t ht
      have hsd : DifferentiableAt ℝ (s k) (replaceRe0 j₀ p t) :=
        ((hs_c2 k).differentiableOn (by norm_num)).differentiableAt
          (isOpen_unitPolydisc.mem_nhds (hslice_U t ht))
      exact hsd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_replaceRe0 j₀ p t)
    have hs_fence : ∀ k ≥ k₀, ∀ a b : ℝ,
        a ∈ Set.Icc (-2 * r_star) (2 * r_star) →
        b ∈ Set.Icc (-2 * r_star) (2 * r_star) →
        a ≤ b → b - a ≤ s k (replaceRe0 j₀ p b) - s k (replaceRe0 j₀ p a) := by
      intro k hk a b ha hb hab
      have h := Catlin.Standard.Calculus.MeanValue.mul_sub_le_sub_of_le_hasDerivAt_Icc
        (a := a) (b := b) (c := (1 : ℝ))
        (φ := fun u => s k (replaceRe0 j₀ p u))
        (φ' := fun u => fderiv ℝ (s k) (replaceRe0 j₀ p u) (Cn.e j₀))
        (fun t ht => hs_deriv_t k hk t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
        (fun t ht => hs_deriv k (le_trans (le_max_left _ _) hk) _
          (hslice_bar t ⟨ha.1.trans ht.1, ht.2.le.trans hb.2⟩))
        b ⟨hab, le_rfl⟩
      simpa using h
    have hex_k : ∀ k : ℕ, ∃ x : ℝ,
        k₀ ≤ k → x ∈ Set.Ioo (-2 * r_star) (2 * r_star) ∧ s k (replaceRe0 j₀ p x) = 0 := by
      intro k
      by_cases hk : k₀ ≤ k
      · have herr_lt : err k < η := by
          have hk' := hk_η k (le_trans (le_max_right _ _) hk)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (fullCTnormScalar_nonneg _ _ _)] at hk'
          exact hk'
        have hpos_k : 0 < s k (replaceRe0 j₀ p (2 * r_star)) := by
          have hmemK : replaceRe0 j₀ p (2 * r_star) ∈ K :=
            hQ_bar_K (hslice_bar _ ⟨by linarith [hr_mem.1], le_rfl⟩)
          have hsub := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 0 0 (by simp) hmemK
          simp only [wirt_zero, cplx_apply, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hsub
          have h1 : err k < S (replaceRe0 j₀ p (2 * r_star)) := lt_of_lt_of_le herr_lt (min_le_left _ _)
          linarith [(abs_le.mp hsub).1]
        have hneg_k : s k (replaceRe0 j₀ p (-2 * r_star)) < 0 := by
          have hmemK : replaceRe0 j₀ p (-2 * r_star) ∈ K :=
            hQ_bar_K (hslice_bar _ ⟨le_rfl, by linarith [hr_mem.1]⟩)
          have hsub := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 0 0 (by simp) hmemK
          simp only [wirt_zero, cplx_apply, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hsub
          have h1 : err k < -S (replaceRe0 j₀ p (-2 * r_star)) := lt_of_lt_of_le herr_lt (min_le_right _ _)
          linarith [(abs_le.mp hsub).2]
        have hcont_k : ContinuousOn (fun u => s k (replaceRe0 j₀ p u))
            (Set.Icc (-2 * r_star) (2 * r_star)) := fun t ht =>
          (hs_deriv_t k hk t ht).continuousAt.continuousWithinAt
        have hmono_k : StrictMonoOn (fun u => s k (replaceRe0 j₀ p u))
            (Set.Icc (-2 * r_star) (2 * r_star)) := by
          intro a ha b hb hab
          have hf := hs_fence k hk a b ha hb hab.le
          linarith
        obtain ⟨x, hx, _⟩ := Catlin.Cited.ivt_unique_Ioo (by linarith [hr_mem.1])
          hcont_k hmono_k hneg_k hpos_k
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h => False.elim (hk h)⟩
    choose x_seq hx_seq using hex_k
    have hx_tendsto : Tendsto x_seq atTop (nhds (p j₀).re) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hconv
      refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
      obtain ⟨hx_ioo, hsk_zero⟩ := hx_seq k hk
      have hx_icc : x_seq k ∈ Set.Icc (-2 * r_star) (2 * r_star) := Set.Ioo_subset_Icc_self hx_ioo
      have hxinf_icc : (p j₀).re ∈ Set.Icc (-2 * r_star) (2 * r_star) := Set.Ioo_subset_Icc_self hx_mem
      have habs_le : |x_seq k - (p j₀).re| ≤ |s k p| := by
        rw [abs_le]
        rcases le_total (p j₀).re (x_seq k) with hle | hle
        · have hf := hs_fence k hk (p j₀).re (x_seq k) hxinf_icc hx_icc hle
          rw [replaceRe0_self, hsk_zero, zero_sub] at hf
          have h1 : x_seq k - (p j₀).re ≤ |s k p| := hf.trans (neg_le_abs (s k p))
          have h2 : -|s k p| ≤ x_seq k - (p j₀).re := by linarith [abs_nonneg (s k p)]
          exact ⟨h2, h1⟩
        · have hf := hs_fence k hk (x_seq k) (p j₀).re hx_icc hxinf_icc hle
          rw [replaceRe0_self, hsk_zero, sub_zero] at hf
          have h1 : -|s k p| ≤ x_seq k - (p j₀).re := by linarith [le_abs_self (s k p)]
          have h2 : x_seq k - (p j₀).re ≤ |s k p| := by linarith [abs_nonneg (s k p)]
          exact ⟨h1, h2⟩
      have hpK : p ∈ K := hQ_bar_K (hQ_sub_bar hp)
      have hsub := norm_wirt_sub_le_fullCTnormScalar (hs_c2 k) hS_c2 0 0 (by simp) hpK
      simp only [wirt_zero, cplx_apply, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, hSp, sub_zero] at hsub
      simpa only [Real.norm_eq_abs] using habs_le.trans hsub
    exact ⟨k₀, x_seq, le_max_left _ _, hx_seq, hx_tendsto⟩
  rcases step2 with ⟨k₀, x_seq, hk₁_le, hx_seq, hx_tendsto⟩
  let p_seq : ℕ → Cn n := fun k => replaceRe0 j₀ p (x_seq k)
  have hp_seq_Q : ∀ k ≥ k₀, p_seq k ∈ Q_star := by
    intro k hk
    obtain ⟨hx_ioo, _⟩ := hx_seq k hk
    refine ⟨?_, ?_, ?_⟩
    · rw [replaceRe0_apply_self]
      simpa using abs_lt.mpr ⟨by linarith [hx_ioo.1], hx_ioo.2⟩
    · rw [replaceRe0_apply_self]
      exact hp.2.1
    · intro j hj
      have hjne : j ≠ j₀ := fun h => by
        have h0 : j.val = 0 := congrArg Fin.val h
        omega
      rw [replaceRe0_apply_ne hjne]
      exact hp.2.2 j hj
  have hp_seq_K : ∀ k ≥ k₀, p_seq k ∈ K := fun k hk => hQ_bar_K (hQ_sub_bar (hp_seq_Q k hk))
  have hp_seq_lim : Tendsto p_seq atTop (nhds p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ k, ‖p_seq k - p‖ = |x_seq k - (p j₀).re| := by
      intro k
      dsimp [p_seq]
      rw [replaceRe0_sub_eq, norm_smul, Real.norm_eq_abs]
      have he : ‖(Cn.e j₀ : Cn n)‖ = 1 := by simp [Cn.e]
      rw [he, mul_one]
    simp_rw [hnorm]
    simpa [Real.norm_eq_abs] using (tendsto_iff_norm_sub_tendsto_zero.mp hx_tendsto)
  have hdz_lim : ∀ j : Fin n,
      Tendsto (fun k => dz j (cplx (s k)) (p_seq k)) atTop (nhds (dz j (cplx S) p)) := by
    intro j
    have h := tendsto_wirt_along hs_c2 hS_c2 hconv (hQ_sub hp) hp_seq_lim hp_seq_K
      (unitMidx j) 0 (by simp)
    simpa [wirt_unitMidx_left] using h
  have step3 : ∃ V_seq : ℕ → Cn n,
      (∀ k ≥ k₀, dAt (cplx (s k)) (p_seq k) (V_seq k) = 0) ∧
      Tendsto V_seq atTop (nhds V) := by
    let V_seq : ℕ → Cn n := fun k => Cn.mk fun j =>
      if j = j₀ then
        -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx (s k)) (p_seq k) * V i) /
          dz j₀ (cplx (s k)) (p_seq k)
      else V j
    have hS_dz_ne : dz j₀ (cplx S) p ≠ 0 := by
      have hpU : p ∈ unitPolydisc n := hQ_sub hp
      have hSd : DifferentiableAt ℝ S p :=
        (hS_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_unitPolydisc.mem_nhds hpU)
      have hdx := hS_deriv p (hQ_sub_bar hp)
      rw [fderiv_e_eq_two_re_dz hSd j₀] at hdx
      intro hzero
      rw [hzero, Complex.zero_re] at hdx
      linarith
    have hsk_dz_ne : ∀ k ≥ k₀, dz j₀ (cplx (s k)) (p_seq k) ≠ 0 := by
      intro k hk
      have hpU : p_seq k ∈ unitPolydisc n := hQ_sub (hp_seq_Q k hk)
      have hsd : DifferentiableAt ℝ (s k) (p_seq k) :=
        ((hs_c2 k).differentiableOn (by norm_num)).differentiableAt
          (isOpen_unitPolydisc.mem_nhds hpU)
      have hdx := hs_deriv k (le_trans hk₁_le hk) (p_seq k) (hQ_sub_bar (hp_seq_Q k hk))
      rw [fderiv_e_eq_two_re_dz hsd j₀] at hdx
      intro hzero
      rw [hzero, Complex.zero_re] at hdx
      linarith
    have hV_tan : ∀ k ≥ k₀, dAt (cplx (s k)) (p_seq k) (V_seq k) = 0 := by
      intro k hk
      rw [dAt_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase j₀, dz j (cplx (s k)) (p_seq k) * V_seq k j) =
            ∑ j ∈ Finset.univ.erase j₀, dz j (cplx (s k)) (p_seq k) * V j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [V_seq, hjne]
      rw [hsum_eq]
      have hV0 : V_seq k j₀ =
          -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx (s k)) (p_seq k) * V i) /
            dz j₀ (cplx (s k)) (p_seq k) := by
        simp [V_seq]
      rw [hV0]
      have hne := hsk_dz_ne k hk
      field_simp [hne]
      ring
    have hVj0 : V j₀ =
        -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx S) p * V i) / dz j₀ (cplx S) p := by
      rw [dAt_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hSV
      have hmul : V j₀ * dz j₀ (cplx S) p =
          -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx S) p * V i) := by
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left hSV
      exact eq_div_of_mul_eq hS_dz_ne hmul
    have hV0_lim : Tendsto (fun k => V_seq k j₀) atTop (nhds (V j₀)) := by
      have hnum : Tendsto
          (fun k => -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx (s k)) (p_seq k) * V i))
          atTop (nhds (-(∑ i ∈ Finset.univ.erase j₀, dz i (cplx S) p * V i))) := by
        refine Tendsto.neg (tendsto_finsetSum _ fun i _ => ?_)
        exact (hdz_lim i).mul_const (V i)
      have hdiv := hnum.div (hdz_lim j₀) hS_dz_ne
      have hV_eq : (fun k => V_seq k j₀) =
          fun k => -(∑ i ∈ Finset.univ.erase j₀, dz i (cplx (s k)) (p_seq k) * V i) /
            dz j₀ (cplx (s k)) (p_seq k) :=
        funext fun k => by simp [V_seq]
      rw [hV_eq, hVj0]
      exact hdiv
    have hV_diff : ∀ k, V_seq k - V = (V_seq k j₀ - V j₀) • (Cn.e j₀ : Cn n) := by
      intro k
      apply Cn.ext
      intro j
      change V_seq k j - V j = (V_seq k j₀ - V j₀) * (Cn.e j₀ : Cn n) j
      by_cases hj : j = j₀
      · subst hj
        simp
      · simp [V_seq, hj]
    have hV_lim : Tendsto V_seq atTop (nhds V) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_V : ∀ k, ‖V_seq k - V‖ = ‖V_seq k j₀ - V j₀‖ := fun k => by
        rw [hV_diff k, norm_smul, show ‖(Cn.e j₀ : Cn n)‖ = 1 by simp [Cn.e], mul_one]
      simp_rw [hnorm_V]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hV0_lim
    exact ⟨V_seq, hV_tan, hV_lim⟩
  rcases step3 with ⟨V_seq, hV_tan, hV_tendsto⟩
  have step4 :
      Tendsto (fun k => (leviAt (cplx (s k)) (p_seq k) (V_seq k) (V_seq k)).re)
        atTop (nhds (leviAt (cplx S) p V V).re) ∧
      (∀ k ≥ k₀, 0 ≤ (leviAt (cplx (s k)) (p_seq k) (V_seq k) (V_seq k)).re) := by
    have hV_coord : ∀ j : Fin n, Tendsto (fun k => V_seq k j) atTop (nhds (V j)) := fun j =>
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).continuous.tendsto V).comp hV_tendsto
    have hlevi_c :
        Tendsto (fun k => leviAt (cplx (s k)) (p_seq k) (V_seq k) (V_seq k))
          atTop (nhds (leviAt (cplx S) p V V)) := by
      simp only [leviAt_def]
      refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
      have hdd : Tendsto (fun k => dz a (dzbar b (cplx (s k))) (p_seq k))
          atTop (nhds (dz a (dzbar b (cplx S)) p)) := by
        have h := tendsto_wirt_along hs_c2 hS_c2 hconv (hQ_sub hp) hp_seq_lim hp_seq_K
          (unitMidx a) (unitMidx b) (by simp)
        simpa [wirt_unitMidx_unitMidx] using h
      have hconj : Tendsto (fun k => conj (V_seq k b)) atTop (nhds (conj (V b))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp (hV_coord b)
      exact (hdd.mul (hV_coord a)).mul hconj
    have hlevi_re :
        Tendsto (fun k => (leviAt (cplx (s k)) (p_seq k) (V_seq k) (V_seq k)).re)
          atTop (nhds (leviAt (cplx S) p V V).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlevi_c
    have hnonneg : ∀ k ≥ k₀, 0 ≤ (leviAt (cplx (s k)) (p_seq k) (V_seq k) (V_seq k)).re := by
      intro k hk
      exact hs_psc k (p_seq k) (hQ_sub (hp_seq_Q k hk)) (hx_seq k hk).2 (V_seq k) (hV_tan k hk)
    exact ⟨hlevi_re, hnonneg⟩
  exact ge_of_tendsto step4.1 (Filter.eventually_atTop.mpr ⟨k₀, step4.2⟩)

end Catlin.C87.W7b
