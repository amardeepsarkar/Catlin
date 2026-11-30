import Catlin.Standard.Calculus.Taylor
import Catlin.Cited.Taylor

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private theorem realMonomial_smul {m : ℕ} (α : Fin m → ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    realMonomial α (t • x) = (t : ℂ) ^ midxAbs α * realMonomial α x := by
  simp only [realMonomial, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, midxAbs]

private theorem exists_eval_ne_zero_of_coeff_ne_zero {m : ℕ} (S : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ℂ) {α₀ : Fin m → ℕ} (hα₀ : α₀ ∈ S) (hc : c α₀ ≠ 0) :
    ∃ x₀ : EuclideanSpace ℝ (Fin m), (∑ α ∈ S, c α * realMonomial α x₀) ≠ 0 := by
  by_contra! hall
  let Q : MvPolynomial (Fin m) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have heval : ∀ x : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (fun i => (x i : ℂ)) Q = ∑ α ∈ S, c α * realMonomial α x := by
    intro x
    simp only [Q, map_sum, MvPolynomial.eval_monomial, realMonomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    rw [Finsupp.prod]
    change (∏ i ∈ (Finsupp.equivFunOnFinite.symm α).support, (x i : ℂ) ^ α i) =
      ∏ i : Fin m, (x i : ℂ) ^ α i
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.mem_support_iff, not_not] at hi
    have h0 : α i = 0 := hi
    rw [h0, pow_zero]
  have hQ_zero : Q = 0 := by
    let s : Fin m → Set ℂ := fun _ => Set.range Complex.ofReal
    have hs : ∀ i : Fin m, (s i).Infinite :=
      fun _ => Set.infinite_range_of_injective Complex.ofReal_injective
    refine MvPolynomial.funext_set s hs fun z hz => ?_
    rw [map_zero]
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => (z i).re)
    have hzx : (fun i : Fin m => (x i : ℂ)) = z := by
      funext i
      obtain ⟨r, hr⟩ := hz i (Set.mem_univ i)
      have hxi : x i = (z i).re := rfl
      rw [hxi, ← hr, Complex.ofReal_re]
    rw [← hzx, heval x, hall x]
  have hcoeff : Q.coeff (Finsupp.equivFunOnFinite.symm α₀) = 0 := by
    rw [hQ_zero]
    simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single α₀] at hcoeff
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    exact hc hcoeff
  · intro β _ hβ
    have hne : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α₀ :=
      fun h => hβ (Finsupp.equivFunOnFinite.symm.injective h)
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hnot
    exact absurd hα₀ hnot

/-- [c87:aux:W6-jet-vanish] If `u` is smooth near `0 ∈ ℝ^m` with `|u(x)| ≤ C |x|^k` near `0`, then all partial derivatives of `u` of order `< k` vanish at `0`. -/
theorem jetVanish {m k : ℕ} {u : EuclideanSpace ℝ (Fin m) → ℂ} {C : ℝ}
    (hu : SmoothNear u 0)
    (hbound : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ‖u x‖ ≤ C * ‖x‖ ^ k) :
    ∀ α : Fin m → ℕ, midxAbs α < k → realPartDeriv α u 0 = 0 := by
  by_contra! hnot
  -- Step 1: Least order j < k of a nonvanishing derivative; the homogeneous Taylor polynomial
  -- P_j is nonzero at some unit vector x₁.
  have step1 : ∃ (j : ℕ) (x₁ : EuclideanSpace ℝ (Fin m)),
      j < k ∧
      (∀ α : Fin m → ℕ, midxAbs α < j → realPartDeriv α u 0 = 0) ∧
      ‖x₁‖ = 1 ∧
      (∑ α ∈ midxEq (Fin m) j,
        (realPartDeriv α u 0 / (midxFact α : ℂ)) * realMonomial α x₁) ≠ 0 := by
    classical
    obtain ⟨α₀, hα₀_lt, hα₀_ne⟩ := hnot
    have hex : ∃ j : ℕ, ∃ α : Fin m → ℕ, midxAbs α = j ∧ realPartDeriv α u 0 ≠ 0 :=
      ⟨midxAbs α₀, α₀, rfl, hα₀_ne⟩
    set j := Nat.find hex
    obtain ⟨α_j, hα_j_eq, hα_j_ne⟩ := Nat.find_spec hex
    have hj_lt : j < k := lt_of_le_of_lt (Nat.find_min' hex ⟨α₀, rfl, hα₀_ne⟩) hα₀_lt
    have hj_min : ∀ α : Fin m → ℕ, midxAbs α < j → realPartDeriv α u 0 = 0 := by
      intro α hα
      by_contra hne
      exact Nat.find_min hex hα ⟨α, rfl, hne⟩
    have hk_ne : k ≠ 0 := by omega
    have hu0 : u 0 = 0 := by
      have h0 := hbound.self_of_nhds
      rw [norm_zero, zero_pow hk_ne, mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    have hj_ne_zero : j ≠ 0 := by
      intro hj0
      have hmidx0 : midxAbs α_j = 0 := hα_j_eq.trans hj0
      have hα_zero : α_j = 0 := by
        ext i
        rw [Pi.zero_apply]
        have hle : α_j i ≤ midxAbs α_j :=
          Finset.single_le_sum (fun l _ => Nat.zero_le (α_j l)) (Finset.mem_univ i)
        omega
      rw [hα_zero, realPartDeriv_zero] at hα_j_ne
      exact hα_j_ne hu0
    let c : (Fin m → ℕ) → ℂ := fun α => realPartDeriv α u 0 / (midxFact α : ℂ)
    let P_j : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun x => ∑ α ∈ midxEq (Fin m) j, c α * realMonomial α x
    have hc_ne : c α_j ≠ 0 :=
      div_ne_zero hα_j_ne (by exact_mod_cast (midxFact_pos α_j).ne')
    obtain ⟨x₀, hx₀_ne_val⟩ :=
      exists_eval_ne_zero_of_coeff_ne_zero (midxEq (Fin m) j) c (mem_midxEq.mpr hα_j_eq) hc_ne
    have hPj_smul : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin m)),
        P_j (t • x) = (t : ℂ) ^ j * P_j x := by
      intro t x
      simp only [P_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [mem_midxEq] at hα
      rw [realMonomial_smul, hα]
      ring
    have hPj_zero : P_j 0 = 0 := by
      rw [← zero_smul ℝ x₀, hPj_smul, Complex.ofReal_zero, zero_pow hj_ne_zero, zero_mul]
    have hx₀_ne : x₀ ≠ 0 := fun h0 => hx₀_ne_val (h0 ▸ hPj_zero)
    have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    let x₁ : EuclideanSpace ℝ (Fin m) := ‖x₀‖⁻¹ • x₀
    have hx₁_norm : ‖x₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_norm_pos.le),
        inv_mul_cancel₀ hx₀_norm_pos.ne']
    have hPj_x₁ : P_j x₁ ≠ 0 := by
      rw [hPj_smul]
      refine mul_ne_zero (pow_ne_zero j ?_) hx₀_ne_val
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hx₀_norm_pos.ne')
    exact ⟨j, x₁, hj_lt, hj_min, hx₁_norm, hPj_x₁⟩
  obtain ⟨j, x₁, hj_lt, hj_min, hx₁_norm, hPj_ne⟩ := step1
  let P_j : EuclideanSpace ℝ (Fin m) → ℂ := fun x =>
    ∑ α ∈ midxEq (Fin m) j, (realPartDeriv α u 0 / (midxFact α : ℂ)) * realMonomial α x
  -- Step 2: By Taylor's theorem and j < k, for small ρ > 0 we have
  -- ‖u (ρ • x₁)‖ ≥ ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) > C * ρ ^ k, contradicting hbound.
  have step2 : ∃ C' : ℝ, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) ≤ ‖u (ρ • x₁)‖ ∧
      C * ρ ^ k < ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) := by
    obtain ⟨U, hU_open, h0U, hu_smooth⟩ := hu
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    set r := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r
    have hKΩ : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_sub
    have hK_conv : Convex ℝ K := convex_closedBall 0 r
    have hK_comp : IsCompact K := isCompact_closedBall 0 r
    have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ K := Metric.mem_closedBall_self hr_pos.le
    have hf_cont : ∀ α : Fin m → ℕ, midxAbs α ≤ j + 1 →
        ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × Unit => realPartDeriv α u q.1)
          (U ×ˢ Set.univ) := by
      intro α _
      have hcd0 : ContDiffOn ℝ (0 : ℕ) (realPartDeriv α u) U :=
        realPartDeriv_contDiffOn (r := 0) (hu_smooth.of_le (by simp)) hU_open
      exact (contDiffOn_zero.mp hcd0).comp continuousOn_fst (fun q hq => hq.1)
    set C' : ℝ := (m : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) *
      sSup ((fun q : EuclideanSpace ℝ (Fin m) × Unit =>
        maxRealPartDerivNorm (j + 1) u q.1) '' (K ×ˢ Set.univ))
    refine ⟨C', ?_⟩
    let g : ℝ → ℝ := fun ρ => C' * ρ + C * ρ ^ (k - j)
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : k - j ≠ 0)]
    have hPj_pos : 0 < ‖P_j x₁‖ := norm_pos_iff.mpr hPj_ne
    have hlt_nhds : ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ), g ρ < ‖P_j x₁‖ :=
      (isOpen_lt hg_cont continuous_const).mem_nhds (by show g 0 < ‖P_j x₁‖; rw [hg0]; exact hPj_pos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr_pos),
      nhdsWithin_le_nhds hlt_nhds] with ρ hρ_pos hρ_lt_r hg_lt
    have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
    have hnorm_smul : ‖ρ • x₁‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ_nn, hx₁_norm, mul_one]
    have hmemK : ρ • x₁ ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_smul]
      exact le_of_lt hρ_lt_r
    have htaylor := Catlin.Cited.taylor_a (k := j + 1) (Nat.le_add_left 1 j)
      hU_open hKΩ hK_conv hK_comp (P := Unit) (f := fun q => u q.1)
      (fun _ => hu_smooth.of_le (by simp)) hf_cont h0K hmemK ()
    rw [sub_zero, hnorm_smul] at htaylor
    have hsum_eq : (∑ α ∈ midxLt (Fin m) (j + 1),
        (realPartDeriv α u 0 / (midxFact α : ℂ)) * realMonomial α (ρ • x₁)) = P_j (ρ • x₁) := by
      symm
      refine Finset.sum_subset (fun α hα => ?_) (fun α hα hnot_eq => ?_)
      · rw [mem_midxEq] at hα
        rw [mem_midxLt]
        omega
      · rw [mem_midxLt] at hα
        rw [mem_midxEq] at hnot_eq
        have hlt : midxAbs α < j := by omega
        simp [hj_min α hlt]
    rw [hsum_eq] at htaylor
    have hPj_scale : P_j (ρ • x₁) = (ρ : ℂ) ^ j * P_j x₁ := by
      simp only [P_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [mem_midxEq] at hα
      rw [realMonomial_smul, hα]
      ring
    have hnorm_Pj : ‖P_j (ρ • x₁)‖ = ρ ^ j * ‖P_j x₁‖ := by
      rw [hPj_scale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_nn]
    have htri : ‖P_j (ρ • x₁)‖ ≤ ‖u (ρ • x₁)‖ + ‖u (ρ • x₁) - P_j (ρ • x₁)‖ := by
      have h := norm_sub_le (u (ρ • x₁)) (u (ρ • x₁) - P_j (ρ • x₁))
      rwa [sub_sub_cancel] at h
    have hpart1 : ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) ≤ ‖u (ρ • x₁)‖ := by
      linarith [htaylor, htri, hnorm_Pj]
    have hρj_pos : 0 < ρ ^ j := pow_pos hρ_pos j
    have hsub_gt : C * ρ ^ (k - j) < ‖P_j x₁‖ - C' * ρ := by
      dsimp only [g] at hg_lt
      linarith
    have hmul := mul_lt_mul_of_pos_left hsub_gt hρj_pos
    have hlhs : ρ ^ j * (C * ρ ^ (k - j)) = C * ρ ^ k := by
      have hk_eq : j + (k - j) = k := by omega
      calc ρ ^ j * (C * ρ ^ (k - j))
          = C * (ρ ^ j * ρ ^ (k - j)) := by ring
        _ = C * ρ ^ (j + (k - j)) := by rw [← pow_add]
        _ = C * ρ ^ k := by rw [hk_eq]
    have hrhs : ρ ^ j * (‖P_j x₁‖ - C' * ρ) = ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) := by
      rw [pow_succ]
      ring
    have hpart2 : C * ρ ^ k < ρ ^ j * ‖P_j x₁‖ - C' * ρ ^ (j + 1) := by
      linarith [hmul, hlhs, hrhs]
    exact ⟨hpart1, hpart2⟩
  obtain ⟨C', hstep2⟩ := step2
  have htend : Filter.Tendsto (fun ρ : ℝ => ρ • x₁) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
    have hcont : Continuous (fun ρ : ℝ => ρ • x₁) := by fun_prop
    exact (hcont.tendsto' (0 : ℝ) 0 (zero_smul ℝ x₁)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hstep2, htend.eventually hbound, self_mem_nhdsWithin] with ρ h12 hub hρ_pos
    have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
    have hnorm_smul : ‖ρ • x₁‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ_nn, hx₁_norm, mul_one]
    rw [hnorm_smul] at hub
    linarith [h12.1, h12.2, hub]
  exact (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl) hev).choose_spec

end Catlin.C87.W6
