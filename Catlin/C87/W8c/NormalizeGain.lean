import Catlin.C87.W5d.OneSidedC2
import Catlin.C87.W8a.Hq

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87.W8

/-- [c87:aux:W8-normalize] Normalizing the Theorem 9.2 weight gain constant to `1` by setting `δ₁ := min(δ_*, min(1, c_fin)^{1/ε_w})` and `ε := ε_w / 2` yields one-sided `C^2` strip weights satisfying `(i)`–`(iii)` of Theorem 2.2 on `(0, δ₁]`. -/
theorem normalizeGain {n : ℕ} (S : Catlin.C87.Setting n)
    {U : Set (Cn n)} (hU : IsOpen U)
    {q : ℕ} {δ_star c_fin eps_w : ℝ}
    (hδ_star : 0 < δ_star) (hc_fin : 0 < c_fin) (heps_w : 0 < eps_w)
    (lam : ℝ → Cn n → ℝ)
    (hlam : ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
      (∃ O : Set (Cn n), IsOpen O ∧ U ∩ closure S.Ω ⊆ O ∧ ContDiffOn ℝ ∞ (lam δ) O) ∧
      (∀ z ∈ U ∩ closure S.Ω, 0 ≤ lam δ z ∧ lam δ z ≤ 7 / 8) ∧
      (∀ z ∈ U ∩ closure S.Ω, HqGe (S.G z) q (lam δ) z 0) ∧
      (∀ z ∈ U ∩ closure S.Ω, -δ ≤ S.r z → S.r z ≤ 0 →
        HqGe (S.G z) q (lam δ) z (c_fin * δ ^ (-(2 * eps_w))))) :
    let δ₁ : ℝ := min δ_star ((min 1 c_fin) ^ (1 / eps_w))
    let ε : ℝ := eps_w / 2
    0 < δ₁ ∧ 0 < ε ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
        lam δ ∈ oneSidedC2 S.Ω U ∧
        (∀ z ∈ U ∩ closure S.Ω, |lam δ z| ≤ 1) ∧
        (∀ z ∈ U ∩ S.strip δ, ∀ (p : ℕ) (f : FormFiber n p q),
          δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.oneSidedHq (lam δ) z f) ∧
        (∀ z ∈ U ∩ closure S.Ω, ∀ (p : ℕ) (f : FormFiber n p q),
          0 ≤ S.oneSidedHq (lam δ) z f) := by
  intro δ₁ ε
  have hδ₁_pos : 0 < δ₁ :=
    lt_min hδ_star (Real.rpow_pos_of_pos (lt_min zero_lt_one hc_fin) (1 / eps_w))
  have hε_pos : 0 < ε := half_pos heps_w
  refine ⟨hδ₁_pos, hε_pos, fun δ hδ => ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ.2
  have hδ_star_mem : δ ∈ Set.Ioc (0 : ℝ) δ_star :=
    ⟨hδ_pos, hδ_le_δ₁.trans (min_le_left _ _)⟩
  obtain ⟨⟨O, hO_open, hsubO, hContDiff⟩, hbound, hHq0, hHqStrip⟩ := hlam δ hδ_star_mem
  have step1 :
      (∀ z ∈ U ∩ closure S.Ω, |lam δ z| ≤ 1) ∧
      (∀ z ∈ U ∩ closure S.Ω, ∀ (p : ℕ) (f : FormFiber n p q),
        0 ≤ Hq (S.G z) (lam δ) z f) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨h0, h78⟩ := hbound z hz
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro z hz p f
      simpa only [zero_mul] using hHq0 z hz p f
  have step2 :
      ∀ z ∈ U ∩ S.strip δ, ∀ (p : ℕ) (f : FormFiber n p q),
        (c_fin * δ ^ (-eps_w)) * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤
          Hq (S.G z) (lam δ) z f := by
    intro z hz p f
    have hz_cl : z ∈ U ∩ closure S.Ω := ⟨hz.1, subset_closure (S.strip_subset_Ω δ hz.2)⟩
    have hstrip : -δ < S.r z ∧ S.r z < 0 := (S.mem_strip_iff δ z).mp hz.2
    have hge := hHqStrip z hz_cl hstrip.1.le hstrip.2.le p f
    have hexp : c_fin * δ ^ (-(2 * eps_w)) = (c_fin * δ ^ (-eps_w)) * δ ^ (-(2 * ε)) := by
      have h2ε : 2 * ε = eps_w := by dsimp [ε]; ring
      rw [h2ε, mul_assoc, ← Real.rpow_add hδ_pos]
      congr 2
      ring
    rw [hexp] at hge
    exact hge
  have step3 : 1 ≤ c_fin * δ ^ (-eps_w) := by
    have hm_pos : 0 < min 1 c_fin := lt_min zero_lt_one hc_fin
    have hδ_le_pow : δ ≤ (min 1 c_fin) ^ (1 / eps_w) := hδ_le_δ₁.trans (min_le_right _ _)
    have hpow_le : δ ^ eps_w ≤ ((min 1 c_fin) ^ (1 / eps_w)) ^ eps_w :=
      Real.rpow_le_rpow hδ_pos.le hδ_le_pow heps_w.le
    have hpow_eq : ((min 1 c_fin) ^ (1 / eps_w)) ^ eps_w = min 1 c_fin := by
      rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel heps_w.ne', Real.rpow_one]
    have hδ_pow_le_c : δ ^ eps_w ≤ c_fin :=
      (hpow_le.trans_eq hpow_eq).trans (min_le_right 1 c_fin)
    calc
      (1 : ℝ) = δ ^ eps_w * δ ^ (-eps_w) := by
        rw [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ c_fin * δ ^ (-eps_w) :=
        mul_le_mul_of_nonneg_right hδ_pow_le_c (Real.rpow_pos_of_pos hδ_pos (-eps_w)).le
  have step4 :
      lam δ ∈ oneSidedC2 S.Ω U ∧
      (∀ z ∈ U ∩ closure S.Ω, ∀ (p : ℕ) (f : FormFiber n p q),
        S.oneSidedHq (lam δ) z f = Hq (S.G z) (lam δ) z f) := by
    have hC2 : ContDiffOn ℝ 2 (lam δ) O := hContDiff.of_le (by simp)
    refine ⟨mem_oneSidedC2_of_contDiffOn_nhd hU hO_open hsubO hC2, ?_⟩
    intro z hz p f
    exact oneSidedHq_eq_Hq_of_contDiffOn_nhd S hU hO_open hsubO hC2 hz f
  refine ⟨step4.1, step1.1, ?_, ?_⟩
  · intro z hz p f
    have hcl : z ∈ U ∩ closure S.Ω := ⟨hz.1, subset_closure (S.strip_subset_Ω δ hz.2)⟩
    rw [step4.2 z hcl p f]
    have hfn_nn : 0 ≤ S.fiberNormSq z f :=
      fiberMetricNormSq_nonneg (S.posDef_G z (S.closure_sub hcl.2)) f
    have hpow_nn : 0 ≤ δ ^ (-(2 * ε)) := (Real.rpow_pos_of_pos hδ_pos _).le
    have hmul : δ ^ (-(2 * ε)) ≤ (c_fin * δ ^ (-eps_w)) * δ ^ (-(2 * ε)) :=
      le_mul_of_one_le_left hpow_nn step3
    exact (mul_le_mul_of_nonneg_right hmul hfn_nn).trans (step2 z hz p f)
  · intro z hz p f
    rw [step4.2 z hz p f]
    exact step1.2 z hz p f

end Catlin.C87.W8
