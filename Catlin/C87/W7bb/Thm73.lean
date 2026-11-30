import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7ba.Prop72
import Catlin.C87.W7ba.InClass
import Catlin.C87.W7bb.Gamma
import Catlin.C87.W7bb.CaseLTwo
import Catlin.C87.W7bb.CaseLGtTwo
import Catlin.C87.W7bb.Thm73E
import Catlin.C87.W7bb.Thm73Transport
import Catlin.C87.W7bb.Thm73Scales
import Catlin.C87.W7bb.Thm73Q5
import Catlin.C87.W7bb.TailDisc
import Catlin.C87.W7a3.DetLipschitz
import Catlin.C87.W7a3.ListAmplitude
import Catlin.C87.W7ba.DeltaMonotone
import Catlin.C87.W7ba.Naturality
import Catlin.C87.W7ba.Denominator
import Catlin.C87.W7bb.NearIdComp
import Catlin.Cited.FaaDiBruno
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.Calculus.Taylor

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### Private uniform constant helpers for Theorem 7.3 (`c87:thm:7.3`) -/

private noncomputable def thm73K' (n T : ℕ) (K : W7b.ConstPackage) : ℕ → ℝ :=
  (W7b.inClass n T K).choose

private theorem thm73K'_seq (n T : ℕ) (K : W7b.ConstPackage) :
    W7b.IsPackageSeq (thm73K' n T K) :=
  (W7b.inClass n T K).choose_spec.1

private noncomputable def thm73_p72_δ (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (prop72 n T K).choose

private noncomputable def thm73_p72_c (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (prop72 n T K).choose_spec.choose

private noncomputable def thm73_p72_ρ₀ (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (prop72 n T K).choose_spec.choose_spec.choose

private noncomputable def thm73_p72_Uθ (n T : ℕ) (K : W7b.ConstPackage) : Set (Cn n) :=
  (prop72 n T K).choose_spec.choose_spec.choose_spec.choose

private noncomputable def thm73_p72_K'' (n T : ℕ) (K : W7b.ConstPackage) : ℕ → ℝ :=
  (prop72 n T K).choose_spec.choose_spec.choose_spec.choose_spec.choose

private theorem thm73_p72_spec (n T : ℕ) (K : W7b.ConstPackage) :
    0 < thm73_p72_δ n T K ∧
    0 < thm73_p72_c n T K ∧
    thm73_p72_ρ₀ n T K ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
    IsOpen (thm73_p72_Uθ n T K) ∧
    thm73_p72_Uθ n T K ⊆ unitPolydisc n ∧
    closedPolydiscR n (thm73_p72_ρ₀ n T K) ⊆ thm73_p72_Uθ n T K ∧
    (∀ m : ℕ, 0 < thm73_p72_K'' n T K m) := by
  have hs := (prop72 n T K).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩

private noncomputable def thm73_c72 (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  min (thm73_p72_c n T K) 1

private theorem thm73_c72_pos (n T : ℕ) (K : W7b.ConstPackage) :
    0 < thm73_c72 n T K :=
  lt_min (thm73_p72_spec n T K).2.1 zero_lt_one

private theorem thm73_c72_le_one (n T : ℕ) (K : W7b.ConstPackage) :
    thm73_c72 n T K ≤ 1 :=
  min_le_right _ _

private noncomputable def thm73_ε₁ (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (W7b.caseLTwo n T (thm73K' n T K)).choose

private noncomputable def thm73_c_l2 (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (W7b.caseLTwo n T (thm73K' n T K)).choose_spec.choose (thm73_c72 n T K)

private noncomputable def thm73_C_d (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (W7b.caseLGtTwo n T (thm73K' n T K)).choose

private noncomputable def thm73_ε₂ (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  (W7b.caseLGtTwo n T (thm73K' n T K)).choose_spec.choose (thm73_c72 n T K)

private theorem thm73_l2_lgt2_spec (n T : ℕ) (K : W7b.ConstPackage) :
    thm73_ε₁ n T K ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
    0 < thm73_c_l2 n T K ∧
    0 < thm73_C_d n T K ∧
    thm73_ε₂ n T K ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have h1 := (W7b.caseLTwo n T (thm73K' n T K)).choose_spec.choose_spec
  have h2 := (W7b.caseLGtTwo n T (thm73K' n T K)).choose_spec.choose_spec
  exact ⟨h1.1, h1.2.1 (thm73_c72_pos n T K), h2.1, h2.2.1 (thm73_c72_pos n T K)⟩


private lemma thm73_fullCTnormScalar_singleton_zero_le {n : ℕ} (N : ℕ) {g : Cn n → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N → ‖wirt α β g 0‖ ≤ M) :
    W7b.fullCTnormScalar N {(0 : Cn n)} g ≤ M := by
  unfold W7b.fullCTnormScalar
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [Catlin.Standard.Calculus.mem_biMidxLe] at hp
  apply Real.toNNReal_le_iff_le_coe.mpr
  simpa using hM p.1 p.2 hp

private lemma thm73_midxAbs_ne_zero_pos {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    1 ≤ midxAbs α := by
  by_contra hlt
  have h0 : midxAbs α = 0 := by omega
  apply hα
  funext j
  have hj : α j ≤ midxAbs α :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change α j = 0
  omega

private lemma thm73_midxAbs_add_eq {n : ℕ} (α β : Fin n → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private lemma thm73_wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (0 : Cn n → ℂ) z = 0 := by
  have heq : (0 : Cn n → ℂ) = fun y => (0 : ℂ) * (fun _ : Cn n => (1 : ℂ)) y := by
    funext y; simp
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) z
  rw [← heq] at h
  simpa using h

private lemma thm73_wirt_eq_zero_of_dz_zero {n : ℕ} {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    {s : Fin n} (hdz : ∀ y : Cn n, dz s g y = 0) {μ : Fin n → ℕ} (hμs : μ s ≠ 0) (z : Cn n) :
    wirt μ 0 g z = 0 := by
  let μ' : Fin n → ℕ := μ - Pi.single s 1
  have hμ_eq : μ = μ' + Pi.single s 1 := by
    funext i
    simp only [μ', Pi.add_apply, Pi.sub_apply]
    by_cases his : i = s
    · subst his; simp only [Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne his]
  have hdz0 : dz s g = (0 : Cn n → ℂ) := funext hdz
  rw [hμ_eq, ← wirt_dz_on s μ' 0 hg.contDiffOn isOpen_univ (by simp) (Set.mem_univ z),
    hdz0, thm73_wirt_zero_fn]

private lemma thm73_dz_zero_of_indep {n : ℕ} {g : Cn n → ℂ} (hg : Differentiable ℝ g) (s : Fin n)
    (hindep : ∀ z w : Cn n, (∀ i : Fin n, i ≠ s → z i = w i) → g z = g w) (y : Cn n) :
    dz s g y = 0 := by
  have hdir : ∀ v : Cn n, (∀ i : Fin n, i ≠ s → v i = 0) → fderiv ℝ g y v = 0 := by
    intro v hv
    have hconst : (fun t : ℝ => g (y + t • v)) = fun _ => g y := by
      funext t
      apply hindep
      intro i his
      simp [hv i his]
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      have h0 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      simpa only [Pi.add_def, zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) y).add h0
    have hgf : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
      simpa using (hg y).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => g (y + t • v)) ((fderiv ℝ g y) v) 0 :=
      hgf.comp_hasDerivAt 0 hline
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (g y))
  have h1 : fderiv ℝ g y (Cn.e s) = 0 := hdir (Cn.e s) fun i his => by simp [Cn.e, his.symm]
  have h2 : fderiv ℝ g y (Complex.I • Cn.e s) = 0 :=
    hdir (Complex.I • Cn.e s) fun i his => by simp [Cn.e, his.symm]
  change (1 / 2 : ℂ) * ((fderiv ℝ g y) (Cn.e s) - Complex.I * (fderiv ℝ g y) (Complex.I • Cn.e s)) = 0
  rw [h1, h2]
  simp

private lemma thm73_wirt_tail_zero_of_indep {n : ℕ} {k : Fin n} {g : Cn n → ℂ}
    (hg_hol : W7b.IsHolPolyFn g)
    (hstrict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w)
    {μ : Fin n → ℕ} (hμ : ∃ s : Fin n, s ≤ k ∧ μ s ≠ 0) (z : Cn n) :
    wirt μ 0 g z = 0 := by
  obtain ⟨s, hsk, hμs⟩ := hμ
  refine thm73_wirt_eq_zero_of_dz_zero hg_hol.contDiff (fun y => ?_) hμs z
  refine thm73_dz_zero_of_indep (hg_hol.differentiable.restrictScalars ℝ) s (fun z' w' hzw => hstrict z' w' fun i hi => ?_) y
  exact hzw i (ne_of_gt (lt_of_le_of_lt hsk hi))

private lemma thm73_holPoly_eq_wirtTaylorPoly {n T : ℕ} {g : Cn n → ℂ}
    (hg : W7b.IsHolPolyFn g) (hdeg : ∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 g = 0) :
    g = Catlin.Poly.toFn (Catlin.Standard.Calculus.wirtTaylorPoly T g 0) := by
  rcases hg with ⟨P, hP_hol, rfl⟩
  have hP_diff : DifferentiableOn ℂ (Catlin.Poly.toFn P) Set.univ :=
    hP_hol.differentiable_toFn.differentiableOn
  have hQ_hol := Catlin.isHolomorphic_wirtTaylorPoly isOpen_univ hP_diff T (Set.mem_univ 0)
  suffices hEq : P = Catlin.Standard.Calculus.wirtTaylorPoly T (Catlin.Poly.toFn P) 0 from
    congrArg Catlin.Poly.toFn hEq
  apply Catlin.Poly.ext_coeff
  intro α β
  by_cases hβ : β = 0
  · subst hβ
    rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly]
    have hfac : ((midxFact α : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) ≠ 0 := by
      have hp : 0 < midxFact α := midxFact_pos α
      simp [hp.ne']
    split_ifs with hle
    · rw [Catlin.Poly.wirt_toFn_zero]
      have hf1 : (midxFact α : ℂ) ≠ 0 := by
        have hp : 0 < midxFact α := midxFact_pos α
        exact Nat.cast_ne_zero.mpr hp.ne'
      simp [midxFact_zero, mul_div_cancel_right₀ _ hf1]
    · simp only [midxAbs_zero, add_zero] at hle
      have hw0 : wirt α 0 (Catlin.Poly.toFn P) 0 = 0 := congrFun (hdeg α (by omega)) 0
      rw [Catlin.Poly.wirt_toFn_zero] at hw0
      rcases mul_eq_zero.mp hw0 with hz | hz
      · exact hz
      · exact absurd hz hfac
  · have h1 : Catlin.Poly.zcoeff P α β = 0 := by
      by_contra hne; exact hβ (hP_hol α β hne)
    have h2 : Catlin.Poly.zcoeff (Catlin.Standard.Calculus.wirtTaylorPoly T (Catlin.Poly.toFn P) 0) α β = 0 := by
      by_contra hne; exact hβ (hQ_hol α β hne)
    rw [h1, h2]

private noncomputable def thm73_polyConst (n T : ℕ) (R : ℝ) : ℝ :=
  (T.factorial : ℝ) ^ n * ((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T

private lemma thm73_polyConst_nonneg (n T : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ thm73_polyConst n T R := by
  unfold thm73_polyConst
  positivity

private lemma thm73_holPoly_bound_closedPolydiscR {n T : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {g : Cn n → ℂ} (hg : W7b.IsHolPolyFn g)
    (hdeg : ∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 g = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ ν : Fin n → ℕ, midxAbs ν ≤ T → ‖wirt ν 0 g 0‖ ≤ B)
    {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T) {z : Cn n} (hz : z ∈ closedPolydiscR n R) :
    ‖wirt ν 0 g z‖ ≤ thm73_polyConst n T R * B := by
  have hg_eq := thm73_holPoly_eq_wirtTaylorPoly hg hdeg
  have hsup_bd : ∀ w ∈ closedPolydiscR n (R + 1),
      ‖g w‖ ≤ ((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B := by
    intro w hw
    have hw_eq : g w = ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n T,
        (wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          Catlin.Standard.Calculus.wirtMonomial p.1 p.2 w := by
      conv_lhs => rw [hg_eq]
      exact Catlin.Standard.Calculus.toFn_wirtTaylorPoly T g 0 w
    rw [hw_eq]
    have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
    have hterm : ∀ p ∈ Catlin.Standard.Calculus.biMidxLe n T,
        ‖(wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          Catlin.Standard.Calculus.wirtMonomial p.1 p.2 w‖ ≤ (R + 1) ^ T * B := by
      intro p hp
      rw [Catlin.Standard.Calculus.mem_biMidxLe] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2] at hp ⊢
        have hp1 : midxAbs p.1 ≤ T := by simpa using hp
        rw [norm_mul, norm_div]
        have hfac_ge : (1 : ℝ) ≤ ‖(midxFact p.1 : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)‖ := by
          simp only [midxFact_zero, Nat.cast_one, mul_one, Complex.norm_natCast]
          exact_mod_cast midxFact_pos p.1
        have hw_le : ‖wirt p.1 0 g 0‖ / ‖(midxFact p.1 : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)‖ ≤ B := by
          exact div_le_of_le_mul₀ (by positivity) hB0
            ((hB p.1 hp1).trans (le_mul_of_one_le_right hB0 hfac_ge))
        have hmon_le : ‖Catlin.Standard.Calculus.wirtMonomial p.1 0 w‖ ≤ (R + 1) ^ T := by
          rw [Catlin.Standard.Calculus.norm_wirtMonomial_eq]
          have hpow1 : (∏ j : Fin n, ‖w j‖ ^ (p.1 j + (0 : Fin n → ℕ) j)) ≤
              ∏ j : Fin n, (R + 1) ^ p.1 j := by
            simp_rw [Pi.zero_apply, add_zero]
            gcongr with j
            exact hw j
          have hpow2 : (∏ j : Fin n, (R + 1) ^ p.1 j) = (R + 1) ^ midxAbs p.1 := by
            simp only [midxAbs]
            rw [Finset.prod_pow_eq_pow_sum]
          calc (∏ j : Fin n, ‖w j‖ ^ (p.1 j + (0 : Fin n → ℕ) j))
              ≤ (R + 1) ^ midxAbs p.1 := hpow1.trans_eq hpow2
            _ ≤ (R + 1) ^ T := pow_le_pow_right₀ hR1 hp1
        calc (‖wirt p.1 0 g 0‖ / ‖(midxFact p.1 : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)‖) *
              ‖Catlin.Standard.Calculus.wirtMonomial p.1 0 w‖
            ≤ B * (R + 1) ^ T :=
              mul_le_mul hw_le hmon_le (norm_nonneg _) hB0
          _ = (R + 1) ^ T * B := by ring
      · have hw0 : wirt p.1 p.2 g 0 = 0 :=
          Catlin.wirt_eq_zero_of_dzbar_ne_zero isOpen_univ hg.differentiable.differentiableOn
            hp2 (Set.mem_univ 0)
        simp [hw0]
        positivity
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n T,
          ‖(wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            Catlin.Standard.Calculus.wirtMonomial p.1 p.2 w‖
        ≤ ∑ _p ∈ Catlin.Standard.Calculus.biMidxLe n T, (R + 1) ^ T * B :=
          Finset.sum_le_sum hterm
      _ = ((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B := by
          simp [mul_assoc]
  have hcauchy := Catlin.norm_wirt_le_of_openPolydisc (x := z) (ρ := fun _ : Fin n => (1 : ℝ))
    (fun _ => zero_lt_one) hg.differentiable.differentiableOn
    (A := ((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B)
    (fun y hy => hsup_bd y fun j => by
      have hyj : ‖y j - z j‖ < 1 := hy j
      have hzj : ‖z j‖ ≤ R := hz j
      calc ‖y j‖ = ‖(y j - z j) + z j‖ := by ring_nf
        _ ≤ ‖y j - z j‖ + ‖z j‖ := norm_add_le _ _
        _ ≤ 1 + R := by linarith
        _ = R + 1 := by ring)
    ν
  have hprod_one : (∏ k : Fin n, (1 : ℝ) ^ (ν k)) = 1 := by simp only [one_pow, Finset.prod_const_one]
  rw [hprod_one, div_one] at hcauchy
  have hfact_le : (midxFact ν : ℝ) ≤ (T.factorial : ℝ) ^ n := by
    have hnat : midxFact ν ≤ T.factorial ^ n := by
      unfold midxFact
      calc ∏ j : Fin n, (ν j).factorial
          ≤ ∏ _j : Fin n, T.factorial := by
            gcongr with j
            exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j)).trans hν
        _ = T.factorial ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hcoeff_nn : 0 ≤ ((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) T)) hB0
  calc ‖wirt ν 0 g z‖
      ≤ (midxFact ν : ℝ) * (((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B) :=
        hcauchy
    _ ≤ (T.factorial : ℝ) ^ n * (((Catlin.Standard.Calculus.biMidxLe n T).card : ℝ) * (R + 1) ^ T * B) :=
        mul_le_mul_of_nonneg_right hfact_le hcoeff_nn
    _ = thm73_polyConst n T R * B := by unfold thm73_polyConst; ring

private lemma thm73_block_midxAbs_lt_of_ge_two {n : ℕ}
    {L : _root_.List ((Fin n → ℕ) × Fin n)} (hlen : 2 ≤ L.length)
    (hnz : ∀ x ∈ L, x.1 ≠ 0) {b : (Fin n → ℕ) × Fin n} (hb : b ∈ L) :
    midxAbs b.1 < midxAbs (L.map Prod.fst).sum := by
  have hsum_abs : ∀ M : _root_.List ((Fin n → ℕ) × Fin n),
      midxAbs (M.map Prod.fst).sum = (M.map fun x => midxAbs x.1).sum := by
    intro M
    induction M with
    | nil => simp
    | cons a tail ih =>
      simp only [_root_.List.map_cons, _root_.List.sum_cons, thm73_midxAbs_add_eq, ih]
  rw [hsum_abs]
  obtain ⟨l₁, l₂, rfl⟩ := _root_.List.mem_iff_append.mp hb
  have hlen' : 2 ≤ l₁.length + (l₂.length + 1) := by simpa using hlen
  have h12 : l₁ ≠ [] ∨ l₂ ≠ [] := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp at hlen'
  have hall_pos : ∀ M : _root_.List ((Fin n → ℕ) × Fin n),
      0 ≤ (M.map fun x => midxAbs x.1).sum := fun _ => Nat.zero_le _
  have hmem_pos : ∀ {M : _root_.List ((Fin n → ℕ) × Fin n)},
      M ≠ [] → (∀ x ∈ M, x.1 ≠ 0) → 1 ≤ (M.map fun x => midxAbs x.1).sum := by
    intro M hMne hMnz
    obtain ⟨c, tl, rfl⟩ := _root_.List.exists_cons_of_ne_nil hMne
    have hc : 1 ≤ midxAbs c.1 := thm73_midxAbs_ne_zero_pos (hMnz c _root_.List.mem_cons_self)
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    omega
  simp only [_root_.List.map_append, _root_.List.sum_append, _root_.List.map_cons, _root_.List.sum_cons]
  rcases h12 with h1ne | h2ne
  · have h1p := hmem_pos h1ne fun x hx => hnz x (by simp [hx])
    omega
  · have h2p := hmem_pos h2ne fun x hx => hnz x (by simp [hx])
    omega


private lemma thm73_fst_le_list_sum {n : ℕ} :
    ∀ (L : _root_.List ((Fin n → ℕ) × Fin n)) {b : (Fin n → ℕ) × Fin n},
      b ∈ L → b.1 ≤ (L.map Prod.fst).sum
  | [], _, hb => by simp at hb
  | _ :: tail, b, hb => by
    simp only [_root_.List.mem_cons, _root_.List.map_cons, _root_.List.sum_cons] at hb ⊢
    rcases hb with rfl | htail
    · intro j; exact Nat.le_add_right _ _
    · intro j; exact (thm73_fst_le_list_sum tail htail j).trans (Nat.le_add_left _ _)

private lemma thm73_normalLevi_unique {n T : ℕ} (hT : 2 ≤ T) (k : Fin n)
    {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hc_pos : 0 < (dz k (dzbar k (cplx f)) 0).re)
    {g₁ g₂ : Cn n → ℂ}
    (hg₁_poly : W7b.IsHolPolyFn g₁) (hg₁_0 : g₁ 0 = 0)
    (hg₁_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g₁ z = g₁ w)
    (hg₁_deg : ∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g₁ = 0)
    (hg₁_LJ : W7b.SatisfiesLJ T k (f ∘ W7b.coordShear k ((Real.sqrt (dz k (dzbar k (cplx f)) 0).re)⁻¹ : ℂ) g₁))
    (hg₂_poly : W7b.IsHolPolyFn g₂) (hg₂_0 : g₂ 0 = 0)
    (hg₂_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g₂ z = g₂ w)
    (hg₂_deg : ∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g₂ = 0)
    (hg₂_LJ : W7b.SatisfiesLJ T k (f ∘ W7b.coordShear k ((Real.sqrt (dz k (dzbar k (cplx f)) 0).re)⁻¹ : ℂ) g₂)) :
    g₁ = g₂ := by
  let c : ℝ := (dz k (dzbar k (cplx f)) 0).re
  let a : ℂ := ((Real.sqrt c)⁻¹ : ℂ)
  let χ₁ : Cn n → Cn n := W7b.coordShear k a g₁
  let χ₂ : Cn n → Cn n := W7b.coordShear k a g₂
  have ha_ne : a ≠ 0 := by
    dsimp [a, c]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne')
  have hconj : starRingEnd ℂ (dz k (dzbar k (cplx f)) 0) = dz k (dzbar k (cplx f)) 0 := by
    have h1 : dz k (dzbar k (cplx f)) 0 = wirt (unitMidx k) (unitMidx k) (cplx f) 0 := by
      rw [← wirt_unitMidx_left, ← wirt_single_bar_eq]
    rw [h1]
    exact Catlin.Cited.leibnizWirtinger_conj_cplx_on hU hf (unitMidx k) (unitMidx k) (by simp) h0U
  have hc_eq : dz k (dzbar k (cplx f)) 0 = (c : ℂ) := by
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      have him0 : (dz k (dzbar k (cplx f)) 0).im = 0 := by linarith
      simpa [c] using him0
  have hχ₁_adm : W7b.AdmissibleMap k χ₁ :=
    (W7b.AdmissibleMap.coordShear k ha_ne hg₁_poly hg₁_0 hg₁_strict).1
  have hχ₂_adm : W7b.AdmissibleMap k χ₂ :=
    (W7b.AdmissibleMap.coordShear k ha_ne hg₂_poly hg₂_0 hg₂_strict).1
  let V : Set (Cn n) := χ₁ ⁻¹' U ∩ χ₂ ⁻¹' U
  have hV_open : IsOpen V :=
    (hU.preimage hχ₁_adm.differentiable.continuous).inter
      (hU.preimage hχ₂_adm.differentiable.continuous)
  have h0V : (0 : Cn n) ∈ V := ⟨by simpa [hχ₁_adm.map_zero], by simpa [hχ₂_adm.map_zero]⟩
  have hχ_dz_k : ∀ (g : Cn n → ℂ),
      W7b.IsHolPolyFn g →
      (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w) →
      ∀ k' : Fin n, dz k (fun y => W7b.coordShear k a g y k') 0 = if k' = k then a else 0 := by
    intro g hg_p hg_s k'
    by_cases hk' : k' = k
    · rw [hk']
      have hfn : (fun y : Cn n => W7b.coordShear k a g y k) =
          fun y => a * y k + g y := by
        funext y; simp [W7b.coordShear]
      have h1 : DifferentiableAt ℝ (fun y : Cn n => a * y k) 0 :=
        ((differentiable_const a).mul (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable).differentiableAt.restrictScalars ℝ
      have h2 : DifferentiableAt ℝ g 0 := (hg_p.differentiable 0).restrictScalars ℝ
      have hdzg : dz k g 0 = 0 :=
        thm73_dz_zero_of_indep (hg_p.differentiable.restrictScalars ℝ) k (fun z w hzw => hg_s z w fun i hi => hzw i (ne_of_gt hi)) 0
      rw [hfn]
      change dz k ((fun y : Cn n => a * y k) + g) 0 = _
      rw [dz_add k h1 h2, dz_const_mul, dz_coord, hdzg]
      simp
    · have hfn : (fun y : Cn n => W7b.coordShear k a g y k') = fun y => y k' := by
        funext y; exact W7b.coordShear_apply_ne hk' a g y
      rw [hfn, dz_coord]
      simp [hk']
  have hwirt_ayk_zero : ∀ {μ : Fin n → ℕ}, μ ≠ 0 → μ k = 0 →
      wirt μ 0 (fun y : Cn n => a * y k) 0 = 0 := by
    intro μ hμ_ne hμk
    have hex : ∃ s : Fin n, μ s ≠ 0 := not_forall.mp fun h => hμ_ne (funext h)
    obtain ⟨s, hμs⟩ := hex
    have hsk : s ≠ k := fun heq => by subst heq; exact hμs hμk
    have hcd : ContDiff ℝ ∞ (fun y : Cn n => a * y k) :=
      ((((a • (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ))).restrictScalars ℝ).contDiff)
    refine thm73_wirt_eq_zero_of_dz_zero hcd (fun y => ?_) hμs 0
    rw [dz_const_mul, dz_coord]
    simp [hsk.symm]
  have hwirt_χ_eq : ∀ (g : Cn n → ℂ) (hg_p : W7b.IsHolPolyFn g)
      {μ : Fin n → ℕ} (hμ_ne : μ ≠ 0) (hμ_k : μ k = 0),
      wirt μ 0 (fun y => W7b.coordShear k a g y k) 0 = wirt μ 0 g 0 := by
    intro g hg_p μ hμ_ne hμ_k
    have hfn : (fun y : Cn n => W7b.coordShear k a g y k) = (fun y => a * y k) + g := by
      funext y; simp [W7b.coordShear]
    have hsm1 : SmoothNear (fun y : Cn n => a * y k) 0 :=
      SmoothNear.of_contDiff
        (((((a • (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ))).restrictScalars ℝ).contDiff)) 0
    have hsm2 : SmoothNear g 0 := SmoothNear.of_contDiff hg_p.contDiff 0
    rw [hfn, wirt_add μ 0 hsm1 hsm2, hwirt_ayk_zero hμ_ne hμ_k, zero_add]
  have hmain : ∀ m : ℕ, ∀ α : Fin n → ℕ,
      midxAbs α = m → m ≤ T - 1 → (∀ i : Fin n, i ≤ k → α i = 0) →
      wirt α 0 g₁ 0 = wirt α 0 g₂ 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro α hα_abs hm_le hα_tail
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hα0 : α = 0 := funext fun j => by
          have hj : α j ≤ midxAbs α :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change α j = 0; omega
        subst hα0
        simpa [wirt_zero] using hg₁_0.trans hg₂_0.symm
      · have hα_ne : α ≠ 0 := by
          intro h0
          rw [h0, midxAbs_zero] at hα_abs
          omega
        have hord : midxAbs α + 1 ≤ T := by omega
        have hf_cd : ContDiffOn ℝ (T : ℕ) (cplx f) U := (hf.cplx).of_le (by simp)
        have hfb1 := Catlin.Cited.faaDiBruno_split_single_hol_unit_anti hV_open hU
          (hχ₁_adm.differentiable.differentiableOn) Set.inter_subset_left hf_cd
          hα_ne k hord h0V
        have hfb2 := Catlin.Cited.faaDiBruno_split_single_hol_unit_anti hV_open hU
          (hχ₂_adm.differentiable.differentiableOn) Set.inter_subset_right hf_cd
          hα_ne k hord h0V
        have hv1 : wirt α (Pi.single k 1) (cplx f ∘ χ₁) 0 = 0 := by
          change wirt α (unitMidx k) (cplx (f ∘ χ₁)) 0 = 0
          exact (W7b.satisfiesLJ_iff_unitMidx T k (f ∘ χ₁)).mp hg₁_LJ α
            (by omega) (by rw [hα_abs]; exact hm_le) hα_tail
        have hv2 : wirt α (Pi.single k 1) (cplx f ∘ χ₂) 0 = 0 := by
          change wirt α (unitMidx k) (cplx (f ∘ χ₂)) 0 = 0
          exact (W7b.satisfiesLJ_iff_unitMidx T k (f ∘ χ₂)).mp hg₂_LJ α
            (by omega) (by rw [hα_abs]; exact hm_le) hα_tail
        rw [hv1] at hfb1
        rw [hv2] at hfb2
        have hhigh_eq :
            (∑ t ∈ (Catlin.Cited.faaTerms n n α (Pi.single k 1)).filter
                (fun t => decide (2 ≤ midxAbs t.α)),
              (t.coeff : ℂ) * wirt t.α t.β (cplx f) (χ₁ 0) * t.holProd χ₁ 0 * t.antiProd χ₁ 0) =
            ∑ t ∈ (Catlin.Cited.faaTerms n n α (Pi.single k 1)).filter
                (fun t => decide (2 ≤ midxAbs t.α)),
              (t.coeff : ℂ) * wirt t.α t.β (cplx f) (χ₂ 0) * t.holProd χ₂ 0 * t.antiProd χ₂ 0 := by
          refine Finset.sum_congr rfl fun t ht_f => ?_
          simp only [Finset.mem_filter, decide_eq_true_eq] at ht_f
          rcases ht_f with ⟨ht, ht_ge2⟩
          have hanti_eq : t.antiProd χ₁ 0 = t.antiProd χ₂ 0 := by
            unfold Catlin.Standard.Holomorphic.FaaDiBrunoTerm.antiProd
              Catlin.Standard.Holomorphic.antiProdK
            congr 1
            refine _root_.List.map_congr_left fun c hc => ?_
            have hcsum := Catlin.Cited.faaTerms_antiBlocks_sum ht
            have hcnz : c.1 ≠ 0 := Catlin.Cited.faaTerms_antiBlocks_nonempty ht c hc
            have hcb_le : c.1 ≤ (t.antiBlocks.map Prod.fst).sum :=
              thm73_fst_le_list_sum t.antiBlocks hc
            have hc_eq_single : c.1 = Pi.single k 1 := by
              have hle_single : ∀ j : Fin n, c.1 j ≤ (Pi.single k 1 : Fin n → ℕ) j := fun j =>
                hcsum ▸ hcb_le j
              have hne_k : ∀ j : Fin n, j ≠ k → c.1 j = 0 := fun j hjk => by
                have := hle_single j
                simp [Pi.single_eq_of_ne hjk] at this
                exact this
              have hck : c.1 k ≠ 0 := by
                intro h0
                apply hcnz; funext j
                by_cases hjk : j = k
                · subst hjk; exact h0
                · exact hne_k j hjk
              have hck1 : c.1 k = 1 := by
                have h1 := hle_single k
                simp at h1
                have hpos := Nat.pos_of_ne_zero hck
                omega
              funext j
              by_cases hjk : j = k
              · subst hjk; simp [hck1]
              · simp [hne_k j hjk, Pi.single_eq_of_ne hjk]
            rw [hc_eq_single]
            have hunit : (Pi.single k 1 : Fin n → ℕ) = unitMidx k := rfl
            rw [hunit, wirt_unitMidx_left, wirt_unitMidx_left]
            rw [hχ_dz_k g₁ hg₁_poly hg₁_strict c.2, hχ_dz_k g₂ hg₂_poly hg₂_strict c.2]
          have hhol_eq : t.holProd χ₁ 0 = t.holProd χ₂ 0 := by
            unfold Catlin.Standard.Holomorphic.FaaDiBrunoTerm.holProd
              Catlin.Standard.Holomorphic.prodK
            congr 1
            refine _root_.List.map_congr_left fun b hb => ?_
            by_cases hbk : b.2 = k
            · rw [hbk]
              have hbnz : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht b hb
              by_cases hb_tail : ∃ s : Fin n, s ≤ k ∧ b.1 s ≠ 0
              · obtain ⟨s, hsk, hbs⟩ := hb_tail
                have hz1 : wirt b.1 0 (fun y => χ₁ y k) 0 = 0 := by
                  have hfn : (fun y : Cn n => χ₁ y k) = fun y => a * y k + g₁ y := by
                    funext y; simp [χ₁, W7b.coordShear]
                  have hsm1 : SmoothNear (fun y : Cn n => a * y k) 0 :=
                    SmoothNear.of_contDiff
                      (((((a • (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ))).restrictScalars ℝ).contDiff)) 0
                  have hsm2 : SmoothNear g₁ 0 := SmoothNear.of_contDiff hg₁_poly.contDiff 0
                  have h1 : wirt b.1 0 (fun y : Cn n => a * y k) 0 = 0 := by
                    by_cases hbk0 : b.1 k = 0
                    · exact hwirt_ayk_zero hbnz hbk0
                    · exfalso
                      have hsum := Catlin.Cited.faaTerms_holBlocks_sum ht
                      have hle_k : b.1 k ≤ α k := by
                        rw [← hsum]
                        exact thm73_fst_le_list_sum t.holBlocks hb k
                      rw [hα_tail k le_rfl] at hle_k
                      exact hbk0 (Nat.eq_zero_of_le_zero hle_k)
                  have h2 : wirt b.1 0 g₁ 0 = 0 :=
                    thm73_wirt_tail_zero_of_indep hg₁_poly hg₁_strict ⟨s, hsk, hbs⟩ 0
                  rw [hfn]
                  change wirt b.1 0 ((fun y : Cn n => a * y k) + g₁) 0 = 0
                  rw [wirt_add b.1 0 hsm1 hsm2, h1, h2, add_zero]
                have hz2 : wirt b.1 0 (fun y => χ₂ y k) 0 = 0 := by
                  have hfn : (fun y : Cn n => χ₂ y k) = fun y => a * y k + g₂ y := by
                    funext y; simp [χ₂, W7b.coordShear]
                  have hsm1 : SmoothNear (fun y : Cn n => a * y k) 0 :=
                    SmoothNear.of_contDiff
                      (((((a • (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ))).restrictScalars ℝ).contDiff)) 0
                  have hsm2 : SmoothNear g₂ 0 := SmoothNear.of_contDiff hg₂_poly.contDiff 0
                  have h1 : wirt b.1 0 (fun y : Cn n => a * y k) 0 = 0 := by
                    by_cases hbk0 : b.1 k = 0
                    · exact hwirt_ayk_zero hbnz hbk0
                    · exfalso
                      have hsum := Catlin.Cited.faaTerms_holBlocks_sum ht
                      have hle_k : b.1 k ≤ α k := by
                        rw [← hsum]
                        exact thm73_fst_le_list_sum t.holBlocks hb k
                      rw [hα_tail k le_rfl] at hle_k
                      exact hbk0 (Nat.eq_zero_of_le_zero hle_k)
                  have h2 : wirt b.1 0 g₂ 0 = 0 :=
                    thm73_wirt_tail_zero_of_indep hg₂_poly hg₂_strict ⟨s, hsk, hbs⟩ 0
                  rw [hfn]
                  change wirt b.1 0 ((fun y : Cn n => a * y k) + g₂) 0 = 0
                  rw [wirt_add b.1 0 hsm1 hsm2, h1, h2, add_zero]
                rw [hz1, hz2]
              · push Not at hb_tail
                rw [hwirt_χ_eq g₁ hg₁_poly hbnz (hb_tail k le_rfl),
                  hwirt_χ_eq g₂ hg₂_poly hbnz (hb_tail k le_rfl)]
                have hblen : 2 ≤ t.holBlocks.length := by simpa [t.midxAbs_α] using ht_ge2
                have hblt := thm73_block_midxAbs_lt_of_ge_two hblen
                  (Catlin.Cited.faaTerms_holBlocks_nonempty ht) hb
                rw [Catlin.Cited.faaTerms_holBlocks_sum ht, hα_abs] at hblt
                exact ih (midxAbs b.1) hblt b.1 rfl (by omega) hb_tail
            · have heq1 : (fun y : Cn n => χ₁ y b.2) = fun y => y b.2 := by
                funext y; exact W7b.coordShear_apply_ne hbk a g₁ y
              have heq2 : (fun y : Cn n => χ₂ y b.2) = fun y => y b.2 := by
                funext y; exact W7b.coordShear_apply_ne hbk a g₂ y
              rw [heq1, heq2]
          rw [hχ₁_adm.map_zero, hχ₂_adm.map_zero, hhol_eq, hanti_eq]
        have hlin1 :
            (∑ r : Fin n, ∑ k' : Fin n,
              dz r (dzbar k' (cplx f)) (χ₁ 0) * wirt α 0 (fun y => χ₁ y r) 0 *
                conj (dz k (fun y => χ₁ y k') 0)) =
            (∑ r ∈ Finset.univ.erase k,
              dz r (dzbar k (cplx f)) 0 * wirt α 0 (fun y => y r) 0 * conj a) +
              (c : ℂ) * wirt α 0 g₁ 0 * conj a := by
          rw [hχ₁_adm.map_zero]
          have hinner : ∀ r : Fin n,
              (∑ k' : Fin n, dz r (dzbar k' (cplx f)) 0 * wirt α 0 (fun y => χ₁ y r) 0 *
                conj (dz k (fun y => χ₁ y k') 0)) =
              dz r (dzbar k (cplx f)) 0 * wirt α 0 (fun y => χ₁ y r) 0 * conj a := by
            intro r
            rw [Finset.sum_eq_single k]
            · rw [hχ_dz_k g₁ hg₁_poly hg₁_strict k]; simp
            · intro k' _ hk'
              rw [hχ_dz_k g₁ hg₁_poly hg₁_strict k']
              simp [hk']
            · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
          simp_rw [hinner]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have heqr : (fun y : Cn n => χ₁ y r) = fun y => y r := by
              funext y; exact W7b.coordShear_apply_ne hrk a g₁ y
            rw [heqr]
          · rw [hc_eq, hwirt_χ_eq g₁ hg₁_poly hα_ne (hα_tail k le_rfl)]
        have hlin2 :
            (∑ r : Fin n, ∑ k' : Fin n,
              dz r (dzbar k' (cplx f)) (χ₂ 0) * wirt α 0 (fun y => χ₂ y r) 0 *
                conj (dz k (fun y => χ₂ y k') 0)) =
            (∑ r ∈ Finset.univ.erase k,
              dz r (dzbar k (cplx f)) 0 * wirt α 0 (fun y => y r) 0 * conj a) +
              (c : ℂ) * wirt α 0 g₂ 0 * conj a := by
          rw [hχ₂_adm.map_zero]
          have hinner : ∀ r : Fin n,
              (∑ k' : Fin n, dz r (dzbar k' (cplx f)) 0 * wirt α 0 (fun y => χ₂ y r) 0 *
                conj (dz k (fun y => χ₂ y k') 0)) =
              dz r (dzbar k (cplx f)) 0 * wirt α 0 (fun y => χ₂ y r) 0 * conj a := by
            intro r
            rw [Finset.sum_eq_single k]
            · rw [hχ_dz_k g₂ hg₂_poly hg₂_strict k]; simp
            · intro k' _ hk'
              rw [hχ_dz_k g₂ hg₂_poly hg₂_strict k']
              simp [hk']
            · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
          simp_rw [hinner]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have heqr : (fun y : Cn n => χ₂ y r) = fun y => y r := by
              funext y; exact W7b.coordShear_apply_ne hrk a g₂ y
            rw [heqr]
          · rw [hc_eq, hwirt_χ_eq g₂ hg₂_poly hα_ne (hα_tail k le_rfl)]
        rw [hlin1] at hfb1
        rw [hlin2, ← hhigh_eq] at hfb2
        have hsub_eq : (c : ℂ) * (wirt α 0 g₁ 0 - wirt α 0 g₂ 0) * conj a = 0 := by
          linear_combination -hfb1 + hfb2
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        have hca_ne : conj a ≠ 0 := star_ne_zero.mpr ha_ne
        have hdiff0 : wirt α 0 g₁ 0 - wirt α 0 g₂ 0 = 0 := by
          rcases mul_eq_zero.mp hsub_eq with h1 | h2
          · rcases mul_eq_zero.mp h1 with hc0 | hd0
            · exact absurd hc0 hc_ne
            · exact hd0
          · exact absurd h2 hca_ne
        exact sub_eq_zero.mp hdiff0
  have heq1 := thm73_holPoly_eq_wirtTaylorPoly (T := T - 1) hg₁_poly hg₁_deg
  have heq2 := thm73_holPoly_eq_wirtTaylorPoly (T := T - 1) hg₂_poly hg₂_deg
  rw [heq1, heq2]
  congr 1
  apply Catlin.Poly.ext_coeff
  intro α β
  rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly, Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly]
  split_ifs with hord
  · by_cases hβ : β = 0
    · subst hβ
      have hα_le : midxAbs α ≤ T - 1 := by simpa using hord
      by_cases htail : ∀ i : Fin n, i ≤ k → α i = 0
      · rw [hmain (midxAbs α) α rfl hα_le htail]
      · push Not at htail
        rw [thm73_wirt_tail_zero_of_indep hg₁_poly hg₁_strict htail 0,
          thm73_wirt_tail_zero_of_indep hg₂_poly hg₂_strict htail 0]
    · have hw1 : wirt α β g₁ 0 = 0 :=
        Catlin.wirt_eq_zero_of_dzbar_ne_zero isOpen_univ hg₁_poly.differentiable.differentiableOn
          hβ (Set.mem_univ 0)
      have hw2 : wirt α β g₂ 0 = 0 :=
        Catlin.wirt_eq_zero_of_dzbar_ne_zero isOpen_univ hg₂_poly.differentiable.differentiableOn
          hβ (Set.mem_univ 0)
      rw [hw1, hw2]
  · rfl

private noncomputable def thm73_p72_K''_mono (n T : ℕ) (K : W7b.ConstPackage) (m : ℕ) : ℝ :=
  (Finset.Iic m).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩ (thm73_p72_K'' n T K)

private lemma thm73_p72_K''_le_mono (n T : ℕ) (K : W7b.ConstPackage) {j m : ℕ} (hjm : j ≤ m) :
    thm73_p72_K'' n T K j ≤ thm73_p72_K''_mono n T K m :=
  Finset.le_sup' (thm73_p72_K'' n T K) (Finset.mem_Iic.mpr hjm)

private noncomputable def thm73_Kmax (n T : ℕ) (K : W7b.ConstPackage) (m : ℕ) : ℝ :=
  max (thm73K' n T K m) (thm73_p72_K''_mono n T K m)

private noncomputable def thm73_M_l2 (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  max 1 ((Catlin.Cited.faaDiBrunoBound n (T + 1) : ℝ) ^ 2 * thm73K' n T K (T + 1))

private lemma thm73_M_l2_ge_one (n T : ℕ) (K : W7b.ConstPackage) : 1 ≤ thm73_M_l2 n T K :=
  le_max_left _ _

private noncomputable def thm73_C_snext (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  let K_X := thm73_Kmax n T K (2 * T)
  let K_f := thm73K' n T K (2 * T)
  ((n : ℝ) * (2 : ℝ) ^ (2 * T) * K_X) ^ T *
    (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (2 * T) * K_f * K_X ^ 2)

private noncomputable def thm73_M_lgt2 (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * thm73_C_snext n T K)

private noncomputable def thm73_C_chi_max (n T : ℕ) (hT : 2 ≤ T) (K : W7b.ConstPackage) : ℝ :=
  let C_nl := (W7b.normalLevi n T hT).choose
  let C_pj := (W7b.normalPureJet n T (by omega : 1 ≤ T)).choose
  max 1 (max (C_nl (thm73_c_l2 n T K)⁻¹ (thm73_M_l2 n T K))
    (C_pj (4 / thm73_c72 n T K) (thm73_M_lgt2 n T K)))

private lemma thm73_C_chi_max_ge_one (n T : ℕ) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    1 ≤ thm73_C_chi_max n T hT K :=
  le_max_left _ _

private noncomputable def thm73_c_chi_val (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  min (thm73_C_d n T K)⁻¹ (Real.sqrt (thm73_M_l2 n T K))⁻¹

private noncomputable def thm73_C_Gchi_val (n T : ℕ) (hT : 2 ≤ T) (K : W7b.ConstPackage) : ℝ :=
  max (n : ℝ) ((n : ℝ) ^ 2 * thm73_C_chi_max n T hT K)

private noncomputable def thm73_M_AInv (n : ℕ) : ℝ :=
  max 1 (((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ))

private noncomputable def thm73_R_inv (n : ℕ) : ℝ :=
  max 2 (2 * (n : ℝ) * thm73_M_AInv n)

private noncomputable def thm73_C_GInv_val (n T : ℕ) (hT : 2 ≤ T) (K : W7b.ConstPackage) : ℝ :=
  let B := thm73_polyConst n T (thm73_R_inv n) * thm73_C_chi_max n T hT K
  max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * B * (thm73_M_AInv n) ^ T)

private noncomputable def thm73_tailRowCLM {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) (r : Fin n) : Cn n →L[ℂ] ℂ :=
  if hr : k ≤ r then
    ∑ m : {i : Fin n // k ≤ i}, A ⟨r, hr⟩ m • (EuclideanSpace.proj m.1 : Cn n →L[ℂ] ℂ)
  else
    (EuclideanSpace.proj r : Cn n →L[ℂ] ℂ)

private lemma thm73_tailRowCLM_apply {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) (r : Fin n) (y : Cn n) :
    thm73_tailRowCLM k A r y = W7b.tailLinear k A y r := by
  by_cases hr : k ≤ r <;>
    simp [thm73_tailRowCLM, W7b.tailLinear, hr]

private lemma thm73_tailLinear_wirt_le {n : ℕ} (k : Fin n)
    {A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ} {M_A : ℝ}
    (hMA : ∀ i j, ‖A i j‖ ≤ M_A) (_hMA0 : 0 ≤ M_A)
    {μ : Fin n → ℕ} (hμ : 1 ≤ midxAbs μ) (r : Fin n) (w : Cn n) :
    ‖wirt μ 0 (fun y => W7b.tailLinear k A y r) w‖ ≤ max 1 M_A := by
  let Lr : Cn n →L[ℂ] ℂ := thm73_tailRowCLM k A r
  have hfn : (fun y : Cn n => W7b.tailLinear k A y r) = fun y => Lr y :=
    funext fun y => (thm73_tailRowCLM_apply k A r y).symm
  rw [hfn]
  have hcd : ContDiff ℝ ∞ (fun y : Cn n => Lr y) := (Lr.restrictScalars ℝ).contDiff
  by_cases h1 : midxAbs μ = 1
  · obtain ⟨j, hj_ne⟩ : ∃ j : Fin n, μ j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : midxAbs μ = 0 := by simp [midxAbs, hall]
      omega
    have hj_abs : μ j ≤ midxAbs μ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hμj : μ j = 1 := by omega
    have hμ_single : μ = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hμj]
      · have hle : μ i + μ j ≤ midxAbs μ := by
          calc μ i + μ j = ∑ s ∈ ({i, j} : Finset (Fin n)), μ s := by rw [Finset.sum_pair hij]
            _ ≤ ∑ s : Fin n, μ s := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hi0 : μ i = 0 := by omega
        simp [hij, hi0]
    rw [hμ_single]
    change ‖wirt (unitMidx j) 0 (fun y => Lr y) w‖ ≤ max 1 M_A
    rw [wirt_unitMidx_left, dz_of_differentiableAt_complex Lr.differentiableAt, Lr.fderiv]
    change ‖thm73_tailRowCLM k A r (Cn.e j)‖ ≤ max 1 M_A
    rw [thm73_tailRowCLM_apply]
    unfold W7b.tailLinear
    simp only
    split_ifs with hr
    ·
      by_cases hj : k ≤ j
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [Cn.e_apply]; simp only [↓reduceIte, mul_one]
          exact (hMA ⟨r, hr⟩ ⟨j, hj⟩).trans (le_max_right 1 M_A)
        · intro m _ hm
          have hmj : m.1 ≠ j := fun h => hm (Subtype.ext h)
          simp [hmj]
        · intro hmem; exact absurd (Finset.mem_univ (⟨j, hj⟩ : {i : Fin n // k ≤ i})) hmem
      · have h0 : (∑ m : {i : Fin n // k ≤ i}, A ⟨r, hr⟩ m * (Cn.e j : Cn n) m.1) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hmj : m.1 ≠ j := fun h => hj (h ▸ m.2)
          simp [hmj]
        rw [h0, norm_zero]
        exact zero_le_one.trans (le_max_left _ _)
    · rw [Cn.e_apply]
      split_ifs <;> simp [zero_le_one.trans (le_max_left 1 M_A)]
  · have hge2 : 2 ≤ midxAbs μ := by omega
    obtain ⟨j, hj_ne⟩ : ∃ j : Fin n, μ j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : midxAbs μ = 0 := by simp [midxAbs, hall]
      omega
    let μ' : Fin n → ℕ := μ - Pi.single j 1
    have hμ_eq : μ = μ' + Pi.single j 1 := by
      funext i; simp only [μ', Pi.add_apply, Pi.sub_apply]
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [Pi.single_eq_of_ne hij]
    have hμ'_ne : μ' ≠ 0 := by
      intro h0
      have hsub : midxAbs μ' = midxAbs μ - 1 := by
        have habs := thm73_midxAbs_add_eq μ' (Pi.single j 1)
        rw [← hμ_eq, Catlin.Standard.Holomorphic.midxAbs_single_nat] at habs
        omega
      rw [h0, midxAbs_zero] at hsub
      omega
    have hdz_const : dz j (fun y : Cn n => Lr y) = fun _ => Lr (Cn.e j) := by
      funext y
      rw [dz_of_differentiableAt_complex Lr.differentiableAt, Lr.fderiv]
    rw [hμ_eq, ← wirt_dz_on j μ' 0 hcd.contDiffOn isOpen_univ (by simp) (Set.mem_univ w),
      hdz_const]
    have hw0 : wirt μ' 0 (fun _ : Cn n => Lr (Cn.e j)) w = 0 := by
      rw [Catlin.C87.wirt_const_apply]
      simp [hμ'_ne]
    rw [hw0, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

private lemma thm73_tailLinear_differentiable {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) :
    Differentiable ℂ (W7b.tailLinear k A) := by
  let L : Cn n →L[ℂ] Cn n := ∑ r : Fin n, (thm73_tailRowCLM k A r).smulRight (Cn.e r : Cn n)
  have hL : W7b.tailLinear k A = L := by
    ext z r
    change W7b.tailLinear k A z r = (L z) r
    have hsumL : L z = ∑ i : Fin n, (thm73_tailRowCLM k A i).smulRight (Cn.e i) z := by simp [L]
    have hpi : ∀ (S : Finset (Fin n)) (F : Fin n → Cn n),
        ((∑ i ∈ S, F i : Cn n) r) = ∑ i ∈ S, (F i) r := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        change (F a + ∑ i ∈ S, F i) r = F a r + ∑ i ∈ S, F i r
        rw [PiLp.add_apply, ih]
    rw [hsumL, hpi Finset.univ _, Finset.sum_eq_single r]
    · simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul,
        Cn.e_apply, ↓reduceIte, mul_one, thm73_tailRowCLM_apply]
    · intro r' _ hr'
      simp [ContinuousLinearMap.smulRight_apply, hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  rw [hL]
  exact L.differentiable

private lemma thm73_rho1_bound {n T v p : ℕ} (hT : 2 ≤ T) {Λ_ext : _root_.List ℝ}
    {K' : ℕ → ℝ} {ε : ℝ}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext K' ε)
    {K : W7b.ConstPackage} (hK' : K' = thm73K' n T K)
    {vIdx : Fin n} (_hvIdx : vIdx = ⟨v, res.hvn⟩)
    {A : Matrix {i : Fin n // vIdx ≤ i} {i : Fin n // vIdx ≤ i} ℂ}
    (hA_entry : ∀ i j, ‖A i j‖ ≤ 1) :
    let ρ₁ : Cn n → ℝ := res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩ ∘ W7b.tailLinear vIdx A
    W7b.fullCTnormScalar (T + 1) {(0 : Cn n)} (cplx ρ₁) ≤ thm73_M_l2 n T K ∧
    (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re ≤ thm73_M_l2 n T K := by
  intro ρ₁
  let Γ : Cn n → Cn n := W7b.tailLinear vIdx A
  have hΓ_diff : Differentiable ℂ Γ := thm73_tailLinear_differentiable vIdx A
  have hΓ0 : Γ 0 = 0 := by
    apply Cn.ext; intro r
    by_cases hr : vIdx ≤ r <;> simp [Γ, W7b.tailLinear]
  let V : Set (Cn n) := Γ ⁻¹' unitPolydisc n
  have hV_open : IsOpen V := isOpen_unitPolydisc.preimage hΓ_diff.continuous
  have h0V : (0 : Cn n) ∈ V := by simp [V, hΓ0]
  have hM_nn : 0 ≤ thm73_M_l2 n T K := zero_le_one.trans (thm73_M_l2_ge_one n T K)
  have hpt : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T + 1 →
      ‖wirt α β (cplx ρ₁) 0‖ ≤ thm73_M_l2 n T K := by
    intro α β hord
    by_cases hab : α + β = 0
    · have hα0 : α = 0 := funext fun j => by
        have h := congrFun hab j; simp at h; exact h.1
      have hβ0 : β = 0 := funext fun j => by
        have h := congrFun hab j; simp at h; exact h.2
      subst hα0; subst hβ0
      have hr0 : ρ₁ 0 = 0 := by simp [ρ₁, Γ, hΓ0, res.s2_zero]
      simpa [wirt_zero, cplx, hr0] using hM_nn
    · have hs1_cd : ContDiffOn ℝ ((T + 1 : ℕ) : ℕ∞) (cplx (res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩))
          (unitPolydisc n) := (res.smooth_s1.cplx).of_le (by simp)
      have hfb := Catlin.Cited.faaDiBruno_uniform_norm_le hV_open isOpen_unitPolydisc
        hΓ_diff.differentiableOn (Set.mapsTo_preimage _ _) hs1_cd hord h0V
        (M_f := thm73K' n T K (T + 1)) (M_K := 1)
        (by
          have := (thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (Nat.zero_le (T + 1)))
          linarith)
        (fun α' β' htot _ => by
          rw [hΓ0, ← hK']
          exact (res.s1_bound_s ⟨0, Nat.zero_lt_of_lt res.hvn⟩ (Or.inl rfl) α' β' 0
            zero_mem_unitPolydisc).trans (res.hK_mono htot))
        (fun μ r hμ1 _ => by
          simpa using thm73_tailLinear_wirt_le vIdx hA_entry zero_le_one hμ1 r 0)
      simp only [max_self, one_pow, mul_one] at hfb
      exact hfb.trans (le_max_right _ _)
  refine ⟨thm73_fullCTnormScalar_singleton_zero_le (T + 1) hM_nn hpt, ?_⟩
  have h11 : midxAbs (unitMidx vIdx) + midxAbs (unitMidx vIdx) ≤ T + 1 := by simp; omega
  exact (Complex.re_le_norm _).trans (by
    rw [← wirt_unitMidx_left, ← wirt_single_bar_eq]
    exact hpt (unitMidx vIdx) (unitMidx vIdx) h11)


private lemma thm73_word_length_eq_sum_countIdx {n : ℕ} (a b : ℕ) :
    ∀ w : C84.Word n, (∀ x ∈ w, a ≤ x.1.val ∧ x.1.val ≤ b) →
      (∑ μ : Fin n, if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx w μ else 0) = w.length
  | [], _ => by simp [C84.Word.countIdx]
  | x :: xs, hx => by
    have hx_self := hx x (by simp)
    have hxs : ∀ y ∈ xs, a ≤ y.1.val ∧ y.1.val ≤ b := fun y hy => hx y (by simp [hy])
    have ih := thm73_word_length_eq_sum_countIdx a b xs hxs
    have hstep : ∀ μ : Fin n,
        (if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx (x :: xs) μ else 0) =
          (if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx xs μ else 0) +
            (if μ = x.1 then 1 else 0) := by
      intro μ
      by_cases hcond : a ≤ μ.val ∧ μ.val ≤ b
      · by_cases hμ : μ = x.1
        · subst hμ; simp [C84.Word.countIdx, hcond]
        · have hne : x.1 ≠ μ := Ne.symm hμ
          simp [C84.Word.countIdx, hcond, hμ, hne]
      · have hμ : μ ≠ x.1 := fun h => hcond (h ▸ hx_self)
        simp [hcond, hμ]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp

private lemma thm73_snext_bound {n T v p : ℕ} (hT : 2 ≤ T) {Λ_ext : _root_.List ℝ}
    {K' : ℕ → ℝ} {ε : ℝ}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext K' ε)
    {K : W7b.ConstPackage} (hK' : K' = thm73K' n T K)
    {U_θ : Set (Cn n)} (hU_open : IsOpen U_θ) (h0_U : (0 : Cn n) ∈ U_θ) (_hU_unit : U_θ ⊆ unitPolydisc n)
    {Lθ : VField n} (hLθ_smooth : ContDiffOn ℝ ∞ Lθ U_θ)
    (hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
      ‖wirt α β (Lθ.coeff k) w‖ ≤ thm73_p72_K'' n T K (midxAbs α + midxAbs β))
    {w_θ : C84.Word n} (hw_len_gt : 2 < w_θ.length) (hw_range : w_θ.IsRangeWord (p + 1) v)
    (hw_wt : 1 ≤ w_θ.countIdx ⟨v, res.hvn⟩ ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
        (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (useIm_θ : Bool)
    {A : Matrix {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i}
        {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i} ℂ}
    (hA_entry : ∀ i j, ‖A i j‖ ≤ 1) :
    let vIdx : Fin n := ⟨v, res.hvn⟩
    let s_next : Cn n → ℝ := W7b.auxFnNextOf (res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩)
      (W7b.sharpFieldOf v res.L Lθ) w_θ useIm_θ
    let ρ_next : Cn n → ℝ := s_next ∘ W7b.tailLinear vIdx A
    ContDiffAt ℝ (T + 1 : ℕ) ρ_next 0 ∧
    W7b.fullCTnormScalar T {(0 : Cn n)} (cplx ρ_next) ≤ thm73_M_lgt2 n T K := by
  intro vIdx s_next ρ_next
  have hsum_len :
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then (w_θ.countIdx μ : ℝ) else 0) =
        (w_θ.length : ℝ) := by
    have hnat := thm73_word_length_eq_sum_countIdx (p + 1) v w_θ hw_range.2
    calc (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then (w_θ.countIdx μ : ℝ) else 0)
        = ∑ μ : Fin n, ((if p + 1 ≤ μ.val ∧ μ.val ≤ v then w_θ.countIdx μ else 0 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> simp
      _ = ((∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then w_θ.countIdx μ else 0 : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
      _ = (w_θ.length : ℝ) := by rw [hnat]
  have hsum_div_le : (w_θ.length : ℝ) / (T : ℝ) ≤ 1 := by
    rw [← hsum_len, Finset.sum_div, ← hw_wt.2]
    refine Finset.sum_le_sum fun μ _ => ?_
    by_cases hμ : p + 1 ≤ μ.val ∧ μ.val ≤ v
    · simp only [hμ]
      have hμ_len : μ.val < Λ_ext.length := by rw [res.hΛ_len]; omega
      have hpos : 0 < Λ_ext[μ.val]'hμ_len :=
        entry_pos_of_mem_GammaPrime res.hΛ_mem μ.val hμ_len
      have hle_T : Λ_ext[μ.val]'hμ_len ≤ (T : ℝ) :=
        (res.hΛ_mem.2.2.2.1 μ.val hμ_len (by omega)).2
      have hgetD : Λ_ext.getD μ.val 0 = Λ_ext[μ.val]'hμ_len := by simp [hμ_len]
      rw [hgetD]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle_T
    · simp only [hμ, ↓reduceIte, zero_div, le_refl]
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hw_len_le_T : w_θ.length ≤ T := by
    have : (w_θ.length : ℝ) ≤ (T : ℝ) := (div_le_one hT_pos_real).mp hsum_div_le
    exact_mod_cast this
  have htail_len_ge : 2 ≤ w_θ.tail.length := by
    cases w_θ with
    | nil => simp at hw_len_gt
    | cons _ tl => simp at hw_len_gt ⊢; omega
  have htail_len_le : w_θ.tail.length ≤ T - 1 := by
    have : w_θ.tail.length = w_θ.length - 1 := by
      cases w_θ <;> simp
    omega
  let I : Set (Fin n) := {k : Fin n | p + 1 ≤ k.val ∧ k.val ≤ v}
  have htail_mem : ∀ y ∈ w_θ.tail, y.1 ∈ I := fun y hy =>
    hw_range.2 y (_root_.List.mem_of_mem_tail hy)
  let M : ℕ := T + w_θ.tail.length - 2
  have hM_le_2T : M ≤ 2 * T := by dsimp [M]; omega
  have hM2_le_2T : M + 2 ≤ 2 * T := by dsimp [M]; omega
  let K_X : ℝ := thm73_Kmax n T K (2 * T)
  let K_f : ℝ := thm73K' n T K (2 * T)
  have hvn_pos : 0 < n := Nat.zero_lt_of_lt res.hvn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hvn_pos
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hvn_pos : 1 ≤ n)
  have hKf_ge_one : 1 ≤ K_f := (thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (Nat.zero_le (2 * T)))
  have hKX_ge_one : 1 ≤ K_X := hKf_ge_one.trans (le_max_left _ _)
  have hKf_pos : 0 < K_f := lt_of_lt_of_le zero_lt_one hKf_ge_one
  have hKX_pos : 0 < K_X := lt_of_lt_of_le zero_lt_one hKX_ge_one
  have hX_jet : ∀ k ∈ I, ∀ j : Fin n,
      (W7b.sharpFieldOf v res.L Lθ k).coeff j ∈ ScaledJet (fun _ : Fin n => (1 : ℝ)) M ((1 : ℝ) / 1) K_X := by
    intro k hk j
    have hk1 : p + 1 ≤ k.val := hk.1
    have hkv : k.val ≤ v := hk.2
    rw [div_one]
    by_cases hkeq : k.val = v
    · have hsharp : W7b.sharpFieldOf v res.L Lθ k = Lθ := by simp [W7b.sharpFieldOf, hkeq]
      rw [hsharp]
      have hsm : ContDiffOn ℝ ∞ (Lθ.coeff j) U_θ := (VField.contDiffOn_iff_coeff Lθ U_θ).mp hLθ_smooth j
      refine ScaledJet.of_contDiffOn hsm hU_open h0_U fun α β hle => ?_
      rw [scaleInvProd_ones, mul_one, mul_one]
      have hbd := hLθ_bound j α β 0 h0_U
      have hmono := thm73_p72_K''_le_mono n T K (hle.trans hM_le_2T)
      exact hbd.trans (hmono.trans (le_max_right _ _))
    · have hk_lt : k.val < v := Nat.lt_of_le_of_ne hkv hkeq
      have hsharp : W7b.sharpFieldOf v res.L Lθ k = res.L k := by simp [W7b.sharpFieldOf, hkeq]
      rw [hsharp]
      have hk_ge1 : 1 ≤ k.val := by omega
      have hsm : ContDiffOn ℝ ∞ ((res.L k).coeff j) (unitPolydisc n) :=
        (VField.contDiffOn_iff_coeff (res.L k) (unitPolydisc n)).mp (res.smooth_L k hk_ge1 hk_lt) j
      refine ScaledJet.of_contDiffOn hsm isOpen_unitPolydisc zero_mem_unitPolydisc fun α β hle => ?_
      rw [scaleInvProd_ones, mul_one, mul_one]
      have hbd : ‖wirt α β ((res.L k).coeff j) 0‖ ≤ thm73K' n T K (midxAbs α + midxAbs β) := by
        simpa [hK'] using res.s1_bound_b k j hk_ge1 hk_lt α β 0 zero_mem_unitPolydisc
      have hmono := (thm73K'_seq n T K).1 (hle.trans hM_le_2T)
      exact hbd.trans (hmono.trans (le_max_left _ _))
  have hs1_jet : cplx (res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩) ∈
      ScaledJet (fun _ : Fin n => (1 : ℝ)) (M + 2) 1 K_f := by
    refine ScaledJet.of_contDiffOn res.smooth_s1.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
      fun α β hle => ?_
    rw [scaleInvProd_ones, mul_one, mul_one]
    have hbd : ‖wirt α β (cplx (res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩)) 0‖ ≤
        thm73K' n T K (midxAbs α + midxAbs β) := by
      simpa [hK'] using res.s1_bound_s ⟨0, Nat.zero_lt_of_lt res.hvn⟩ (Or.inl rfl) α β 0 zero_mem_unitPolydisc
    exact hbd.trans ((thm73K'_seq n T K).1 (hle.trans hM2_le_2T))
  have hamp := listAmplitude isScaleVec_ones I (W7b.sharpFieldOf v res.L Lθ) T
    zero_lt_one hKf_pos.le hKX_pos.le w_θ.tail htail_len_ge htail_mem hX_jet hs1_jet
  have hA_one : 1 * (w_θ.tail.map fun _ => ((1 : ℝ))⁻¹).prod = 1 := by simp
  rw [hA_one] at hamp
  have hKL_le :
      ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w_θ.tail.length - 2) *
          (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2) ≤ thm73_C_snext n T K := by
    have hlen_sub_le : w_θ.tail.length - 2 ≤ T := by omega
    have hbase_ge_one : 1 ≤ (n : ℝ) * (2 : ℝ) ^ M * K_X := by
      have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn_ge_one h2M) hKX_ge_one
    have hbase_le : (n : ℝ) * (2 : ℝ) ^ M * K_X ≤ (n : ℝ) * (2 : ℝ) ^ (2 * T) * K_X := by
      have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * T) := pow_le_pow_right₀ (by norm_num) hM_le_2T
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hn_pos.le) hKX_pos.le
    have hpow_le :
        ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w_θ.tail.length - 2) ≤
          ((n : ℝ) * (2 : ℝ) ^ (2 * T) * K_X) ^ T :=
      (pow_le_pow_right₀ hbase_ge_one hlen_sub_le).trans (pow_le_pow_left₀ (by positivity) hbase_le T)
    have htail_le :
        2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2 ≤
          2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (2 * T) * K_f * K_X ^ 2 := by
      have h4 : (4 : ℝ) ^ M ≤ (4 : ℝ) ^ (2 * T) := pow_le_pow_right₀ (by norm_num) hM_le_2T
      have hpos : 0 ≤ 2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2 := by positivity
      calc 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2
          = (2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2) * (4 : ℝ) ^ M := by ring
        _ ≤ (2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2) * (4 : ℝ) ^ (2 * T) := mul_le_mul_of_nonneg_left h4 hpos
        _ = 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (2 * T) * K_f * K_X ^ 2 := by ring
    exact mul_le_mul hpow_le htail_le (by positivity) (by positivity)
  have hg_jet :
      C84.evalListDdbar (cplx (res.rSys ⟨0, Nat.zero_lt_of_lt res.hvn⟩))
          (C84.Word.realize (W7b.sharpFieldOf v res.L Lθ) w_θ.tail) ∈
        ScaledJet (fun _ : Fin n => (1 : ℝ)) T 1 (thm73_C_snext n T K) :=
    ScaledJet.mono (fun _ => zero_le_one) le_rfl (by positivity) zero_le_one le_rfl hKL_le hamp
  have hs_jet : cplx s_next ∈ ScaledJet (fun _ : Fin n => (1 : ℝ)) T 1 (thm73_C_snext n T K) := by
    cases useIm_θ
    · exact ScaledJet.re hg_jet
    · exact ScaledJet.im hg_jet
  obtain ⟨U_s, hUs_open, h0_Us, hs_cd⟩ := hs_jet.1
  let Γ : Cn n → Cn n := W7b.tailLinear vIdx A
  have hΓ_diff : Differentiable ℂ Γ := thm73_tailLinear_differentiable vIdx A
  have hΓ0 : Γ 0 = 0 := by
    apply Cn.ext; intro r
    by_cases hr : vIdx ≤ r <;> simp [Γ, W7b.tailLinear]
  have hs_real_cont : ContDiffAt ℝ ∞ s_next 0 := by
    have hre : s_next = Complex.reCLM ∘ cplx s_next := by funext y; simp [cplx]
    rw [hre]
    exact Complex.reCLM.contDiff.contDiffAt.comp 0 (hs_cd.contDiffAt (hUs_open.mem_nhds h0_Us))
  have hρ_cont : ContDiffAt ℝ (T + 1 : ℕ) ρ_next 0 := by
    have hcomp : ContDiffAt ℝ ∞ (s_next ∘ Γ) 0 := by
      rw [← hΓ0] at hs_real_cont
      exact hs_real_cont.comp 0
        ((hΓ_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ 0)))
    exact hcomp.of_le (by simp)
  let V : Set (Cn n) := Γ ⁻¹' U_s
  have hV_open : IsOpen V := hUs_open.preimage hΓ_diff.continuous
  have h0V : (0 : Cn n) ∈ V := by simp [V, hΓ0, h0_Us]
  have hCsn_nn : 0 ≤ thm73_C_snext n T K := by unfold thm73_C_snext; positivity
  have hM_nn : 0 ≤ thm73_M_lgt2 n T K := zero_le_one.trans (le_max_left _ _)
  have hpt : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
      ‖wirt α β (cplx ρ_next) 0‖ ≤ thm73_M_lgt2 n T K := by
    intro α β hord
    have hfb := Catlin.Cited.faaDiBruno_uniform_norm_le hV_open hUs_open
      hΓ_diff.differentiableOn (Set.mapsTo_preimage _ _) (hs_cd.of_le (by simp)) hord h0V
      (M_f := thm73_C_snext n T K) (M_K := 1) hCsn_nn
      (fun α' β' htot _ => by
        rw [hΓ0]
        simpa using hs_jet.2 α' β' htot)
      (fun μ r hμ1 _ => by
        simpa using thm73_tailLinear_wirt_le vIdx hA_entry zero_le_one hμ1 r 0)
    simp only [max_self, one_pow, mul_one] at hfb
    exact hfb.trans (le_max_right _ _)
  exact ⟨hρ_cont, thm73_fullCTnormScalar_singleton_zero_le T hM_nn hpt⟩


private lemma thm73_G_GInv_CTnorm_of_chi {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) (k : Fin n)
    {chiDiag : ℂ} (hchiDiag_ne : chiDiag ≠ 0) {chiShear : Cn n → ℂ}
    (hpoly : W7b.IsHolPolyFn chiShear)
    (hzero : chiShear 0 = 0)
    (hstrict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → chiShear z = chiShear w)
    (hdeg : ∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 chiShear = 0)
    {A AInv : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ}
    (hA_entry : ∀ i j, ‖A i j‖ ≤ 1)
    (hAInv_entry : ∀ i j, ‖AInv i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ))
    {C_χ : ℝ} (hCχ1 : 1 ≤ C_χ)
    (hχ_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShear k chiDiag chiShear) ≤ C_χ)
    (hχInv_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShearInv k chiDiag chiShear) ≤ C_χ) :
    let χ := W7b.coordShear k chiDiag chiShear
    let χInv := W7b.coordShearInv k chiDiag chiShear
    let Γ := W7b.tailLinear k A
    let ΓInv := W7b.tailLinear k AInv
    W7b.CTnorm T (closedPolydiscR n 2) (Γ ∘ χ) ≤ max (n : ℝ) ((n : ℝ) ^ 2 * C_χ) / (n : ℝ) ∧
    W7b.CTnorm T (closedPolydiscR n 2) (χInv ∘ ΓInv) ≤
      max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
        (thm73_polyConst n T (thm73_R_inv n) * C_χ) * (thm73_M_AInv n) ^ T) := by
  intro χ χInv Γ ΓInv
  have hadm := W7b.AdmissibleMap.coordShear k hchiDiag_ne hpoly hzero hstrict
  have hχ_diff : Differentiable ℂ χ := hadm.1.differentiable
  have hχInv_diff : Differentiable ℂ χInv := hadm.2.1.differentiable
  have hΓInv_diff : Differentiable ℂ ΓInv := thm73_tailLinear_differentiable k AInv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hCχ0 : 0 ≤ C_χ := zero_le_one.trans hCχ1
  constructor
  · have hG_bd : W7b.CTnorm T (closedPolydiscR n 2) (Γ ∘ χ) ≤ (n : ℝ) * C_χ := by
      refine W7b.CTnorm_le_of_bound (mul_nonneg hn_pos.le hCχ0) fun m ν hν z hz => ?_
      have hz8 : z ∈ closedPolydiscR n 8 := W7b.closedPolydiscR_mono (by norm_num) hz
      by_cases hm : k ≤ m
      · have hfn : (fun w : Cn n => (Γ ∘ χ) w m) =
            fun w => ∑ s : {i : Fin n // k ≤ i}, A ⟨m, hm⟩ s * χ w s.1 := by
          funext w; simp [Γ, W7b.tailLinear, hm]
        have hw_sum : wirt ν 0 (fun w => ∑ s : {i : Fin n // k ≤ i}, A ⟨m, hm⟩ s * χ w s.1) z =
            ∑ s : {i : Fin n // k ≤ i}, A ⟨m, hm⟩ s * wirt ν 0 (fun w => χ w s.1) z := by
          have hterm_cd : ∀ s ∈ (Finset.univ : Finset {i : Fin n // k ≤ i}),
              ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ)
                (fun w => A ⟨m, hm⟩ s * χ w s.1) Set.univ := fun s _ =>
            ((((differentiable_const (A ⟨m, hm⟩ s)).mul
              ((EuclideanSpace.proj s.1 : Cn n →L[ℂ] ℂ).differentiable.comp hχ_diff)).differentiableOn).contDiffOn_real
              isOpen_univ le_rfl).of_le (by simp)
          have hw1 : wirt ν 0 (fun w => ∑ s : {i : Fin n // k ≤ i}, A ⟨m, hm⟩ s * χ w s.1) z =
              ∑ s : {i : Fin n // k ≤ i}, wirt ν 0 (fun w => A ⟨m, hm⟩ s * χ w s.1) z := by
            -- Let's use Finset.induction on Finset.univ cleanly
            have : ∀ (S : Finset {i : Fin n // k ≤ i}),
                (∀ s ∈ S, SmoothNear (fun w => A ⟨m, hm⟩ s * χ w s.1) z) →
                wirt ν 0 (fun w => ∑ s ∈ S, A ⟨m, hm⟩ s * χ w s.1) z =
                  ∑ s ∈ S, wirt ν 0 (fun w => A ⟨m, hm⟩ s * χ w s.1) z := by
              intro S
              induction S using Finset.induction_on with
              | empty =>
                intro _
                rw [show (fun w => ∑ s ∈ (∅ : Finset {i : Fin n // k ≤ i}),
                    A ⟨m, hm⟩ s * χ w s.1) = (0 : Cn n → ℂ) from by funext w; simp,
                  thm73_wirt_zero_fn]
                simp
              | insert a S ha ih =>
                intro hS
                have ha_sm : SmoothNear (fun w => A ⟨m, hm⟩ a * χ w a.1) z :=
                  hS a (Finset.mem_insert_self a S)
                have hS_diff : Differentiable ℂ (fun w => ∑ s ∈ S, A ⟨m, hm⟩ s * χ w s.1) := by
                  intro w
                  exact DifferentiableAt.fun_sum fun s _ =>
                    ((differentiable_const (A ⟨m, hm⟩ s)).mul
                      ((EuclideanSpace.proj s.1 : Cn n →L[ℂ] ℂ).differentiable.comp hχ_diff)).differentiableAt
                have hS_sm : SmoothNear (fun w => ∑ s ∈ S, A ⟨m, hm⟩ s * χ w s.1) z :=
                  SmoothNear.of_contDiffOn (hS_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl)
                    isOpen_univ (Set.mem_univ z)
                have hfn_eq : (fun w => ∑ s ∈ insert a S, A ⟨m, hm⟩ s * χ w s.1) =
                    (fun w => A ⟨m, hm⟩ a * χ w a.1) + (fun w => ∑ s ∈ S, A ⟨m, hm⟩ s * χ w s.1) := by
                  funext w; simp [Finset.sum_insert ha]
                rw [hfn_eq, wirt_add ν 0 ha_sm hS_sm, Finset.sum_insert ha,
                  ih fun s hs => hS s (Finset.mem_insert_of_mem hs)]
            refine this Finset.univ fun s _ => SmoothNear.of_contDiffOn
              (((differentiable_const (A ⟨m, hm⟩ s)).mul
                ((EuclideanSpace.proj s.1 : Cn n →L[ℂ] ℂ).differentiable.comp hχ_diff)).differentiableOn.contDiffOn_real
                isOpen_univ le_rfl)
              isOpen_univ (Set.mem_univ z)
          rw [hw1]
          refine Finset.sum_congr rfl fun s _ => ?_
          exact congrFun (wirt_const_mul ν 0 (A ⟨m, hm⟩ s) (fun w => χ w s.1)) z
        rw [hfn, hw_sum]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ s ∈ (Finset.univ : Finset {i : Fin n // k ≤ i}),
            ‖A ⟨m, hm⟩ s * wirt ν 0 (fun w => χ w s.1) z‖ ≤ C_χ := by
          intro s _
          rw [norm_mul]
          have h1 := hA_entry ⟨m, hm⟩ s
          have h2 := (W7b.norm_wirt_le_CTnorm_closedPolydiscR hχ_diff hν hz8 (i := s.1)).trans hχ_ct
          exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hcard : ((Finset.univ : Finset {i : Fin n // k ≤ i}).card : ℝ) ≤ (n : ℝ) := by
          have hc : (Finset.univ : Finset {i : Fin n // k ≤ i}).card ≤ n :=
            (Fintype.card_subtype_le (fun i : Fin n => k ≤ i)).trans_eq (Fintype.card_fin n)
          exact_mod_cast hc
        calc ∑ s : {i : Fin n // k ≤ i}, ‖A ⟨m, hm⟩ s * wirt ν 0 (fun w => χ w s.1) z‖
            ≤ ∑ _s : {i : Fin n // k ≤ i}, C_χ := Finset.sum_le_sum hterm
          _ = ((Finset.univ : Finset {i : Fin n // k ≤ i}).card : ℝ) * C_χ := by simp
          _ ≤ (n : ℝ) * C_χ := mul_le_mul_of_nonneg_right hcard hCχ0
      · have hfn : (fun w : Cn n => (Γ ∘ χ) w m) = fun w => χ w m := by
          funext w; simp [Γ, W7b.tailLinear, hm]
        rw [hfn]
        have h2 := (W7b.norm_wirt_le_CTnorm_closedPolydiscR hχ_diff hν hz8 (i := m)).trans hχ_ct
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        exact h2.trans (le_mul_of_one_le_left hCχ0 hn1)
    have hdiv_eq : (n : ℝ) * C_χ ≤ max (n : ℝ) ((n : ℝ) ^ 2 * C_χ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc (n : ℝ) * C_χ * (n : ℝ) = (n : ℝ) ^ 2 * C_χ := by ring
        _ ≤ max (n : ℝ) ((n : ℝ) ^ 2 * C_χ) := le_max_right _ _
    exact hG_bd.trans hdiv_eq
  · let M_AInv : ℝ := thm73_M_AInv n
    let R_inv : ℝ := thm73_R_inv n
    let B : ℝ := thm73_polyConst n T R_inv * C_χ
    have hMAInv_ge1 : 1 ≤ M_AInv := le_max_left _ _
    have hRinv_ge2 : 2 ≤ R_inv := le_max_left _ _
    have hRinv_nn : 0 ≤ R_inv := by linarith
    have hB0 : 0 ≤ B := mul_nonneg (thm73_polyConst_nonneg n T hRinv_nn) hCχ0
    have hfdb1 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
      exact_mod_cast Catlin.Cited.one_le_faaDiBrunoBound n T
    have hB_le_RHS : B ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * B * M_AInv ^ T := by
      have h1 : 1 ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 := by nlinarith
      have h2 : 1 ≤ M_AInv ^ T := one_le_pow₀ hMAInv_ge1
      calc B = 1 * B * 1 := by ring
        _ ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * B * M_AInv ^ T :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hB0) h2 zero_le_one (by positivity)
    have hχInv_deg : ∀ (m : Fin n) (ν : Fin n → ℕ), T < midxAbs ν →
        wirt ν 0 (fun w => χInv w m) = 0 := by
      intro m ν hν
      have hge2 : 2 ≤ midxAbs ν := by omega
      have hcoord_zero : ∀ j : Fin n, wirt ν 0 (fun w : Cn n => w j) = 0 := by
        intro j
        obtain ⟨s, hνs⟩ : ∃ s : Fin n, ν s ≠ 0 := by
          by_contra h0; push Not at h0
          have : midxAbs ν = 0 := by simp [midxAbs, h0]
          omega
        have hcd_j : ContDiff ℝ ∞ (fun w : Cn n => w j) :=
          ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
        by_cases hsj : s = j
        · rw [hsj] at hνs
          let ν' : Fin n → ℕ := ν - Pi.single j 1
          have hν_eq : ν = ν' + Pi.single j 1 := by
            funext i; simp only [ν', Pi.add_apply, Pi.sub_apply]
            by_cases hij : i = j
            · subst hij; simp; omega
            · simp [Pi.single_eq_of_ne hij]
          have hν'_ne : ν' ≠ 0 := by
            intro h0
            have habs := thm73_midxAbs_add_eq ν' (Pi.single j 1)
            rw [← hν_eq, Catlin.Standard.Holomorphic.midxAbs_single_nat, h0, midxAbs_zero] at habs
            omega
          have hdz_1 : dz j (fun w : Cn n => w j) = fun _ => (1 : ℂ) := by
            funext w; rw [dz_coord]; simp
          funext w
          rw [hν_eq, ← wirt_dz_on j ν' 0 hcd_j.contDiffOn isOpen_univ (by simp) (Set.mem_univ w),
            hdz_1, Catlin.C87.wirt_const_apply]
          simp [hν'_ne]
        · funext w
          refine thm73_wirt_eq_zero_of_dz_zero hcd_j
            (fun y => by rw [dz_coord]; simp [Ne.symm hsj]) hνs w
      by_cases hmk : m = k
      · rw [hmk]
        have hfn : (fun w : Cn n => χInv w k) =
            fun w => chiDiag⁻¹ * (w k) + (-chiDiag⁻¹) * chiShear w := by
          funext w
          simp [χInv, W7b.coordShearInv]
          ring
        have hsm1 : ∀ w : Cn n, SmoothNear (fun y : Cn n => chiDiag⁻¹ * y k) w := fun w =>
          SmoothNear.of_contDiffOn
            (((differentiable_const chiDiag⁻¹).mul
              (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable).differentiableOn.contDiffOn_real
              isOpen_univ le_rfl)
            isOpen_univ (Set.mem_univ w)
        have hsm2 : ∀ w : Cn n, SmoothNear (fun y : Cn n => (-chiDiag⁻¹) * chiShear y) w := fun w =>
          SmoothNear.of_contDiffOn
            (((differentiable_const (-chiDiag⁻¹)).mul hpoly.differentiable).differentiableOn.contDiffOn_real
              isOpen_univ le_rfl)
            isOpen_univ (Set.mem_univ w)
        funext w
        rw [hfn]
        change wirt ν 0 ((fun w => chiDiag⁻¹ * w k) + fun w => (-chiDiag⁻¹) * chiShear w) w = 0
        rw [wirt_add ν 0 (hsm1 w) (hsm2 w), wirt_const_mul, wirt_const_mul]
        simp [hcoord_zero k, hdeg ν hν]
      · have hfn : (fun w : Cn n => χInv w m) = fun w => w m := by
          funext w; exact W7b.coordShearInv_apply_ne hmk chiDiag chiShear w
        rw [hfn, hcoord_zero m]
    have hχInv_bd : ∀ (m : Fin n) (α : Fin n → ℕ), midxAbs α ≤ T →
        ∀ u ∈ closedPolydiscR n R_inv, ‖wirt α 0 (fun w => χInv w m) u‖ ≤ B := by
      intro m α hα u hu
      exact thm73_holPoly_bound_closedPolydiscR hRinv_nn (hadm.2.1.isHolPolyMap m)
        (hχInv_deg m) hCχ0
        (fun ν hν => (W7b.norm_wirt_le_CTnorm_closedPolydiscR hχInv_diff hν
          (W7b.zero_mem_closedPolydiscR (by norm_num : (0 : ℝ) ≤ 8))).trans hχInv_ct)
        hα hu
    have hΓInv_maps : Set.MapsTo ΓInv (closedPolydiscR n 2) (closedPolydiscR n R_inv) := by
      intro z hz r
      by_cases hr : k ≤ r
      · have hfn : ΓInv z r = ∑ s : {i : Fin n // k ≤ i}, AInv ⟨r, hr⟩ s * z s.1 := by
          simp [ΓInv, W7b.tailLinear, hr]
        rw [hfn]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ s ∈ (Finset.univ : Finset {i : Fin n // k ≤ i}),
            ‖AInv ⟨r, hr⟩ s * z s.1‖ ≤ M_AInv * 2 := fun s _ => by
          rw [norm_mul]
          exact mul_le_mul ((hAInv_entry ⟨r, hr⟩ s).trans (le_max_right _ _)) (hz s.1)
            (norm_nonneg _) (zero_le_one.trans hMAInv_ge1)
        have hcard : ((Finset.univ : Finset {i : Fin n // k ≤ i}).card : ℝ) ≤ (n : ℝ) := by
          have hc : (Finset.univ : Finset {i : Fin n // k ≤ i}).card ≤ n :=
            (Fintype.card_subtype_le (fun i : Fin n => k ≤ i)).trans_eq (Fintype.card_fin n)
          exact_mod_cast hc
        calc ∑ s : {i : Fin n // k ≤ i}, ‖AInv ⟨r, hr⟩ s * z s.1‖
            ≤ ∑ _s : {i : Fin n // k ≤ i}, M_AInv * 2 := Finset.sum_le_sum hterm
          _ = ((Finset.univ : Finset {i : Fin n // k ≤ i}).card : ℝ) * (M_AInv * 2) := by simp
          _ ≤ (n : ℝ) * (M_AInv * 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 * (n : ℝ) * M_AInv := by ring
          _ ≤ R_inv := le_max_right _ _
      · have hfn : ΓInv z r = z r := by simp [ΓInv, W7b.tailLinear, hr]
        rw [hfn]
        exact (hz r).trans hRinv_ge2
    refine W7b.CTnorm_le_of_bound (zero_le_one.trans (le_max_left _ _)) fun m ν hν z hz => ?_
    by_cases hν0 : ν = 0
    · subst hν0
      have h0 := hχInv_bd m 0 (by simp) (ΓInv z) (hΓInv_maps hz)
      simpa [wirt_zero] using h0.trans (hB_le_RHS.trans (le_max_right _ _))
    · have hfb := Catlin.Cited.faaDiBruno_holomorphic_uniform_norm_le hΓInv_diff
        ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hχInv_diff)
        hν0 hν z hB0 hMAInv_ge1
        (fun α hα1 hαT => hχInv_bd m α hαT (ΓInv z) (hΓInv_maps hz))
        (fun μ r hμ1 _ =>
          thm73_tailLinear_wirt_le k hAInv_entry (by positivity) hμ1 r z)
      exact hfb.trans (le_max_right _ _)

private noncomputable def thm73_c_chi (n T : ℕ) (_hn : 2 ≤ n) (_hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  thm73_c_chi_val n T K

private noncomputable def thm73_C_Gchi (n T : ℕ) (_hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  thm73_C_Gchi_val n T hT K

private noncomputable def thm73_C_GInv (n T : ℕ) (_hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  thm73_C_GInv_val n T hT K

private theorem thm73_step5_uniform_spec (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    0 < thm73_c_chi n T hn hT K ∧
    (n : ℝ) ≤ thm73_C_Gchi n T hn hT K ∧
    0 < thm73_C_GInv n T hn hT K := by
  have hl := thm73_l2_lgt2_spec n T K
  have hM : 0 < thm73_M_l2 n T K := lt_of_lt_of_le zero_lt_one (thm73_M_l2_ge_one n T K)
  refine ⟨lt_min (inv_pos.mpr hl.2.2.1) (inv_pos.mpr (Real.sqrt_pos.mpr hM)), ?_, ?_⟩
  · exact le_max_left _ _
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem thm73_step5_coord_bounds {n T v p : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {Λ_ext : _root_.List ℝ} {ε : ℝ} {K : W7b.ConstPackage}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext (thm73K' n T K) ε)
    (hε1 : ε ≤ thm73_ε₁ n T K) (hε2 : ε ≤ thm73_ε₂ n T K)
    {U_θ : Set (Cn n)} (hU_open : IsOpen U_θ) (h0U : (0 : Cn n) ∈ U_θ) (hU_unit : U_θ ⊆ unitPolydisc n)
    {θ : Cn n} (hθ_head : ∀ j : Fin n, j.val < v → θ j = 0) (hθ_norm : ‖θ‖ = 1)
    {Lθ : VField n} (hLθ_smooth : ContDiffOn ℝ ∞ Lθ U_θ)
    (hLθ_tail : ∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s)
    (hLθ_tang : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ w ∈ U_θ, Lθ.apply (cplx (res.rSys i)) w = 0)
    (hLθ_orth : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      ∀ w ∈ U_θ, CVField.ddbar (cplx res.s1) (CVField.ofHol Lθ) (CVField.ofBar (res.L j)) w = 0)
    (hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
      ‖wirt α β (Lθ.coeff k) w‖ ≤ thm73_p72_K'' n T K (midxAbs α + midxAbs β))
    {w_θ : C84.Word n} (hw_len : 2 ≤ w_θ.length) (hw_range : w_θ.IsRangeWord (p + 1) v)
    (hw_ord : w_θ.IsOrdered)
    (hw_wt : 1 ≤ w_θ.countIdx ⟨v, res.hvn⟩ ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
        (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (hw_amp : thm73_c72 n T K ≤
      ‖C84.evalListDdbar (cplx res.s1) (C84.Word.realize (W7b.sharpFieldOf v res.L Lθ) w_θ) 0‖)
    {A AInv : Matrix {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i}
        {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i} ℂ}
    (hA_mul_inv : A * AInv = 1) (hAInv_mul : AInv * A = 1)
    (hA_col : ∀ s : {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i},
      A s ⟨⟨v, res.hvn⟩, le_rfl⟩ = θ s.1)
    (hA_entry : ∀ i j, ‖A i j‖ ≤ 1)
    (hAInv_entry : ∀ i j, ‖AInv i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ)) :
    ∃ (useIm_θ : Bool) (chiDiag : ℂ) (chiShear : Cn n → ℂ),
      (w_θ.length = 2 → res.lamNext = 2 ∧ v = p + 1) ∧
      (2 < w_θ.length → 3 ≤ res.lamNext) ∧
      (2 < w_θ.length →
        thm73_c72 n T K / 2 ≤
          ‖Lθ.apply (cplx (W7b.auxFnNextOf res.s1 (W7b.sharpFieldOf v res.L Lθ) w_θ useIm_θ)) 0‖) ∧
      chiDiag ≠ 0 ∧
      thm73_c_chi n T hn hT K ≤ ‖chiDiag‖ ∧
      W7b.IsHolPolyFn chiShear ∧
      chiShear 0 = 0 ∧
      (∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → chiShear z = chiShear w) ∧
      (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 chiShear = 0) ∧
      (let vIdx : Fin n := ⟨v, res.hvn⟩
       let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
       let rT1 : Cn n → ℝ := res.s1 ∘ G0
       let LT : Fin n → VField n := fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)
       (w_θ.length = 2 →
         W7b.SatisfiesP1 T rT1 ∧
         (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p + 1 → W7b.SatisfiesP2At T j rT1) ∧
         thm73_c72 n T K ≤
           (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
         (thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K) ≤
           ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt res.hpv res.hvn) 0).det‖) ∧
       (2 < w_θ.length →
         let rTv : Cn n → ℝ := W7b.auxFnNextOf res.s1 (W7b.sharpFieldOf v res.L Lθ) w_θ useIm_θ ∘ G0
         dz vIdx (cplx rTv) 0 = 1 ∧ W7b.SatisfiesPJ T vIdx rTv) ∧
       W7b.CTnorm T (closedPolydiscR n 2) G0 ≤ thm73_C_Gchi n T hn hT K / (n : ℝ) ∧
       W7b.CTnorm T (closedPolydiscR n 2)
         (W7b.coordShearInv vIdx chiDiag chiShear ∘ W7b.tailLinear vIdx AInv) ≤
         thm73_C_GInv n T hn hT K) := by
  let vIdx : Fin n := ⟨v, res.hvn⟩
  let Γ : Cn n → Cn n := W7b.tailLinear vIdx A
  have hΓ_diff : Differentiable ℂ Γ := thm73_tailLinear_differentiable vIdx A
  have hΓ0 : Γ 0 = 0 := by
    apply Cn.ext; intro r
    by_cases hr : vIdx ≤ r <;> simp [Γ, W7b.tailLinear]
  have hc72_pos : 0 < thm73_c72 n T K := thm73_c72_pos n T K
  have hCχ_ge1 : 1 ≤ thm73_C_chi_max n T hT K := thm73_C_chi_max_ge_one n T hT K
  have hisUnitA : IsUnit A := ⟨⟨A, AInv, hA_mul_inv, hAInv_mul⟩, rfl⟩
  have hadm_Γ : W7b.AdmissibleMap vIdx Γ := W7b.AdmissibleMap.tailLinear_of_isUnit vIdx hisUnitA
  by_cases hl2 : w_θ.length = 2
  · have hl2_res := (W7b.caseLTwo n T (thm73K' n T K)).choose_spec.choose_spec.2.2
      res hε1 hU_open h0U hU_unit hθ_head hθ_norm hLθ_smooth hLθ_tail hLθ_tang hLθ_orth
      hl2 hw_range hw_ord hw_wt.1 hw_wt.2 hc72_pos hw_amp hA_mul_inv hAInv_mul hA_col
    rcases hl2_res with ⟨⟨hlam2, hv_eq⟩, ⟨hρ₁_P1, hρ₁_P2, hcv1_ge⟩,
      ⟨g, hg_poly, hg0, hg_strict, hg_deg, hadm_χ, hrT1_P1, hrT1_P2, _, hdd_re, _, hdet_l2⟩⟩
    let ρ₁ : Cn n → ℝ := res.s1 ∘ Γ
    let c_v1 : ℝ := (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re
    let chiDiag : ℂ := ((Real.sqrt c_v1)⁻¹ : ℂ)
    have hc_l2_pos : 0 < thm73_c_l2 n T K := (thm73_l2_lgt2_spec n T K).2.1
    have hcv1_pos : 0 < c_v1 := lt_of_lt_of_le hc_l2_pos hcv1_ge
    have hsqrt_pos : 0 < Real.sqrt c_v1 := Real.sqrt_pos.mpr hcv1_pos
    have hchiDiag_ne : chiDiag ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
    have hrho1_bd := thm73_rho1_bound hT res rfl rfl hA_entry
    have hcv1_le_M : c_v1 ≤ thm73_M_l2 n T K := hrho1_bd.2
    have hchiDiag_ge : thm73_c_chi n T hn hT K ≤ ‖chiDiag‖ := by
      have hsq_le : Real.sqrt c_v1 ≤ Real.sqrt (thm73_M_l2 n T K) := Real.sqrt_le_sqrt hcv1_le_M
      have hinv : (Real.sqrt (thm73_M_l2 n T K))⁻¹ ≤ (Real.sqrt c_v1)⁻¹ :=
        inv_anti₀ hsqrt_pos hsq_le
      have hnorm : ‖chiDiag‖ = (Real.sqrt c_v1)⁻¹ := by
        simp [chiDiag, Complex.norm_real]
      rw [hnorm]
      exact (min_le_right _ _).trans hinv
    let C_nl := (W7b.normalLevi n T hT).choose
    have hv1 : 1 ≤ vIdx.val := by have := res.one_le_v; simpa [vIdx] using this
    let V : Set (Cn n) := Γ ⁻¹' unitPolydisc n
    have hV_open : IsOpen V := isOpen_unitPolydisc.preimage hΓ_diff.continuous
    have h0V : (0 : Cn n) ∈ V := by simp [V, hΓ0]
    have hΓ_cd : ContDiffOn ℝ ∞ Γ V :=
      (hadm_Γ.isPolyAutomorphism.contDiff.contDiffOn).mono (Set.subset_univ V)
    have hρ₁_cd : ContDiffOn ℝ ∞ ρ₁ V :=
      res.smooth_s1.comp hΓ_cd (Set.mapsTo_preimage _ _)
    have hρ₁_at : ContDiffAt ℝ (T + 1 : ℕ) ρ₁ 0 :=
      (hρ₁_cd.contDiffAt (hV_open.mem_nhds h0V)).of_le (by simp)
    obtain ⟨g_nl, hgnl_poly, hgnl0, hgnl_strict, hgnl_deg, _, _, ⟨_, hgnl_P2⟩, hgnl_bd, _⟩ :=
      (W7b.normalLevi n T hT).choose_spec.choose_spec.2.2 (k := vIdx) hv1 hρ₁_at hρ₁_P1
        (fun j hj1 hjk => hρ₁_P2 j hj1 (Fin.lt_def.mp hjk)) hcv1_pos
    have hLJ_g : W7b.SatisfiesLJ T vIdx (ρ₁ ∘ W7b.coordShear vIdx chiDiag g) :=
      (hrT1_P2 vIdx hv1 (by simp [vIdx, hv_eq])).2
    have hLJ_gnl : W7b.SatisfiesLJ T vIdx (ρ₁ ∘ W7b.coordShear vIdx chiDiag g_nl) :=
      (hgnl_P2 vIdx hv1 le_rfl).2
    have hg_strict' : ∀ z w : Cn n, (∀ i : Fin n, vIdx < i → z i = w i) → g z = g w :=
      fun z w hzw => hg_strict z w fun i hi => hzw i (Fin.lt_def.mpr hi)
    have hgeq : g = g_nl := thm73_normalLevi_unique hT vIdx hV_open h0V hρ₁_cd hcv1_pos
      hg_poly hg0 hg_strict' hg_deg hLJ_g hgnl_poly hgnl0 hgnl_strict hgnl_deg hLJ_gnl
    have hχ_sum := hgnl_bd (A := (thm73_c_l2 n T K)⁻¹) (M := thm73_M_l2 n T K)
      (inv_pos.mpr hc_l2_pos) (by rw [inv_inv]; exact hcv1_ge) hrho1_bd.1
    rw [← hgeq] at hχ_sum
    have hCnl_le : C_nl (thm73_c_l2 n T K)⁻¹ (thm73_M_l2 n T K) ≤ thm73_C_chi_max n T hT K :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hχ_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShear vIdx chiDiag g) ≤
        thm73_C_chi_max n T hT K := by
      have hnn := W7b.CTnorm_nonneg T (closedPolydiscR n 8) (W7b.coordShearInv vIdx chiDiag g)
      linarith
    have hχInv_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShearInv vIdx chiDiag g) ≤
        thm73_C_chi_max n T hT K := by
      have hnn := W7b.CTnorm_nonneg T (closedPolydiscR n 8) (W7b.coordShear vIdx chiDiag g)
      linarith
    have hg_degT : ∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 g = 0 :=
      fun ν hν => hg_deg ν (by omega)
    have hG_bd := thm73_G_GInv_CTnorm_of_chi hn hT vIdx hchiDiag_ne hg_poly hg0 hg_strict'
      hg_degT hA_entry hAInv_entry hCχ_ge1 hχ_ct hχInv_ct
    let G0 : Cn n → Cn n := Γ ∘ W7b.coordShear vIdx chiDiag g
    have hLT_eq : (fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)) =
        fun j => VField.pullback (W7b.coordShear vIdx chiDiag g)
          (VField.pullback Γ (W7b.sharpFieldOf v res.L Lθ j)) := by
      funext j w
      exact VField.pullback_comp hadm_Γ.isBiholomorphOn_univ hadm_χ.isBiholomorphOn_univ _ (Set.mem_univ w)
    refine ⟨false, chiDiag, g, fun _ => ⟨hlam2, hv_eq⟩, fun hgt => absurd hl2 (by omega),
      fun hgt => absurd hl2 (by omega), hchiDiag_ne, hchiDiag_ge, hg_poly, hg0,
      hg_strict, hg_degT, ?_, fun hgt => absurd hl2 (by omega), hG_bd.1, hG_bd.2⟩
    intro _
    refine ⟨hrT1_P1, hrT1_P2, ?_, ?_⟩
    · rw [hLT_eq]; exact hdd_re
    · rw [hLT_eq]; exact hdet_l2
  · have hge3 : 3 ≤ w_θ.length := by omega
    have hgt2 : 2 < w_θ.length := by omega
    have hlgt2_res := (W7b.caseLGtTwo n T (thm73K' n T K)).choose_spec.choose_spec.2.2
      res hU_open h0U hU_unit hθ_head hθ_norm hLθ_smooth hLθ_tail hLθ_tang hLθ_orth
      hge3 hw_range hw_ord hw_wt.1 hw_wt.2 hc72_pos hw_amp hε2
    rcases hlgt2_res with ⟨hlam_ge3, ⟨useIm_θ, hpiv_gt2⟩, hrest⟩
    have hrest' := hrest useIm_θ hpiv_gt2 hA_mul_inv hAInv_mul hA_col
    rcases hrest' with ⟨hd_ge, hd_le, _, ⟨h, hh_poly, hh0, hh_strict, hh_deg, hdz1, hPJ⟩⟩
    let s_next : Cn n → ℝ := W7b.auxFnNextOf res.s1 (W7b.sharpFieldOf v res.L Lθ) w_θ useIm_θ
    let ρ_next : Cn n → ℝ := s_next ∘ Γ
    let d_next : ℂ := dz vIdx (cplx ρ_next) 0
    have hd_pos : 0 < ‖d_next‖ := lt_of_lt_of_le (by positivity) hd_ge
    have hd_ne : d_next ≠ 0 := norm_pos_iff.mp hd_pos
    let chiDiag : ℂ := d_next⁻¹
    have hchiDiag_ne : chiDiag ≠ 0 := inv_ne_zero hd_ne
    have hchiDiag_ge : thm73_c_chi n T hn hT K ≤ ‖chiDiag‖ := by
      have hCd_pos : 0 < thm73_C_d n T K := (thm73_l2_lgt2_spec n T K).2.2.1
      have hinv : (thm73_C_d n T K)⁻¹ ≤ ‖d_next‖⁻¹ := inv_anti₀ hd_pos hd_le
      have hnorm : ‖chiDiag‖ = ‖d_next‖⁻¹ := norm_inv d_next
      rw [hnorm]
      exact (min_le_left _ _).trans hinv
    have hsn_bd := thm73_snext_bound hT res rfl hU_open h0U hU_unit hLθ_smooth hLθ_bound
      hgt2 hw_range hw_wt useIm_θ hA_entry
    let C_pj := (W7b.normalPureJet n T (by omega : 1 ≤ T)).choose
    have hh_strict' : ∀ z w : Cn n, (∀ i : Fin n, vIdx < i → z i = w i) → h z = h w :=
      fun z w hzw => hh_strict z w fun i hi => hzw i (Fin.lt_def.mpr hi)
    have hpj_h := (W7b.normalPureJet n T (by omega : 1 ≤ T)).choose_spec.choose_spec.2.2
      (k := vIdx) (f := ρ_next) hsn_bd.1 hd_ne |>.2 h hh_poly hh0 hh_strict' hh_deg hPJ
    have hχ_sum := hpj_h.2.2.1 (A := 4 / thm73_c72 n T K) (M := thm73_M_lgt2 n T K)
      (by positivity) (by rwa [inv_div]) hsn_bd.2
    have hCpj_le : C_pj (4 / thm73_c72 n T K) (thm73_M_lgt2 n T K) ≤ thm73_C_chi_max n T hT K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hχ_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShear vIdx chiDiag h) ≤
        thm73_C_chi_max n T hT K := by
      have hnn := W7b.CTnorm_nonneg T (closedPolydiscR n 8) (W7b.coordShearInv vIdx chiDiag h)
      linarith
    have hχInv_ct : W7b.CTnorm T (closedPolydiscR n 8) (W7b.coordShearInv vIdx chiDiag h) ≤
        thm73_C_chi_max n T hT K := by
      have hnn := W7b.CTnorm_nonneg T (closedPolydiscR n 8) (W7b.coordShear vIdx chiDiag h)
      linarith
    have hG_bd := thm73_G_GInv_CTnorm_of_chi hn hT vIdx hchiDiag_ne hh_poly hh0 hh_strict'
      hh_deg hA_entry hAInv_entry hCχ_ge1 hχ_ct hχInv_ct
    refine ⟨useIm_θ, chiDiag, h, fun h2 => absurd h2 (by omega), fun _ => hlam_ge3,
      fun _ => hpiv_gt2, hchiDiag_ne, hchiDiag_ge, hh_poly, hh0, hh_strict, hh_deg,
      fun h2 => absurd h2 (by omega), fun _ => ⟨hdz1, hPJ⟩, hG_bd.1, hG_bd.2⟩

private lemma thm73_wirt_mul_bound {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hf_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν f w‖ ≤ M₁)
    (hg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν g w‖ ≤ M₂) :
    ‖wirt α β (f * g) w‖ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
  rw [wirt_mul_on α β hf hg hU (by simp) hw]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ ∈ Finset.Iic α, ‖∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) * wirt μ ν f w *
          wirt (α - μ) (β - ν) g w‖
      ≤ ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * M₁ * M₂ := by
        refine Finset.sum_le_sum fun μ hμ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun ν hν => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : ‖wirt μ ν f w‖ ≤ M₁ := hf_bd μ ν (Finset.mem_Iic.mp hμ) (Finset.mem_Iic.mp hν)
        have h2 : ‖wirt (α - μ) (β - ν) g w‖ ≤ M₂ := hg_bd (α - μ) (β - ν) tsub_le_self tsub_le_self
        have hle12 : ‖wirt μ ν f w‖ * ‖wirt (α - μ) (β - ν) g w‖ ≤ M₁ * M₂ :=
          mul_le_mul h1 h2 (norm_nonneg _) hM₁
        have hcoeff_nn : (0 : ℝ) ≤ (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) := by positivity
        calc (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * ‖wirt μ ν f w‖ *
              ‖wirt (α - μ) (β - ν) g w‖
            = ((midxChoose α μ : ℝ) * (midxChoose β ν : ℝ)) *
                (‖wirt μ ν f w‖ * ‖wirt (α - μ) (β - ν) g w‖) := by ring
          _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β ν : ℝ)) * (M₁ * M₂) :=
              mul_le_mul_of_nonneg_left hle12 hcoeff_nn
          _ = (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * M₁ * M₂ := by ring
    _ = ((∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          midxChoose α μ * midxChoose β ν : ℕ) : ℝ) * M₁ * M₂ := by
        push_cast
        simp only [Finset.sum_mul]
    _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
        rw [sum_Iic_midxChoose_mul]
        push_cast
        rfl

private lemma thm73_wirt_mul3_bound {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g h : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U)
    {M₁ M₂ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν f w‖ ≤ M₁)
    (hg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν g w‖ ≤ M₂)
    (hh_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν h w‖ ≤ M₃) :
    ‖wirt α β (fun y => f y * g y * h y) w‖ ≤
      (4 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ * M₃ := by
  have hfg : ContDiffOn ℝ ∞ (f * g) U := hf.mul hg
  have hfg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β →
      ‖wirt μ ν (f * g) w‖ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
    intro μ ν hμ hν
    have h1 := thm73_wirt_mul_bound hU hf hg μ ν hw hM₁ hM₂
      (fun μ' ν' hμ' hν' => hf_bd μ' ν' (hμ'.trans hμ) (hν'.trans hν))
      (fun μ' ν' hμ' hν' => hg_bd μ' ν' (hμ'.trans hμ) (hν'.trans hν))
    have hle : midxAbs μ + midxAbs ν ≤ midxAbs α + midxAbs β :=
      Nat.add_le_add (Finset.sum_le_sum fun j _ => hμ j) (Finset.sum_le_sum fun j _ => hν j)
    have h2pow : (2 : ℝ) ^ (midxAbs μ + midxAbs ν) ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) :=
      pow_le_pow_right₀ (by norm_num) hle
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow hM₁) hM₂)
  have htot := thm73_wirt_mul_bound hU hfg hh α β hw (by positivity) hM₃ hfg_bd hh_bd
  have hpow4 : (2 : ℝ) ^ (midxAbs α + midxAbs β) * ((2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂) * M₃ =
      (4 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ * M₃ := by
    have h4 : (2 : ℝ) ^ (midxAbs α + midxAbs β) * (2 : ℝ) ^ (midxAbs α + midxAbs β) =
        (4 : ℝ) ^ (midxAbs α + midxAbs β) := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ (midxAbs α + midxAbs β) * ((2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂) * M₃
        = ((2 : ℝ) ^ (midxAbs α + midxAbs β) * (2 : ℝ) ^ (midxAbs α + midxAbs β)) * M₁ * M₂ * M₃ := by ring
      _ = (4 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ * M₃ := by rw [h4]
  exact htot.trans_eq hpow4

private lemma thm73_norm_sub_zero_le_of_dz_dzbar {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set (Cn n)} (hU : IsOpen U) (hPU : closedPolydiscR n ρ ⊆ U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hdz : ∀ j : Fin n, ∀ x ∈ closedPolydiscR n ρ, ‖dz j f x‖ ≤ M₁)
    (hdzb : ∀ j : Fin n, ∀ x ∈ closedPolydiscR n ρ, ‖dzbar j f x‖ ≤ M₁)
    {w : Cn n} (hw : w ∈ closedPolydiscR n ρ) :
    ‖f w - f 0‖ ≤ 2 * (n : ℝ) * M₁ * W7b.supNorm w := by
  let γ : ℝ → Cn n := fun t => t • w
  have h0_mem : (0 : Cn n) ∈ closedPolydiscR n ρ := W7b.zero_mem_closedPolydiscR hρ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedPolydiscR n ρ := fun t ht => by
    have hseg : t • w ∈ segment ℝ (0 : Cn n) w :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by simp⟩
    exact (W7b.convex_closedPolydiscR ρ).segment_subset h0_mem hw hseg
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (γ s)) (fderiv ℝ f (γ t) w) t := fun t ht => by
    have hγt : HasDerivAt γ w t := by
      simpa [γ] using (hasDerivAt_id t).smul_const w
    have hfx : DifferentiableAt ℝ f (γ t) :=
      ((hf.differentiableOn (by simp)) (γ t) (hPU (hγ_mem t ht))).differentiableAt
        (hU.mem_nhds (hPU (hγ_mem t ht)))
    exact HasFDerivAt.comp_hasDerivAt t hfx.hasFDerivAt hγt
  have hderiv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (γ t) w‖ ≤ 2 * (n : ℝ) * M₁ * W7b.supNorm w := fun t ht => by
    have hx := hγ_mem t ht
    rw [← dzDir_add_dzbarDir w f (γ t), dzDir_eq_sum, dzbarDir_eq_sum]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ j : Fin n, dz j f (γ t) * w j‖ ≤ (n : ℝ) * M₁ * W7b.supNorm w := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin n, ‖dz j f (γ t) * w j‖
          ≤ ∑ _j : Fin n, M₁ * W7b.supNorm w := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hdz j (γ t) hx) (Catlin.Cited.norm_coord_le_cnSupNorm w j)
              (norm_nonneg _) hM₁
        _ = (n : ℝ) * M₁ * W7b.supNorm w := by simp [mul_assoc]
    have h2 : ‖∑ j : Fin n, dzbar j f (γ t) * conj (w j)‖ ≤ (n : ℝ) * M₁ * W7b.supNorm w := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin n, ‖dzbar j f (γ t) * conj (w j)‖
          ≤ ∑ _j : Fin n, M₁ * W7b.supNorm w := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul (hdzb j (γ t) hx) (Catlin.Cited.norm_coord_le_cnSupNorm w j)
              (norm_nonneg _) hM₁
        _ = (n : ℝ) * M₁ * W7b.supNorm w := by simp [mul_assoc]
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (γ s))
    (f' := fun t : ℝ => fderiv ℝ f (γ t) w)
    (C := 2 * (n : ℝ) * M₁ * W7b.supNorm w)
    (s := Set.Icc (0 : ℝ) 1)
    (fun t ht => (hcomp_deriv t ht).hasDerivWithinAt)
    hderiv_bound
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ0 : f (γ 0) = f 0 := by simp [γ]
  have hγ1 : f (γ 1) = f w := by simp [γ]
  simpa [hγ0, hγ1] using hmv

private noncomputable def thm73_L_ddbar (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) ^ 2 * 4 * thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2) *
    thm73_C_Gchi n T hn hT K

private noncomputable def thm73_R_mat (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  (n : ℝ) * thm73_C_GInv n T hn hT K * thm73_Kmax n T K 1

private noncomputable def thm73_L_det (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  (n : ℝ) * (n.factorial : ℝ) * (thm73_R_mat n T hn hT K) ^ (n - 1) *
    (2 * (n : ℝ) * (2 * thm73_R_mat n T hn hT K) * thm73_C_Gchi n T hn hT K)

private noncomputable def thm73_min_lower (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  min (thm73K' n T K 0)⁻¹ (min (thm73_c72 n T K) ((thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K)))

private noncomputable def thm73_ρ₃_val (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  min (thm73_p72_ρ₀ n T K / thm73_C_Gchi n T hn hT K)
    (thm73_min_lower n T K / (2 * max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K)))

private lemma thm73_Kmax_ge_one (n T : ℕ) (K : W7b.ConstPackage) (m : ℕ) :
    1 ≤ thm73_Kmax n T K m :=
  ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (Nat.zero_le m))).trans (le_max_left _ _)

private lemma thm73_R_mat_ge_one (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    1 ≤ thm73_R_mat n T hn hT K := by
  unfold thm73_R_mat thm73_C_GInv thm73_C_GInv_val
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hCGI1 : 1 ≤ max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
      (thm73_polyConst n T (thm73_R_inv n) * thm73_C_chi_max n T hT K) * (thm73_M_AInv n) ^ T) :=
    le_max_left _ _
  have hK1 : 1 ≤ thm73_Kmax n T K 1 := thm73_Kmax_ge_one n T K 1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hCGI1) hK1

private lemma thm73_ρ₃_val_pos (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    0 < thm73_ρ₃_val n T hn hT K := by
  have hsp := thm73_step5_uniform_spec n T hn hT K
  have hρ₀ := (thm73_p72_spec n T K).2.2.1
  have hc72 := thm73_c72_pos n T K
  have hcl2 := (thm73_l2_lgt2_spec n T K).2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hCG_pos : 0 < thm73_C_Gchi n T hn hT K := lt_of_lt_of_le hn_pos hsp.2.1
  have hK'0_pos : 0 < thm73K' n T K 0 := lt_of_lt_of_le zero_lt_one (thm73K'_seq n T K).2
  have hK'3_pos : 0 < thm73K' n T K 3 :=
    lt_of_lt_of_le zero_lt_one ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (by omega)))
  have hK1_pos : 0 < thm73_Kmax n T K 1 := lt_of_lt_of_le zero_lt_one (thm73_Kmax_ge_one n T K 1)
  have hLdd_pos : 0 < thm73_L_ddbar n T hn hT K := by unfold thm73_L_ddbar; positivity
  have hRmat_pos : 0 < thm73_R_mat n T hn hT K :=
    lt_of_lt_of_le zero_lt_one (thm73_R_mat_ge_one n T hn hT K)
  have hLdet_pos : 0 < thm73_L_det n T hn hT K := by
    unfold thm73_L_det
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hmin_pos : 0 < thm73_min_lower n T K := by
    unfold thm73_min_lower
    exact lt_min (inv_pos.mpr hK'0_pos) (lt_min hc72 (mul_pos (inv_pos.mpr hK'0_pos) (Real.sqrt_pos.mpr hcl2)))
  have hLmax_pos : 0 < max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K) :=
    lt_of_lt_of_le hLdd_pos (le_max_left _ _)
  unfold thm73_ρ₃_val
  exact lt_min (div_pos hρ₀.1 hCG_pos) (div_pos hmin_pos (by positivity))

private noncomputable def thm73_ρ₃ (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  thm73_ρ₃_val n T hn hT K

private theorem thm73_ρ₃_spec (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    0 < thm73_ρ₃ n T hn hT K ∧
    thm73_ρ₃ n T hn hT K ≤ thm73_p72_ρ₀ n T K / thm73_C_Gchi n T hn hT K :=
  ⟨thm73_ρ₃_val_pos n T hn hT K, min_le_left _ _⟩

private lemma thm73_G0_maps {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage)
    (h1T : 1 ≤ T) {G0 : Cn n → Cn n} (hG0_diff : Differentiable ℂ G0) (hG0_0 : G0 0 = 0)
    (hG_ct : W7b.CTnorm T (closedPolydiscR n 2) G0 ≤ thm73_C_Gchi n T hn hT K / (n : ℝ))
    {z : Cn n} (hz : z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT K)) :
    G0 z ∈ closedPolydiscR n (thm73_p72_ρ₀ n T K) ∧
    W7b.supNorm (G0 z) ≤ thm73_C_Gchi n T hn hT K * thm73_ρ₃ n T hn hT K := by
  let ρ₀ := thm73_p72_ρ₀ n T K
  let C_Gchi := thm73_C_Gchi n T hn hT K
  let ρ₃ := thm73_ρ₃ n T hn hT K
  have hp72 := thm73_p72_spec n T K
  have hρ₀ := hp72.2.2.1
  have hρ₃_spec := thm73_ρ₃_spec n T hn hT K
  have hsp5 := thm73_step5_uniform_spec n T hn hT K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hCG_pos : 0 < C_Gchi := lt_of_lt_of_le hn_pos hsp5.2.1
  have hC2 : (2 : ℝ) ≤ C_Gchi := le_trans (by exact_mod_cast hn) hsp5.2.1
  have hρ₃_le_2 : ρ₃ ≤ 2 := by
    have h1 : ρ₀ / C_Gchi ≤ 1 / 4 := by
      rw [div_le_iff₀ hCG_pos]; nlinarith [hρ₀.2]
    linarith [hρ₃_spec.2]
  have hz2 : z ∈ closedPolydiscR n 2 := W7b.closedPolydiscR_mono hρ₃_le_2 hz
  have hC1_le : W7b.C1seminorm (closedPolydiscR n 2) G0 ≤ C_Gchi / (n : ℝ) :=
    (W7b.C1seminorm_le_CTnorm h1T _ G0).trans hG_ct
  have hmv := W7b.supNorm_sub_le_C1seminorm_closedPolydiscR hG0_diff hz2
    (W7b.zero_mem_closedPolydiscR (by norm_num : (0 : ℝ) ≤ 2))
  simp only [hG0_0, sub_zero] at hmv
  have hnC1 : (n : ℝ) * W7b.C1seminorm (closedPolydiscR n 2) G0 ≤ C_Gchi := by
    calc (n : ℝ) * W7b.C1seminorm (closedPolydiscR n 2) G0
        ≤ (n : ℝ) * (C_Gchi / (n : ℝ)) := mul_le_mul_of_nonneg_left hC1_le hn_pos.le
      _ = C_Gchi := mul_div_cancel₀ C_Gchi hn_pos.ne'
  have hsup_z : W7b.supNorm z ≤ ρ₃ := W7b.supNorm_le_of_mem_closedPolydiscR hρ₃_spec.1.le hz
  have hsup_G : W7b.supNorm (G0 z) ≤ C_Gchi * ρ₃ :=
    hmv.trans (mul_le_mul hnC1 hsup_z (Catlin.Cited.cnSupNorm_nonneg z) hCG_pos.le)
  have hsup_ρ₀ : W7b.supNorm (G0 z) ≤ ρ₀ := by
    calc W7b.supNorm (G0 z) ≤ C_Gchi * ρ₃ := hsup_G
      _ ≤ C_Gchi * (ρ₀ / C_Gchi) := mul_le_mul_of_nonneg_left hρ₃_spec.2 hCG_pos.le
      _ = ρ₀ := mul_div_cancel₀ ρ₀ hCG_pos.ne'
  exact ⟨(W7b.mem_closedPolydiscR_iff_supNorm_le hρ₀.1.le).mpr hsup_ρ₀, hsup_G⟩

private lemma thm73_step6_ddbar_osc {n T v p : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {Λ_ext : _root_.List ℝ} {ε : ℝ} {K : W7b.ConstPackage}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext (thm73K' n T K) ε)
    {Lθ : VField n} (hLθ_smooth : ContDiffOn ℝ ∞ Lθ (thm73_p72_Uθ n T K))
    (hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ thm73_p72_Uθ n T K,
      ‖wirt α β (Lθ.coeff k) w‖ ≤ thm73_p72_K'' n T K (midxAbs α + midxAbs β))
    {vIdx : Fin n} (_hvIdx : vIdx = ⟨v, res.hvn⟩)
    {G0 : Cn n → Cn n} (hadm_G0 : W7b.AdmissibleMap vIdx G0)
    (hG_ct : W7b.CTnorm T (closedPolydiscR n 2) G0 ≤ thm73_C_Gchi n T hn hT K / (n : ℝ))
    {k : Fin n} (hk1 : 1 ≤ k.val) (hkv : k.val ≤ v)
    {z : Cn n} (hz : z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT K)) :
    let rT1 : Cn n → ℝ := res.s1 ∘ G0
    let LT : Fin n → VField n := fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)
    ‖CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z -
     CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0‖ ≤
      thm73_L_ddbar n T hn hT K * thm73_ρ₃ n T hn hT K := by
  intro rT1 LT
  let ρ₀ := thm73_p72_ρ₀ n T K
  let U_θ := thm73_p72_Uθ n T K
  let C_Gchi := thm73_C_Gchi n T hn hT K
  let ρ₃ := thm73_ρ₃ n T hn hT K
  have hp72 := thm73_p72_spec n T K
  have hρ₀ := hp72.2.2.1
  have hU_open : IsOpen U_θ := hp72.2.2.2.1
  have hU_unit : U_θ ⊆ unitPolydisc n := hp72.2.2.2.2.1
  have hρ₀_sub : closedPolydiscR n ρ₀ ⊆ U_θ := hp72.2.2.2.2.2.1
  have hρ₀_unit : closedPolydiscR n ρ₀ ⊆ unitPolydisc n := hρ₀_sub.trans hU_unit
  have hρ₃_pos : 0 < ρ₃ := (thm73_ρ₃_spec n T hn hT K).1
  have hBi_G0 : IsBiholomorphOn G0 Set.univ Set.univ := hadm_G0.isBiholomorphOn_univ
  have hGz := thm73_G0_maps hn hT K (by omega) hadm_G0.differentiable hadm_G0.map_zero hG_ct hz
  have hpb_eq : ∀ u ∈ closedPolydiscR n ρ₃,
      CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) u =
        leviAt (cplx res.s1) (G0 u) ((W7b.sharpFieldOf v res.L Lθ k) (G0 u))
          ((W7b.sharpFieldOf v res.L Lθ k) (G0 u)) := by
    intro u hu
    have hGu_unit : G0 u ∈ unitPolydisc n :=
      hρ₀_unit (thm73_G0_maps hn hT K (by omega) hadm_G0.differentiable hadm_G0.map_zero hG_ct hu).1
    have hs1_c2 : ContDiffAt ℝ 2 (cplx res.s1) (G0 u) :=
      (res.smooth_s1.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds hGu_unit)).of_le (by simp)
    have hcomp : cplx rT1 = (cplx res.s1) ∘ G0 := rfl
    rw [hcomp, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar,
      CVField.pullback_ddbar hBi_G0 _ _ (Set.mem_univ u) hs1_c2]
    simp [CVField.ddbar, CVField.ofHol, CVField.ofBar, leviAt]
  have h0_ρ₃ : (0 : Cn n) ∈ closedPolydiscR n ρ₃ := W7b.zero_mem_closedPolydiscR hρ₃_pos.le
  rw [hpb_eq z hz, hpb_eq 0 h0_ρ₃, hadm_G0.map_zero]
  let L := W7b.sharpFieldOf v res.L Lθ k
  let φ : Cn n → ℂ := fun w => ∑ i : Fin n, ∑ j : Fin n,
    dz i (dzbar j (cplx res.s1)) w * L.coeff i w * conj (L.coeff j w)
  have hφ_eq : ∀ w : Cn n, leviAt (cplx res.s1) w (L w) (L w) = φ w := fun _ => rfl
  rw [hφ_eq (G0 z), hφ_eq 0]
  have hs1_U : ContDiffOn ℝ ∞ (cplx res.s1) U_θ := res.smooth_s1.cplx.mono hU_unit
  have hL_sm : ContDiffOn ℝ ∞ L U_θ := by
    by_cases hkeq : k.val = v
    · simp [L, W7b.sharpFieldOf, hkeq]; exact hLθ_smooth
    · simp only [L, W7b.sharpFieldOf, hkeq, ↓reduceIte]
      exact (res.smooth_L k hk1 (Nat.lt_of_le_of_ne hkv hkeq)).mono hU_unit
  have hL_bd : ∀ m : Fin n, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ 1 →
      ∀ w ∈ U_θ, ‖wirt α β (L.coeff m) w‖ ≤ thm73_Kmax n T K 1 := by
    intro m α β hord w hw
    by_cases hkeq : k.val = v
    · simp only [L, W7b.sharpFieldOf, hkeq, ↓reduceIte]
      exact (hLθ_bound m α β w hw).trans ((thm73_p72_K''_le_mono n T K hord).trans (le_max_right _ _))
    · simp only [L, W7b.sharpFieldOf, hkeq, ↓reduceIte]
      exact (res.s1_bound_b k m hk1 (Nat.lt_of_le_of_ne hkv hkeq) α β w (hU_unit hw)).trans
        (((thm73K'_seq n T K).1 hord).trans (le_max_left _ _))
  have hterm_sm : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun w => dz i (dzbar j (cplx res.s1)) w * L.coeff i w * conj (L.coeff j w)) U_θ :=
    fun i j => (((hs1_U.dzbar hU_open j).dz hU_open i).mul ((VField.contDiffOn_iff_coeff L U_θ).mp hL_sm i)).mul
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn ((VField.contDiffOn_iff_coeff L U_θ).mp hL_sm j))
  have hφ_sm : ContDiffOn ℝ ∞ φ U_θ :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hterm_sm i j
  have hK₁_nn : 0 ≤ thm73_Kmax n T K 1 := zero_le_one.trans (thm73_Kmax_ge_one n T K 1)
  have hKs3_nn : 0 ≤ thm73K' n T K 3 :=
    zero_le_one.trans ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (by omega)))
  let M₁_φ : ℝ := (n : ℝ) ^ 2 * 4 * thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2
  have hφ_wirt : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ 1 →
      ∀ w ∈ closedPolydiscR n ρ₀, ‖wirt α β φ w‖ ≤ M₁_φ := by
    intro α β hord w hw
    have hwU : w ∈ U_θ := hρ₀_sub hw
    have hw_unit : w ∈ unitPolydisc n := hU_unit hwU
    rw [wirt_sum_on α β Finset.univ
      (fun i _ => ContDiffOn.sum fun j _ => hterm_sm i j) hU_open (by simp) hwU]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖wirt α β (fun y => ∑ j : Fin n,
          dz i (dzbar j (cplx res.s1)) y * L.coeff i y * conj (L.coeff j y)) w‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, 4 * thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [wirt_sum_on α β Finset.univ (fun j _ => hterm_sm i j) hU_open (by simp) hwU]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hsm1 := (hs1_U.dzbar hU_open j).dz hU_open i
          have hsm2 := (VField.contDiffOn_iff_coeff L U_θ).mp hL_sm i
          have hsm3 : ContDiffOn ℝ ∞ (fun y => conj (L.coeff j y)) U_θ :=
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
              ((VField.contDiffOn_iff_coeff L U_θ).mp hL_sm j)
          have hm3 := thm73_wirt_mul3_bound hU_open hsm1 hsm2 hsm3 α β hwU hKs3_nn hK₁_nn hK₁_nn
            (fun μ ν hμ hν => by
              have hle : midxAbs μ + midxAbs ν ≤ 1 :=
                (Nat.add_le_add (Finset.sum_le_sum fun s _ => hμ s)
                  (Finset.sum_le_sum fun s _ => hν s)).trans hord
              rw [wirt_dz_on i μ ν (hs1_U.dzbar hU_open j) hU_open (by simp) hwU,
                wirt_dzbar_on j (μ + Pi.single i 1) ν hs1_U hU_open (by simp) hwU]
              have hle3 : midxAbs (μ + Pi.single i 1) + midxAbs (ν + Pi.single j 1) ≤ 3 := by
                rw [thm73_midxAbs_add_eq, thm73_midxAbs_add_eq,
                  Catlin.Standard.Holomorphic.midxAbs_single_nat,
                  Catlin.Standard.Holomorphic.midxAbs_single_nat]
                omega
              exact (res.s1_bound_s ⟨0, res.n_pos⟩ (Or.inl rfl) _ _ w hw_unit).trans
                ((thm73K'_seq n T K).1 hle3))
            (fun μ ν hμ hν => hL_bd i μ ν
              ((Nat.add_le_add (Finset.sum_le_sum fun s _ => hμ s)
                (Finset.sum_le_sum fun s _ => hν s)).trans hord) w hwU)
            (fun μ ν hμ hν => by
              have hle' : midxAbs μ + midxAbs ν ≤ 1 :=
                (Nat.add_le_add (Finset.sum_le_sum fun s _ => hμ s)
                  (Finset.sum_le_sum fun s _ => hν s)).trans hord
              have hle : midxAbs ν + midxAbs μ ≤ 1 := Nat.add_comm (midxAbs μ) (midxAbs ν) ▸ hle'
              have hsm2_j := (VField.contDiffOn_iff_coeff L U_θ).mp hL_sm j
              rw [wirt_conj_on μ ν hsm2_j hU_open (by simp) hwU, Complex.norm_conj]
              exact hL_bd j ν μ hle w hwU)
          have h4pow : (4 : ℝ) ^ (midxAbs α + midxAbs β) ≤ 4 := by
            calc (4 : ℝ) ^ (midxAbs α + midxAbs β) ≤ (4 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hord
              _ = 4 := by norm_num
          exact hm3.trans (by
            calc (4 : ℝ) ^ (midxAbs α + midxAbs β) * thm73K' n T K 3 * thm73_Kmax n T K 1 * thm73_Kmax n T K 1
                = (4 : ℝ) ^ (midxAbs α + midxAbs β) * (thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2) := by ring
              _ ≤ 4 * (thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right h4pow (by positivity)
              _ = 4 * thm73K' n T K 3 * (thm73_Kmax n T K 1) ^ 2 := by ring)
      _ = M₁_φ := by simp [M₁_φ]; ring
  have hM₁_φ_nn : 0 ≤ M₁_φ := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) hKs3_nn) (sq_nonneg _)
  have hosc := thm73_norm_sub_zero_le_of_dz_dzbar hρ₀.1.le hU_open hρ₀_sub hφ_sm hM₁_φ_nn
    (fun s w hw => by rw [← wirt_unitMidx_left]; exact hφ_wirt (unitMidx s) 0 (by simp) w hw)
    (fun s w hw => by rw [← wirt_unitMidx_right]; exact hφ_wirt 0 (unitMidx s) (by simp) w hw)
    hGz.1
  exact hosc.trans (by
    unfold thm73_L_ddbar
    calc 2 * (n : ℝ) * M₁_φ * W7b.supNorm (G0 z)
        ≤ 2 * (n : ℝ) * M₁_φ * (C_Gchi * ρ₃) := mul_le_mul_of_nonneg_left hGz.2 (by positivity)
      _ = 2 * (n : ℝ) * M₁_φ * C_Gchi * ρ₃ := by ring)

private lemma thm73_step6_det_osc {n T v p : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {Λ_ext : _root_.List ℝ} {ε : ℝ} {K : W7b.ConstPackage}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext (thm73K' n T K) ε)
    {Lθ : VField n} (hLθ_smooth : ContDiffOn ℝ ∞ Lθ (thm73_p72_Uθ n T K))
    (hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ thm73_p72_Uθ n T K,
      ‖wirt α β (Lθ.coeff k) w‖ ≤ thm73_p72_K'' n T K (midxAbs α + midxAbs β))
    {vIdx : Fin n} (_hvIdx : vIdx = ⟨v, res.hvn⟩)
    {G0 G0Inv : Cn n → Cn n}
    (hadm_G0 : W7b.AdmissibleMap vIdx G0) (hadm_G0Inv : W7b.AdmissibleMap vIdx G0Inv)
    (hleft_G0 : Function.LeftInverse G0Inv G0) (hright_G0 : Function.RightInverse G0Inv G0)
    (hG_ct : W7b.CTnorm T (closedPolydiscR n 2) G0 ≤ thm73_C_Gchi n T hn hT K / (n : ℝ))
    (hGInv_ct : W7b.CTnorm T (closedPolydiscR n 2) G0Inv ≤ thm73_C_GInv n T hn hT K)
    {q : ℕ} (hq : q < n) (hqv : q ≤ v)
    {z : Cn n} (hz : z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT K)) :
    let LT : Fin n → VField n := fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)
    ‖(leviSubmatrix LT q hq z).det - (leviSubmatrix LT q hq 0).det‖ ≤
      thm73_L_det n T hn hT K * thm73_ρ₃ n T hn hT K := by
  intro LT
  let ρ₀ := thm73_p72_ρ₀ n T K
  let U_θ := thm73_p72_Uθ n T K
  let C_Gchi := thm73_C_Gchi n T hn hT K
  let C_GInv := thm73_C_GInv n T hn hT K
  let ρ₃ := thm73_ρ₃ n T hn hT K
  let R_mat := thm73_R_mat n T hn hT K
  have hp72 := thm73_p72_spec n T K
  have hρ₀ := hp72.2.2.1
  have hU_open : IsOpen U_θ := hp72.2.2.2.1
  have hU_unit : U_θ ⊆ unitPolydisc n := hp72.2.2.2.2.1
  have hρ₀_sub : closedPolydiscR n ρ₀ ⊆ U_θ := hp72.2.2.2.2.2.1
  have hρ₀_le2 : ρ₀ ≤ 2 := by linarith [hρ₀.2]
  have h0_ρ₀ : (0 : Cn n) ∈ closedPolydiscR n ρ₀ := W7b.zero_mem_closedPolydiscR hρ₀.1.le
  have hsp5 := thm73_step5_uniform_spec n T hn hT K
  have hCGI_pos : 0 < C_GInv := hsp5.2.2
  have hRmat_1 : 1 ≤ R_mat := thm73_R_mat_ge_one n T hn hT K
  have hK₁_nn : 0 ≤ thm73_Kmax n T K 1 := zero_le_one.trans (thm73_Kmax_ge_one n T K 1)
  have hGz := thm73_G0_maps hn hT K (by omega) hadm_G0.differentiable hadm_G0.map_zero hG_ct hz
  have hLT_bd_diff : ∀ a b : Fin q,
      ‖leviSubmatrix LT q hq z a b‖ ≤ R_mat ∧
      ‖leviSubmatrix LT q hq 0 a b‖ ≤ R_mat ∧
      ‖leviSubmatrix LT q hq z a b - leviSubmatrix LT q hq 0 a b‖ ≤
        2 * (n : ℝ) * (2 * R_mat) * (C_Gchi * ρ₃) := by
    intro a b
    let k : Fin n := ⟨a.val + 1, by omega⟩
    let i : Fin n := ⟨b.val + 1, by omega⟩
    have hk1 : 1 ≤ k.val := by simp [k]
    have hkv : k.val ≤ v := by simp [k]; omega
    let F : Cn n → ℂ := fun w =>
      ∑ m : Fin n, dz m (fun y => G0Inv y i) w * (W7b.sharpFieldOf v res.L Lθ k).coeff m w
    have hcoeff_eq : ∀ u : Cn n, (LT k).coeff i u = F (G0 u) := fun u =>
      VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
        hadm_G0.differentiable.differentiableOn hadm_G0Inv.differentiable.differentiableOn
        (Set.mapsTo_univ _ _) (fun y _ => hleft_G0 y) (fun y _ => hright_G0 y)
        (W7b.sharpFieldOf v res.L Lθ k) i (Set.mem_univ u)
    have hGInv_i_diff : Differentiable ℂ (fun y : Cn n => G0Inv y i) :=
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hadm_G0Inv.differentiable
    have hGInv_i_cd : ContDiffOn ℝ ∞ (fun y : Cn n => G0Inv y i) U_θ :=
      (hGInv_i_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl).mono (Set.subset_univ _)
    have hL_sm : ContDiffOn ℝ ∞ (W7b.sharpFieldOf v res.L Lθ k) U_θ := by
      by_cases hkeq : k.val = v
      · simp [W7b.sharpFieldOf, hkeq]; exact hLθ_smooth
      · simp only [W7b.sharpFieldOf, hkeq, ↓reduceIte]
        exact (res.smooth_L k hk1 (Nat.lt_of_le_of_ne hkv hkeq)).mono hU_unit
    have hL_bd : ∀ m : Fin n, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ 1 →
        ∀ w ∈ U_θ, ‖wirt α β ((W7b.sharpFieldOf v res.L Lθ k).coeff m) w‖ ≤ thm73_Kmax n T K 1 := by
      intro m α β hord w hw
      by_cases hkeq : k.val = v
      · simp only [W7b.sharpFieldOf, hkeq, ↓reduceIte]
        exact (hLθ_bound m α β w hw).trans ((thm73_p72_K''_le_mono n T K hord).trans (le_max_right _ _))
      · simp only [W7b.sharpFieldOf, hkeq, ↓reduceIte]
        exact (res.s1_bound_b k m hk1 (Nat.lt_of_le_of_ne hkv hkeq) α β w (hU_unit hw)).trans
          (((thm73K'_seq n T K).1 hord).trans (le_max_left _ _))
    have hterm_sm : ∀ m : Fin n,
        ContDiffOn ℝ ∞ (fun w => dz m (fun y => G0Inv y i) w *
          (W7b.sharpFieldOf v res.L Lθ k).coeff m w) U_θ := fun m =>
      (hGInv_i_cd.dz hU_open m).mul ((VField.contDiffOn_iff_coeff _ U_θ).mp hL_sm m)
    have hF_sm : ContDiffOn ℝ ∞ F U_θ := ContDiffOn.sum fun m _ => hterm_sm m
    have hdzG_bd : ∀ m : Fin n, ∀ μ ν : Fin n → ℕ, midxAbs μ + midxAbs ν ≤ 1 →
        ∀ w ∈ closedPolydiscR n ρ₀, ‖wirt μ ν (dz m (fun y => G0Inv y i)) w‖ ≤ C_GInv := by
      intro m μ ν hord w hw
      have hwU : w ∈ U_θ := hρ₀_sub hw
      have hw2 : w ∈ closedPolydiscR n 2 := W7b.closedPolydiscR_mono hρ₀_le2 hw
      rw [wirt_dz_on m μ ν hGInv_i_cd hU_open (by simp) hwU]
      by_cases hν0 : ν = 0
      · subst hν0
        have hord' : midxAbs (μ + Pi.single m 1) ≤ T := by
          rw [thm73_midxAbs_add_eq, Catlin.Standard.Holomorphic.midxAbs_single_nat]
          simp at hord; omega
        exact (W7b.norm_wirt_le_CTnorm_closedPolydiscR hadm_G0Inv.differentiable hord' hw2
          (i := i)).trans hGInv_ct
      · rw [Catlin.wirt_eq_zero_of_dzbar_ne_zero isOpen_univ hGInv_i_diff.differentiableOn hν0
          (Set.mem_univ w), norm_zero]
        exact hCGI_pos.le
    have hF_0 : ∀ w ∈ closedPolydiscR n ρ₀, ‖F w‖ ≤ R_mat := fun w hw => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m : Fin n, ‖dz m (fun y => G0Inv y i) w * (W7b.sharpFieldOf v res.L Lθ k).coeff m w‖
          ≤ ∑ _m : Fin n, C_GInv * thm73_Kmax n T K 1 := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul]
            have h1 := hdzG_bd m 0 0 (by simp) w hw
            have h2 := hL_bd m 0 0 (by simp) w (hρ₀_sub hw)
            simp only [wirt_zero] at h1 h2
            exact mul_le_mul h1 h2 (norm_nonneg _) hCGI_pos.le
        _ = R_mat := by simp [R_mat, thm73_R_mat]; ring
    have hF_1 : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ 1 →
        ∀ w ∈ closedPolydiscR n ρ₀, ‖wirt α β F w‖ ≤ 2 * R_mat := by
      intro α β hord w hw
      have hwU : w ∈ U_θ := hρ₀_sub hw
      rw [wirt_sum_on α β Finset.univ (fun m _ => hterm_sm m) hU_open (by simp) hwU]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m : Fin n, ‖wirt α β (fun y => dz m (fun u => G0Inv u i) y *
            (W7b.sharpFieldOf v res.L Lθ k).coeff m y) w‖
          ≤ ∑ _m : Fin n, 2 * (C_GInv * thm73_Kmax n T K 1) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hm2 := thm73_wirt_mul_bound hU_open (hGInv_i_cd.dz hU_open m)
              ((VField.contDiffOn_iff_coeff _ U_θ).mp hL_sm m) α β hwU hCGI_pos.le hK₁_nn
              (fun μ ν hμ hν => hdzG_bd m μ ν
                ((Nat.add_le_add (Finset.sum_le_sum fun s _ => hμ s)
                  (Finset.sum_le_sum fun s _ => hν s)).trans hord) w hw)
              (fun μ ν hμ hν => hL_bd m μ ν
                ((Nat.add_le_add (Finset.sum_le_sum fun s _ => hμ s)
                  (Finset.sum_le_sum fun s _ => hν s)).trans hord) w hwU)
            have h2p : (2 : ℝ) ^ (midxAbs α + midxAbs β) ≤ 2 := by
              calc (2 : ℝ) ^ (midxAbs α + midxAbs β) ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hord
                _ = 2 := by norm_num
            calc ‖wirt α β (fun y => dz m (fun u => G0Inv u i) y *
                  (W7b.sharpFieldOf v res.L Lθ k).coeff m y) w‖
                ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * C_GInv * thm73_Kmax n T K 1 := hm2
              _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * (C_GInv * thm73_Kmax n T K 1) := by ring
              _ ≤ 2 * (C_GInv * thm73_Kmax n T K 1) := mul_le_mul_of_nonneg_right h2p (by positivity)
        _ = 2 * R_mat := by simp [R_mat, thm73_R_mat]; ring
    have h2R_nn : 0 ≤ 2 * R_mat := by linarith
    have hdiff_F := thm73_norm_sub_zero_le_of_dz_dzbar hρ₀.1.le hU_open hρ₀_sub hF_sm h2R_nn
      (fun s w hw => by rw [← wirt_unitMidx_left]; exact hF_1 (unitMidx s) 0 (by simp) w hw)
      (fun s w hw => by rw [← wirt_unitMidx_right]; exact hF_1 0 (unitMidx s) (by simp) w hw)
      hGz.1
    change ‖(LT k).coeff i z‖ ≤ R_mat ∧ ‖(LT k).coeff i 0‖ ≤ R_mat ∧
        ‖(LT k).coeff i z - (LT k).coeff i 0‖ ≤ 2 * (n : ℝ) * (2 * R_mat) * (C_Gchi * ρ₃)
    rw [hcoeff_eq z, hcoeff_eq 0, hadm_G0.map_zero]
    have hpref_nn : 0 ≤ 2 * (n : ℝ) * (2 * R_mat) := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n, mul_nonneg (Nat.cast_nonneg n) h2R_nn]
    exact ⟨hF_0 (G0 z) hGz.1, hF_0 0 h0_ρ₀, hdiff_F.trans (mul_le_mul_of_nonneg_left hGz.2 hpref_nn)⟩
  have hdetL := detLipschitz (leviSubmatrix LT q hq z) (leviSubmatrix LT q hq 0) hRmat_1
    (fun a b => (hLT_bd_diff a b).1) (fun a b => (hLT_bd_diff a b).2.1)
  have hCG_nn : 0 ≤ C_Gchi := le_trans (Nat.cast_nonneg n) hsp5.2.1
  have hρ₃_nn : 0 ≤ ρ₃ := (thm73_ρ₃_spec n T hn hT K).1.le
  have hsup_le : (((Finset.univ : Finset (Fin q × Fin q)).sup
      (fun p => ‖leviSubmatrix LT q hq z p.1 p.2 - leviSubmatrix LT q hq 0 p.1 p.2‖₊) : NNReal) : ℝ) ≤
      2 * (n : ℝ) * (2 * R_mat) * (C_Gchi * ρ₃) := by
    have hnn : 0 ≤ 2 * (n : ℝ) * (2 * R_mat) * (C_Gchi * ρ₃) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn_nn) (by linarith)) (mul_nonneg hCG_nn hρ₃_nn)
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro ab _
    rw [← NNReal.coe_le_coe]
    exact (hLT_bd_diff ab.1 ab.2).2.2
  have hpref_le : (q : ℝ) * (q.factorial : ℝ) * R_mat ^ (q - 1) ≤
      (n : ℝ) * (n.factorial : ℝ) * R_mat ^ (n - 1) := by
    have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq.le
    have hfact : (q.factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hq.le
    have hpow : R_mat ^ (q - 1) ≤ R_mat ^ (n - 1) :=
      pow_le_pow_right₀ hRmat_1 (Nat.sub_le_sub_right hq.le 1)
    exact mul_le_mul (mul_le_mul hqn hfact (by positivity) (by positivity)) hpow (by positivity) (by positivity)
  calc ‖(leviSubmatrix LT q hq z).det - (leviSubmatrix LT q hq 0).det‖
      ≤ (q : ℝ) * (q.factorial : ℝ) * R_mat ^ (q - 1) *
          (((Finset.univ : Finset (Fin q × Fin q)).sup
            (fun p => ‖leviSubmatrix LT q hq z p.1 p.2 - leviSubmatrix LT q hq 0 p.1 p.2‖₊) : NNReal) : ℝ) := hdetL
    _ ≤ (n : ℝ) * (n.factorial : ℝ) * R_mat ^ (n - 1) *
          (2 * (n : ℝ) * (2 * R_mat) * (C_Gchi * ρ₃)) := by
        have hsup_nn : 0 ≤ (((Finset.univ : Finset (Fin q × Fin q)).sup
            (fun p => ‖leviSubmatrix LT q hq z p.1 p.2 - leviSubmatrix LT q hq 0 p.1 p.2‖₊) : NNReal) : ℝ) :=
          NNReal.coe_nonneg _
        have hpref_nn : 0 ≤ (n : ℝ) * (n.factorial : ℝ) * R_mat ^ (n - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _)
        exact mul_le_mul hpref_le hsup_le hsup_nn hpref_nn
    _ = thm73_L_det n T hn hT K * ρ₃ := by unfold thm73_L_det; ring

private theorem thm73_step6_bounds_of_res {n T v p : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {Λ_ext : _root_.List ℝ} {ε : ℝ} {K : W7b.ConstPackage}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext (thm73K' n T K) ε)
    {Lθ : VField n} (hLθ_smooth : ContDiffOn ℝ ∞ Lθ (thm73_p72_Uθ n T K))
    (hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ thm73_p72_Uθ n T K,
      ‖wirt α β (Lθ.coeff k) w‖ ≤ thm73_p72_K'' n T K (midxAbs α + midxAbs β))
    {w_θ : C84.Word n}
    {A AInv : Matrix {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i}
        {i : Fin n // (⟨v, res.hvn⟩ : Fin n) ≤ i} ℂ}
    (hA_mul_inv : A * AInv = 1) (hAInv_mul : AInv * A = 1)
    {chiDiag : ℂ} (hchiDiag_ne : chiDiag ≠ 0) {chiShear : Cn n → ℂ}
    (hchi_poly : W7b.IsHolPolyFn chiShear) (hchi_0 : chiShear 0 = 0)
    (hchi_strict : ∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → chiShear z = chiShear w)
    (hG_ct : W7b.CTnorm T (closedPolydiscR n 2)
      (W7b.tailLinear ⟨v, res.hvn⟩ A ∘ W7b.coordShear ⟨v, res.hvn⟩ chiDiag chiShear) ≤
      thm73_C_Gchi n T hn hT K / (n : ℝ))
    (hGInv_ct : W7b.CTnorm T (closedPolydiscR n 2)
      (W7b.coordShearInv ⟨v, res.hvn⟩ chiDiag chiShear ∘ W7b.tailLinear ⟨v, res.hvn⟩ AInv) ≤
      thm73_C_GInv n T hn hT K)
    (h0_l2 : w_θ.length = 2 →
      let vIdx : Fin n := ⟨v, res.hvn⟩
      let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
      let rT1 : Cn n → ℝ := res.s1 ∘ G0
      let LT : Fin n → VField n := fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)
      thm73_c72 n T K ≤
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
      (thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K) ≤
        ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt res.hpv res.hvn) 0).det‖) :
    let vIdx : Fin n := ⟨v, res.hvn⟩
    let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
    let rT1 : Cn n → ℝ := res.s1 ∘ G0
    let LT : Fin n → VField n := fun j => VField.pullback G0 (W7b.sharpFieldOf v res.L Lθ j)
    let ρ₃ : ℝ := thm73_ρ₃ n T hn hT K
    (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ closedPolydiscR n ρ₃,
      (2 : ℝ)⁻¹ * (thm73K' n T K 0)⁻¹ ≤
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z).re) ∧
    (w_θ.length = 2 → ∀ z ∈ closedPolydiscR n ρ₃,
      (2 : ℝ)⁻¹ * thm73_c72 n T K ≤
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z).re) ∧
    (2 < w_θ.length → ∀ z ∈ closedPolydiscR n ρ₃,
      (2 : ℝ)⁻¹ * (thm73K' n T K 0)⁻¹ ≤
        ‖(leviSubmatrix LT p (by have := res.hpv; have := res.hvn; omega) z).det‖) ∧
    ((hl2 : w_θ.length = 2) → ∀ z ∈ closedPolydiscR n ρ₃,
      (2 : ℝ)⁻¹ * ((thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K)) ≤
        ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt res.hpv res.hvn) z).det‖) := by
  intro vIdx G0 rT1 LT ρ₃
  let G0Inv : Cn n → Cn n := W7b.coordShearInv vIdx chiDiag chiShear ∘ W7b.tailLinear vIdx AInv
  have hisUnitA : IsUnit A := ⟨⟨A, AInv, hA_mul_inv, hAInv_mul⟩, rfl⟩
  have hadm_Γ := W7b.AdmissibleMap.tailLinear_of_isUnit vIdx hisUnitA
  have hadm_χ := W7b.AdmissibleMap.coordShear vIdx hchiDiag_ne hchi_poly hchi_0
    (fun z w hzw => hchi_strict z w fun i hi => hzw i hi)
  have hadm_G0 : W7b.AdmissibleMap vIdx G0 := hadm_Γ.comp hadm_χ.1
  have hleft_Γ : Function.LeftInverse (W7b.tailLinear vIdx AInv) (W7b.tailLinear vIdx A) := fun z => by
    change (W7b.tailLinear vIdx AInv ∘ W7b.tailLinear vIdx A) z = z
    rw [W7b.tailLinear_comp, hAInv_mul, W7b.tailLinear_one]; rfl
  have hright_Γ : Function.RightInverse (W7b.tailLinear vIdx AInv) (W7b.tailLinear vIdx A) := fun z => by
    change (W7b.tailLinear vIdx A ∘ W7b.tailLinear vIdx AInv) z = z
    rw [W7b.tailLinear_comp, hA_mul_inv, W7b.tailLinear_one]; rfl
  have hleft_χ := W7b.coordShear_leftInv vIdx hchiDiag_ne
    (fun z w hzw => hchi_strict z w fun i hi => hzw i hi)
  have hright_χ := W7b.coordShear_rightInv vIdx hchiDiag_ne
    (fun z w hzw => hchi_strict z w fun i hi => hzw i hi)
  have hleft_G0 : Function.LeftInverse G0Inv G0 := fun z => by
    simp only [G0Inv, G0, Function.comp_apply]; rw [hleft_Γ, hleft_χ]
  have hright_G0 : Function.RightInverse G0Inv G0 := fun z => by
    simp only [G0Inv, G0, Function.comp_apply]; rw [hright_χ, hright_Γ]
  have hadm_G0Inv : W7b.AdmissibleMap vIdx G0Inv := hadm_G0.inv_of_leftInv hleft_G0
  have hBi_G0 : IsBiholomorphOn G0 Set.univ Set.univ := hadm_G0.isBiholomorphOn_univ
  have hρ₃_pos : 0 < ρ₃ := (thm73_ρ₃_spec n T hn hT K).1
  have hLmax_pos : 0 < max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K) := by
    have hsp5 := thm73_step5_uniform_spec n T hn hT K
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hCG_pos : 0 < thm73_C_Gchi n T hn hT K := lt_of_lt_of_le hn_pos hsp5.2.1
    have hK'3_pos : 0 < thm73K' n T K 3 :=
      lt_of_lt_of_le zero_lt_one ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (by omega)))
    have hK1_pos : 0 < thm73_Kmax n T K 1 := lt_of_lt_of_le zero_lt_one (thm73_Kmax_ge_one n T K 1)
    have hLdd_pos : 0 < thm73_L_ddbar n T hn hT K := by unfold thm73_L_ddbar; positivity
    exact lt_of_lt_of_le hLdd_pos (le_max_left _ _)
  have hρ_le_min : ρ₃ ≤ thm73_min_lower n T K /
      (2 * max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K)) := min_le_right _ _
  have hLdd_rho3 : thm73_L_ddbar n T hn hT K * ρ₃ ≤ (2 : ℝ)⁻¹ * thm73_min_lower n T K := by
    calc thm73_L_ddbar n T hn hT K * ρ₃
        ≤ max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K) *
            (thm73_min_lower n T K /
              (2 * max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K))) :=
          mul_le_mul (le_max_left _ _) hρ_le_min hρ₃_pos.le hLmax_pos.le
      _ = (2 : ℝ)⁻¹ * thm73_min_lower n T K := by field_simp [hLmax_pos.ne']
  have hLdet_rho3 : thm73_L_det n T hn hT K * ρ₃ ≤ (2 : ℝ)⁻¹ * thm73_min_lower n T K := by
    calc thm73_L_det n T hn hT K * ρ₃
        ≤ max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K) *
            (thm73_min_lower n T K /
              (2 * max (thm73_L_ddbar n T hn hT K) (thm73_L_det n T hn hT K))) :=
          mul_le_mul (le_max_right _ _) hρ_le_min hρ₃_pos.le hLmax_pos.le
      _ = (2 : ℝ)⁻¹ * thm73_min_lower n T K := by field_simp [hLmax_pos.ne']
  have hmin_K : thm73_min_lower n T K ≤ (thm73K' n T K 0)⁻¹ := min_le_left _ _
  have hmin_c72 : thm73_min_lower n T K ≤ thm73_c72 n T K := (min_le_right _ _).trans (min_le_left _ _)
  have hmin_l2 : thm73_min_lower n T K ≤ (thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hkp z hz
    have hk_lt_v : k.val < v := Nat.lt_of_le_of_lt hkp res.hpv
    have hpb0 : CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0 =
        CVField.ddbar (cplx res.s1) (CVField.ofHol (res.L k)) (CVField.ofBar (res.L k)) 0 := by
      have hs1_c2 : ContDiffAt ℝ 2 (cplx res.s1) (G0 0) := by
        rw [hadm_G0.map_zero]
        exact (res.smooth_s1.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
      have hcomp : cplx rT1 = (cplx res.s1) ∘ G0 := rfl
      have hsharp : W7b.sharpFieldOf v res.L Lθ k = res.L k := by simp [W7b.sharpFieldOf, hk_lt_v.ne]
      rw [hcomp, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar,
        CVField.pullback_ddbar hBi_G0 _ _ (Set.mem_univ 0) hs1_c2, hadm_G0.map_zero, hsharp]
    have h0_ge : (thm73K' n T K 0)⁻¹ ≤
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0).re := by
      rw [hpb0]; exact res.s4_levi k hk1 hkp
    have hosc := (thm73_step6_ddbar_osc hn hT res hLθ_smooth hLθ_bound rfl hadm_G0 hG_ct hk1 hk_lt_v.le hz).trans
      (hLdd_rho3.trans (mul_le_mul_of_nonneg_left hmin_K (by norm_num)))
    have hre : (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0).re -
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z).re ≤
        ‖CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z -
         CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0‖ := by
      rw [norm_sub_rev]
      simpa [Complex.sub_re] using Complex.re_le_norm
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) 0 -
         CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z)
    linarith
  · intro hl2 z hz
    have h0 := (h0_l2 hl2).1
    have hv1 : 1 ≤ vIdx.val := by have := res.one_le_v; simpa [vIdx] using this
    have hosc := (thm73_step6_ddbar_osc hn hT res hLθ_smooth hLθ_bound rfl hadm_G0 hG_ct hv1 le_rfl hz).trans
      (hLdd_rho3.trans (mul_le_mul_of_nonneg_left hmin_c72 (by norm_num)))
    have hre : (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re -
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z).re ≤
        ‖CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z -
         CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0‖ := by
      rw [norm_sub_rev]
      simpa [Complex.sub_re] using Complex.re_le_norm
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0 -
         CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z)
    linarith
  · intro _ z hz
    have hp_lt_n : p < n := by have := res.hpv; have := res.hvn; omega
    have hmat0 : leviSubmatrix LT p hp_lt_n 0 = leviSubmatrix res.L p hp_lt_n 0 := by
      ext a b
      simp only [leviSubmatrix_apply]
      let k : Fin n := ⟨a.val + 1, by omega⟩
      let i : Fin n := ⟨b.val + 1, by omega⟩
      have hk_lt_v : k.val < v := by simp [k]; have := res.hpv; omega
      have hi_lt_v : i < vIdx := by change b.val + 1 < v; have := res.hpv; omega
      have hcoeff : (LT k).coeff i 0 =
          ∑ m : Fin n, dz m (fun y => G0Inv y i) (G0 0) * (W7b.sharpFieldOf v res.L Lθ k).coeff m (G0 0) :=
        VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
          hadm_G0.differentiable.differentiableOn hadm_G0Inv.differentiable.differentiableOn
          (Set.mapsTo_univ _ _) (fun y _ => hleft_G0 y) (fun y _ => hright_G0 y)
          (W7b.sharpFieldOf v res.L Lθ k) i (Set.mem_univ 0)
      have hGInv_fix : (fun y : Cn n => G0Inv y i) = fun y => y i := funext fun y => hadm_G0Inv.fix_lt i y hi_lt_v
      rw [hcoeff, hadm_G0.map_zero, hGInv_fix, Finset.sum_eq_single i]
      · have hdz_1 : dz i (fun y : Cn n => y i) 0 = 1 := by rw [dz_coord]; simp
        have hsharp : W7b.sharpFieldOf v res.L Lθ k = res.L k := by simp [W7b.sharpFieldOf, hk_lt_v.ne]
        rw [hdz_1, one_mul, hsharp]
      · intro m _ hmi
        have hdz_0 : dz m (fun y : Cn n => y i) 0 = 0 := by rw [dz_coord]; simp [hmi.symm]
        rw [hdz_0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have h0_ge : (thm73K' n T K 0)⁻¹ ≤ ‖(leviSubmatrix LT p hp_lt_n 0).det‖ := by
      rw [hmat0]; exact res.s4_det
    have hosc := (thm73_step6_det_osc hn hT res hLθ_smooth hLθ_bound rfl hadm_G0 hadm_G0Inv
      hleft_G0 hright_G0 hG_ct hGInv_ct (q := p) hp_lt_n (by have := res.hpv; omega) hz).trans
      (hLdet_rho3.trans (mul_le_mul_of_nonneg_left hmin_K (by norm_num)))
    have hsub := norm_sub_norm_le
      (leviSubmatrix LT p hp_lt_n 0).det (leviSubmatrix LT p hp_lt_n z).det
    rw [norm_sub_rev] at hsub
    linarith
  · intro hl2 z hz
    have h0_ge := (h0_l2 hl2).2
    have hosc := (thm73_step6_det_osc hn hT res hLθ_smooth hLθ_bound rfl hadm_G0 hadm_G0Inv
      hleft_G0 hright_G0 hG_ct hGInv_ct (q := p + 1)
      (Nat.lt_of_le_of_lt res.hpv res.hvn) res.hpv hz).trans
      (hLdet_rho3.trans (mul_le_mul_of_nonneg_left hmin_l2 (by norm_num)))
    have hsub := norm_sub_norm_le (leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt res.hpv res.hvn) 0).det
      (leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt res.hpv res.hvn) z).det
    rw [norm_sub_rev] at hsub
    linarith

private noncomputable def thm73_κ_valid (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  (thm73_ρ₃ n T hn hT K / 2) ^ T

private theorem thm73_κ_valid_mem (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    thm73_κ_valid n T hn hT K ∈ Set.Ioc (0 : ℝ) 1 := by
  have hρ₀ := (thm73_p72_spec n T K).2.2.1
  have hCG := (thm73_step5_uniform_spec n T hn hT K).2.1
  have hρ₃ := thm73_ρ₃_spec n T hn hT K
  have hCG_pos : 0 < thm73_C_Gchi n T hn hT K :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hCG
  have hρ₃_le_one : thm73_ρ₃ n T hn hT K ≤ 1 := by
    have h1 : thm73_p72_ρ₀ n T K / thm73_C_Gchi n T hn hT K ≤ 1 := by
      rw [div_le_one hCG_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [hρ₀.2]
    exact hρ₃.2.trans h1
  refine ⟨pow_pos (half_pos hρ₃.1) T, pow_le_one₀ (half_pos hρ₃.1).le ?_⟩
  linarith

private noncomputable def thm73_F73_aux (n T : ℕ) (K : W7b.ConstPackage) : W7b.ConstPackage :=
  if h : 2 ≤ n ∧ 2 ≤ T then
    let hn := h.1
    let hT := h.2
    let c_chi := thm73_c_chi n T hn hT K
    let C_Gchi := thm73_C_Gchi n T hn hT K
    let C_GInv := thm73_C_GInv n T hn hT K
    let ρ₃ := thm73_ρ₃ n T hn hT K
    let h5 := thm73_step5_uniform_spec n T hn hT K
    let h6 := thm73_ρ₃_spec n T hn hT K
    let hl := thm73_l2_lgt2_spec n T K
    let hCG_pos : 0 < C_Gchi := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) h5.2.1
    let htr := W7b.thm73Transport n T (K''_max := thm73_p72_K'' n T K) (thm73K'_seq n T K) (thm73_c72_pos n T K) hl.2.1
      hCG_pos h5.2.2 h6.1
    let hsc := W7b.thm73Scales n T K.B hCG_pos h5.1
    let C_tr := htr.choose
    let c_viii := htr.choose_spec.choose
    let C_viii := htr.choose_spec.choose_spec.choose
    let c_xi := htr.choose_spec.choose_spec.choose_spec.choose
    let C_xi := htr.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let htr_s := htr.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let C_ord := hsc.choose
    let C_iii := hsc.choose_spec.choose
    let c_iii := hsc.choose_spec.choose_spec.choose
    let hsc_s := hsc.choose_spec.choose_spec.choose_spec
    let κ := thm73_κ_valid n T hn hT K
    let hκ := thm73_κ_valid_mem n T hn hT K
    { B :=
        { C := C_tr
          C_pos := htr_s.1
          C_iii := C_iii
          c_iii := c_iii
          C_ord := C_ord
          C_x := 1
          c_viii := c_viii
          C_viii := C_viii
          c_xi := c_xi
          C_xi := C_xi
          one_le_C_iii := hsc_s.2.1
          c_iii_pos := hsc_s.2.2.1.1
          c_iii_le_one := hsc_s.2.2.1.2
          one_le_C_ord := hsc_s.1
          one_le_C_x := le_rfl
          c_viii_pos := htr_s.2.1.1
          c_viii_le_one := htr_s.2.1.2
          one_le_C_viii := htr_s.2.2.1
          c_xi_pos := htr_s.2.2.2.1.1
          c_xi_le_one := htr_s.2.2.2.1.2
          one_le_C_xi := htr_s.2.2.2.2.1 }
      hCx := rfl
      c_Pi := K.c_Pi * κ
      c_Pi_pos := mul_pos K.c_Pi_pos hκ.1
      c_Pi_le_one := (mul_le_mul K.c_Pi_le_one hκ.2 hκ.1.le zero_le_one).trans_eq (one_mul 1)
      c_piv := min K.c_piv (thm73_c72 n T K / 2)
      c_piv_pos := lt_min K.c_piv_pos (half_pos (thm73_c72_pos n T K)) }
  else K

private noncomputable def thm73_κ_fn_aux (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  if h : 2 ≤ n ∧ 2 ≤ T then thm73_κ_valid n T h.1 h.2 K else 1 / 2

private noncomputable def thm73_C_E_fn_aux (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  if h : 2 ≤ n ∧ 2 ≤ T then thm73_C_Gchi n T h.1 h.2 K else 1

private noncomputable def thm73_C_Q5_valid (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) : ℝ :=
  let hK'_pos : 0 ≤ thm73K' n T K T :=
    (zero_le_one.trans ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (Nat.zero_le T))))
  let hCG_nn : 0 ≤ thm73_C_Gchi n T hn hT K :=
    le_trans (Nat.cast_nonneg n) (thm73_step5_uniform_spec n T hn hT K).2.1
  (W7b.thm73Q5 n T hK'_pos hCG_nn).choose

private theorem thm73_C_Q5_valid_spec (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    1 ≤ thm73_C_Q5_valid n T hn hT K ∧
      ∀ {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
        {sys : ApproxBoundarySystemOnR R₀ S B p v}
        (st : W7b.thm73Setting S B p v R₀ R sys),
        S.T = T →
        st.K' S.T ≤ thm73K' n T K T →
        st.C_Gchi ≤ thm73_C_Gchi n T hn hT K →
        thm73_C_Q5_valid n T hn hT K * st.κ⁻¹ * Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4) ≤ 1 →
        ∀ α β : Fin n → ℕ,
          listWt st.Λ_ext (α + β) < 1 →
          ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖ ≤
            Real.rpow (S.delta st.Λ_ext) ((1 - listWt st.Λ_ext (α + β)) / 2) := by
  let hK'_pos : 0 ≤ thm73K' n T K T :=
    (zero_le_one.trans ((thm73K'_seq n T K).2.trans ((thm73K'_seq n T K).1 (Nat.zero_le T))))
  let hCG_nn : 0 ≤ thm73_C_Gchi n T hn hT K :=
    le_trans (Nat.cast_nonneg n) (thm73_step5_uniform_spec n T hn hT K).2.1
  exact (W7b.thm73Q5 n T hK'_pos hCG_nn).choose_spec

private noncomputable def thm73_δ_core_aux (n T : ℕ) (K : W7b.ConstPackage) : ℝ :=
  if h : 2 ≤ n ∧ 2 ≤ T then
    let δ72 := thm73_p72_δ n T K
    let ε₁ := thm73_ε₁ n T K
    let ε₂ := thm73_ε₂ n T K
    let κ := thm73_κ_valid n T h.1 h.2 K
    let C_Q5 := thm73_C_Q5_valid n T h.1 h.2 K
    min δ72 (min ((min ε₁ ε₂) ^ 2) (min (κ ^ 5) ((κ / C_Q5) ^ (4 * T ^ n))))
  else 1 / 2


private theorem thm73_F73_c_Pi (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    (thm73_F73_aux n T K).c_Pi = K.c_Pi * thm73_κ_valid n T hn hT K := by
  simp only [thm73_F73_aux, hn, hT, and_self, ↓reduceDIte]

private theorem thm73_F73_c_piv (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    (thm73_F73_aux n T K).c_piv = min K.c_piv (thm73_c72 n T K / 2) := by
  simp only [thm73_F73_aux, hn, hT, and_self, ↓reduceDIte]

private theorem thm73_κ_fn_eq (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    thm73_κ_fn_aux n T K = thm73_κ_valid n T hn hT K := by
  simp only [thm73_κ_fn_aux, hn, hT, and_self, ↓reduceDIte]

private theorem thm73_C_E_fn_eq (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T) (K : W7b.ConstPackage) :
    thm73_C_E_fn_aux n T K = thm73_C_Gchi n T hn hT K := by
  simp only [thm73_C_E_fn_aux, hn, hT, and_self, ↓reduceDIte]

private lemma thm73_listRecip_append_eq {n v : ℕ} (_hvn : v < n)
    {Λ : _root_.List ℝ} (hlen : Λ.length = v) (lam_next : ℝ) (j : Fin n) :
    listRecip n (Λ ++ [lam_next]) j = 1 / W7b.tildeWeightOf Λ lam_next j := by
  by_cases hj : j.val < v
  · have hj_ext : j.val < (Λ ++ [lam_next]).length := by simp [hlen]; omega
    have hj_sys : j.val < Λ.length := hlen ▸ hj
    rw [listRecip_of_lt _ hj_ext, _root_.List.getElem_append_left hj_sys]
    simp [W7b.tildeWeightOf, hj_sys, one_div]
  · have hge : v ≤ j.val := not_lt.mp hj
    have hnj : ¬ j.val < Λ.length := by omega
    simp only [W7b.tildeWeightOf, hnj, ↓reduceDIte, one_div]
    by_cases heq : j.val = v
    · have hj_ext : j.val < (Λ ++ [lam_next]).length := by simp [hlen]; omega
      rw [listRecip_of_lt _ hj_ext]
      have hlen' : Λ.length = j.val := hlen.trans heq.symm
      simp [_root_.List.getElem_append_right hlen'.le, hlen']
    · have hge_ext : (Λ ++ [lam_next]).length ≤ j.val := by simp [hlen]; omega
      have hne : Λ ++ [lam_next] ≠ [] := by simp
      rw [listRecip_of_ge _ hne hge_ext]
      simp

private theorem thm73_transport_spec (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    ∀ {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
      {sys : ApproxBoundarySystemOnR R₀ S B p v}
      (st : W7b.thm73Setting S B p v R₀ R sys),
      S.T = T →
      (∀ m : ℕ, st.K' m ≤ thm73K' n T K m) →
      (∀ m : ℕ, st.K'' m ≤ thm73_p72_K'' n T K m) →
      thm73_c72 n T K ≤ st.c72 →
      thm73_c_l2 n T K ≤ st.c_l2 →
      st.C_Gchi ≤ thm73_C_Gchi n T hn hT K →
      st.C_GInv ≤ thm73_C_GInv n T hn hT K →
      thm73_ρ₃ n T hn hT K ≤ st.ρ₃ →
      ContDiffOn ℝ ∞ (st.rHat ⟨0, S.n_pos⟩) (polydiscR n R) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R)) ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.LHat k) (polydiscR n R)) ∧
      (∃ R₁_hat : Cn n → ℝ,
        ContDiffOn ℝ ∞ R₁_hat (polydiscR n R) ∧
        R₁_hat 0 = 0 ∧
        fderiv ℝ R₁_hat 0 = 0 ∧
        (∀ z ∈ polydiscR n R,
          st.rHat ⟨0, S.n_pos⟩ z =
            2 * (z ⟨0, S.n_pos⟩).re +
              (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) +
              R₁_hat z) ∧
        (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          wirt α 0 (cplx R₁_hat) 0 = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
          dz j (dzbar j (cplx R₁_hat)) 0 = 0) ∧
        (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ st.pPlus →
          midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
          wirt α 0 (dzbar j (cplx R₁_hat)) 0 = 0) ∧
        (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β (cplx R₁_hat) z‖ ≤ (thm73_F73_aux n T K).B.C (midxAbs α + midxAbs β))) ∧
      (∃ Rk_hat : Fin n → Cn n → ℝ,
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          ContDiffOn ℝ ∞ (Rk_hat k) (polydiscR n R)) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
          st.rHat k z = 2 * (z k).re + Rk_hat k z) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
            (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk_hat k)) 0 = 0) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          dz k (cplx (Rk_hat k)) 0 = 0) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
            ‖wirt α β (cplx (Rk_hat k)) z‖ ≤ (thm73_F73_aux n T K).B.C (midxAbs α + midxAbs β))) ∧
      (∀ (k i : Fin n), 1 ≤ k.val → k.val < v + 1 →
        ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β ((st.LHat k).coeff i) z‖ ≤ (thm73_F73_aux n T K).B.C (midxAbs α + midxAbs β)) ∧
      ((∀ k : Fin n, 1 ≤ k.val → k.val ≤ st.pPlus → ∀ z ∈ polydiscR n R,
          (thm73_F73_aux n T K).B.c_viii ≤
            (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ∧
          (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ≤ (thm73_F73_aux n T K).B.C_viii) ∧
        (∀ z ∈ polydiscR n R,
          (thm73_F73_aux n T K).B.c_viii ≤ ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ∧
          ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ≤ (thm73_F73_aux n T K).B.C_viii)) ∧
      ((∀ (i k : Fin n), 1 ≤ i.val → i.val < v + 1 →
          (k.val = 0 ∨ (st.pPlus + 1 ≤ k.val ∧ k.val < v + 1)) → k < i →
          ∀ z ∈ polydiscR n R, (st.LHat i).apply (cplx (st.rHat k)) z = 0) ∧
        (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ st.pPlus → 1 ≤ i.val → i.val < v + 1 → i ≠ j →
          ∀ z ∈ polydiscR n R,
            CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (CVField.ofHol (st.LHat i)) (CVField.ofBar (st.LHat j)) z = 0)) ∧
      ((∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          3 ≤ (st.wNext k).length) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          (st.wNext k).IsRangeWord (st.pPlus + 1) k.val) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          (st.wNext k).IsOrdered) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          1 ≤ (st.wNext k).countIdx k ∧
          (∑ μ : Fin n, if st.pPlus + 1 ≤ μ.val ∧ μ ≤ k then
              ((st.wNext k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          (thm73_F73_aux n T K).B.c_xi ≤
            ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (C84.Word.realize st.LHat (st.wNext k)) 0‖ ∧
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext k)) 0‖ ≤ (thm73_F73_aux n T K).B.C_xi) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
          st.rHat k z =
            C84.realPartChoice (st.useImNext k)
              (C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
                (C84.Word.realize st.LHat (st.wNext k).tail) z))) := by
  intro S B p v R₀ R sys st hS_T hK' hK'' hc72 hcl2 hCG hCGInv hρ₃
  have h5 := thm73_step5_uniform_spec n T hn hT K
  have h6 := thm73_ρ₃_spec n T hn hT K
  have hl := thm73_l2_lgt2_spec n T K
  have hCG_pos : 0 < thm73_C_Gchi n T hn hT K :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) h5.2.1
  let htr := W7b.thm73Transport n T (K''_max := thm73_p72_K'' n T K)
    (thm73K'_seq n T K) (thm73_c72_pos n T K) hl.2.1 hCG_pos h5.2.2 h6.1
  have htr_eq :
      (thm73_F73_aux n T K).B.C = htr.choose ∧
      (thm73_F73_aux n T K).B.c_viii = htr.choose_spec.choose ∧
      (thm73_F73_aux n T K).B.C_viii = htr.choose_spec.choose_spec.choose ∧
      (thm73_F73_aux n T K).B.c_xi = htr.choose_spec.choose_spec.choose_spec.choose ∧
      (thm73_F73_aux n T K).B.C_xi = htr.choose_spec.choose_spec.choose_spec.choose_spec.choose := by
    simp only [thm73_F73_aux, hn, hT, and_self, ↓reduceDIte]
  rw [htr_eq.1, htr_eq.2.1, htr_eq.2.2.1, htr_eq.2.2.2.1, htr_eq.2.2.2.2]
  exact htr.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
    st hS_T hK' hK'' hc72 hcl2 hCG hCGInv hρ₃

private theorem thm73_scales_spec (n T : ℕ) (hn : 2 ≤ n) (hT : 2 ≤ T)
    (K : W7b.ConstPackage) :
    ∀ {S : StandingData n} {p v : ℕ} {R₀ R : ℝ}
      {sys : ApproxBoundarySystemOnR R₀ S K.B p v}
      (st : W7b.thm73Setting S K.B p v R₀ R sys),
      S.T = T →
      st.C_Gchi ≤ thm73_C_Gchi n T hn hT K →
      thm73_c_chi n T hn hT K ≤ st.c_chi →
      Real.rpow S.δ₀ ((1 : ℝ) / 5) ≤ st.κ →
      (Real.rpow (S.delta (seqPlus S.T st.Λ_ext)) ((1 : ℝ) / 4) ≤ st.MPlus ⟨0, S.n_pos⟩ ∧
        ∀ j : Fin n, st.MPlus j ≤ 1) ∧
      (∀ j : Fin n, v ≤ j.val → st.MPlus j = st.MPlus st.vIdx) ∧
      (∀ i j : Fin n, i ≤ j → st.MPlus i ≤ (thm73_F73_aux n T K).B.C_ord * st.MPlus j) ∧
      (∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
        ‖dz j (fun w => st.ψNext w i) z‖ ≤ (thm73_F73_aux n T K).B.C_iii * st.MPlus j) ∧
      (∀ z ∈ polydiscR n R,
        (thm73_F73_aux n T K).B.c_iii * (∏ j : Fin n, st.MPlus j) ≤
          ‖(Catlin.holJacMatrix st.ψNext z).det‖ ∧
        ‖(Catlin.holJacMatrix st.ψNext z).det‖ ≤
          (thm73_F73_aux n T K).B.C_iii * (∏ j : Fin n, st.MPlus j)) := by
  intro S p v R₀ R sys st hS_T hCG hc_chi hκ
  have h5 := thm73_step5_uniform_spec n T hn hT K
  have hCG_pos : 0 < thm73_C_Gchi n T hn hT K :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) h5.2.1
  let hsc := W7b.thm73Scales n T K.B hCG_pos h5.1
  have hsc_eq :
      (thm73_F73_aux n T K).B.C_ord = hsc.choose ∧
      (thm73_F73_aux n T K).B.C_iii = hsc.choose_spec.choose ∧
      (thm73_F73_aux n T K).B.c_iii = hsc.choose_spec.choose_spec.choose := by
    simp only [thm73_F73_aux, hn, hT, and_self, ↓reduceDIte]
  rw [hsc_eq.1, hsc_eq.2.1, hsc_eq.2.2]
  exact hsc.choose_spec.choose_spec.choose_spec.2.2.2 st hS_T hCG hc_chi hκ

private lemma thm73_res_cast {n T₁ T₂ v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (hT : T₁ = T₂) (res : W7b.RescaledClass (n := n) T₁ v p Λ_ext K ε) :
    ∃ resT : W7b.RescaledClass (n := n) T₂ v p Λ_ext K ε,
      resT.rSys = res.rSys ∧ resT.L = res.L ∧ resT.w = res.w ∧ resT.useIm = res.useIm := by
  subst hT; exact ⟨res, rfl, rfl, rfl, rfl⟩

private lemma thm73_unitMidx_eq_single_iff {n : ℕ} {j k : Fin n} :
    unitMidx j = Pi.single k (1 : ℕ) ↔ j = k := by
  constructor
  · intro h
    have hc : (Pi.single j (1 : ℕ) : Fin n → ℕ) j = (Pi.single k (1 : ℕ) : Fin n → ℕ) j := congrFun h j
    by_contra hne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hc
    exact one_ne_zero hc
  · rintro rfl; rfl

private lemma thm73_contDiff_two_re {n : ℕ} (r : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w r).re)) := by
  have hfn : cplx (fun w : Cn n => 2 * (w r).re) =
      (fun w : Cn n => w r) + (fun w : Cn n => conj (w r)) := by
    funext w; apply Complex.ext
    · simp [cplx]; ring
    · simp [cplx]
  rw [hfn]
  have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
    ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)

private lemma thm73_contDiff_normSq {n : ℕ} (r : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w r‖ ^ 2)) := by
  have hfn : cplx (fun w : Cn n => ‖w r‖ ^ 2) =
      (fun w : Cn n => w r) * (fun w : Cn n => conj (w r)) := by
    funext w; simp [cplx, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hfn]
  have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
    ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  exact h1.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)

private lemma thm73_wirt_coord_at_zero {n : ℕ} (α β : Fin n → ℕ) (r : Fin n) :
    wirt α β (fun w : Cn n => w r) 0 = if α = Pi.single r 1 ∧ β = 0 then 1 else 0 := by
  have hdiff : Differentiable ℂ (fun w : Cn n => w r) :=
    (EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).differentiable
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = Pi.single r 1
    · subst hα
      have hu : Pi.single r (1 : ℕ) = unitMidx r := rfl
      rw [hu, wirt_unitMidx_left, dz_coord]; simp
    · by_cases hα0 : α = 0
      · subst hα0; simp [wirt_zero, hα]
      · obtain ⟨s, hαs⟩ : ∃ s : Fin n, α s ≠ 0 := by
          by_contra h0; push Not at h0; exact hα0 (funext h0)
        by_cases hsr : s = r
        · subst hsr
          let α' : Fin n → ℕ := α - Pi.single s 1
          have hα_eq : α = α' + Pi.single s 1 := by
            funext i; simp only [α', Pi.add_apply, Pi.sub_apply]
            by_cases his : i = s
            · subst his; simp; omega
            · simp [Pi.single_eq_of_ne his]
          have hα'_ne : α' ≠ 0 := fun h0 => hα (by simpa [h0] using hα_eq)
          have hcd : ContDiff ℝ ∞ (fun w : Cn n => w s) :=
            ((EuclideanSpace.proj s : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          have hdz1 : dz s (fun w : Cn n => w s) = fun _ => (1 : ℂ) := by
            funext y; rw [dz_coord]; simp
          rw [hα_eq, ← wirt_dz_on s α' 0 hcd.contDiffOn isOpen_univ (by simp) (Set.mem_univ 0),
            hdz1, Catlin.C87.wirt_const_apply]
          simp [hα'_ne]
        · have hcd : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
            ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          rw [thm73_wirt_eq_zero_of_dz_zero hcd (fun y => by rw [dz_coord]; simp [Ne.symm hsr]) hαs 0]
          simp [hα]
  · rw [Catlin.wirt_eq_zero_of_dzbar_ne_zero isOpen_univ hdiff.differentiableOn hβ (Set.mem_univ 0)]
    simp [hβ]

private lemma thm73_wirt_normSq_at_zero {n : ℕ} (α β : Fin n → ℕ) (r : Fin n) :
    wirt α β (cplx (fun w : Cn n => ‖w r‖ ^ 2)) 0 =
      if α = Pi.single r 1 ∧ β = Pi.single r 1 then 1 else 0 := by
  have hfn : cplx (fun w : Cn n => ‖w r‖ ^ 2) =
      (fun w : Cn n => w r) * (fun w : Cn n => conj (w r)) := by
    funext w; simp [cplx, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : ContDiffOn ℝ ∞ (fun w : Cn n => w r) Set.univ :=
    ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w r)) Set.univ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffOn.comp h1 (Set.mapsTo_univ _ _)
  rw [hfn, wirt_mul_on α β h1 h2 isOpen_univ (by simp) (Set.mem_univ 0)]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
    · rw [tsub_self, tsub_zero, wirt_conj_on 0 β h1 isOpen_univ (by simp) (Set.mem_univ 0),
        thm73_wirt_coord_at_zero α 0 r, thm73_wirt_coord_at_zero β 0 r]
      split_ifs <;> simp_all
    · intro ν _ hν0
      rw [thm73_wirt_coord_at_zero α ν r]
      simp [hν0]
    · intro hmem; exact absurd (Finset.mem_Iic.mpr (fun _ => Nat.zero_le _)) hmem
  · intro μ hμ_mem hμα
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [wirt_conj_on (α - μ) (β - ν) h1 isOpen_univ (by simp) (Set.mem_univ 0),
      thm73_wirt_coord_at_zero (β - ν) (α - μ) r]
    have hsub : α - μ ≠ 0 := fun h => hμα (funext fun i =>
      le_antisymm ((Finset.mem_Iic.mp hμ_mem) i) (Nat.sub_eq_zero_iff_le.mp (congrFun h i)))
    simp [hsub]
  · intro hmem; exact absurd (Finset.mem_Iic.mpr le_rfl) hmem

private lemma thm73_wirt_two_re_at_zero {n : ℕ} (α β : Fin n → ℕ) (r : Fin n) :
    wirt α β (cplx (fun w : Cn n => 2 * (w r).re)) 0 =
      if (α = Pi.single r 1 ∧ β = 0) ∨ (α = 0 ∧ β = Pi.single r 1) then 1 else 0 := by
  have hfn : cplx (fun w : Cn n => 2 * (w r).re) =
      (fun w : Cn n => w r) + (fun w : Cn n => conj (w r)) := by
    funext w; apply Complex.ext
    · simp [cplx]; ring
    · simp [cplx]
  have h1 : ContDiffOn ℝ ∞ (fun w : Cn n => w r) Set.univ :=
    ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w r)) Set.univ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffOn.comp h1 (Set.mapsTo_univ _ _)
  rw [hfn, wirt_add α β (SmoothNear.of_contDiffOn h1 isOpen_univ (Set.mem_univ 0))
    (SmoothNear.of_contDiffOn h2 isOpen_univ (Set.mem_univ 0)),
    wirt_conj_on α β h1 isOpen_univ (by simp) (Set.mem_univ 0),
    thm73_wirt_coord_at_zero α β r, thm73_wirt_coord_at_zero β α r]
  by_cases hA : α = Pi.single r 1 ∧ β = 0 <;> by_cases hB : α = 0 ∧ β = Pi.single r 1
  · exfalso; have := congrFun hA.1 r; rw [hB.1] at this; simp at this
  · have hC : ¬(β = Pi.single r 1 ∧ α = 0) := fun h => hB ⟨h.2, h.1⟩
    rw [ite_eq_left hA, ite_eq_right hC, ite_eq_left (Or.inl hA)]; simp
  · have hC : β = Pi.single r 1 ∧ α = 0 := ⟨hB.2, hB.1⟩
    rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left (Or.inr hB)]; simp
  · have hC : ¬(β = Pi.single r 1 ∧ α = 0) := fun h => hB ⟨h.2, h.1⟩
    rw [ite_eq_right hA, ite_eq_right hC, ite_eq_right (not_or.mpr ⟨hA, hB⟩)]; simp

private lemma thm73_preTracked_dz0_eq_one {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : W7b.ConstPackage} {p v : ℕ} (pre : W7b.PreTrackedNoIvX R S_pt P p v) :
    dz ⟨0, S_pt.n_pos⟩ (cplx (pre.rSys ⟨0, S_pt.n_pos⟩)) 0 = 1 := by
  let j₀ : Fin n := ⟨0, S_pt.n_pos⟩
  let r_sum : Cn n → ℂ := fun w => cplx (fun y => 2 * (y j₀).re) w +
    (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) +
    cplx pre.R₁ w
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one pre.hR.1
  have hev : cplx (pre.rSys j₀) =ᶠ[nhds 0] r_sum := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR hR_pos)] with w hw
    simp only [r_sum, cplx, j₀]
    rw [pre.cl_v_eq w hw, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) rfl
    split_ifs <;> simp
  have hR1_df_cplx : fderiv ℝ (cplx pre.R₁) 0 = 0 := by
    have hd : DifferentiableAt ℝ pre.R₁ 0 :=
      (pre.cl_v_smooth.contDiffAt ((isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR hR_pos))).differentiableAt (by simp)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
    change fderiv ℝ (cplx pre.R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ pre.R₁ 0) at hc
    rw [hc, pre.cl_v_dzero]; ext w; simp
  have hdz_R1 : dz j₀ (cplx pre.R₁) 0 = 0 := by simp [dz, dzDir, hR1_df_cplx]
  have hre_cd := thm73_contDiff_two_re j₀
  have hquad_cd : ContDiff ℝ ∞ (fun w : Cn n =>
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) :=
    ContDiff.sum fun k _ => by split_ifs; exact thm73_contDiff_normSq k; exact contDiff_const
  have hR1_diff : DifferentiableAt ℝ (cplx pre.R₁) 0 :=
    (pre.cl_v_smooth.cplx.contDiffAt ((isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR hR_pos))).differentiableAt (by simp)
  rw [dz_congr_of_eventuallyEq hev j₀]
  change dz j₀ ((cplx (fun y => 2 * (y j₀).re) + (fun w => ∑ k : Fin n,
    if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0)) + cplx pre.R₁) 0 = 1
  rw [dz_add j₀ ((hre_cd.contDiffAt.differentiableAt (by simp)).add (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_diff,
    dz_add j₀ (hre_cd.contDiffAt.differentiableAt (by simp)) (hquad_cd.contDiffAt.differentiableAt (by simp)),
    hdz_R1, add_zero]
  rw [← wirt_unitMidx_left j₀, ← wirt_unitMidx_left j₀]
  have h1 : wirt (unitMidx j₀) 0 (cplx (fun y => 2 * (y j₀).re)) 0 = 1 := by
    rw [thm73_wirt_two_re_at_zero]; simp [unitMidx]
  have h2 : wirt (unitMidx j₀) 0 (fun w => ∑ k : Fin n,
      if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) 0 = 0 := by
    rw [wirt_sum_on (unitMidx j₀) 0 Finset.univ (fun k _ => by
      split_ifs; exact (thm73_contDiff_normSq k).contDiffOn; exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rw [thm73_wirt_normSq_at_zero]
      have hne0k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by have := congrFun h k; simp at this
      simp [hne0k]
    · exact thm73_wirt_zero_fn (unitMidx j₀) 0 0
  rw [h1, h2, add_zero]

private lemma thm73_res_jets {n T v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (res : W7b.RescaledClass (n := n) T v p Λ_ext K ε) :
    W7b.SatisfiesP1 T (res.rSys ⟨0, res.n_pos⟩) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → W7b.SatisfiesP2At T j (res.rSys ⟨0, res.n_pos⟩)) ∧
    (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
      dz i (cplx (res.rSys i)) 0 = 1 ∧ W7b.SatisfiesPJ T i (res.rSys i)) := by
  let j₀ : Fin n := ⟨0, res.n_pos⟩
  have hs1_ev : cplx (res.rSys j₀) =ᶠ[nhds 0]
      cplx (fun w : Cn n => 2 * (w j₀).re) +
      (fun w : Cn n => ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) +
      cplx res.R₁ := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    simp only [Pi.add_apply, cplx, j₀]
    rw [res.s2_eq w hw, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) rfl
    split_ifs <;> simp
  have hquad_cd : ContDiff ℝ ∞ (fun w : Cn n =>
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) :=
    ContDiff.sum fun k _ => by split_ifs; exact thm73_contDiff_normSq k; exact contDiff_const
  have hw_s1 : ∀ α β : Fin n → ℕ,
      wirt α β (cplx (res.rSys j₀)) 0 =
        wirt α β (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          wirt α β (cplx (fun w : Cn n => ‖w k‖ ^ 2)) 0 else 0) +
        wirt α β (cplx res.R₁) 0 := by
    intro α β
    have hsm_r : SmoothNear (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 := SmoothNear.of_contDiff (thm73_contDiff_two_re j₀) 0
    have hsm_q : SmoothNear (fun w : Cn n =>
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun y => ‖y k‖ ^ 2) w else 0) 0 :=
      SmoothNear.of_contDiff hquad_cd 0
    have hsm_R : SmoothNear (cplx res.R₁) 0 :=
      SmoothNear.of_contDiffOn res.s2_smooth.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
    rw [wirt_congr_of_eventuallyEq α β hs1_ev, wirt_add α β (hsm_r.add hsm_q) hsm_R, wirt_add α β hsm_r hsm_q,
      wirt_sum_on α β Finset.univ (fun k _ => by
        split_ifs; exact (thm73_contDiff_normSq k).contDiffOn; exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
    congr 2; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs
    · rfl
    · exact thm73_wirt_zero_fn α β 0
  have hR1_df : fderiv ℝ (cplx res.R₁) 0 = 0 := by
    have hd : DifferentiableAt ℝ res.R₁ 0 :=
      (res.s2_smooth.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
    change fderiv ℝ (cplx res.R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ res.R₁ 0) at hc
    rw [hc, res.s2_R1_dzero]; ext w; simp
  have hdz_R1 : ∀ k : Fin n, dz k (cplx res.R₁) 0 = 0 := fun k => by simp [dz, dzDir, hR1_df]
  refine ⟨?_, ?_, ?_⟩
  · rw [W7b.satisfiesP1_iff (hn := res.n_pos)]
    refine ⟨res.s2_zero, ?_, ?_⟩
    · rw [← wirt_unitMidx_left j₀, hw_s1, thm73_wirt_two_re_at_zero, wirt_unitMidx_left, hdz_R1]
      have h0q : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          wirt (unitMidx j₀) 0 (cplx (fun w : Cn n => ‖w k‖ ^ 2)) 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [thm73_wirt_normSq_at_zero]
          have hne0k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by have := congrFun h k; simp at this
          simp [hne0k]
        · rfl
      rw [h0q]; simp [unitMidx]
    · intro α h1 hle hzero
      have hα0 : α j₀ = 0 := hzero j₀ le_rfl
      have hne_single : α ≠ Pi.single j₀ 1 := fun h => by have := congrFun h j₀; simp [hα0] at this
      have hne0 : α ≠ 0 := fun h => by simp [h] at h1
      rw [hw_s1, thm73_wirt_two_re_at_zero, res.s2_va α hα0 h1 hle]
      have h0q : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          wirt α 0 (cplx (fun w : Cn n => ‖w k‖ ^ 2)) 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [thm73_wirt_normSq_at_zero]
          have hne0k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by have := congrFun h k; simp at this
          simp [hne0k]
        · rfl
      rw [h0q]; simp [hne_single, hne0]
  · intro j hj1 hjp
    refine ⟨?_, ?_⟩
    · rw [← wirt_unitMidx_left j, ← wirt_single_bar_eq, hw_s1, thm73_wirt_two_re_at_zero]
      have hnj0 : unitMidx j ≠ (0 : Fin n → ℕ) := fun h => by have := congrFun h j; simp [unitMidx] at this
      have h0re : (if (unitMidx j = Pi.single j₀ 1 ∧ unitMidx j = 0) ∨
          (unitMidx j = 0 ∧ unitMidx j = Pi.single j₀ 1) then (1 : ℂ) else 0) = 0 := by
        simp [hnj0]
      have h0q : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          wirt (unitMidx j) (unitMidx j) (cplx (fun w : Cn n => ‖w k‖ ^ 2)) 0 else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp only [hj1, hjp, and_self, ↓reduceIte, thm73_wirt_normSq_at_zero]; simp [unitMidx]
        · intro k _ hkj; split_ifs
          · rw [thm73_wirt_normSq_at_zero]
            have hne : unitMidx j ≠ Pi.single k (1 : ℕ) :=
              fun h => hkj (thm73_unitMidx_eq_single_iff.mp h).symm
            simp [hne]
          · rfl
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hvb : wirt (unitMidx j) (unitMidx j) (cplx res.R₁) 0 = 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]; exact res.s2_vb j hj1 hjp
      rw [h0re, h0q, hvb, zero_add, add_zero]
    · rw [W7b.satisfiesLJ_iff_unitMidx]
      intro α h1 hle hzero
      have hne0 : α ≠ 0 := fun h => by simp [h] at h1
      have hnj0 : unitMidx j ≠ (0 : Fin n → ℕ) := fun h => by have := congrFun h j; simp [unitMidx] at this
      have hvc : wirt α (unitMidx j) (cplx res.R₁) 0 = 0 := by
        rw [wirt_single_bar_eq]; exact res.s2_vc j α hj1 hjp hle hzero
      have h0q : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          wirt α (unitMidx j) (cplx (fun w : Cn n => ‖w k‖ ^ 2)) 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [thm73_wirt_normSq_at_zero]
          split_ifs with hcond
          · exfalso
            have hk : unitMidx j = Pi.single k 1 := hcond.2
            have hkj : j = k := thm73_unitMidx_eq_single_iff.mp hk
            have hαj := hzero j le_rfl
            have hc2 := congrFun hcond.1 j
            rw [← hkj, hαj] at hc2; simp at hc2
          · rfl
        · rfl
      rw [hw_s1, thm73_wirt_two_re_at_zero, h0q, hvc]; simp [hne0, hnj0]
  · intro i hi1 hiv
    have hsi_ev : cplx (res.rSys i) =ᶠ[nhds 0]
        cplx (fun w : Cn n => 2 * (w i).re) + cplx (res.Rk i) := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      simp only [Pi.add_apply, cplx, res.s3_eq i hi1 hiv w hw, Complex.ofReal_add]
    have hsm_r : SmoothNear (cplx (fun w : Cn n => 2 * (w i).re)) 0 := SmoothNear.of_contDiff (thm73_contDiff_two_re i) 0
    have hsm_R : SmoothNear (cplx (res.Rk i)) 0 :=
      SmoothNear.of_contDiffOn (res.s3_smooth i hi1 hiv).cplx isOpen_unitPolydisc zero_mem_unitPolydisc
    have hw_si : ∀ α : Fin n → ℕ,
        wirt α 0 (cplx (res.rSys i)) 0 =
          wirt α 0 (cplx (fun w : Cn n => 2 * (w i).re)) 0 + wirt α 0 (cplx (res.Rk i)) 0 := fun α => by
      rw [wirt_congr_of_eventuallyEq α 0 hsi_ev, wirt_add α 0 hsm_r hsm_R]
    refine ⟨?_, ?_⟩
    · rw [← wirt_unitMidx_left i, hw_si, thm73_wirt_two_re_at_zero, wirt_unitMidx_left,
        res.s3_vib i hi1 hiv]
      simp [unitMidx]
    · intro α h1 hle hzero
      have hαi : α i = 0 := hzero i le_rfl
      have hne : α ≠ Pi.single i 1 := fun h => by have := congrFun h i; simp [hαi] at this
      have hne0 : α ≠ 0 := fun h => by simp [h] at h1
      rw [hw_si, thm73_wirt_two_re_at_zero, res.s3_via i hi1 hiv α h1 hle hzero]
      simp [hne, hne0]

private lemma thm73_tracked_p_cast {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : W7b.ConstPackage} {p₁ p₂ v : ℕ} (hp : p₁ = p₂)
    (s : W7b.Tracked R S_pt P p₁ (v + 1)) :
    let s' : W7b.Tracked R S_pt P p₂ (v + 1) := hp ▸ s
    s'.toApproxSystemData = s.toApproxSystemData ∧
    s'.Λ = s.Λ ∧ s'.ψ = s.ψ ∧ s'.ψInv = s.ψInv ∧ s'.κ = s.κ ∧ s'.M = s.M := by
  subst hp
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [c87:thm:7.3] Repaired Theorem 7.3: one-step dimension extension `ℬ_v ↦ ℬ_{v+1}` (`v ≤ n - q`) of a tracked approximate boundary system on `P_R` (`R ∈ [1, 2]`) with transition map `E = Φ ∘ Γ ∘ χ ∘ Δ_κ` satisfying `(E1)`–`(E3)`, requiring both `K ≤ K^*` and `F_{7.3}(n, T, K) ≤ K^*` at Stage 6. -/
theorem thm73 (n T : ℕ) :
    ∃ (F73 : W7b.ConstPackage → W7b.ConstPackage)
      (κ_fn C_E_fn δ_73_core : W7b.ConstPackage → ℝ),
      (∀ K : W7b.ConstPackage,
        κ_fn K ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ C_E_fn K ∧ 0 < δ_73_core K) ∧
      (∀ {S : W7b.standing n}, S.T = T →
        W7b.IsThm73Ops S F73 κ_fn C_E_fn ∧
        (∀ K : W7b.ConstPackage, W7b.IsThm73OpsAt S F73 κ_fn C_E_fn K (δ_73_core K)) ∧
        ∀ (K : W7b.ConstPackage) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
          {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω)
          {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
          (sys : W7b.Tracked R₀ (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) K p v),
          R ∈ Set.Icc (1 : ℝ) 2 →
          δ₀ ≤ deltaSix n S.q S.T K.B →
          δ₀ ≤ δ_73_core K →
          ∃ (st : W7b.thm73Setting
              (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f)
              K.B p v R₀ R sys.toApproxBoundarySystemOnR)
            (out : W7b.ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K)),
            st.c72 ≤ 1 ∧
            st.lam_next = (sys.toSec5Standing hv).candLam out.i₀ ∧
            st.lam_succ = (sys.toSec5Standing hv).candLam ⟨out.i₀.val + 1, out.hi_succ⟩ ∧
            out.pPlus = st.pPlus ∧
            out.pre.toApproxSystemData = st.newSysData ∧
            out.pre.Λ = st.Λ_ext ∧
            out.pre.ψ = st.ψNext ∧
            out.pre.ψInv = st.ψNextInv ∧
            out.pre.κ = st.PiNext ∧
            out.pre.M = st.MPlus ∧
            out.E = st.E ∧
            out.EInv = st.EInv ∧
            out.κ = st.κ ∧
            Set.MapsTo st.E (closedPolydiscR n 2)
              (closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2))) ∧
      (∀ {S : W7b.standing n}, S.T = T →
        ∀ (st6 : W7b.ConstantOrderUpToStage6 S),
          (∀ (K : W7b.ConstPackage),
            K.Dominates st6.KStarAll →
            (st6.ops.F73 K).Dominates st6.KStarAll →
            ∃ δ_73 : ℝ, 0 < δ_73 ∧
              ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
                δ₀ ≤ δ_73 →
                ∀ {z₀' : Cn n} (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω)
                  {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
                  (sys : W7b.Tracked R₀ (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) K p v),
                  R ∈ Set.Icc (1 : ℝ) 2 →
                  ∃ (out : W7b.ExtStepCoreOut R (st6.ops.F73 K) hv sys
                      (st6.ops.κ_fn K) (st6.ops.C_E_fn K))
                    (hiv : out.pre.SatisfiesIv),
                    let sys_next : W7b.Tracked R
                        (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf)
                        (st6.ops.F73 K) out.pPlus (v + 1) :=
                      out.pre.toTracked hiv out.satX
                    sys_next.Λ = sys.Λ ++ [out.lamNext] ∧
                    sys_next.ψ = sys.ψ ∘ out.E ∧
                    sys_next.Pi = sys.Pi * out.γ * out.κ) ∧
          (∀ (K : W7b.ConstPackage),
            K.Dominates st6.KStarAll →
            (F73 K).Dominates st6.KStarAll →
            ∃ δ_73 : ℝ, 0 < δ_73 ∧
              ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
                δ₀ ≤ δ_73 →
                ∀ {z₀' : Cn n} (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω)
                  {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
                  (sys : W7b.Tracked R₀ (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) K p v),
                  R ∈ Set.Icc (1 : ℝ) 2 →
                  ∃ (st : W7b.thm73Setting
                      (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf)
                      K.B p v R₀ R sys.toApproxBoundarySystemOnR)
                    (sys_next : W7b.Tracked R
                      (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf)
                      (F73 K) st.pPlus (v + 1))
                    (out : W7b.ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K))
                    (_ : out.pre.SatisfiesIv),
                    st.c72 ≤ 1 ∧
                    st.lam_next = (sys.toSec5Standing hv).candLam out.i₀ ∧
                    st.lam_succ =
                      (sys.toSec5Standing hv).candLam ⟨out.i₀.val + 1, out.hi_succ⟩ ∧
                    out.pPlus = st.pPlus ∧
                    sys_next.toApproxSystemData = st.newSysData ∧
                    sys_next.Λ = st.Λ_ext ∧
                    sys_next.ψ = st.ψNext ∧
                    sys_next.ψInv = st.ψNextInv ∧
                    sys_next.κ = st.PiNext ∧
                    sys_next.M = st.MPlus ∧
                    out.E = st.E ∧
                    out.EInv = st.EInv ∧
                    out.κ = st.κ ∧
                    Set.MapsTo st.E (closedPolydiscR n 2)
                      (closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2)))) := by
  let F73 := thm73_F73_aux n T
  let κ_fn := thm73_κ_fn_aux n T
  let C_E_fn := thm73_C_E_fn_aux n T
  let δ_73_core := thm73_δ_core_aux n T
  -- Step 15 (bookkeeping): uniform package bounds and core threshold positivity.
  have hStep15_consts :
      ∀ K : W7b.ConstPackage,
        κ_fn K ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ C_E_fn K ∧ 0 < δ_73_core K := by
    intro K
    dsimp only [κ_fn, C_E_fn, δ_73_core, thm73_κ_fn_aux, thm73_C_E_fn_aux, thm73_δ_core_aux]
    split_ifs with h
    · have hκ := thm73_κ_valid_mem n T h.1 h.2 K
      have hCG := (thm73_step5_uniform_spec n T h.1 h.2 K).2.1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hδ72 : 0 < thm73_p72_δ n T K := (thm73_p72_spec n T K).1
      have hε1 : 0 < thm73_ε₁ n T K := (thm73_l2_lgt2_spec n T K).1.1
      have hε2 : 0 < thm73_ε₂ n T K := (thm73_l2_lgt2_spec n T K).2.2.2.1
      have hCQ5 : 1 ≤ thm73_C_Q5_valid n T h.1 h.2 K :=
        (thm73_C_Q5_valid_spec n T h.1 h.2 K).1
      refine ⟨hκ, hn1.trans hCG, lt_min hδ72 (lt_min (sq_pos_of_pos (lt_min hε1 hε2))
        (lt_min (pow_pos hκ.1 5) (pow_pos (div_pos hκ.1 (lt_of_lt_of_le zero_lt_one hCQ5)) _)))⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, le_rfl, by norm_num⟩
  -- Core pre-Stage-6 extension (Blueprint Steps 1-11, 13-14).
  have hCoreExt :
      ∀ {S : W7b.standing n}, S.T = T →
        ∀ (K : W7b.ConstPackage) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
          {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω)
          {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
          (sys : W7b.Tracked R₀ (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) K p v),
          R ∈ Set.Icc (1 : ℝ) 2 →
          δ₀ ≤ deltaSix n S.q S.T K.B →
          δ₀ ≤ δ_73_core K →
          ∃ (st : W7b.thm73Setting
              (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f)
              K.B p v R₀ R sys.toApproxBoundarySystemOnR)
            (out : W7b.ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K)),
            st.c72 ≤ 1 ∧
            st.lam_next = (sys.toSec5Standing hv).candLam out.i₀ ∧
            st.lam_succ = (sys.toSec5Standing hv).candLam ⟨out.i₀.val + 1, out.hi_succ⟩ ∧
            out.pPlus = st.pPlus ∧
            out.pre.toApproxSystemData = st.newSysData ∧
            out.pre.Λ = st.Λ_ext ∧
            out.pre.ψ = st.ψNext ∧
            out.pre.ψInv = st.ψNextInv ∧
            out.pre.κ = st.PiNext ∧
            out.pre.M = st.MPlus ∧
            out.E = st.E ∧
            out.EInv = st.EInv ∧
            out.κ = st.κ ∧
            Set.MapsTo st.E (closedPolydiscR n 2)
              (closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2)) := by
    intro S hST K δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f R₀ R p v hv sys hR hδ₆ hδ_core
    let S_pt := S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f
    let H : Sec5Standing S_pt K.B p v := sys.toSec5Standing hv
    -- Steps 1-3: Proposition 5.3 crossing, (E3) order, and inClass dilation to rescaled class S.
    have step1_3 :
        ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
          W7b.IsProp53Crossing H i₀ hi_succ ∧
          W7b.Prop65RescaledConcl H (H.candLam i₀) (H.candLam ⟨i₀.val + 1, hi_succ⟩)
            (thm73K' n T K) ∧
          let lam_next : ℝ := H.candLam i₀
          let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
          let δ'' : ℝ := S_pt.delta (sys.Λ ++ [lam_next])
          let γ : ℝ := (S_pt.delta (sys.Λ ++ [lam_succ])) ^ (S_pt.T ^ (n - 1))
          let ε : ℝ := δ'' / γ
          ε ≤ Real.rpow δ'' (1 - ((S_pt.T : ℝ) ^ (n + 1))⁻¹) ∧
          Real.rpow δ'' (1 - ((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤ Real.rpow S_pt.δ₀ (1 / 2) ∧
          ∃ res : W7b.RescaledClass S_pt.T v p (sys.Λ ++ [lam_next]) (thm73K' n T K) ε,
            res.rSys = W7b.rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys ∧
            res.L = W7b.rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L ∧
            res.w = sys.w ∧
            res.useIm = sys.useIm := by
      have hin := (W7b.inClass n T K).choose_spec.2 (S := S_pt) hST sys hv hδ₆
      rcases hin.1 with ⟨i₀, hi_succ, hcross⟩
      exact ⟨i₀, hi_succ, hcross, hin.2 i₀ hi_succ hcross⟩
    -- Steps 4-7: prop72 direction, Γ, χ (cases ℓ=2 and ℓ>2), uniform domain fix ρ₃, and W7b.thm73Setting.
    have step4_7 :
        ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount)
          (st : W7b.thm73Setting S_pt K.B p v R₀ R sys.toApproxBoundarySystemOnR),
          W7b.IsProp53Crossing H i₀ hi_succ ∧
          st.lam_next = H.candLam i₀ ∧
          st.lam_succ = H.candLam ⟨i₀.val + 1, hi_succ⟩ ∧
          st.K' = thm73K' n T K ∧
          st.c72 = thm73_c72 n T K ∧
          st.K'' = thm73_p72_K'' n T K ∧
          st.c_l2 = thm73_c_l2 n T K ∧
          st.c_chi = thm73_c_chi n T S.two_le_n (hST ▸ S.two_le_T) K ∧
          st.C_Gchi = thm73_C_Gchi n T S.two_le_n (hST ▸ S.two_le_T) K ∧
          st.C_GInv = thm73_C_GInv n T S.two_le_n (hST ▸ S.two_le_T) K ∧
          st.ρ₃ = thm73_ρ₃ n T S.two_le_n (hST ▸ S.two_le_T) K := by
      rcases step1_3 with ⟨i₀, hi_succ, hcross, hP65, hε_rpow, hδ_rpow, res, hres_rSys, hres_L, hres_w, hres_useIm⟩
      have hn : 2 ≤ n := S.two_le_n
      have hT_le : 2 ≤ T := hST ▸ S.two_le_T
      let lam_next : ℝ := H.candLam i₀
      let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
      let δ'' : ℝ := S_pt.delta (sys.Λ ++ [lam_next])
      let γ : ℝ := (S_pt.delta (sys.Λ ++ [lam_succ])) ^ (S_pt.T ^ (n - 1))
      let ε : ℝ := δ'' / γ
      let Dγ : ℝ := H.DReal γ
      have hδ_split : S_pt.δ₀ ≤ thm73_p72_δ n T K ∧
          S_pt.δ₀ ≤ (min (thm73_ε₁ n T K) (thm73_ε₂ n T K)) ^ 2 := by
        have hdc : S_pt.δ₀ ≤ thm73_δ_core_aux n T K := hδ_core
        simp only [thm73_δ_core_aux, hn, hT_le, and_self, ↓reduceDIte] at hdc
        exact ⟨hdc.trans (min_le_left _ _), (hdc.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
      have hε_sqrt : ε ≤ Real.rpow S_pt.δ₀ (1 / 2) := hε_rpow.trans hδ_rpow
      have hε1 : ε ≤ thm73_ε₁ n T K := by
        have h1 : 0 ≤ thm73_ε₁ n T K := (thm73_l2_lgt2_spec n T K).1.1.le
        have h2 : S_pt.δ₀ ≤ (thm73_ε₁ n T K) ^ 2 := hδ_split.2.trans
          (pow_le_pow_left₀ (le_min h1 (thm73_l2_lgt2_spec n T K).2.2.2.1.le) (min_le_left _ _) 2)
        have hsq : Real.rpow S_pt.δ₀ (1 / 2) ≤ thm73_ε₁ n T K := by
          change S_pt.δ₀ ^ (1 / 2 : ℝ) ≤ thm73_ε₁ n T K
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨h1, h2⟩
        exact hε_sqrt.trans hsq
      have hε2 : ε ≤ thm73_ε₂ n T K := by
        have h2' : 0 ≤ thm73_ε₂ n T K := (thm73_l2_lgt2_spec n T K).2.2.2.1.le
        have h2 : S_pt.δ₀ ≤ (thm73_ε₂ n T K) ^ 2 := hδ_split.2.trans
          (pow_le_pow_left₀ (le_min (thm73_l2_lgt2_spec n T K).1.1.le h2') (min_le_right _ _) 2)
        have hsq : Real.rpow S_pt.δ₀ (1 / 2) ≤ thm73_ε₂ n T K := by
          change S_pt.δ₀ ^ (1 / 2 : ℝ) ≤ thm73_ε₂ n T K
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨h2', h2⟩
        exact hε_sqrt.trans hsq
      have hp72_full := (prop72 n T K).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      rcases (hp72_full.2.2.2.2.2.2.2 hST sys hv hδ_split.1).2 i₀ hi_succ hcross with
        ⟨θ, Lθ, w_θ, hθ_head, hθ_norm, hLθ_smooth, hLθ_tail, hLθ_tang, hLθ_orth,
          hLθ_bound, hLθ_a0, hLθ_head_zero, hw_len, hw_range, hw_ord, hw_wt, hw_amp_raw⟩
      have hp72 := thm73_p72_spec n T K
      have h0U : (0 : Cn n) ∈ thm73_p72_Uθ n T K :=
        hp72.2.2.2.2.2.1 (fun _ => by simpa [norm_zero] using hp72.2.2.1.1.le)
      have hSptT : S_pt.T = T := hST
      rcases thm73_res_cast hSptT res with ⟨resT, hresT_rSys, hresT_L, hresT_w, hresT_useIm⟩
      have hrew_rSys : W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys = resT.rSys :=
        hres_rSys.symm.trans hresT_rSys.symm
      have hrew_L : W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L = resT.L :=
        hres_L.symm.trans hresT_L.symm
      have hrew_w : resT.w = sys.w := hresT_w.trans hres_w
      have hrew_useIm : resT.useIm = sys.useIm := hresT_useIm.trans hres_useIm
      have hw_amp : thm73_c72 n T K ≤
          ‖C84.evalListDdbar (cplx resT.s1) (C84.Word.realize (W7b.sharpFieldOf v resT.L Lθ) w_θ) 0‖ := by
        change thm73_p72_c n T K ≤ _ at hw_amp_raw
        have hw_amp_raw' : thm73_p72_c n T K ≤
            ‖C84.evalListDdbar (cplx resT.s1) (C84.Word.realize (W7b.sharpFieldOf v resT.L Lθ) w_θ) 0‖ := by
          dsimp only [W7b.RescaledClass.s1]
          rw [← hrew_rSys, ← hrew_L]
          exact hw_amp_raw
        exact (min_le_left _ _).trans hw_amp_raw'
      have hLθ_tang_res : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w ∈ thm73_p72_Uθ n T K, Lθ.apply (cplx (resT.rSys i)) w = 0 := by
        intro i hi w hw
        rw [← hrew_rSys]
        exact hLθ_tang i hi w hw
      have hLθ_orth_res : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w ∈ thm73_p72_Uθ n T K, CVField.ddbar (cplx resT.s1) (CVField.ofHol Lθ) (CVField.ofBar (resT.L j)) w = 0 := by
        intro j hj1 hjp w hw
        dsimp only [W7b.RescaledClass.s1]
        rw [← hrew_rSys, ← hrew_L]
        exact hLθ_orth j hj1 hjp w hw
      have hGam := W7b.Gamma resT.hvn hθ_head hθ_norm
      let s₀ := hGam.1.choose
      have hs₀ := hGam.1.choose_spec
      rcases hGam.2 s₀ hs₀ with
        ⟨_, _, _, _, hA_col, hAdet_eq, hθs0_lb, hn_lb, hA_entry, ⟨AInv, hA_mul_inv, hAInv_mul, hAInv_entry⟩, _⟩
      let A : Matrix {i : Fin n // (⟨v, resT.hvn⟩ : Fin n) ≤ i}
          {i : Fin n // (⟨v, resT.hvn⟩ : Fin n) ≤ i} ℂ :=
        fun i j =>
          if j.1.val = v then θ i.1
          else if i.1.val = (if j.1.val ≤ s₀.1.val then j.1.val - 1 else j.1.val) then 1
          else 0
      have hA_det : (Real.sqrt (n : ℝ))⁻¹ ≤ ‖A.det‖ := by
        rw [hAdet_eq]; exact hn_lb.trans hθs0_lb
      have hstep5 := thm73_step5_coord_bounds hn hT_le resT hε1 hε2 hp72.2.2.2.1 h0U hp72.2.2.2.2.1
        hθ_head hθ_norm hLθ_smooth hLθ_tail hLθ_tang_res hLθ_orth_res hLθ_bound
        hw_len hw_range hw_ord hw_wt hw_amp hA_mul_inv hAInv_mul hA_col hA_entry hAInv_entry
      rcases hstep5 with ⟨useIm_θ, chiDiag, chiShear, hl2_lam, hlgt2_lam, hlgt2_piv,
        hchiDiag_ne, hchiDiag_ge, hchi_poly, hchi_0, hchi_strict, hchi_deg,
        hl2_norm, hlgt2_norm, hG_ct, hGInv_ct⟩
      have hstep6 := thm73_step6_bounds_of_res hn hT_le resT hLθ_smooth hLθ_bound
        hA_mul_inv hAInv_mul hchiDiag_ne hchi_poly hchi_0 hchi_strict hG_ct hGInv_ct
        (fun hl2 => ⟨(hl2_norm hl2).2.2.1, (hl2_norm hl2).2.2.2⟩)
      rcases hstep6 with ⟨hρ₃_levi_old, hρ₃_levi_l2, hρ₃_det_lgt2, hρ₃_det_l2⟩
      have hres_jets := thm73_res_jets resT
      have hsp5 := thm73_step5_uniform_spec n T hn hT_le K
      have hsp6 := thm73_ρ₃_spec n T hn hT_le K
      have hS1_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys i)) w‖ ≤
              thm73K' n T K (midxAbs α + midxAbs β) := by
        rw [hrew_rSys]; exact resT.s1_bound_s
      have hS1_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β ((W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L j).coeff k) w‖ ≤
              thm73K' n T K (midxAbs α + midxAbs β) := by
        rw [hrew_L]; exact resT.s1_bound_b
      have hS2_P1 : W7b.SatisfiesP1 S_pt.T (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩) := by
        rw [hSptT, hrew_rSys]; exact hres_jets.1
      have hS2_P2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          W7b.SatisfiesP2At S_pt.T j (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩) := by
        rw [hSptT, hrew_rSys]; exact hres_jets.2.1
      have hS3 : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          dz i (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys i)) 0 = 1 ∧
          W7b.SatisfiesPJ S_pt.T i (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys i) := by
        rw [hSptT, hrew_rSys]; exact hres_jets.2.2
      have hS4_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
          (thm73K' n T K 0)⁻¹ ≤
            (CVField.ddbar (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩))
              (CVField.ofHol (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L k))
              (CVField.ofBar (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L k)) 0).re := by
        rw [hrew_rSys, hrew_L]; exact resT.s4_levi
      have hS4_det : (thm73K' n T K 0)⁻¹ ≤
          ‖(leviSubmatrix (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) p (sys.hpv.trans sys.hvn) 0).det‖ := by
        rw [hrew_L]; exact resT.s4_det
      have hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i → ∀ w ∈ unitPolydisc n,
          (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L i).apply
            (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys k)) w = 0 := by
        rw [hrew_rSys, hrew_L]; exact resT.s5_tang
      have hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
          ∀ w ∈ unitPolydisc n,
          CVField.ddbar (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩))
            (CVField.ofHol (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L i))
            (CVField.ofBar (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L j)) w = 0 := by
        rw [hrew_rSys, hrew_L]; exact resT.s5_orth
      have hS6_amp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          (thm73K' n T K 0)⁻¹ ≤ ‖C84.evalListDdbar
            (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩))
            (C84.Word.realize (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) (sys.w k)) 0‖ := by
        rw [hrew_rSys, hrew_L, ← hrew_w]; exact resT.s6_amp
      have hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ unitPolydisc n,
          W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys k w =
          C84.realPartChoice (sys.useIm k) (C84.evalListDdbar
            (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩))
            (C84.Word.realize (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) (sys.w k).tail) w) := by
        rw [hrew_rSys, hrew_L, ← hrew_w, ← hrew_useIm]; exact resT.s6_xii
      have hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) → ∀ (α β : Fin n → ℕ),
          ‖wirt α β (cplx (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys i)) 0‖ ≤
          thm73K' n T K (midxAbs α + midxAbs β) *
            Real.rpow ε (1 / W7b.tildeWeightOf sys.Λ lam_next i - listWt (sys.Λ ++ [lam_next]) (α + β)) := by
        intro i hi α β
        rw [← thm73_listRecip_append_eq resT.hvn sys.cl_i_len lam_next i, hrew_rSys]
        exact resT.s8_s i hi α β
      have hS8_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v → ∀ (α β : Fin n → ℕ),
          ‖wirt α β ((W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L j).coeff k) 0‖ ≤
          thm73K' n T K (midxAbs α + midxAbs β) *
            Real.rpow ε (1 / W7b.tildeWeightOf sys.Λ lam_next k - 1 / W7b.tildeWeightOf sys.Λ lam_next j -
              listWt (sys.Λ ++ [lam_next]) (α + β)) := by
        intro j k hj1 hjv α β
        rw [← thm73_listRecip_append_eq resT.hvn sys.cl_i_len lam_next k,
          ← thm73_listRecip_append_eq resT.hvn sys.cl_i_len lam_next j, hrew_L]
        exact resT.s8_b j k hj1 hjv α β
      have hS10 : LeviPscOn (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩) (unitPolydisc n) := by
        rw [hrew_rSys]; exact resT.s10_psc
      have h_lgt2_piv' : 2 < w_θ.length → thm73_c72 n T K / 2 ≤
          ‖Lθ.apply (cplx (W7b.auxFnNextOf (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩)
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ) w_θ useIm_θ)) 0‖ := by
        dsimp only [W7b.RescaledClass.s1] at hlgt2_piv
        rw [hrew_rSys, hrew_L]; exact hlgt2_piv
      have h_l2_norm' : (hl2 : w_θ.length = 2) →
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let rT1 : Cn n → ℝ := W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩ ∘ G0
          let LT : Fin n → VField n := fun j => VField.pullback G0
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ j)
          W7b.SatisfiesP1 S_pt.T rT1 ∧ (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p + 1 → W7b.SatisfiesP2At S_pt.T j rT1) ∧
          thm73_c72 n T K ≤ (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
          (thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K) ≤
            ‖(leviSubmatrix LT (p + 1) (by have hv_eq := (hl2_lam hl2).2; have hlt := resT.hvn; omega) 0).det‖ := by
        intro hl2
        have h := hl2_norm hl2
        rw [hrew_rSys, hrew_L]
        exact ⟨hSptT ▸ h.1, fun j hj1 hjp => hSptT ▸ h.2.1 j hj1 hjp, h.2.2.1, h.2.2.2⟩
      have h_lgt2_norm' : 2 < w_θ.length →
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let rTv : Cn n → ℝ := W7b.auxFnNextOf (W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩)
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ) w_θ useIm_θ ∘ G0
          dz vIdx (cplx rTv) 0 = 1 ∧ W7b.SatisfiesPJ S_pt.T vIdx rTv := by
        intro hgt
        have h := hlgt2_norm hgt
        rw [hrew_rSys, hrew_L]
        exact ⟨h.1, hSptT ▸ h.2⟩
      have hρ₃_levi_old' : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT_le K),
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let rT1 : Cn n → ℝ := W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩ ∘ G0
          let LT : Fin n → VField n := fun j => VField.pullback G0
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ j)
          (2 : ℝ)⁻¹ * (thm73K' n T K 0)⁻¹ ≤
            (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z).re := by
        rw [hrew_rSys, hrew_L]; exact hρ₃_levi_old
      have hρ₃_levi_l2' : w_θ.length = 2 → ∀ z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT_le K),
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let rT1 : Cn n → ℝ := W7b.rescaledFnOf sys.Λ lam_next γ Dγ sys.rSys ⟨0, S_pt.n_pos⟩ ∘ G0
          let LT : Fin n → VField n := fun j => VField.pullback G0
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ j)
          (2 : ℝ)⁻¹ * thm73_c72 n T K ≤
            (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z).re := by
        rw [hrew_rSys, hrew_L]; exact hρ₃_levi_l2
      have hρ₃_det_lgt2' : 2 < w_θ.length → ∀ z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT_le K),
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let LT : Fin n → VField n := fun j => VField.pullback G0
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ j)
          (2 : ℝ)⁻¹ * (thm73K' n T K 0)⁻¹ ≤ ‖(leviSubmatrix LT p (sys.hpv.trans sys.hvn) z).det‖ := by
        rw [hrew_L]; exact hρ₃_det_lgt2
      have hρ₃_det_l2' : (hl2 : w_θ.length = 2) → ∀ z ∈ closedPolydiscR n (thm73_ρ₃ n T hn hT_le K),
          let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S_pt.n_pos S_pt.one_le_q)⟩
          let G0 : Cn n → Cn n := W7b.tailLinear vIdx A ∘ W7b.coordShear vIdx chiDiag chiShear
          let LT : Fin n → VField n := fun j => VField.pullback G0
            (W7b.sharpFieldOf v (W7b.rescaledFieldOf sys.Λ lam_next γ Dγ sys.L) Lθ j)
          (2 : ℝ)⁻¹ * ((thm73K' n T K 0)⁻¹ * Real.sqrt (thm73_c_l2 n T K)) ≤
            ‖(leviSubmatrix LT (p + 1) (by have hv_eq := (hl2_lam hl2).2; have hlt := resT.hvn; omega) z).det‖ := by
        rw [hrew_L]; exact hρ₃_det_l2
      let st : W7b.thm73Setting S_pt K.B p v R₀ R sys.toApproxBoundarySystemOnR :=
        { hR₀ := sys.hR, hR := hR, hv_le := hv, hψ_closed := sys.mapsTo_closed,
          c_Pi := K.c_Pi, hc_Pi := ⟨K.c_Pi_pos, K.c_Pi_le_one⟩, hPi_ge := sys.record_ge,
          c_piv := K.c_piv, hc_piv_pos := K.c_piv_pos, hpiv := sys.pivots_ge,
          lam_next := lam_next, lam_succ := lam_succ,
          hΛ_ext_mem := hcross.2.2.1, hΛ_prime_mem := hcross.2.2.2.1,
          hlam_ge_prev := hcross.2.2.2.2.1, hlam_ge_two := (two_le_tildeLam H.Λ).trans hcross.2.2.2.2.2.1,
          hlam_le_T0v := hcross.2.2.2.2.2.2.1, hlam_lt_succ := hcross.2.2.2.2.2.2.2.1,
          hlam_succ_le_T := hcross.2.2.2.2.2.2.2.2.1,
          Dγ := Dγ, hDγ_lower := hP65.Dγ_bounds.1, hDγ_upper := hP65.Dγ_bounds.2.1,
          K' := thm73K' n T K, hK'_mono := (thm73K'_seq n T K).1, hK'0 := (thm73K'_seq n T K).2,
          hS1_s := hS1_s, hS1_b := hS1_b, hS2_P1 := hS2_P1, hS2_P2 := hS2_P2, hS3 := hS3,
          hS4_levi := hS4_levi, hS4_det := hS4_det, hS5_tang := hS5_tang, hS5_orth := hS5_orth,
          hS6_amp := hS6_amp, hS6_xii := hS6_xii, hS8_s := hS8_s, hS8_b := hS8_b, hS10 := hS10,
          c72 := thm73_c72 n T K, hc72_pos := thm73_c72_pos n T K,
          ρ₀ := thm73_p72_ρ₀ n T K, hρ₀ := hp72.2.2.1,
          U_θ := thm73_p72_Uθ n T K, hU_θ_open := hp72.2.2.2.1,
          hU_θ_sub := hp72.2.2.2.2.1, hρ₀_sub_U_θ := hp72.2.2.2.2.2.1,
          K'' := thm73_p72_K'' n T K, hK''_pos := hp72.2.2.2.2.2.2,
          θ := θ, hθ_head := hθ_head, hθ_norm := hθ_norm,
          Lθ := Lθ, hLθ_smooth := hLθ_smooth, hLθ_tail := hLθ_tail, hLθ_tang := hLθ_tang,
          hLθ_orth := hLθ_orth, hLθ_bound := hLθ_bound, hLθ_a0 := hLθ_a0, hLθ_head_zero := hLθ_head_zero,
          w_θ := w_θ, hw_θ_len := hw_len, hw_θ_range := hw_range, hw_θ_ord := hw_ord, hw_θ_wt := hw_wt,
          hw_θ_amp := (min_le_left _ _).trans hw_amp_raw,
          A := A, AInv := AInv, hA_mul_inv := hA_mul_inv, hAInv_mul := hAInv_mul,
          hA_col := hA_col, hA_entry := hA_entry, hAInv_entry := hAInv_entry, hA_det := hA_det,
          h_l2_lam := by
            intro hl2; have h := hl2_lam hl2
            have hlam_eq : resT.lamNext = lam_next := by
              dsimp only [W7b.RescaledClass.lamNext]
              have hlen : sys.Λ.length = v := sys.cl_i_len
              simp [hlen]; rfl
            exact ⟨hlam_eq ▸ h.1, h.2⟩,
          c_l2 := thm73_c_l2 n T K, hc_l2_pos := (thm73_l2_lgt2_spec n T K).2.1,
          h_lgt2_lam := by
            intro hgt; have h := hlgt2_lam hgt
            have hlam_eq : resT.lamNext = lam_next := by
              dsimp only [W7b.RescaledClass.lamNext]
              have hlen : sys.Λ.length = v := sys.cl_i_len
              simp [hlen]; rfl
            exact hlam_eq ▸ h,
          useIm_θ := useIm_θ, h_lgt2_piv := h_lgt2_piv',
          chiDiag := chiDiag, hchiDiag_ne := hchiDiag_ne,
          c_chi := thm73_c_chi n T hn hT_le K, hc_chi_pos := hsp5.1, hchiDiag_ge := hchiDiag_ge,
          chiShear := chiShear, hchiShear_poly := hchi_poly, hchiShear_zero := hchi_0,
          hchiShear_strict := hchi_strict, hchiShear_deg := by rw [hSptT]; exact hchi_deg,
          h_l2_norm := h_l2_norm', h_lgt2_norm := h_lgt2_norm',
          C_Gchi := thm73_C_Gchi n T hn hT_le K, hC_Gchi_ge := hsp5.2.1,
          hG_CTnorm := by rw [hSptT]; exact hG_ct,
          C_GInv := thm73_C_GInv n T hn hT_le K, hC_GInv_pos := hsp5.2.2,
          hGInv_CTnorm := by rw [hSptT]; exact hGInv_ct,
          ρ₃ := thm73_ρ₃ n T hn hT_le K, hρ₃_pos := hsp6.1, hρ₃_le := hsp6.2,
          hρ₃_levi_old := hρ₃_levi_old', hρ₃_levi_l2 := hρ₃_levi_l2',
          hρ₃_det_lgt2 := hρ₃_det_lgt2', hρ₃_det_l2 := hρ₃_det_l2' }
      exact ⟨i₀, hi_succ, st, hcross, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases step4_7 with ⟨i₀, hi_succ, st, hcross, hlam_n, hlam_s, hK', hc72, hK'', hcl2, hc_chi, hCG, hCGInv, hρ₃⟩
    -- Step 8: Clause (E1) via thm73E and (E2) via definition of s_i, rHat_i, PiNext.
    have step8_E :
        W7b.IsTowerLinkTW3 R p v sys.Λ sys.rSys st.rHat sys.Pi st.PiNext st.E st.γ st.κ ∧
        Set.MapsTo st.E (closedPolydiscR n 2)
          (closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2)) := by
      refine ⟨⟨?_, rfl⟩, fun z hz =>
        st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz)⟩
      intro i hi z _hz
      have hi_lt : i.val < v := by
        rcases hi with h0 | ⟨_, hlt⟩
        · rw [h0]; exact Nat.le_trans (Nat.le_add_left 1 p) sys.hpv
        · exact hlt
      rw [st.rHat_eq_comp_E hi_lt z, listRecip_of_lt sys.Λ (by rw [sys.cl_i_len]; exact hi_lt),
        st.tildeWeight_of_lt hi_lt, one_div]
    -- Step 9: Clauses (v)-(ix), (xi), (xii) via thm73Transport.
    have hn : 2 ≤ n := S.two_le_n
    have hT_le : 2 ≤ T := hST ▸ S.two_le_T
    have htr_all := thm73_transport_spec n T hn hT_le K st hST
      (fun m => (congrFun hK' m).le) (fun m => (congrFun hK'' m).le)
      hc72.symm.le hcl2.symm.le hCG.le hCGInv.le hρ₃.symm.le
    have step9_transport :
        ContDiffOn ℝ ∞ (st.rHat ⟨0, S_pt.n_pos⟩) (polydiscR n R) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R)) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < v + 1 →
          ContDiffOn ℝ ∞ (st.LHat k) (polydiscR n R)) :=
      ⟨htr_all.1, htr_all.2.1, htr_all.2.2.1⟩
    -- Step 10: Clause (iii) via thm73Scales under δ₀^{1/5} ≤ st.κ.
    have step10_scales :
        Real.rpow S_pt.δ₀ ((1 : ℝ) / 5) ≤ st.κ := by
      have hdc : S_pt.δ₀ ≤ thm73_δ_core_aux n T K := hδ_core
      simp only [thm73_δ_core_aux, hn, hT_le, and_self, ↓reduceDIte] at hdc
      have hδ_le_pow : S_pt.δ₀ ≤ (thm73_κ_valid n T hn hT_le K) ^ 5 :=
        ((hdc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hSptT : S_pt.T = T := hST
      have hρ₃_eq : st.ρ₃ = thm73_ρ₃ n T hn hT_le K := hρ₃
      have hκ_eq : st.κ = thm73_κ_valid n T hn hT_le K := by
        change (st.ρ₃ / 2) ^ S_pt.T = (thm73_ρ₃ n T hn hT_le K / 2) ^ T
        rw [hρ₃_eq, hSptT]
      rw [hκ_eq]
      calc Real.rpow S_pt.δ₀ ((1 : ℝ) / 5)
          ≤ ((thm73_κ_valid n T hn hT_le K) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow S_pt.δ₀_pos.le hδ_le_pow (by norm_num)
        _ = thm73_κ_valid n T hn hT_le K := by
            rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (thm73_κ_valid_mem n T hn hT_le K).1.le]
            norm_num
    -- Step 11: (T1) record and closed-polydisc inclusion, and (T2) pivots.
    have hSptT : S_pt.T = T := hST
    have hρ₃_eq : st.ρ₃ = thm73_ρ₃ n T hn hT_le K := hρ₃
    have hκ_eq : st.κ = thm73_κ_valid n T hn hT_le K := by
      change (st.ρ₃ / 2) ^ S_pt.T = (thm73_ρ₃ n T hn hT_le K / 2) ^ T
      rw [hρ₃_eq, hSptT]
    have step11_T1T2 :
        (F73 K).c_Pi * Real.rpow (S_pt.delta (seqPlus S_pt.T st.Λ_ext))
          (((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤ st.PiNext ∧
        Set.MapsTo st.ψNext (closedPolydiscR n R) S_pt.U₀ ∧
        ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          (F73 K).c_piv ≤ ‖(st.LHat k).apply (cplx (st.rHat k)) 0‖ := by
      refine ⟨?_, st.ψNext_mapsTo_closedPolydiscR, ?_⟩
      · have hcPi_eq : (F73 K).c_Pi = K.c_Pi * st.κ := by
          rw [hκ_eq]; exact thm73_F73_c_Pi n T hn hT_le K
        let Δ_ext := S_pt.delta (seqPlus S_pt.T st.Λ_ext)
        let Δ_v := S_pt.delta (seqPlus S_pt.T sys.Λ)
        have hΔ_ext_pos : 0 < Δ_ext := S_pt.delta_pos _
        have hΛ_ext_mem : seqPlus S_pt.T st.Λ_ext ∈ GammaT n S_pt.q S_pt.T :=
          Or.inr ⟨st.Λ_ext, st.hΛ_ext_mem, rfl⟩
        have hΛ_v_mem : seqPlus S_pt.T sys.Λ ∈ GammaT n S_pt.q S_pt.T :=
          Or.inr ⟨sys.Λ, sys.cl_i_mem, rfl⟩
        have hΔ_ext_le_v : Δ_ext ≤ Δ_v :=
          ((W7b.deltaMonotone S_pt).1 hΛ_ext_mem hΛ_v_mem
            (lt_of_lt_of_le st.seqPlus_Λ_ext_lt_Λ_prime st.Λ_prime_le_seqPlus_Λ)).2.le
        have hΔ_ext_pow : Δ_ext ≤ st.δ' ^ (S_pt.T ^ (2 * n)) :=
          ((W7b.deltaMonotone S_pt).1 hΛ_ext_mem st.hΛ_prime_mem st.seqPlus_Λ_ext_lt_Λ_prime).1
        have hv1 : 1 ≤ v := Nat.le_trans (Nat.le_add_left 1 p) sys.hpv
        have hexp_split : ((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹ =
            ((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹ + ((S_pt.T : ℝ) ^ (n + 1))⁻¹ := by
          have hv_cast : ((v : ℕ) : ℝ) = ((v - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hv1).symm
          rw [hv_cast, add_mul, one_mul]
        have hrpow_le_v :
            Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤
              Real.rpow Δ_v (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) :=
          Real.rpow_le_rpow hΔ_ext_pos.le hΔ_ext_le_v (by positivity)
        have hT_pos : (0 : ℝ) < (S_pt.T : ℝ) := by exact_mod_cast S_pt.one_le_T
        have hTpow_pos : (0 : ℝ) < (S_pt.T : ℝ) ^ (n + 1) := by positivity
        have h2n : 2 * n = (n - 1) + (n + 1) := by omega
        have hrpow_le_γ : Real.rpow Δ_ext (((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤ st.γ := by
          calc Δ_ext ^ (((S_pt.T : ℝ) ^ (n + 1))⁻¹)
              ≤ (st.δ' ^ (S_pt.T ^ (2 * n))) ^ (((S_pt.T : ℝ) ^ (n + 1))⁻¹) :=
                Real.rpow_le_rpow hΔ_ext_pos.le hΔ_ext_pow (by positivity)
            _ = (st.γ ^ (S_pt.T ^ (n + 1))) ^ (((S_pt.T : ℝ) ^ (n + 1))⁻¹) := by
                congr 1; rw [h2n, pow_add, pow_mul]; rfl
            _ = st.γ := by
                rw [← Real.rpow_natCast st.γ (S_pt.T ^ (n + 1)), ← Real.rpow_mul st.γ_pos.le,
                  Nat.cast_pow, mul_inv_cancel₀ hTpow_pos.ne', Real.rpow_one]
        have hrec_le : K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤ sys.κ :=
          (mul_le_mul_of_nonneg_left hrpow_le_v K.c_Pi_pos.le).trans sys.record_ge
        calc (F73 K).c_Pi * Real.rpow Δ_ext (((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹)
            = (K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹)) *
                Real.rpow Δ_ext (((S_pt.T : ℝ) ^ (n + 1))⁻¹) * st.κ := by
              have hadd : Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹ + ((S_pt.T : ℝ) ^ (n + 1))⁻¹) =
                  Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) *
                  Real.rpow Δ_ext (((S_pt.T : ℝ) ^ (n + 1))⁻¹) := Real.rpow_add hΔ_ext_pos _ _
              rw [hcPi_eq, hexp_split, hadd]; ring
          _ ≤ sys.κ * st.γ * st.κ := by
              have hnn1 : 0 ≤ K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) :=
                mul_nonneg K.c_Pi_pos.le (Real.rpow_nonneg hΔ_ext_pos.le _)
              have h12 : (K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹)) *
                  Real.rpow Δ_ext (((S_pt.T : ℝ) ^ (n + 1))⁻¹) ≤ sys.κ * st.γ :=
                mul_le_mul hrec_le hrpow_le_γ (Real.rpow_nonneg hΔ_ext_pos.le _) sys.cl_ii_κ_pos.le
              exact mul_le_mul_of_nonneg_right h12 st.κ_pos.le
      · intro k hk1 hk_lt
        have hcpiv_eq : (F73 K).c_piv = min K.c_piv (thm73_c72 n T K / 2) :=
          thm73_F73_c_piv n T hn hT_le K
        rw [hcpiv_eq]
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_lt) with hk_eq | hk_lt_v
        · have hne2 : st.ell ≠ 2 := fun hl2 => by
            have hp_eq := st.pPlus_eq_of_l2 hl2
            have hv_eq := (st.h_l2_lam hl2).2
            omega
          have hgt2 : 2 < st.w_θ.length := lt_of_le_of_ne st.two_le_ell hne2.symm
          have hk_vIdx : k = st.vIdx := Fin.ext hk_eq
          have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
          have hrHat_cd : ContDiffAt ℝ ∞ (cplx (st.rHat k)) 0 :=
            (htr_all.2.1 k hk1 hk_lt).cplx.contDiffAt ((isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR hR_pos))
          have hrTilde_eq : cplx (st.rTilde k) =
              fun y => (Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) * cplx (st.rHat k) (st.DeltaKappaInv y) := by
            funext y
            have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
            simp only [cplx, W7b.thm73Setting.rHat, st.rightInverse_DeltaKappaInv y, ← Complex.ofReal_mul, ← mul_assoc]
            simp only [hrp, ← Real.rpow_add st.κ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          have hdkInv_poly : W7b.IsPolyAutomorphism st.DeltaKappaInv :=
            W7b.IsPolyAutomorphism.diag fun j => inv_ne_zero (Complex.ofReal_ne_zero.mpr (st.deltaKappaScale_pos j).ne')
          have hdkInv_zero : st.DeltaKappaInv 0 = 0 := by
            apply Cn.ext; intro j; simp [W7b.thm73Setting.DeltaKappaInv]
          have hrHat_cd0 : ContDiffAt ℝ ∞ (cplx (st.rHat k)) (st.DeltaKappaInv 0) := by
            rw [hdkInv_zero]; exact hrHat_cd
          have hrT_cd : ContDiffAt ℝ ∞ (cplx (st.rTilde k)) 0 := by
            rw [hrTilde_eq]
            exact contDiffAt_const.mul (hrHat_cd0.comp (0 : Cn n) hdkInv_poly.contDiff.contDiffAt)
          have hrTilde_diff : DifferentiableAt ℝ (cplx (st.rTilde k)) (st.DeltaKappa 0) := by
            rw [st.DeltaKappa_zero]; exact hrT_cd.differentiableAt (by simp)
          have hsFull_eq : cplx (st.sFull k) = fun y => cplx (st.rTilde k) (st.GInv y) := by
            funext y
            change ((st.sFull k y : ℝ) : ℂ) = ((st.sFull k (st.G (st.GInv y)) : ℝ) : ℂ)
            rw [st.rightInverse_GInv y]
          have hsFull_diff : DifferentiableAt ℝ (cplx (st.sFull k)) (st.G 0) := by
            rw [st.admissible_G.map_zero, hsFull_eq]
            have hrT_cd0 : ContDiffAt ℝ ∞ (cplx (st.rTilde k)) (st.GInv 0) := by
              rw [st.admissible_GInv.map_zero]; exact hrT_cd
            exact (hrT_cd0.comp (0 : Cn n) st.admissible_GInv.isPolyAutomorphism.contDiff.contDiffAt).differentiableAt (by simp)
          have hrHat_eq_smul : cplx (st.rHat k) =
              fun y => (Real.rpow st.κ (-(1 / st.tildeWeight k)) : ℂ) * (cplx (st.rTilde k) ∘ st.DeltaKappa) y := by
            funext y; simp [W7b.thm73Setting.rHat, cplx]
          have hLHat_apply : (st.LHat k).apply (cplx (st.rHat k)) 0 =
              (st.LSharp k).apply (cplx (st.sFull k)) 0 := by
            have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
            change ((Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) • VField.pullback st.DeltaKappa (st.LTilde k)).apply
              (cplx (st.rHat k)) 0 = _
            rw [Catlin.Standard.Holomorphic.VField.smul_apply, hrHat_eq_smul,
              VField.apply_const_mul _ _ _ 0,
              VField.pullback_apply st.isPolyAutomorphism_DeltaKappa.isBiholomorphOn_univ (st.LTilde k) (Set.mem_univ 0) hrTilde_diff,
              ← mul_assoc, ← Complex.ofReal_mul]
            simp only [hrp, ← Real.rpow_add st.κ_pos, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul,
              st.DeltaKappa_zero]
            exact (VField.pullback_apply st.isBiholomorphOn_G (st.LSharp k) (Set.mem_univ 0) hsFull_diff).trans
              (by rw [st.admissible_G.map_zero])
          have hLSharp_k : st.LSharp k = st.Lθ := by simp [W7b.thm73Setting.LSharp, W7b.sharpFieldOf, hk_eq]
          have hsFull_k : st.sFull k = st.sNext := by simp [W7b.thm73Setting.sFull, hk_eq]
          rw [hLHat_apply, hLSharp_k, hsFull_k]
          exact (min_le_right _ _).trans (hc72 ▸ st.h_lgt2_piv hgt2)
        · have hk1' : p + 1 ≤ k.val := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · have := st.pPlus_eq_of_l2 hl2; omega
            · have := st.pPlus_eq_of_lgt2 hlgt2; omega
          have hR0_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one sys.hR.1
          have hrk_diff : DifferentiableAt ℝ (cplx (sys.rSys k)) (st.E 0) := by
            rw [st.E_zero]
            exact ((sys.smooth_rk k hk1' hk_lt_v).cplx.contDiffAt
              ((isOpen_polydiscR R₀).mem_nhds (zero_mem_polydiscR hR0_pos))).differentiableAt (by simp)
          have hLHat_comp : st.LHat k =
              (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight k) : ℂ) • VField.pullback st.E (sys.L k) := by
            have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
            have hLSharp_k : st.LSharp k = st.LPrime k := by
              simp [W7b.thm73Setting.LSharp, W7b.sharpFieldOf, hk_lt_v.ne]
            have hpb : VField.pullback st.DeltaKappa (VField.pullback st.G (VField.pullback st.Φ (sys.L k))) =
                VField.pullback st.E (sys.L k) := by
              have hc : VField.pullback st.G (VField.pullback st.Φ (sys.L k)) =
                  VField.pullback (st.Φ ∘ st.G) (sys.L k) := by
                funext y
                exact (VField.pullback_comp st.isPolyAutomorphism_Φ.isBiholomorphOn_univ st.isBiholomorphOn_G (sys.L k) (Set.mem_univ y)).symm
              funext w
              rw [hc]
              exact (VField.pullback_comp (st.isPolyAutomorphism_Φ.comp st.admissible_G.isPolyAutomorphism).isBiholomorphOn_univ
                st.isPolyAutomorphism_DeltaKappa.isBiholomorphOn_univ (sys.L k) (Set.mem_univ w)).symm
            dsimp only [W7b.thm73Setting.LHat, W7b.thm73Setting.LTilde]
            rw [hLSharp_k]
            dsimp only [W7b.thm73Setting.LPrime, W7b.rescaledFieldOf]
            have hpb' : VField.pullback st.DeltaKappa (VField.pullback st.G (VField.pullback (W7b.phiMapOf sys.Λ st.γ st.Dγ) (sys.L k))) =
                VField.pullback st.E (sys.L k) := hpb
            rw [VField.pullback_smul, VField.pullback_smul, smul_smul, hpb', ← Complex.ofReal_mul]
            have hpow : Real.rpow st.κ (1 / st.tildeWeight k) * Real.rpow st.γ (1 / st.tildeWeight k) =
                Real.rpow (st.γ * st.κ) (1 / st.tildeWeight k) := by
              rw [mul_comm]; simp only [hrp, ← Real.mul_rpow st.γ_pos.le st.κ_pos.le]
            change ((Real.rpow st.κ (1 / st.tildeWeight k) * Real.rpow st.γ (1 / st.tildeWeight k) : ℝ) : ℂ) •
              VField.pullback st.E (sys.L k) = _
            rw [hpow]
          have hrHat_eq : cplx (st.rHat k) =
              fun y => (Real.rpow (st.γ * st.κ) (-(1 / st.tildeWeight k)) : ℂ) * (cplx (sys.rSys k) ∘ st.E) y := by
            funext y; simp [cplx, st.rHat_eq_comp_E hk_lt_v y]
          have hLHat_apply : (st.LHat k).apply (cplx (st.rHat k)) 0 = (sys.L k).apply (cplx (sys.rSys k)) 0 := by
            have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
            rw [hLHat_comp, hrHat_eq, Catlin.Standard.Holomorphic.VField.smul_apply,
              VField.apply_const_mul _ _ _ 0,
              VField.pullback_apply st.isBiholomorphOn_E (sys.L k) (Set.mem_univ 0) hrk_diff,
              ← mul_assoc, ← Complex.ofReal_mul, st.E_zero]
            simp only [hrp, ← Real.rpow_add (mul_pos st.γ_pos st.κ_pos), add_neg_cancel, Real.rpow_zero,
              Complex.ofReal_one, one_mul]
          rw [hLHat_apply]
          exact (min_le_left _ _).trans (sys.pivots_ge k hk1' hk_lt_v)
    -- Steps 13-14: Clause (x) via thm73Q5, PreTrackedNoIvX, and ExtStepCoreOut assembly.
    have step13_14 :
        ∃ (out : W7b.ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K)),
          out.i₀ = i₀ ∧
          out.pPlus = st.pPlus ∧
          out.pre.toApproxSystemData = st.newSysData ∧
          out.pre.Λ = st.Λ_ext ∧
          out.pre.ψ = st.ψNext ∧
          out.pre.ψInv = st.ψNextInv ∧
          out.pre.κ = st.PiNext ∧
          out.pre.M = st.MPlus ∧
          out.E = st.E ∧
          out.EInv = st.EInv ∧
          out.κ = st.κ := by
      have hsc_all := thm73_scales_spec n T hn hT_le K st hST hCG.le hc_chi.symm.le step10_scales
      have hcl_i_two : ∀ (i : ℕ) (hi : i < st.Λ_ext.length), 1 ≤ i → i ≤ st.pPlus → st.Λ_ext[i]'hi = 2 := by
        intro i hi hi1 hip
        rcases lt_or_eq_of_le hip with hi_lt | hi_eq
        · have hi_p : i ≤ p := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · rw [st.pPlus_eq_of_l2 hl2] at hi_lt; omega
            · rw [st.pPlus_eq_of_lgt2 hlgt2] at hi_lt; omega
          have hi_sys : i < sys.Λ.length := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · rw [sys.cl_i_len, (st.h_l2_lam hl2).2]; rw [st.pPlus_eq_of_l2 hl2] at hi_lt; omega
            · rw [sys.cl_i_len]; exact Nat.lt_of_le_of_lt hi_p (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) sys.hpv)
          have hget : (sys.Λ ++ [st.lam_next])[i]'(by simpa [W7b.thm73Setting.Λ_ext] using hi) = sys.Λ[i]'hi_sys :=
            _root_.List.getElem_append_left hi_sys
          exact hget.trans (sys.cl_i_two i hi_sys hi1 hi_p)
        · subst hi_eq
          by_cases hp_eq : st.pPlus = p
          · have hi_sys : st.pPlus < sys.Λ.length := by rw [sys.cl_i_len, hp_eq]; exact sys.hpv
            have hget : (sys.Λ ++ [st.lam_next])[st.pPlus]'(by simpa [W7b.thm73Setting.Λ_ext] using hi) = sys.Λ[st.pPlus]'hi_sys :=
              _root_.List.getElem_append_left hi_sys
            exact hget.trans (sys.cl_i_two st.pPlus hi_sys hi1 hp_eq.le)
          · have hl2 : st.ell = 2 := by
              by_contra hne2
              exact hp_eq (st.pPlus_eq_of_lgt2 (lt_of_le_of_ne st.two_le_ell (fun h => hne2 h.symm)))
            have hpp : st.pPlus = v := by rw [st.pPlus_eq_of_l2 hl2, (st.h_l2_lam hl2).2]
            have hlen : sys.Λ.length = st.pPlus := sys.cl_i_len.trans hpp.symm
            have hi' : st.pPlus < (sys.Λ ++ [st.lam_next]).length := by
              simp only [List.length_append, List.length_singleton, hlen, Nat.lt_succ_self]
            have hget : (sys.Λ ++ [st.lam_next])[st.pPlus]'hi' =
                [st.lam_next][st.pPlus - sys.Λ.length]'(by
                  simp only [hlen, Nat.sub_self, List.length_singleton, Nat.zero_lt_one]) :=
              _root_.List.getElem_append_right hlen.le
            change (sys.Λ ++ [st.lam_next])[st.pPlus]'hi' = 2
            rw [hget]
            simp only [hlen, Nat.sub_self, List.getElem_cons_zero, (st.h_l2_lam hl2).1]
      have hcl_ii_r1 : ∀ z ∈ polydiscR n R, st.rHat ⟨0, S_pt.n_pos⟩ z = st.PiNext⁻¹ * S_pt.r (st.ψNext z) := by
        intro z hz
        have hz2 : z ∈ closedPolydiscR n 2 := W7b.closedPolydiscR_mono hR.2 (polydiscR_subset_closedPolydiscR R hz)
        have hEz : st.E z ∈ polydiscR n R₀ :=
          polydiscR_mono (by linarith [sys.hR.1] : (1 / 2 : ℝ) ≤ R₀) (st.E_mapsTo_closedPolydiscR_two.2.2
            (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz2)))
        have hrp1 : Real.rpow (st.γ * st.κ) (-1) = (st.γ * st.κ)⁻¹ := Real.rpow_neg_one (st.γ * st.κ)
        rw [st.rHat_eq_comp_E (show (⟨0, S_pt.n_pos⟩ : Fin n).val < v from st.one_le_v) z, st.tildeWeight_zero, div_one, hrp1,
          sys.cl_ii_r1 (st.E z) hEz]
        change (st.γ * st.κ)⁻¹ * (sys.κ⁻¹ * S_pt.r (st.ψNext z)) = (sys.κ * st.γ * st.κ)⁻¹ * S_pt.r (st.ψNext z)
        rw [← mul_assoc, ← mul_inv, mul_comm (st.γ * st.κ) sys.κ, mul_assoc]
      have hcl_ix_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v + 1 →
          (k.val = 0 ∨ (st.pPlus + 1 ≤ k.val ∧ k.val < v + 1)) → k < i →
          ∀ z ∈ polydiscR n R, (st.LHat i).apply (cplx (st.rHat k)) z = 0 := htr_all.2.2.2.2.2.2.2.1.1
      rcases htr_all.2.2.2.1 with ⟨R₁_hat, hR1_s, hR1_z, hR1_dz, hR1_eq, hR1_va, hR1_vb, hR1_vc, hR1_vd⟩
      rcases htr_all.2.2.2.2.1 with ⟨Rk_hat, hRk_s, hRk_eq, hRk_va, hRk_vb, hRk_vc⟩
      let pre : W7b.PreTrackedNoIvX R S_pt (F73 K) st.pPlus (v + 1) :=
        { rSys := st.rHat, L := st.LHat, hR := hR,
          hpv := st.pPlus_add_one_le_v_add_one, hvn := st.v_add_one_le_n,
          smooth_r1 := step9_transport.1, smooth_rk := step9_transport.2.1, smooth_Lk := step9_transport.2.2,
          Λ := st.Λ_ext, cl_i_len := st.Λ_ext_length, cl_i_mem := st.hΛ_ext_mem, cl_i_two := hcl_i_two,
          ψ := st.ψNext, ψInv := st.ψNextInv, κ := st.PiNext,
          cl_ii_hol_ψ := st.differentiable_ψNext, cl_ii_hol_ψInv := st.differentiable_ψNextInv,
          cl_ii_leftInv := st.leftInverse_ψNextInv, cl_ii_rightInv := st.rightInverse_ψNextInv,
          cl_ii_origin := st.ψNext_zero,
          cl_ii_mapsTo := step11_T1T2.2.1.mono_left (polydiscR_subset_closedPolydiscR R),
          cl_ii_κ_pos := mul_pos (mul_pos sys.cl_ii_κ_pos st.γ_pos) st.κ_pos,
          cl_ii_r1 := hcl_ii_r1,
          M := st.MPlus, cl_iii_a := hsc_all.1,
          cl_iii_b := fun j hj => hsc_all.2.1 j (by omega),
          cl_iii_c := hsc_all.2.2.1, cl_iii_d := hsc_all.2.2.2.1, cl_iii_e := hsc_all.2.2.2.2,
          R₁ := R₁_hat, cl_v_smooth := hR1_s, cl_v_zero := hR1_z, cl_v_dzero := hR1_dz,
          cl_v_eq := hR1_eq, cl_v_a := hR1_va, cl_v_b := hR1_vb, cl_v_c := hR1_vc, cl_v_d := hR1_vd,
          Rk := Rk_hat, cl_vi_smooth := hRk_s, cl_vi_eq := hRk_eq, cl_vi_a := hRk_va, cl_vi_b := hRk_vb, cl_vi_c := hRk_vc,
          cl_vii := htr_all.2.2.2.2.2.1,
          cl_viii_levi := htr_all.2.2.2.2.2.2.1.1, cl_viii_det := htr_all.2.2.2.2.2.2.1.2,
          cl_ix_tang := hcl_ix_tang, cl_ix_orth := htr_all.2.2.2.2.2.2.2.1.2,
          w := st.wNext, useIm := st.useImNext,
          cl_xi_len := htr_all.2.2.2.2.2.2.2.2.1, cl_xi_alpha := htr_all.2.2.2.2.2.2.2.2.2.1,
          cl_xi_beta := htr_all.2.2.2.2.2.2.2.2.2.2.1, cl_xi_gamma := htr_all.2.2.2.2.2.2.2.2.2.2.2.1,
          cl_xi_delta := htr_all.2.2.2.2.2.2.2.2.2.2.2.2.1, cl_xii := htr_all.2.2.2.2.2.2.2.2.2.2.2.2.2,
          mapsTo_closed := step11_T1T2.2.1, record_ge := step11_T1T2.1, pivots_ge := step11_T1T2.2.2 }
      have hsatX : pre.SatisfiesX := by
        intro α β hw_lt
        have hq5_sp := thm73_C_Q5_valid_spec n T hn hT_le K
        have hdc : S_pt.δ₀ ≤ thm73_δ_core_aux n T K := hδ_core
        simp only [thm73_δ_core_aux, hn, hT_le, and_self, ↓reduceDIte] at hdc
        have hδ_q5 : S_pt.δ₀ ≤ (thm73_κ_valid n T hn hT_le K / thm73_C_Q5_valid n T hn hT_le K) ^ (4 * T ^ n) :=
          ((hdc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hCQ5_pos : 0 < thm73_C_Q5_valid n T hn hT_le K := lt_of_lt_of_le zero_lt_one hq5_sp.1
        have hκ_pos : 0 < st.κ := st.κ_pos
        have hrpow_q5 : Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ n)⁻¹ / 4) ≤ st.κ / thm73_C_Q5_valid n T hn hT_le K := by
          have hTn_pos : (0 : ℝ) < (T : ℝ) ^ n := by positivity
          calc S_pt.δ₀ ^ (((S_pt.T : ℝ) ^ n)⁻¹ / 4)
              ≤ ((thm73_κ_valid n T hn hT_le K / thm73_C_Q5_valid n T hn hT_le K) ^ (4 * T ^ n : ℕ)) ^
                  (((T : ℝ) ^ n)⁻¹ / 4) := by
                rw [hSptT]; exact Real.rpow_le_rpow S_pt.δ₀_pos.le hδ_q5 (by positivity)
            _ = st.κ / thm73_C_Q5_valid n T hn hT_le K := by
                rw [← hκ_eq, ← Real.rpow_natCast _ (4 * T ^ n),
                  ← Real.rpow_mul (div_pos hκ_pos hCQ5_pos).le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
                have hexp : ((4 : ℝ) * (T : ℝ) ^ n) * (((T : ℝ) ^ n)⁻¹ / 4) = 1 := by
                  field_simp [hTn_pos.ne']
                rw [hexp, Real.rpow_one]
        have hcond : thm73_C_Q5_valid n T hn hT_le K * st.κ⁻¹ * Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ n)⁻¹ / 4) ≤ 1 := by
          calc thm73_C_Q5_valid n T hn hT_le K * st.κ⁻¹ * Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ n)⁻¹ / 4)
              ≤ thm73_C_Q5_valid n T hn hT_le K * st.κ⁻¹ * (st.κ / thm73_C_Q5_valid n T hn hT_le K) :=
                mul_le_mul_of_nonneg_left hrpow_q5 (mul_nonneg hCQ5_pos.le (inv_nonneg.mpr hκ_pos.le))
            _ = 1 := by field_simp [hCQ5_pos.ne', hκ_pos.ne']
        have hres := hq5_sp.2 st hST (by rw [hK', hSptT]) hCG.le hcond α β hw_lt
        simpa [pre, (F73 K).hCx] using hres
      have hCE_eq : thm73_C_Gchi n T hn hT_le K = C_E_fn K :=
        (thm73_C_E_fn_eq n T hn hT_le K).symm
      have hκfn_eq : thm73_κ_valid n T hn hT_le K = κ_fn K :=
        (thm73_κ_fn_eq n T hn hT_le K).symm
      let out : W7b.ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K) :=
        { i₀ := i₀, hi_succ := hi_succ, crossing := hcross,
          pPlus := st.pPlus, pre := pre, satX := hsatX,
          pre_Λ := by change st.Λ_ext = sys.Λ ++ [H.candLam i₀]; rw [← hlam_n]; rfl,
          κ := st.κ, κ_mem := ⟨by rw [← hκfn_eq, ← hκ_eq], st.κ_lt_one.le⟩,
          E := st.E, EInv := st.EInv,
          E_poly := st.isPolyAutomorphism_E.1, EInv_poly := st.isPolyAutomorphism_EInv.1,
          E_leftInv := st.leftInverse_EInv, E_rightInv := st.rightInverse_EInv, E_zero := st.E_zero,
          pre_ψ := rfl,
          E_head := by
            dsimp only
            intro j hj z
            rw [← hlam_s, st.E_apply_lt hj z, listRecip_of_lt sys.Λ (by rw [sys.cl_i_len]; exact hj),
              st.tildeWeight_of_lt hj, one_div]
            rfl,
          E_tail := fun j hj => (st.E_apply_ge hj).2,
          E_norm := by
            dsimp only
            rw [← hlam_s]
            have hE := (W7b.thm73E st).2.2.2.2.1
            rw [hCG, hCE_eq] at hE
            exact hE,
          E_mapsTo := fun z hz => st.E_mapsTo_closedPolydiscR_two.2.2
            (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz)),
          tw3 := by
            dsimp only
            rw [← hlam_s]
            exact step8_E.1 }
      exact ⟨out, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases step13_14 with ⟨out, hi₀_eq, hp, hdata, hΛ, hψ, hψInv, hκ_eq, hM, hE, hEInv, hout_κ⟩
    refine ⟨st, out, ?_, ?_, ?_, hp, hdata, hΛ, hψ, hψInv, hκ_eq, hM, hE, hEInv, hout_κ, step8_E.2⟩
    · rw [hc72]
      exact thm73_c72_le_one n T K
    · rw [hlam_n, hi₀_eq]
    · rw [hlam_s]
      congr 1
      exact Fin.ext (by simp [hi₀_eq])
  -- Step 12: Tail-disc Clause (iv) on st6.V ∩ bΩ via tailDisc.
  have step12_tailDisc :
      ∀ {S : W7b.standing n}, S.T = T →
        ∀ (st6 : W7b.ConstantOrderUpToStage6 S),
          ∃ δ_tail : ℝ, 0 < δ_tail ∧ st6.IsTailDiscAt δ_tail := by
    intro S hST st6
    obtain ⟨δ_tail, hδ_tail_pos, htail⟩ :=
      W7b.tailDisc n T (st6.ops.one_le_C_star S) (st6.ops.c_star_mem_Ioc S)
        st6.KStarAll.hc_Pi st6.hc34_pos (st6.toStage3Data.hr_norm_nonneg 1)
    refine ⟨δ_tail, hδ_tail_pos, ?_⟩
    intro δ₀ hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf R P p μ pre hdom hv_le η hη
    let S_pt : StandingData n := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf
    let pre' : W7b.PreTrackedNoIvX R S_pt st6.KStarAll p μ := pre.mono_package hdom
    have hM_nn : ∀ j : Fin n, 0 ≤ pre'.M j := fun j => by
      have hpos0 : 0 < pre'.M ⟨0, S_pt.n_pos⟩ :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) pre'.cl_iii_a.1
      have h0j : pre'.M ⟨0, S_pt.n_pos⟩ ≤ st6.KStarAll.B.C_ord * pre'.M j :=
        pre'.cl_iii_c ⟨0, S_pt.n_pos⟩ j (Nat.zero_le j.val)
      have hC_pos : 0 < st6.KStarAll.B.C_ord := lt_of_lt_of_le zero_lt_one st6.KStarAll.B.one_le_C_ord
      by_contra hlt
      push Not at hlt
      have : st6.KStarAll.B.C_ord * pre'.M j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_pos.le hlt.le
      linarith
    have hμ1 : 1 ≤ μ := pre.cl_i_len ▸ pre.cl_i_mem.1
    have hμd : μ ≤ n - S_pt.q + 1 := pre.cl_i_len ▸ pre.cl_i_mem.2.1
    have hψ0_mem : pre'.ψ 0 ∈ st6.V ∩ frontier S_pt.Ω := by
      rw [pre'.cl_ii_origin]
      exact ⟨hzV, hzf⟩
    have hψ_maps1 : Set.MapsTo pre'.ψ (closedPolydiscR n 1) S_pt.U₀ :=
      pre'.mapsTo_closed.mono_left (W7b.closedPolydiscR_mono pre'.hR.1)
    have hC_ord_le : st6.KStarAll.B.C_ord ≤ st6.C_star := st6.KStarAll.C_ord_le_CSharp
    have hC_iii_le : st6.KStarAll.B.C_iii ≤ st6.C_star := st6.KStarAll.C_iii_le_CSharp
    have hdz0 : dz ⟨0, S_pt.n_pos⟩ (cplx (pre'.rSys ⟨0, S_pt.n_pos⟩)) 0 = 1 :=
      thm73_preTracked_dz0_eq_one pre'
    exact htail S_pt hST hδ₀_le
      (fun {ζ} hζ {σ} hσ {g} hnorm hmaps hg0 hbdd => st6.thm34_est_on_V hζ hσ hnorm hmaps hg0 hbdd)
      (fun z hz α β hord => st6.toStage3Data.hr_norm_bound 1 α β hord z (subset_closure hz))
      hμ1 hμd pre'.cl_i_len pre'.cl_i_mem
      (pre'.cl_ii_hol_ψ.differentiableOn.mono (Set.subset_univ _))
      pre'.cl_ii_hol_ψ.continuous.continuousOn
      hψ0_mem hψ_maps1
      pre'.cl_iii_a.1 pre'.cl_iii_a.2
      (fun j hj => by simpa using pre'.cl_iii_b j hj)
      (fun i j hij => (pre'.cl_iii_c i j hij).trans
        (mul_le_mul_of_nonneg_right hC_ord_le (hM_nn j)))
      (fun i j z hz => (pre'.cl_iii_d i j z (unitPolydisc_subset_polydiscR pre'.hR.1 hz)).trans
        (mul_le_mul_of_nonneg_right hC_iii_le (hM_nn j)))
      (fun z hz => (pre'.cl_iii_e z (unitPolydisc_subset_polydiscR pre'.hR.1 hz)).1)
      pre'.cl_ii_κ_pos pre'.record_ge
      (fun z hz => pre'.cl_ii_r1 z (unitPolydisc_subset_polydiscR pre'.hR.1 hz))
      hdz0 η hη
  refine ⟨F73, κ_fn, C_E_fn, δ_73_core, hStep15_consts, ?_, ?_⟩
  · intro S hST
    have hAt : ∀ K : W7b.ConstPackage, W7b.IsThm73OpsAt S F73 κ_fn C_E_fn K (δ_73_core K) := by
      intro K δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f R₀ R p v hv sys hR hδ₆ hδ_c
      obtain ⟨_, out, _⟩ := hCoreExt hST K hδ₀_pos hδ₀_lt hz₀U hz₀f hv sys hR hδ₆ hδ_c
      exact ⟨out⟩
    exact ⟨⟨δ_73_core, fun K => (hStep15_consts K).2.2, hAt⟩, hAt, hCoreExt hST⟩
  · intro S hST st6
    obtain ⟨δ_tail, hδ_tail_pos, htail⟩ := step12_tailDisc hST st6
    refine ⟨?_, ?_⟩
    · intro K hK_dom hK_out_dom
      obtain ⟨δ_73, hδ_73_pos, hext⟩ :=
        st6.exists_thm73_step hδ_tail_pos htail hK_dom hK_out_dom
      refine ⟨δ_73, hδ_73_pos, fun hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf R₀ R p v hv sys hR => ?_⟩
      obtain ⟨out, hiv, _⟩ := hext hδ₀_pos hδ₀_lt hδ₀_le hzV hzf hv sys hR
      exact ⟨out, hiv, out.pre_Λ, out.pre_ψ, out.tw3.Pi_eq⟩
    · intro K hK_dom hK_out_dom
      let δ_thr : ℝ := min (deltaSix n S.q S.T K.B) (min (δ_73_core K) δ_tail)
      have hδ_thr_pos : 0 < δ_thr :=
        lt_min (deltaSix_pos S.one_le_n S.one_le_q S.one_le_T K.B)
          (lt_min (hStep15_consts K).2.2 hδ_tail_pos)
      refine ⟨δ_thr, hδ_thr_pos, fun {δ₀} hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf R₀ R p v hv sys hR => ?_⟩
      have hδ₆ : δ₀ ≤ deltaSix n S.q S.T K.B := hδ₀_le.trans (min_le_left _ _)
      have hδ_c : δ₀ ≤ δ_73_core K := (hδ₀_le.trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ_t : δ₀ ≤ δ_tail := (hδ₀_le.trans (min_le_right _ _)).trans (min_le_right _ _)
      obtain ⟨st, out, hc72, hln, hls, hp, hdata, hΛ, hψ, hψInv, hκ_eq, hM, hE, hEInv, hout_κ, hEm⟩ :=
        hCoreExt hST K hδ₀_pos hδ₀_lt (st6.V_subset_U₀ hzV) hzf hv sys hR hδ₆ hδ_c
      have hiv : out.pre.SatisfiesIv := htail hδ₀_pos hδ₀_lt hδ_t hzV hzf out.pre hK_out_dom
      let sys_next_raw := out.pre.toTracked hiv out.satX
      let sys_next : W7b.Tracked R (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) (F73 K) st.pPlus (v + 1) :=
        hp ▸ sys_next_raw
      have hcast := thm73_tracked_p_cast hp sys_next_raw
      exact ⟨st, sys_next, out, hiv, hc72, hln, hls, hp,
        hcast.1.trans hdata, hcast.2.1.trans hΛ, hcast.2.2.1.trans hψ,
        hcast.2.2.2.1.trans hψInv, hcast.2.2.2.2.1.trans hκ_eq,
        hcast.2.2.2.2.2.trans hM, hE, hEInv, hout_κ, hEm⟩

end Catlin.C87
