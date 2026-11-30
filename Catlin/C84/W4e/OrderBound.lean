import Mathlib
import Catlin.Core.Param
import Catlin.C84.W1a.DAngeloType
import Catlin.Cited.Taylor

set_option autoImplicit false

open scoped ENNReal ContDiff ComplexConjugate Topology
open Catlin Catlin.C84

namespace Catlin.C84.W4

private abbrev cn1OfC (t : ℂ) : Cn 1 :=
  Cn.mk (fun _ => t)

private noncomputable def cn1Equiv : Cn 1 ≃ₗᵢ[ℂ] ℂ where
  toFun z := z 0
  invFun := cn1OfC
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    apply Cn.ext
    intro j
    rw [Subsingleton.elim j 0]
  right_inv _ := rfl
  norm_map' z := by
    change ‖z 0‖ = ‖z‖
    have hz : z = (z 0) • (Cn.e 0 : Cn 1) := by
      apply Cn.ext
      intro j
      rw [Subsingleton.elim j 0]
      simp [Cn.e]
    conv_rhs => rw [hz]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

private theorem norm_cn1OfC (t : ℂ) : ‖cn1OfC t‖ = ‖t‖ :=
  cn1Equiv.symm.norm_map t

private theorem cn1OfC_real_smul (ε : ℝ) (t : ℂ) :
    cn1OfC ((ε : ℂ) * t) = ε • cn1OfC t := by
  apply Cn.ext
  intro _
  simp [cn1OfC, Complex.real_smul]

private theorem wirt_comp_cn1Equiv_zero (h : ℂ → ℂ) (α β : Fin 1 → ℕ) :
    wirt α β (h ∘ cn1Equiv) (0 : Cn 1) =
      (dzDir (1 : ℂ))^[α 0] ((dzbarDir (1 : ℂ))^[β 0] h) (0 : ℂ) := by
  let L : Cn 1 ≃L[ℂ] ℂ := cn1Equiv.toContinuousLinearEquiv
  have hw := congrFun (wirtDir_comp_cle L (fun j : Fin 1 => Cn.e j) α β h) (0 : Cn 1)
  have he : L ∘ (fun j : Fin 1 => Cn.e j) = fun _ : Fin 1 => (1 : ℂ) := by
    funext j
    rw [Subsingleton.elim j 0]
    change (Cn.e (0 : Fin 1)) 0 = 1
    simp [Cn.e]
  have hL0 : L (0 : Cn 1) = (0 : ℂ) := map_zero L
  have hfin : List.finRange 1 = [(0 : Fin 1)] := rfl
  change wirtDir (fun j : Fin 1 => Cn.e j) α β (h ∘ L) (0 : Cn 1) = _
  rw [hw, Function.comp_apply, he, hL0]
  simp [wirtDir, hfin]

private theorem vanishOrder1_eq_coe_iff {h : ℂ → ℂ} {k : ℕ}
    (hv : vanishOrder1 h = (k : ℕ∞)) :
    (∀ a b : ℕ, a + b < k →
      (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[b] h) (0 : ℂ) = 0) ∧
    (∃ a b : ℕ, a + b = k ∧
      (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[b] h) (0 : ℂ) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_contra hne
    have hle : vanishOrder1 h ≤ ((a + b : ℕ) : ℕ∞) := by
      unfold vanishOrder1
      exact sInf_le ⟨a, b, hne, rfl⟩
    rw [hv] at hle
    have hab' : k ≤ a + b := Nat.cast_le.mp hle
    omega
  · by_contra hall
    have hall' : ∀ a b : ℕ, a + b = k →
        (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[b] h) (0 : ℂ) = 0 := by
      intro a b hab
      by_contra hne
      exact hall ⟨a, b, hab, hne⟩
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ vanishOrder1 h := by
      unfold vanishOrder1
      refine le_sInf ?_
      rintro m ⟨a, b, hne, rfl⟩
      have hle : vanishOrder1 h ≤ ((a + b : ℕ) : ℕ∞) := by
        unfold vanishOrder1
        exact sInf_le ⟨a, b, hne, rfl⟩
      rw [hv] at hle
      have hab_ge : k ≤ a + b := Nat.cast_le.mp hle
      have hab_ne : a + b ≠ k := fun heq => hne (hall' a b heq)
      have hab_gt : k + 1 ≤ a + b := by omega
      exact Nat.cast_le.mpr hab_gt
    rw [hv] at hge
    have hk1 : k + 1 ≤ k := Nat.cast_le.mp hge
    omega

private theorem toFn_smul_of_isHomog_one {k : ℕ} {P : Poly (Fin 1)}
    (hP : P.IsHomog (fun _ => 1) (k : ℝ)) (ε : ℝ) (z : Cn 1) :
    Poly.toFn P (ε • z) = (ε : ℂ) ^ k * Poly.toFn P z := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  have hsum : ∀ Q : Finset ((Fin 1 ⊕ Fin 1) →₀ ℕ),
      Poly.toFn (∑ d ∈ Q, MvPolynomial.monomial d (P.coeff d)) =
        fun w => ∑ d ∈ Q, Poly.toFn (MvPolynomial.monomial d (P.coeff d)) w := by
    intro Q; funext w; simp [Poly.toFn, Poly.zeval]
  rw [hsum]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Catlin.Standard.Calculus.toFn_monomial_smul_real]
  have hdeg : (d.sum fun _ e => e) = k := by
    have hc : Poly.zcoeff P (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj]
      exact MvPolynomial.mem_support_iff.mp hd
    have hw := (Poly.isHomog_iff (fun _ : Fin 1 => (1 : ℝ)) (k : ℝ) P).mp hP _ _ hc
    have hwt : wt (fun _ : Fin 1 => (1 : ℝ)) (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) =
        ((d (Sum.inl 0) + d (Sum.inr 0) : ℕ) : ℝ) := by
      simp [wt]
    have hdsum : (d.sum fun _ e => e) = d (Sum.inl 0) + d (Sum.inr 0) := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
      simp
    rw [hdsum]
    exact_mod_cast (hwt.symm.trans hw)
  rw [hdeg]

private theorem exists_unit_toFn_ne_zero {k : ℕ} {P : Poly (Fin 1)}
    (hP_ne : P ≠ 0) (hP_hom : P.IsHomog (fun _ => 1) (k : ℝ)) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ Poly.toFn P (cn1OfC τ) ≠ 0 := by
  have hex : ∃ z₀ : Cn 1, Poly.toFn P z₀ ≠ 0 := by
    by_contra hall
    exact hP_ne ((Catlin.Standard.Calculus.toFn_eq_zero_iff P).mp fun z =>
      not_not.mp fun hz => hall ⟨z, hz⟩)
  obtain ⟨z₀, hz₀⟩ := hex
  have hz₀_eq : cn1OfC (z₀ 0) = z₀ := cn1Equiv.left_inv z₀
  rw [← hz₀_eq] at hz₀
  set t₀ : ℂ := z₀ 0
  by_cases ht₀ : t₀ = 0
  · refine ⟨1, norm_one, ?_⟩
    have h0 : cn1OfC t₀ = (0 : ℝ) • cn1OfC 1 := by
      rw [← cn1OfC_real_smul, ht₀]
      simp
    have hscale := toFn_smul_of_isHomog_one hP_hom 0 (cn1OfC 1)
    rw [← h0] at hscale
    intro h1
    rw [h1, mul_zero] at hscale
    exact hz₀ hscale
  · have hn_pos : 0 < ‖t₀‖ := norm_pos_iff.mpr ht₀
    refine ⟨((‖t₀‖⁻¹ : ℝ) : ℂ) * t₀, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
        inv_mul_cancel₀ hn_pos.ne']
    · rw [cn1OfC_real_smul, toFn_smul_of_isHomog_one hP_hom]
      refine mul_ne_zero ?_ hz₀
      exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn_pos.ne'))

/-- [c84:aux:W4-order-bound] Power-bound criterion for vanishing order at `0 ∈ ℂ`: if `h` is smooth near `0` and `‖h t‖ ≤ C * ‖t‖ ^ s` near `0` for some real `s > 0`, then `ν(h) ≥ s`. -/
theorem orderBound {h : ℂ → ℂ} (hh : SmoothNear h (0 : ℂ)) {C s : ℝ} (hs : 0 < s)
    (hbnd : ∀ᶠ t in nhds (0 : ℂ), ‖h t‖ ≤ C * ‖t‖ ^ s) :
    (s : WithTop ℝ) ≤ ennrealToWithTopReal ((vanishOrder1 h : ℕ∞) : ℝ≥0∞) := by
  have _ := hs
  cases hv : vanishOrder1 h with
  | top =>
    simp
  | coe k =>
    have hrhs : ennrealToWithTopReal (((k : ℕ∞) : ℝ≥0∞)) = ((k : ℝ) : WithTop ℝ) := by
      change ennrealToWithTopReal (k : ℝ≥0∞) = ((k : ℝ) : WithTop ℝ)
      rw [ennrealToWithTopReal_natCast]
      simp
    rw [hrhs, WithTop.coe_le_coe]
    by_contra! hks
    let f : Cn 1 → ℂ := h ∘ cn1Equiv
    let P : Poly (Fin 1) := Catlin.Standard.Calculus.wirtTaylorPoly k f 0
    -- Step 1: T_k h = h_k is a nonzero homogeneous polynomial of degree k in (t, t̄)
    -- with |h(t) - h_k(t)| ≤ C' |t|^{k+1} near 0.
    have step1 : P ≠ 0 ∧ P.IsHomog (fun _ => 1) (k : ℝ) ∧
        ∃ C' > 0, ∀ᶠ t in nhds (0 : ℂ),
          ‖h t - Poly.toFn P (cn1OfC t)‖ ≤ C' * ‖t‖ ^ (k + 1) := by
      obtain ⟨hvan_lt, ⟨a, b, hab, hne_ab⟩⟩ := vanishOrder1_eq_coe_iff hv
      refine ⟨?_, ?_, ?_⟩
      · intro hP0
        let α : Fin 1 → ℕ := fun _ => a
        let β : Fin 1 → ℕ := fun _ => b
        have hzc : Poly.zcoeff P α β ≠ 0 := by
          rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly]
          have hle : midxAbs α + midxAbs β ≤ k := by simp [α, β, midxAbs, hab]
          simp only [hle, ↓reduceIte]
          refine div_ne_zero ?_ (mul_ne_zero
            (Nat.cast_ne_zero.mpr (midxFact_pos α).ne')
            (Nat.cast_ne_zero.mpr (midxFact_pos β).ne'))
          simpa [f, α, β, wirt_comp_cn1Equiv_zero] using hne_ab
        rw [hP0] at hzc
        simp [Poly.zcoeff] at hzc
      · rw [Poly.isHomog_iff]
        intro α β hzc
        rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly] at hzc
        split_ifs at hzc with hle
        · have hw_ne : wirt α β f 0 ≠ 0 := fun h0 => by simp [h0] at hzc
          rw [wirt_comp_cn1Equiv_zero] at hw_ne
          have hnot_lt : ¬ (α 0 + β 0 < k) := fun hlt => hw_ne (hvan_lt (α 0) (β 0) hlt)
          have hle' : α 0 + β 0 ≤ k := by simpa [midxAbs] using hle
          have heq : α 0 + β 0 = k := by omega
          have hwt : wt (fun _ : Fin 1 => (1 : ℝ)) α β = ((α 0 + β 0 : ℕ) : ℝ) := by
            simp [wt]
          rw [hwt, heq]
        · exact False.elim (hzc rfl)
      · obtain ⟨U, hU_open, h0U, hhU⟩ := hh
        obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
        have hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn 1) R) := by
          have hL_cd : ContDiff ℝ ∞ cn1Equiv := by
            have heq_fn : (cn1Equiv : Cn 1 → ℂ) = fun z : Cn 1 => z 0 := rfl
            rw [heq_fn]
            exact ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          refine hhU.comp hL_cd.contDiffOn ?_
          intro z hz
          apply hball_sub
          rw [Metric.mem_ball, dist_zero_right] at hz ⊢
          rwa [cn1Equiv.norm_map]
        have hr_nonneg : 0 ≤ R / 2 := (half_pos hR_pos).le
        have hBV : Metric.closedBall (0 : Cn 1) (R / 2) ⊆ Metric.ball (0 : Cn 1) R :=
          Metric.closedBall_subset_ball (half_lt_self hR_pos)
        obtain ⟨C', hC'_pos, hC'_bnd⟩ :=
          Catlin.Cited.taylor_c_wirt hR_pos hr_nonneg hBV hf_ball k
            (α := 0) (β := 0) (by simp)
        refine ⟨C', hC'_pos, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hR_pos)] with t ht
        have hz_mem : cn1OfC t ∈ Metric.closedBall (0 : Cn 1) (R / 2) := by
          apply Metric.ball_subset_closedBall
          rw [Metric.mem_ball, dist_zero_right] at ht ⊢
          rwa [norm_cn1OfC]
        have hb := hC'_bnd (cn1OfC t) hz_mem
        have hc : cn1Equiv (cn1OfC t) = t := rfl
        simpa [f, P, hc, wirt_zero, midxAbs_zero, norm_cn1OfC] using hb
    -- Step 2: Choose τ with ‖τ‖ = 1 and h_k(τ) ≠ 0; scaling t = ε τ for small ε > 0
    -- gives ‖h(ε τ)‖ ≥ (1/2)|h_k(τ)| ε^k, contradicting ‖h(ε τ)‖ ≤ C ε^s with s > k.
    have step2 : False := by
      obtain ⟨hP_ne, hP_hom, C', hC'_pos, hrem⟩ := step1
      obtain ⟨τ, hτ_norm, hτ_ne⟩ := exists_unit_toFn_ne_zero hP_ne hP_hom
      set a : ℝ := ‖Poly.toFn P (cn1OfC τ)‖
      have ha_pos : 0 < a := norm_pos_iff.mpr hτ_ne
      let curve : ℝ → ℂ := fun ε => (ε : ℂ) * τ
      have hcurve_tendsto : Filter.Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        have hcont : Continuous curve := Complex.continuous_ofReal.mul continuous_const
        have h0 : curve 0 = 0 := by simp [curve]
        exact (hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds
      have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have hev_rem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ‖h (curve ε) - Poly.toFn P (cn1OfC (curve ε))‖ ≤ C' * ‖curve ε‖ ^ (k + 1) :=
        hcurve_tendsto.eventually hrem
      have hev_bnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h (curve ε)‖ ≤ C * ‖curve ε‖ ^ s :=
        hcurve_tendsto.eventually hbnd
      have hev_small1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a / (2 * C') :=
        Filter.eventually_of_mem
          (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos ha_pos (mul_pos zero_lt_two hC'_pos))))
          fun _ h => h
      have hdiff_pos : 0 < s - (k : ℝ) := sub_pos.mpr hks
      let M : ℝ := max C 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      let B : ℝ := a / (4 * M)
      have hB_pos : 0 < B := div_pos ha_pos (by positivity)
      let δ : ℝ := B ^ (1 / (s - (k : ℝ)))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hB_pos _
      have hev_small2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)) fun _ h => h
      have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨ε, hε_pos, hε_rem, hε_bnd, hε_s1, hε_s2⟩ :=
        (hev_pos.and (hev_rem.and (hev_bnd.and (hev_small1.and hev_small2)))).exists
      have hnorm_curve : ‖curve ε‖ = ε := by
        simp [curve, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, hτ_norm]
      have hhk_norm : ‖Poly.toFn P (cn1OfC (curve ε))‖ = ε ^ k * a := by
        rw [cn1OfC_real_smul, toFn_smul_of_isHomog_one hP_hom, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hrev : ‖Poly.toFn P (cn1OfC (curve ε))‖ -
          ‖h (curve ε) - Poly.toFn P (cn1OfC (curve ε))‖ ≤ ‖h (curve ε)‖ := by
        have htri := norm_sub_le (h (curve ε)) (h (curve ε) - Poly.toFn P (cn1OfC (curve ε)))
        rw [sub_sub_cancel] at htri
        linarith
      rw [hhk_norm] at hrev
      rw [hnorm_curve] at hε_rem hε_bnd
      have hC'_eps : C' * ε ≤ (1 / 2 : ℝ) * a := by
        have h1 : ε * (2 * C') < a := (lt_div_iff₀ (mul_pos zero_lt_two hC'_pos)).mp hε_s1
        linarith
      have hrem_half : C' * ε ^ (k + 1) ≤ (1 / 2 : ℝ) * a * ε ^ k := by
        have hpow_nn : 0 ≤ ε ^ k := pow_nonneg hε_pos.le k
        calc C' * ε ^ (k + 1)
            = ε ^ k * (C' * ε) := by rw [pow_succ]; ring
          _ ≤ ε ^ k * ((1 / 2 : ℝ) * a) := mul_le_mul_of_nonneg_left hC'_eps hpow_nn
          _ = (1 / 2 : ℝ) * a * ε ^ k := by ring
      have hlow : (1 / 2 : ℝ) * a * ε ^ k ≤ ‖h (curve ε)‖ := by
        linarith
      have hup1 : ‖h (curve ε)‖ ≤ M * ε ^ s := by
        calc ‖h (curve ε)‖
            ≤ C * ε ^ s := hε_bnd
          _ ≤ M * ε ^ s :=
              mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hε_pos.le s)
      have hrpow_split : ε ^ s = ε ^ k * ε ^ (s - (k : ℝ)) := by
        have hadd : (k : ℝ) + (s - (k : ℝ)) = s := by ring
        calc ε ^ s
            = ε ^ ((k : ℝ) + (s - (k : ℝ))) := by rw [hadd]
          _ = ε ^ (k : ℝ) * ε ^ (s - (k : ℝ)) := Real.rpow_add hε_pos (k : ℝ) (s - (k : ℝ))
          _ = ε ^ k * ε ^ (s - (k : ℝ)) := by rw [Real.rpow_natCast]
      have hcomb : ((1 / 2 : ℝ) * a) * ε ^ k ≤ (M * ε ^ (s - (k : ℝ))) * ε ^ k := by
        calc ((1 / 2 : ℝ) * a) * ε ^ k
            ≤ ‖h (curve ε)‖ := hlow
          _ ≤ M * ε ^ s := hup1
          _ = (M * ε ^ (s - (k : ℝ))) * ε ^ k := by rw [hrpow_split]; ring
      have hle_contra : (1 / 2 : ℝ) * a ≤ M * ε ^ (s - (k : ℝ)) :=
        le_of_mul_le_mul_right hcomb (pow_pos hε_pos k)
      have hrpow_lt : ε ^ (s - (k : ℝ)) < B := by
        calc ε ^ (s - (k : ℝ))
            < δ ^ (s - (k : ℝ)) := Real.rpow_lt_rpow hε_pos.le hε_s2 hdiff_pos
          _ = (B ^ (1 / (s - (k : ℝ)))) ^ (s - (k : ℝ)) := rfl
          _ = B ^ ((1 / (s - (k : ℝ))) * (s - (k : ℝ))) := (Real.rpow_mul hB_pos.le _ _).symm
          _ = B ^ (1 : ℝ) := by rw [one_div_mul_cancel hdiff_pos.ne']
          _ = B := Real.rpow_one B
      have hM_lt : M * ε ^ (s - (k : ℝ)) < (1 / 2 : ℝ) * a := by
        calc M * ε ^ (s - (k : ℝ))
            < M * B := mul_lt_mul_of_pos_left hrpow_lt hM_pos
          _ = M * (a / (4 * M)) := rfl
          _ = (1 / 4 : ℝ) * a := by field_simp [hM_pos.ne']
          _ < (1 / 2 : ℝ) * a := by linarith
      linarith
    exact step2.elim

end Catlin.C84.W4
