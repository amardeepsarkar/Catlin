import Catlin.C87.W7a3.ScaledJet
import Catlin.Cited.SmoothReciprocal

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-jet-calculus] Calculus rules for the scaled origin jet classes `ScaledJet`: monotonicity and rescaling, sums and scalar multiples, conjugation and real/imaginary parts, products, Wirtinger derivatives, ordinary origin bounds, and smooth reciprocals. -/
theorem scaledJetCalculus {n : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d) (N : ℕ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ((∀ {N' : ℕ} {A' K'' : ℝ}, N' ≤ N → A ≤ A' → K ≤ K'' →
        ScaledJet d N A K ⊆ ScaledJet d N' A' K'') ∧
      (∀ {c : ℝ}, 0 < c → ScaledJet d N (c * A) K = ScaledJet d N A (c * K))) ∧
    (∀ {f g : Cn n → ℂ} (lam : ℂ),
      f ∈ ScaledJet d N A K → g ∈ ScaledJet d N A K' →
        (f + g) ∈ ScaledJet d N A (K + K') ∧
        (fun z => lam * f z) ∈ ScaledJet d N A (‖lam‖ * K)) ∧
    (∀ {f : Cn n → ℂ}, f ∈ ScaledJet d N A K →
      (fun z => conj (f z)) ∈ ScaledJet d N A K ∧
      cplx (fun z => (f z).re) ∈ ScaledJet d N A K ∧
      cplx (fun z => (f z).im) ∈ ScaledJet d N A K) ∧
    (∀ {f g : Cn n → ℂ},
      f ∈ ScaledJet d N A K → g ∈ ScaledJet d N B K' →
        (f * g) ∈ ScaledJet d N (A * B) ((2 : ℝ) ^ N * K * K')) ∧
    (∀ {f : Cn n → ℂ} (k : Fin n),
      f ∈ ScaledJet d (N + 1) A K →
        dz k f ∈ ScaledJet d N (A / d k) K ∧
        dzbar k f ∈ ScaledJet d N (A / d k) K) ∧
    (∀ {f : Cn n → ℂ}, SmoothNear f 0 →
      (∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N → ‖wirt α β f 0‖ ≤ K) →
        f ∈ ScaledJet d N 1 K) ∧
    (∀ {f : Cn n → ℂ} {c : ℝ}, 0 < c →
      f ∈ ScaledJet d N A K → c * A ≤ ‖f 0‖ →
        let Krec : ℕ → ℝ := fun m =>
          Nat.rec (1 / c) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K * prev / c)) m
        (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
          (∀ z ∈ U, f z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / f) U) ∧
        (1 / f) ∈ ScaledJet d N A⁻¹ (Krec N)) := by
  -- Step 1: (1),(2) monotonicity, rescaling, sums, and scalar multiples
  have h_mono_add :
      ((∀ {N' : ℕ} {A' K'' : ℝ}, N' ≤ N → A ≤ A' → K ≤ K'' →
          ScaledJet d N A K ⊆ ScaledJet d N' A' K'') ∧
        (∀ {c : ℝ}, 0 < c → ScaledJet d N (c * A) K = ScaledJet d N A (c * K))) ∧
      (∀ {f g : Cn n → ℂ} (lam : ℂ),
        f ∈ ScaledJet d N A K → g ∈ ScaledJet d N A K' →
          (f + g) ∈ ScaledJet d N A (K + K') ∧
          (fun z => lam * f z) ∈ ScaledJet d N A (‖lam‖ * K)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro N' A' K'' hN' hAA' hKK''
      exact ScaledJet.mono hd.nonneg hN' hK (hA.le.trans hAA') hAA' hKK''
    · intro c _
      exact ScaledJet.rescale d N c A K
    · intro f g lam hf hg
      exact ⟨ScaledJet.add hf hg, ScaledJet.const_mul lam hf⟩
  -- Step 2: (3) conjugation, real part, and imaginary part
  have h_conj :
      ∀ {f : Cn n → ℂ}, f ∈ ScaledJet d N A K →
        (fun z => conj (f z)) ∈ ScaledJet d N A K ∧
        cplx (fun z => (f z).re) ∈ ScaledJet d N A K ∧
        cplx (fun z => (f z).im) ∈ ScaledJet d N A K := by
    intro f hf
    exact ⟨ScaledJet.conjFn hf, ScaledJet.re hf, ScaledJet.im hf⟩
  -- Step 3: (4) products via the Wirtinger Leibniz rule
  have h_mul :
      ∀ {f g : Cn n → ℂ},
        f ∈ ScaledJet d N A K → g ∈ ScaledJet d N B K' →
          (f * g) ∈ ScaledJet d N (A * B) ((2 : ℝ) ^ N * K * K') := by
    intro f g hf hg
    exact ScaledJet.mul hd.nonneg hA.le hB.le hK hK' hf hg
  -- Step 4: (5) holomorphic and antiholomorphic Wirtinger derivatives
  have h_deriv :
      ∀ {f : Cn n → ℂ} (k : Fin n),
        f ∈ ScaledJet d (N + 1) A K →
          dz k f ∈ ScaledJet d N (A / d k) K ∧
          dzbar k f ∈ ScaledJet d N (A / d k) K := by
    intro f k hf
    exact ⟨ScaledJet.dz k hf, ScaledJet.dzbar k hf⟩
  -- Step 5: (6) ordinary origin bounds give scaled jet membership with A = 1
  have h_ord :
      ∀ {f : Cn n → ℂ}, SmoothNear f 0 →
        (∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N → ‖wirt α β f 0‖ ≤ K) →
          f ∈ ScaledJet d N 1 K := by
    intro f hf hbound
    exact ScaledJet.of_origin_bound hd hK hf hbound
  -- Step 6: (7) smooth reciprocals via nonvanishing reciprocal neighborhood, Leibniz rule, and induction
  have h_rec :
      ∀ {f : Cn n → ℂ} {c : ℝ}, 0 < c →
        f ∈ ScaledJet d N A K → c * A ≤ ‖f 0‖ →
          let Krec : ℕ → ℝ := fun m =>
            Nat.rec (1 / c) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K * prev / c)) m
          (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
            (∀ z ∈ U, f z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / f) U) ∧
          (1 / f) ∈ ScaledJet d N A⁻¹ (Krec N) := by
    intro f c hc hf hcA
    dsimp only
    let Krec : ℕ → ℝ := fun m =>
      Nat.rec (1 / c) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K * prev / c)) m
    have hCA_pos : 0 < c * A := mul_pos hc hA
    have hf0_ne : f 0 ≠ 0 := by
      intro hz
      have hle : c * A ≤ 0 := by simpa [hz] using hcA
      linarith
    obtain ⟨U₀, hU₀, h0U₀, hfU₀⟩ := hf.1
    obtain ⟨U, hU, h0U, _, hne, hinv⟩ := Catlin.Cited.smoothReciprocal hU₀ hfU₀ h0U₀ hf0_ne
    have hg_sm : SmoothNear (1 / f) 0 := SmoothNear.of_contDiffOn hinv hU h0U
    have hfg : f * (1 / f) =ᶠ[nhds (0 : Cn n)] fun _ => (1 : ℂ) := by
      filter_upwards [hU.mem_nhds h0U] with z hz
      simp only [Pi.mul_apply, Pi.div_apply, Pi.one_apply]
      exact mul_one_div_cancel (hne z hz)
    have hKrec_pos : ∀ m : ℕ, 0 < Krec m := by
      intro m
      induction m with
      | zero => exact one_div_pos.mpr hc
      | succ m ih => exact lt_of_lt_of_le ih (le_max_left _ _)
    have hbound : ∀ m : ℕ, m ≤ N → ∀ α β : Fin n → ℕ,
        midxAbs α + midxAbs β ≤ m →
          ‖wirt α β (1 / f) 0‖ ≤ Krec m * A⁻¹ * scaleInvProd d (α + β) := by
      intro m
      induction m with
      | zero =>
        intro _ α β hord
        have hα0 : α = 0 := by
          funext j
          have hz : midxAbs α = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
        have hβ0 : β = 0 := by
          funext j
          have hz : midxAbs β = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
        subst hα0 hβ0
        rw [wirt_zero, zero_add, scaleInvProd_zero, mul_one]
        change ‖(1 : ℂ) / f 0‖ ≤ (1 / c) * A⁻¹
        rw [norm_div, norm_one, one_div]
        have hle1 : ‖f 0‖⁻¹ ≤ (c * A)⁻¹ := inv_anti₀ hCA_pos hcA
        have heq1 : (c * A)⁻¹ = (1 / c) * A⁻¹ := by rw [one_div, mul_inv]
        exact hle1.trans_eq heq1
      | succ m ih =>
        intro hm α β hord
        have ihm := ih (Nat.le_of_succ_le hm)
        by_cases hle_m : midxAbs α + midxAbs β ≤ m
        · have hle_prev := ihm α β hle_m
          have hKrec_le : Krec m ≤ Krec (m + 1) := le_max_left _ _
          have hfac : 0 ≤ A⁻¹ * scaleInvProd d (α + β) :=
            mul_nonneg (inv_nonneg.mpr hA.le) (scaleInvProd_nonneg hd.nonneg (α + β))
          calc ‖wirt α β (1 / f) 0‖
              ≤ Krec m * A⁻¹ * scaleInvProd d (α + β) := hle_prev
            _ = Krec m * (A⁻¹ * scaleInvProd d (α + β)) := by ring
            _ ≤ Krec (m + 1) * (A⁻¹ * scaleInvProd d (α + β)) :=
                mul_le_mul_of_nonneg_right hKrec_le hfac
            _ = Krec (m + 1) * A⁻¹ * scaleInvProd d (α + β) := by ring
        · have heq_succ : midxAbs α + midxAbs β = m + 1 := by omega
          have hpos : 0 < midxAbs α + midxAbs β := by omega
          have hleib := Catlin.Cited.leibnizWirtinger_mul_eq_one hf.1 hg_sm hfg hpos
          have hterm : ∀ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
              ‖(midxChoose α p.1 : ℂ) * (midxChoose β p.2 : ℂ) *
                  wirt p.1 p.2 f 0 * wirt (α - p.1) (β - p.2) (1 / f) 0‖ ≤
                (midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ) *
                  (K * Krec m * scaleInvProd d (α + β)) := by
            intro p hp
            have hp_ne : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
            have hp_mem := Finset.mem_product.mp (Finset.mem_erase.mp hp).2
            have hμα : p.1 ≤ α := Finset.mem_Iic.mp hp_mem.1
            have hκβ : p.2 ≤ β := Finset.mem_Iic.mp hp_mem.2
            have hpos_μκ : 0 < midxAbs p.1 + midxAbs p.2 := by
              by_contra hnp
              have hμ0 : p.1 = 0 := by
                funext j
                have hz : midxAbs p.1 = 0 := by omega
                exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
              have hκ0 : p.2 = 0 := by
                funext j
                have hz : midxAbs p.2 = 0 := by omega
                exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
              exact hp_ne (Prod.ext hμ0 hκ0)
            have hsum_α : midxAbs p.1 + midxAbs (α - p.1) = midxAbs α := by
              simp only [midxAbs, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact Nat.add_sub_of_le (hμα j)
            have hsum_β : midxAbs p.2 + midxAbs (β - p.2) = midxAbs β := by
              simp only [midxAbs, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact Nat.add_sub_of_le (hκβ j)
            have hle_rem : midxAbs (α - p.1) + midxAbs (β - p.2) ≤ m := by omega
            have hle_f : midxAbs p.1 + midxAbs p.2 ≤ N := by
              have h1 : midxAbs p.1 ≤ midxAbs α := Finset.sum_le_sum fun j _ => hμα j
              have h2 : midxAbs p.2 ≤ midxAbs β := Finset.sum_le_sum fun j _ => hκβ j
              omega
            have hscale :
                scaleInvProd d (p.1 + p.2) * scaleInvProd d ((α - p.1) + (β - p.2)) =
                  scaleInvProd d (α + β) := by
              rw [← scaleInvProd_add]
              congr 1
              funext j
              simp only [Pi.add_apply, Pi.sub_apply]
              rw [add_add_add_comm, Nat.add_sub_of_le (hμα j), Nat.add_sub_of_le (hκβ j)]
            have hprod_term :
                ‖wirt p.1 p.2 f 0‖ * ‖wirt (α - p.1) (β - p.2) (1 / f) 0‖ ≤
                  K * Krec m * scaleInvProd d (α + β) := by
              calc ‖wirt p.1 p.2 f 0‖ * ‖wirt (α - p.1) (β - p.2) (1 / f) 0‖
                  ≤ (K * A * scaleInvProd d (p.1 + p.2)) *
                      (Krec m * A⁻¹ * scaleInvProd d ((α - p.1) + (β - p.2))) :=
                    mul_le_mul (hf.2 p.1 p.2 hle_f) (ihm (α - p.1) (β - p.2) hle_rem)
                      (norm_nonneg _)
                      (mul_nonneg (mul_nonneg hK hA.le) (scaleInvProd_nonneg hd.nonneg _))
                _ = (K * Krec m) * (A * A⁻¹) *
                      (scaleInvProd d (p.1 + p.2) * scaleInvProd d ((α - p.1) + (β - p.2))) := by
                    ring
                _ = K * Krec m * scaleInvProd d (α + β) := by
                    rw [mul_inv_cancel₀ hA.ne', mul_one, hscale]
            simp only [norm_mul, Complex.norm_natCast]
            calc (midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ) * ‖wirt p.1 p.2 f 0‖ *
                    ‖wirt (α - p.1) (β - p.2) (1 / f) 0‖
                = ((midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ)) *
                    (‖wirt p.1 p.2 f 0‖ * ‖wirt (α - p.1) (β - p.2) (1 / f) 0‖) := by ring
              _ ≤ ((midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ)) *
                    (K * Krec m * scaleInvProd d (α + β)) :=
                  mul_le_mul_of_nonneg_left hprod_term (by positivity)
          have hsum_le :
              ‖f 0 * wirt α β (1 / f) 0‖ ≤
                (∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                  (midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ)) *
                  (K * Krec m * scaleInvProd d (α + β)) := by
            rw [hleib, norm_neg, Finset.sum_mul]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          have hbinom_le :
              (∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                (midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ)) ≤
                (2 : ℝ) ^ (m + 1) := by
            simpa [heq_succ] using Catlin.Cited.leibnizWirtinger_choose_sum_erase_zero_le_real α β
          have htail_nn : 0 ≤ K * Krec m * scaleInvProd d (α + β) :=
            mul_nonneg (mul_nonneg hK (hKrec_pos m).le) (scaleInvProd_nonneg hd.nonneg _)
          have hmul_bound :
              ‖f 0‖ * ‖wirt α β (1 / f) 0‖ ≤
                (2 : ℝ) ^ (m + 1) * (K * Krec m * scaleInvProd d (α + β)) := by
            rw [← norm_mul]
            exact hsum_le.trans (mul_le_mul_of_nonneg_right hbinom_le htail_nn)
          have hf0_norm_pos : 0 < ‖f 0‖ := lt_of_lt_of_le hCA_pos hcA
          have hdiv_bound :
              ‖wirt α β (1 / f) 0‖ ≤
                ‖f 0‖⁻¹ * ((2 : ℝ) ^ (m + 1) * (K * Krec m * scaleInvProd d (α + β))) := by
            rw [le_inv_mul_iff₀ hf0_norm_pos]
            exact hmul_bound
          have hinv_le : ‖f 0‖⁻¹ ≤ (c * A)⁻¹ := inv_anti₀ hCA_pos hcA
          have hrhs_nn : 0 ≤ (2 : ℝ) ^ (m + 1) * (K * Krec m * scaleInvProd d (α + β)) :=
            mul_nonneg (by positivity) htail_nn
          calc ‖wirt α β (1 / f) 0‖
              ≤ ‖f 0‖⁻¹ * ((2 : ℝ) ^ (m + 1) * (K * Krec m * scaleInvProd d (α + β))) :=
                hdiv_bound
            _ ≤ (c * A)⁻¹ * ((2 : ℝ) ^ (m + 1) * (K * Krec m * scaleInvProd d (α + β))) :=
                mul_le_mul_of_nonneg_right hinv_le hrhs_nn
            _ = ((2 : ℝ) ^ (m + 1) * K * Krec m / c) * A⁻¹ * scaleInvProd d (α + β) := by
                rw [mul_inv, div_eq_mul_inv]; ring
            _ ≤ Krec (m + 1) * A⁻¹ * scaleInvProd d (α + β) := by
                have hmax : (2 : ℝ) ^ (m + 1) * K * Krec m / c ≤ Krec (m + 1) := le_max_right _ _
                have hfac : 0 ≤ A⁻¹ * scaleInvProd d (α + β) :=
                  mul_nonneg (inv_nonneg.mpr hA.le) (scaleInvProd_nonneg hd.nonneg _)
                calc ((2 : ℝ) ^ (m + 1) * K * Krec m / c) * A⁻¹ * scaleInvProd d (α + β)
                    = ((2 : ℝ) ^ (m + 1) * K * Krec m / c) * (A⁻¹ * scaleInvProd d (α + β)) := by
                        ring
                  _ ≤ Krec (m + 1) * (A⁻¹ * scaleInvProd d (α + β)) :=
                      mul_le_mul_of_nonneg_right hmax hfac
                  _ = Krec (m + 1) * A⁻¹ * scaleInvProd d (α + β) := by ring
    exact ⟨⟨U, hU, h0U, hne, hinv⟩, ⟨hg_sm, hbound N le_rfl⟩⟩
  exact ⟨h_mono_add.1, h_mono_add.2, h_conj, h_mul, h_deriv, h_ord, h_rec⟩

end Catlin.C87
