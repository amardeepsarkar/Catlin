import Mathlib
import Catlin.C84.W1a.BoundarySystem

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem ne_of_countIdx_eq_zero {n : ℕ} {w : Word n} {k : Fin n}
    (h : w.countIdx k = 0) {x : Fin n × Bool} (hx : x ∈ w) : x.1 ≠ k := by
  induction w with
  | nil => cases hx
  | cons a tail ih =>
    unfold Word.countIdx at h
    rw [_root_.List.filter_cons] at h
    by_cases ha : a.1 = k
    · simp [ha] at h
    · rw [ite_eq_right (by simp [ha])] at h
      rcases _root_.List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact ih h hxt

private theorem one_le_countIdx_head {n : ℕ} (a : Fin n × Bool) (tail : Word n) :
    1 ≤ Word.countIdx (a :: tail) a.1 := by
  simp [Word.countIdx]

private theorem le_head_of_isOrdered {n : ℕ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) {x : Fin n × Bool} (hx : x ∈ a :: tail) :
    x.1.val ≤ a.1.val := by
  simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
  rcases _root_.List.mem_cons.mp hx with rfl | hxt
  · exact le_rfl
  · exact hord.1 x.1 (_root_.List.mem_map.mpr ⟨x, hxt, rfl⟩)

private theorem lowerWeightSum_add_div_le {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z p v) (w : Word n) {μ : Fin n}
    (hμ_lo : p + 1 ≤ μ.val) (hμ_hi : μ.val < v) :
    w.lowerWeightSum p μ B.c + (w.countIdx μ : ℝ) / B.c μ ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < v),
        (w.countIdx k : ℝ) / B.c k := by
  unfold Word.lowerWeightSum
  have hsingle : (w.countIdx μ : ℝ) / B.c μ =
      ∑ k : Fin n, if k = μ then (w.countIdx k : ℝ) / B.c k else 0 := by
    simp
  rw [hsingle, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hkμ : k = μ
  · subst hkμ
    rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2), ite_eq_left rfl,
      ite_eq_left ⟨hμ_lo, hμ_hi⟩, zero_add]
  · rw [ite_eq_right hkμ, add_zero]
    by_cases hlow : p + 1 ≤ k.val ∧ k.val < μ.val
    · rw [ite_eq_left hlow, ite_eq_left ⟨hlow.1, Nat.lt_trans hlow.2 hμ_hi⟩]
    · rw [ite_eq_right hlow]
      by_cases hfull : p + 1 ≤ k.val ∧ k.val < v
      · rw [ite_eq_left hfull]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (B.ck_pos k hfull.1 hfull.2))
      · rw [ite_eq_right hfull]

private theorem cVal_lt_of_sum_lt_one {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {w : Word n} (hlow : w.lowerWeightSum p k c < 1) {ck : ℝ} (hck : 0 < ck)
    (hsum : w.lowerWeightSum p k c + (w.countIdx k : ℝ) / ck < 1) :
    w.cVal p k c < ck := by
  unfold Word.cVal
  have hden : 0 < 1 - w.lowerWeightSum p k c := by linarith
  rw [div_lt_iff₀ hden]
  have hdiv : (w.countIdx k : ℝ) / ck < 1 - w.lowerWeightSum p k c := by linarith
  have hmul : (w.countIdx k : ℝ) < (1 - w.lowerWeightSum p k c) * ck :=
    (div_lt_iff₀ hck).mp hdiv
  rwa [mul_comm] at hmul

private theorem one_le_cStar {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z p v) (hv : v < n) :
    (1 : WithTop ℝ) ≤ B.toBoundaryData.cStar U p v z := by
  have h1 : (1 : WithTop ℝ) = ennrealToWithTopReal (1 : ENNReal) := by
    simpa using (ennrealToWithTopReal_natCast 1).symm
  rw [BoundaryData.cStar, h1, ennrealToWithTopReal_le_iff]
  have hcond : 0 < n ∧ v < n := ⟨B.hn, hv⟩
  simp only [BoundaryData.cStarENNReal, hcond]
  refine le_sInf ?_
  rintro t ⟨w, _, _, hadm, _, _, rfl⟩
  have hlow_nonneg : 0 ≤ w.lowerWeightSum p ⟨v, hv⟩ B.c := by
    unfold Word.lowerWeightSum
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hj
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (B.ck_pos j hj.1 hj.2))
    · exact le_rfl
  rcases hadm with ⟨_, hcnt, hlt⟩
  have hcval : 1 ≤ w.cVal p ⟨v, hv⟩ B.c := by
    unfold Word.cVal
    have hcnt' : (1 : ℝ) ≤ (w.countIdx ⟨v, hv⟩ : ℝ) := by exact_mod_cast hcnt
    have hden : 0 < 1 - w.lowerWeightSum p ⟨v, hv⟩ B.c := by linarith
    rw [le_div_iff₀ hden]
    linarith
  simpa using ENNReal.ofReal_le_ofReal hcval

private theorem realizeWith_eq_realize_of_countIdx_eq_zero {n : ℕ}
    (L : Fin n → VField n) (k : Fin n) (X₀ : VField n) {w : Word n}
    (hcnt : w.countIdx k = 0) :
    Word.realizeWith L k X₀ w = Word.realize L w := by
  unfold Word.realizeWith Word.realize
  refine _root_.List.map_congr_left fun xb hxb => ?_
  have hne : xb.1 ≠ k := ne_of_countIdx_eq_zero hcnt hxb
  simp [Function.update, hne]

/-- [c84:aux:W1-lower-lists] Ordered `[p + 2, v]`-words and `(v + 1)`-words of weight strictly
less than `1` vanish at the base point `z`. -/
theorem lowerListsVanish {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z p v) :
    (∀ w : Word n,
      w.IsRangeWord (p + 1) (v - 1) → w.IsOrdered →
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < v),
        (w.countIdx k : ℝ) / B.c k) < 1 →
      evalListD (cplx B.r1) (Word.realize B.L w) z = 0) ∧
    (∀ (hv : v < n) (w : Word n) (g : GermConvention n U z),
      w.IsStepWord p ⟨v, hv⟩ → w.IsOrdered →
      B.toBoundaryData.IsSectionT U p v B.hn z g →
      w.lowerWeightSum p ⟨v, hv⟩ B.c +
        (w.countIdx ⟨v, hv⟩ : ℝ) * wtRecip (B.toBoundaryData.cStar U p v z) < 1 →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) z = 0) := by
  have partA : ∀ w : Word n,
      w.IsRangeWord (p + 1) (v - 1) → w.IsOrdered →
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < v),
        (w.countIdx k : ℝ) / B.c k) < 1 →
      evalListD (cplx B.r1) (Word.realize B.L w) z = 0 := by
    intro w hrange hord hsum
    -- Step 1: Take μ = σ₁ (largest index in ordered w) and realize with L_μ ∈ 𝒯_μ(ℬ_{μ-1})_z.
    have step1 : ∃ (μ : Fin n) (gμ : GermConvention n U z),
        p + 1 ≤ μ.val ∧ μ.val < v ∧ w.IsAdmissible p μ B.c ∧
        w.lowerWeightSum p μ B.c + (w.countIdx μ : ℝ) / B.c μ < 1 ∧
        B.toBoundaryData.IsSectionT U p μ.val B.hn z gμ ∧
        Word.realizeWith B.L μ gμ.field w = Word.realize B.L w := by
      cases w with
      | nil =>
        rcases hrange with ⟨hlen, _⟩
        simp at hlen
      | cons a tail =>
        let μ : Fin n := a.1
        have ha_mem : a ∈ a :: tail := _root_.List.mem_cons_self
        have ha_rng := hrange.2 a ha_mem
        have hμ_lo : p + 1 ≤ μ.val := ha_rng.1
        have hμ_hi : μ.val < v := by omega
        have hstep : Word.IsStepWord p μ (a :: tail) :=
          ⟨hrange.1, fun x hx => ⟨(hrange.2 x hx).1, le_head_of_isOrdered hord hx⟩⟩
        have hcnt : 1 ≤ Word.countIdx (a :: tail) μ := one_le_countIdx_head a tail
        have hwt_μ : Word.lowerWeightSum p μ B.c (a :: tail) +
            (Word.countIdx (a :: tail) μ : ℝ) / B.c μ < 1 :=
          lt_of_le_of_lt (lowerWeightSum_add_div_le B (a :: tail) hμ_lo hμ_hi) hsum
        have hc_pos : 0 < B.c μ := B.ck_pos μ hμ_lo hμ_hi
        have hdiv_pos : 0 < (Word.countIdx (a :: tail) μ : ℝ) / B.c μ := by
          have hcnt_pos : (0 : ℝ) < (Word.countIdx (a :: tail) μ : ℝ) := by
            have : (1 : ℝ) ≤ (Word.countIdx (a :: tail) μ : ℝ) := by exact_mod_cast hcnt
            linarith
          exact div_pos hcnt_pos hc_pos
        have hlow_lt : Word.lowerWeightSum p μ B.c (a :: tail) < 1 := by linarith
        have hadm : Word.IsAdmissible p μ B.c (a :: tail) := ⟨hstep, hcnt, hlow_lt⟩
        let gμ : GermConvention n U z :=
          GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L μ)
            (B.Lj_smooth μ (by omega) hμ_hi)
        have hsec_μ : B.toBoundaryData.IsSectionT U p μ.val B.hn z gμ :=
          B.bs2_a μ hμ_lo hμ_hi
        have hreal_μ : Word.realizeWith B.L μ gμ.field (a :: tail) =
            Word.realize B.L (a :: tail) :=
          Word.realizeWith_self B.L μ (a :: tail)
        exact ⟨μ, gμ, hμ_lo, hμ_hi, hadm, hwt_μ, hsec_μ, hreal_μ⟩
    rcases step1 with ⟨μ, gμ, hμ_lo, hμ_hi, hadm, hwt_μ, hsec_μ, hreal_μ⟩
    -- Step 2: Algebra gives c(w) < c_μ.
    have step2 : w.cVal p μ B.c < B.c μ :=
      cVal_lt_of_sum_lt_one hadm.2.2 (B.ck_pos μ hμ_lo hμ_hi) hwt_μ
    -- Step 3: Nonvanishing at z would imply c*_μ ≤ c(w) < c_μ = c*_μ, contradiction.
    have step3 : evalListD (cplx B.r1) (Word.realize B.L w) z = 0 := by
      by_contra hne
      have hne' : evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
          (Word.realizeWith B.L ⟨μ.val, μ.isLt⟩ gμ.field w) z ≠ 0 := by
        simpa [BoundarySystem.r1, hreal_μ] using hne
      have hcstar_le : B.toBoundaryData.cStar U p μ.val z ≤
          ((w.cVal p μ B.c : ℝ) : WithTop ℝ) :=
        B.toBoundaryData.cStar_le_of_witness B.hn μ.isLt hord hadm hsec_μ hne'
      have hbs2c : ((B.c μ : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p μ.val z :=
        B.bs2_c μ hμ_lo hμ_hi
      rw [← hbs2c] at hcstar_le
      have hle : B.c μ ≤ w.cVal p μ B.c := WithTop.coe_le_coe.mp hcstar_le
      linarith
    exact step3
  -- Step 4: Part (b) — either l_{v+1}(w) = 0 (reducing to partA) or l_{v+1}(w) ≥ 1.
  have step4 : ∀ (hv : v < n) (w : Word n) (g : GermConvention n U z),
      w.IsStepWord p ⟨v, hv⟩ → w.IsOrdered →
      B.toBoundaryData.IsSectionT U p v B.hn z g →
      w.lowerWeightSum p ⟨v, hv⟩ B.c +
        (w.countIdx ⟨v, hv⟩ : ℝ) * wtRecip (B.toBoundaryData.cStar U p v z) < 1 →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) z = 0 := by
    intro hv w g hstep hord hsec hwt
    by_cases hcnt0 : w.countIdx ⟨v, hv⟩ = 0
    · have hrange : w.IsRangeWord (p + 1) (v - 1) := by
        refine ⟨hstep.1, fun x hx => ?_⟩
        have hxr := hstep.2 x hx
        have hxr_lo : p + 1 ≤ x.1.val := hxr.1
        have hxr_hi : x.1.val ≤ v := hxr.2
        have hne_fin : x.1 ≠ ⟨v, hv⟩ := ne_of_countIdx_eq_zero hcnt0 hx
        have hne_val : x.1.val ≠ v := fun heq => hne_fin (Fin.ext heq)
        exact ⟨hxr_lo, by omega⟩
      have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < v),
          (w.countIdx k : ℝ) / B.c k) < 1 := by
        rw [Finset.sum_filter]
        change w.lowerWeightSum p ⟨v, hv⟩ B.c < 1
        simp only [hcnt0, Nat.cast_zero, zero_mul, add_zero] at hwt
        exact hwt
      rw [realizeWith_eq_realize_of_countIdx_eq_zero B.L ⟨v, hv⟩ g.field hcnt0]
      exact partA w hrange hord hsum
    · have hcnt : 1 ≤ w.countIdx ⟨v, hv⟩ := Nat.one_le_iff_ne_zero.mpr hcnt0
      have hcstar_ge_one : (1 : WithTop ℝ) ≤ B.toBoundaryData.cStar U p v z :=
        one_le_cStar B hv
      have hrecip_nonneg : 0 ≤ wtRecip (B.toBoundaryData.cStar U p v z) :=
        wtRecip_nonneg hcstar_ge_one
      have hterm_nonneg :
          0 ≤ (w.countIdx ⟨v, hv⟩ : ℝ) * wtRecip (B.toBoundaryData.cStar U p v z) :=
        mul_nonneg (Nat.cast_nonneg _) hrecip_nonneg
      have hlow : w.lowerWeightSum p ⟨v, hv⟩ B.c < 1 := by linarith
      have hadm : w.IsAdmissible p ⟨v, hv⟩ B.c := ⟨hstep, hcnt, hlow⟩
      have hcval_lt : ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) <
          B.toBoundaryData.cStar U p v z := by
        cases hcstar : B.toBoundaryData.cStar U p v z with
        | top => exact WithTop.coe_lt_top _
        | coe cv1 =>
          rw [hcstar] at hcstar_ge_one hwt
          have hcv1_ge_one : (1 : ℝ) ≤ cv1 := WithTop.coe_le_coe.mp hcstar_ge_one
          have hcv1_pos : 0 < cv1 := by linarith
          have hwt' : w.lowerWeightSum p ⟨v, hv⟩ B.c + (w.countIdx ⟨v, hv⟩ : ℝ) / cv1 < 1 := by
            simpa [wtRecip_coe, div_eq_mul_inv] using hwt
          exact WithTop.coe_lt_coe.mpr (cVal_lt_of_sum_lt_one hlow hcv1_pos hwt')
      by_contra hne
      have hne' : evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
          (Word.realizeWith B.L ⟨v, hv⟩ g.field w) z ≠ 0 :=
        hne
      have hcstar_le : B.toBoundaryData.cStar U p v z ≤
          ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) :=
        B.toBoundaryData.cStar_le_of_witness B.hn hv hord hadm hsec hne'
      exact (not_le_of_gt hcval_lt) hcstar_le
  exact ⟨partA, step4⟩

end Catlin.C84
