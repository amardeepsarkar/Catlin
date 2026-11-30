import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.LowerListsVanish

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem exists_mem_of_one_le_countIdx {n : ℕ} {w : Word n} {k : Fin n}
    (h : 1 ≤ w.countIdx k) : ∃ x ∈ w, x.1 = k := by
  induction w with
  | nil =>
    simp [Word.countIdx] at h
  | cons a tail ih =>
    by_cases ha : a.1 = k
    · exact ⟨a, _root_.List.mem_cons_self, ha⟩
    · unfold Word.countIdx at h
      rw [_root_.List.filter_cons, ite_eq_right (by simp [ha])] at h
      rcases ih h with ⟨x, hx, hxk⟩
      exact ⟨x, _root_.List.mem_cons_of_mem a hx, hxk⟩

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

private theorem realizeWith_eq_realize_of_countIdx_eq_zero {n : ℕ}
    (L : Fin n → VField n) (k : Fin n) (X₀ : VField n) {w : Word n}
    (hcnt : w.countIdx k = 0) :
    Word.realizeWith L k X₀ w = Word.realize L w := by
  unfold Word.realizeWith Word.realize
  refine _root_.List.map_congr_left fun xb hxb => ?_
  have hne : xb.1 ≠ k := ne_of_countIdx_eq_zero hcnt hxb
  simp [Function.update, hne]

private theorem le_head_of_isOrdered {n : ℕ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) {x : Fin n × Bool} (hx : x ∈ a :: tail) :
    x.1.val ≤ a.1.val := by
  simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
  rcases _root_.List.mem_cons.mp hx with rfl | hxt
  · exact le_rfl
  · exact hord.1 x.1 (_root_.List.mem_map.mpr ⟨x, hxt, rfl⟩)

private theorem isOrdered_cons_tail {n : ℕ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) : Word.IsOrdered tail := by
  simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
  exact hord.2

private theorem countIdx_cons_of_eq {n : ℕ} {a : Fin n × Bool} {tail : Word n} {k : Fin n}
    (ha : a.1 = k) : Word.countIdx (a :: tail) k = Word.countIdx tail k + 1 := by
  unfold Word.countIdx
  rw [_root_.List.filter_cons, ite_eq_left (by simp [ha]), _root_.List.length_cons]

private theorem countIdx_cons_of_ne {n : ℕ} {a : Fin n × Bool} {tail : Word n} {k : Fin n}
    (ha : a.1 ≠ k) : Word.countIdx (a :: tail) k = Word.countIdx tail k := by
  unfold Word.countIdx
  rw [_root_.List.filter_cons, ite_eq_right (by simp [ha])]

private theorem head_eq_of_isOrdered_of_isAdmissible {n : ℕ} {p : ℕ} {k : Fin n}
    {c : Fin n → ℝ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) (hadm : Word.IsAdmissible p k c (a :: tail)) :
    a.1 = k := by
  rcases exists_mem_of_one_le_countIdx hadm.2.1 with ⟨x, hx, hxk⟩
  have hle1 : k.val ≤ a.1.val := by
    have := le_head_of_isOrdered hord hx
    rwa [hxk] at this
  have hle2 : a.1.val ≤ k.val := (hadm.1.2 a _root_.List.mem_cons_self).2
  exact Fin.ext (le_antisymm hle2 hle1)

private theorem lowerWeightSum_cons_of_eq {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {a : Fin n × Bool} {tail : Word n} (ha : a.1 = k) :
    Word.lowerWeightSum p k c (a :: tail) = Word.lowerWeightSum p k c tail := by
  unfold Word.lowerWeightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p + 1 ≤ j.val ∧ j.val < k.val
  · have hne : a.1 ≠ j := by
      intro heq
      have : k.val = j.val := by rw [← ha, heq]
      omega
    rw [ite_eq_left hj, ite_eq_left hj, countIdx_cons_of_ne hne]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- [c84:aux:W1-rk-vanish] Tail lists of attaining ordered admissible words of length `≥ 3` and
all defining functions `r_k` (`k ∈ {1, p + 2, …, v}`) vanish at the base point `z`. -/
theorem rkVanish {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z p v) :
    (∀ (hv : v < n) (w : Word n) (g : GermConvention n U z),
      3 ≤ w.length → w.IsOrdered → w.IsAdmissible p ⟨v, hv⟩ B.c →
      ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z →
      B.toBoundaryData.IsSectionT U p v B.hn z g →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w.tail) z = 0) ∧
    (∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v) → B.r k z = 0) := by
  -- Step 1: If l_{μ+1}(w) ≥ 2, then w' = w.tail is ordered and admissible with c(w') < c(w) = c*,
  -- so a nonzero evaluation at z would contradict the infimum (D3).
  have step1 : ∀ {μ : ℕ} (Bμ : BoundarySystem n U z p μ) (hμ : μ < n) (w : Word n)
      (g : GermConvention n U z),
      3 ≤ w.length → w.IsOrdered → w.IsAdmissible p ⟨μ, hμ⟩ Bμ.c →
      ((w.cVal p ⟨μ, hμ⟩ Bμ.c : ℝ) : WithTop ℝ) = Bμ.toBoundaryData.cStar U p μ z →
      Bμ.toBoundaryData.IsSectionT U p μ Bμ.hn z g →
      2 ≤ w.countIdx ⟨μ, hμ⟩ →
      evalListD (cplx Bμ.r1) (Word.realizeWith Bμ.L ⟨μ, hμ⟩ g.field w.tail) z = 0 := by
    intro μ Bμ hμ w g hlen hord hadm hcval hsec hge2
    cases w with
    | nil => simp at hlen
    | cons a tail =>
      have ha : a.1 = ⟨μ, hμ⟩ := head_eq_of_isOrdered_of_isAdmissible hord hadm
      have hord' : Word.IsOrdered tail := isOrdered_cons_tail hord
      have hlen' : 2 ≤ tail.length := by
        simp only [_root_.List.length_cons] at hlen
        omega
      have hstep' : Word.IsStepWord p ⟨μ, hμ⟩ tail :=
        ⟨hlen', fun x hx => hadm.1.2 x (_root_.List.mem_cons_of_mem a hx)⟩
      have hcnt_eq : Word.countIdx (a :: tail) ⟨μ, hμ⟩ = Word.countIdx tail ⟨μ, hμ⟩ + 1 :=
        countIdx_cons_of_eq ha
      change 2 ≤ Word.countIdx (a :: tail) ⟨μ, hμ⟩ at hge2
      have hcnt' : 1 ≤ Word.countIdx tail ⟨μ, hμ⟩ := by omega
      have hlow_eq : Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c tail =
          Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c (a :: tail) :=
        (lowerWeightSum_cons_of_eq ha).symm
      have hlow' : Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c tail < 1 := by
        rw [hlow_eq]
        exact hadm.2.2
      have hadm' : Word.IsAdmissible p ⟨μ, hμ⟩ Bμ.c tail := ⟨hstep', hcnt', hlow'⟩
      have hcval_lt : Word.cVal p ⟨μ, hμ⟩ Bμ.c tail < Word.cVal p ⟨μ, hμ⟩ Bμ.c (a :: tail) := by
        unfold Word.cVal
        rw [hlow_eq]
        have hden : 0 < 1 - Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c (a :: tail) := by
          have := hadm.2.2
          linarith
        have hnum :
            (Word.countIdx tail ⟨μ, hμ⟩ : ℝ) < (Word.countIdx (a :: tail) ⟨μ, hμ⟩ : ℝ) := by
          exact_mod_cast (by omega : Word.countIdx tail ⟨μ, hμ⟩ < Word.countIdx (a :: tail) ⟨μ, hμ⟩)
        rw [div_lt_iff₀ hden, div_mul_cancel₀ _ (ne_of_gt hden)]
        exact hnum
      simp only [_root_.List.tail_cons]
      by_contra hne
      have hne' : evalListD (cplx (Bμ.toBoundaryData.r ⟨0, Bμ.hn⟩))
          (Word.realizeWith Bμ.L ⟨μ, hμ⟩ g.field tail) z ≠ 0 := hne
      have hcstar_le : Bμ.toBoundaryData.cStar U p μ z ≤
          ((Word.cVal p ⟨μ, hμ⟩ Bμ.c tail : ℝ) : WithTop ℝ) :=
        Bμ.toBoundaryData.cStar_le_of_witness Bμ.hn hμ hord' hadm' hsec hne'
      rw [← hcval] at hcstar_le
      have hle : Word.cVal p ⟨μ, hμ⟩ Bμ.c (a :: tail) ≤ Word.cVal p ⟨μ, hμ⟩ Bμ.c tail :=
        WithTop.coe_le_coe.mp hcstar_le
      linarith
  -- Step 2: If l_{μ+1}(w) = 1, all letters of w' = w.tail have index < μ (1-based ≤ μ) and
  -- ∑_{j < μ} l_j(w') / c_j = 1 - 1 / c(w) < 1, so lowerListsVanish (a) applies.
  have step2 : ∀ {μ : ℕ} (Bμ : BoundarySystem n U z p μ) (hμ : μ < n) (w : Word n)
      (g : GermConvention n U z),
      3 ≤ w.length → w.IsOrdered → w.IsAdmissible p ⟨μ, hμ⟩ Bμ.c →
      ((w.cVal p ⟨μ, hμ⟩ Bμ.c : ℝ) : WithTop ℝ) = Bμ.toBoundaryData.cStar U p μ z →
      Bμ.toBoundaryData.IsSectionT U p μ Bμ.hn z g →
      w.countIdx ⟨μ, hμ⟩ = 1 →
      evalListD (cplx Bμ.r1) (Word.realizeWith Bμ.L ⟨μ, hμ⟩ g.field w.tail) z = 0 := by
    intro μ Bμ hμ w g hlen hord hadm _ _ heq1
    cases w with
    | nil => simp at hlen
    | cons a tail =>
      have ha : a.1 = ⟨μ, hμ⟩ := head_eq_of_isOrdered_of_isAdmissible hord hadm
      have hord' : Word.IsOrdered tail := isOrdered_cons_tail hord
      have hlen' : 2 ≤ tail.length := by
        simp only [_root_.List.length_cons] at hlen
        omega
      have hcnt_eq : Word.countIdx (a :: tail) ⟨μ, hμ⟩ = Word.countIdx tail ⟨μ, hμ⟩ + 1 :=
        countIdx_cons_of_eq ha
      change Word.countIdx (a :: tail) ⟨μ, hμ⟩ = 1 at heq1
      have hcnt0 : Word.countIdx tail ⟨μ, hμ⟩ = 0 := by omega
      have hrange' : Word.IsRangeWord (p + 1) (μ - 1) tail := by
        refine ⟨hlen', fun x hx => ?_⟩
        have hxr := hadm.1.2 x (_root_.List.mem_cons_of_mem a hx)
        have hxr_lo : p + 1 ≤ x.1.val := hxr.1
        have hxr_hi : x.1.val ≤ μ := hxr.2
        have hne_fin : x.1 ≠ ⟨μ, hμ⟩ := ne_of_countIdx_eq_zero hcnt0 hx
        have hne_val : x.1.val ≠ μ := fun heq => hne_fin (Fin.ext heq)
        exact ⟨hxr_lo, by omega⟩
      have hlow_eq : Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c tail =
          Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c (a :: tail) :=
        (lowerWeightSum_cons_of_eq ha).symm
      have hsum_eq : Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c tail =
          1 - 1 / Word.cVal p ⟨μ, hμ⟩ Bμ.c (a :: tail) := by
        have hcat := Word.lowerWeightSum_add_div_cVal_eq_one hadm
        rw [heq1, Nat.cast_one] at hcat
        linarith [hlow_eq]
      have hsum' : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < μ),
          (Word.countIdx tail k : ℝ) / Bμ.c k) < 1 := by
        rw [Finset.sum_filter]
        change Word.lowerWeightSum p ⟨μ, hμ⟩ Bμ.c tail < 1
        have hcpos : 0 < Word.cVal p ⟨μ, hμ⟩ Bμ.c (a :: tail) := Word.cVal_pos hadm
        have hrec_pos : 0 < 1 / Word.cVal p ⟨μ, hμ⟩ Bμ.c (a :: tail) := one_div_pos.mpr hcpos
        linarith [hsum_eq]
      simp only [_root_.List.tail_cons]
      rw [realizeWith_eq_realize_of_countIdx_eq_zero Bμ.L ⟨μ, hμ⟩ g.field hcnt0]
      exact (lowerListsVanish Bμ).1 tail hrange' hord' hsum'
  have tailVanish : ∀ {μ : ℕ} (Bμ : BoundarySystem n U z p μ) (hμ : μ < n) (w : Word n)
      (g : GermConvention n U z),
      3 ≤ w.length → w.IsOrdered → w.IsAdmissible p ⟨μ, hμ⟩ Bμ.c →
      ((w.cVal p ⟨μ, hμ⟩ Bμ.c : ℝ) : WithTop ℝ) = Bμ.toBoundaryData.cStar U p μ z →
      Bμ.toBoundaryData.IsSectionT U p μ Bμ.hn z g →
      evalListD (cplx Bμ.r1) (Word.realizeWith Bμ.L ⟨μ, hμ⟩ g.field w.tail) z = 0 := by
    intro μ Bμ hμ w g hlen hord hadm hcval hsec
    have hcnt : 1 ≤ w.countIdx ⟨μ, hμ⟩ := hadm.2.1
    by_cases hge2 : 2 ≤ w.countIdx ⟨μ, hμ⟩
    · exact step1 Bμ hμ w g hlen hord hadm hcval hsec hge2
    · exact step2 Bμ hμ w g hlen hord hadm hcval hsec (by omega)
  -- Step 3: For ℬ_v, r_1(z) = 0 by hypothesis, and for p + 1 ≤ k.val < v, r_k = ε_k F_k with F_k
  -- vanishing at z by Steps 1–2 applied to the prefix system ℬ_{k-1} (trunc), w_k, and L_k.
  have step3 : ∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v) → B.r k z = 0 := by
    intro k hk
    rcases hk with hk0 | ⟨hk_lo, hk_hi⟩
    · have hk_eq : k = ⟨0, B.hn⟩ := Fin.ext hk0
      rw [hk_eq]
      exact B.r1_zero
    · rcases (B.trunc hk_lo (le_of_lt hk_hi)).1 with ⟨Bk, hBk⟩
      have hBk_r : Bk.r = B.r := congrArg BoundaryData.r hBk
      have hBk_L : Bk.L = B.L := congrArg BoundaryData.L hBk
      have hBk_c : Bk.c = B.c := congrArg BoundaryData.c hBk
      rcases B.bs2_b k hk_lo hk_hi with ⟨hlen_k, hord_k, hadm_k, hcval_k, _⟩
      have hadm_Bk : (B.w k).IsAdmissible p ⟨k.val, k.isLt⟩ Bk.c := by
        simpa [hBk_c] using hadm_k
      have hcval_Bk :
          (((B.w k).cVal p ⟨k.val, k.isLt⟩ Bk.c : ℝ) : WithTop ℝ) =
            Bk.toBoundaryData.cStar U p k.val z := by
        rw [hBk]
        change (((B.w k).cVal p k B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p k.val z
        rw [hcval_k]
        exact B.bs2_c k hk_lo hk_hi
      let gk : GermConvention n U z :=
        GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L k)
          (B.Lj_smooth k (by omega) hk_hi)
      have hsec_Bk : Bk.toBoundaryData.IsSectionT U p k.val Bk.hn z gk := by
        unfold BoundaryData.IsSectionT
        rw [hBk]
        exact B.bs2_a k hk_lo hk_hi
      have hF_zero :
          evalListD (cplx Bk.r1)
            (Word.realizeWith Bk.L ⟨k.val, k.isLt⟩ gk.field (B.w k).tail) z = 0 :=
        tailVanish Bk k.isLt (B.w k) gk hlen_k hord_k hadm_Bk hcval_Bk hsec_Bk
      have hF_zero' :
          evalListD (cplx (B.r ⟨0, B.hn⟩)) (Word.realize B.L (B.w k).tail) z = 0 := by
        have hr1 : Bk.r1 = B.r ⟨0, B.hn⟩ := by
          unfold BoundarySystem.r1
          have hfin : (⟨0, Bk.hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
          rw [hBk_r, hfin]
        have hreal : Word.realizeWith Bk.L ⟨k.val, k.isLt⟩ gk.field (B.w k).tail =
            Word.realize B.L (B.w k).tail := by
          change Word.realizeWith Bk.L k (B.L k) (B.w k).tail = Word.realize B.L (B.w k).tail
          rw [hBk_L]
          exact Word.realizeWith_self B.L k (B.w k).tail
        rwa [hr1, hreal] at hF_zero
      rw [B.bs2_d k hk_lo hk_hi z B.hz₀, hF_zero']
      cases B.useIm k <;> simp [realPartChoice]
  exact ⟨fun hv w g hlen hord hadm hcval hsec => tailVanish B hv w g hlen hord hadm hcval hsec,
    step3⟩

end Catlin.C84
