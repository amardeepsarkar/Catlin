import Mathlib
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.CStarAttained
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Cor35
import Catlin.C84.W1b.HypW

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem recip_eq_inv_c_of_commutatorMultitypeV_eq {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    Λ.recip k = (B.c k)⁻¹ := by
  have hget := congrArg (fun T => WeightTuple.get T ⟨k.val, hkv⟩) hC
  rw [commutatorMultitypeV_get, commutatorEntry_of_between B k hk1 hkv,
    Weight.prefixTuple_get_of_lt Λ ⟨k.val, hkv⟩ k.isLt] at hget
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
  rw [hk_eq] at hget
  rw [Weight.recip_apply, ← hget, wtRecip_coe]

private theorem countIdx_eq_zero_of_forall_ne {n : ℕ} {w : Word n} {j : Fin n}
    (hne : ∀ x ∈ w, x.1 ≠ j) : Word.countIdx w j = 0 := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    have ha : a.1 ≠ j := hne a (by simp)
    have htail : Word.countIdx tail j = 0 :=
      ih fun x hx => hne x (by simp [hx])
    simpa [Word.countIdx, ha] using htail

private theorem exists_mem_of_one_le_countIdx {n : ℕ} {w : Word n} {k : Fin n}
    (hcnt : 1 ≤ Word.countIdx w k) : ∃ x ∈ w, x.1 = k := by
  by_contra hall
  have h0 : Word.countIdx w k = 0 :=
    countIdx_eq_zero_of_forall_ne fun x hx hxk => hall ⟨x, hx, hxk⟩
  omega

private theorem weightVal_cons {n : ℕ} (μ : Fin n → ℝ) (a : Fin n × Bool) (tail : Word n) :
    Word.weightVal μ (a :: tail) = μ a.1 + Word.weightVal μ tail := by
  have hterm : ∀ j : Fin n,
      (Word.countIdx (a :: tail) j : ℝ) * μ j =
        (if j = a.1 then μ j else 0) + (Word.countIdx tail j : ℝ) * μ j := by
    intro j
    by_cases hj : j = a.1
    · subst hj
      have hc : Word.countIdx (a :: tail) a.1 = Word.countIdx tail a.1 + 1 := by
        simp [Word.countIdx]
      simp [hc]
      ring
    · have hc : Word.countIdx (a :: tail) j = Word.countIdx tail j := by
        have hne : a.1 ≠ j := Ne.symm hj
        simp [Word.countIdx, hne]
      simp [hj, hc]
  unfold Word.weightVal
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp [Finset.sum_add_distrib]

private theorem head_fst_eq_of_ordered_admissible {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) (hadm : Word.IsAdmissible p k c (a :: tail)) :
    a.1 = k := by
  have ha_le : a.1.val ≤ k.val := (hadm.1.2 a (by simp)).2
  obtain ⟨x, hx, hxk⟩ := exists_mem_of_one_le_countIdx hadm.2.1
  have hk_le : k.val ≤ a.1.val := by
    rcases _root_.List.mem_cons.mp hx with rfl | hxtail
    · rw [← hxk]
    · have hpair : ∀ j ∈ tail.map Prod.fst, a.1 ≥ j :=
        (_root_.List.pairwise_cons.mp hord).1
      have hge : a.1 ≥ x.1 := hpair x.1 (_root_.List.mem_map.mpr ⟨x, hxtail, rfl⟩)
      rw [← hxk]
      exact hge
  exact Fin.ext (by omega)

private theorem weightVal_eq_lowerWeightSum_add {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hkv : k.val ≤ v) {w : Word n} (hadm : Word.IsAdmissible p k B.c w) :
    Word.weightVal Λ.recip w =
      Word.lowerWeightSum p k B.c w + (Word.countIdx w k : ℝ) * Λ.recip k := by
  have hterm : ∀ j : Fin n,
      (Word.countIdx w j : ℝ) * Λ.recip j =
        (if p + 1 ≤ j.val ∧ j.val < k.val then (Word.countIdx w j : ℝ) / B.c j else 0) +
          (if j = k then (Word.countIdx w k : ℝ) * Λ.recip k else 0) := by
    intro j
    by_cases hlt : p + 1 ≤ j.val ∧ j.val < k.val
    · have hjne : j ≠ k := fun h => by subst h; omega
      have hrec : Λ.recip j = (B.c j)⁻¹ :=
        recip_eq_inv_c_of_commutatorMultitypeV_eq Λ B hC hlt.1 (Nat.lt_of_lt_of_le hlt.2 hkv)
      rw [ite_eq_left hlt, ite_eq_right hjne, hrec, div_eq_mul_inv, add_zero]
    · by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_right hlt, ite_eq_left rfl, zero_add]
      · have h0 : Word.countIdx w j = 0 := by
          refine countIdx_eq_zero_of_forall_ne fun x hx hxj => ?_
          have hrange := hadm.1.2 x hx
          have hxval : x.1.val = j.val := congrArg Fin.val hxj
          have hjval_ne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
          omega
        rw [ite_eq_right hlt, ite_eq_right hjk, h0, Nat.cast_zero, zero_mul, add_zero]
  unfold Word.weightVal Word.lowerWeightSum
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp

/-- [c84:prop:3.6] Induction transfer of `r_k ∈ 𝒜(1/λ_k; Λ)` and lower bound `c*_{v+1}(ℬ_v; 0) ≥ λ_{v+1}` from `𝒞^v(ℬ_v) = Λ^v` (Catlin 1984, Proposition 3.6). -/
theorem prop36 {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hW : HypW p Λ) (hr1 : cplx B.r1 ∈ Aclass Λ.recip 1)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) :
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) ∧
    (∀ hv : v < n, Λ ⟨v, hv⟩ ≤ B.toBoundaryData.cStar U p v 0) := by
  let P : ℕ → Prop := fun η =>
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)
  -- Step 1: Base predicate P(p + 1) has empty index range and holds vacuously.
  have step1 : P (p + 1) := by
    intro k hk1 hklt
    omega
  -- Step 2: Under P(η) (p + 1 ≤ η < v), B_η satisfies (W_η) and w_{η+1} satisfies (BS2)(b).
  have step2 : ∀ (η : ℕ), p + 1 ≤ η → (hηv : η < v) → P η →
      let ηIdx : Fin n := ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩
      (∃ Bη : BoundarySystem n U 0 p η, Bη.toBoundaryData = B.toBoundaryData ∧ HypWv Λ Bη) ∧
      3 ≤ (B.w ηIdx).length ∧
      (B.w ηIdx).IsOrdered ∧
      (B.w ηIdx).IsAdmissible p ηIdx B.c ∧
      1 ≤ (B.w ηIdx).countIdx ηIdx ∧
      (B.w ηIdx).lowerWeightSum p ηIdx B.c +
        ((B.w ηIdx).countIdx ηIdx : ℝ) / B.c ηIdx = 1 := by
    intro η hpη hηv hP
    dsimp only
    let hηn : η < n := Nat.lt_of_lt_of_le hηv B.hvn
    obtain ⟨Bη, hBη⟩ := (BoundarySystem.trunc B hpη (Nat.le_of_lt hηv)).1
    have hr_eq : Bη.r = B.r := congrArg BoundaryData.r hBη
    have hr1_η : cplx Bη.r1 ∈ Aclass Λ.recip 1 := by
      change cplx (Bη.r ⟨0, Bη.hn⟩) ∈ Aclass Λ.recip 1
      have h0 : (⟨0, Bη.hn⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext rfl
      rw [hr_eq, h0]
      exact hr1
    have hWη : HypWv Λ Bη :=
      HypWv.of_r1_one hW hr1_η fun k hk1 hkη => by
        rw [hr_eq]
        exact hP k hk1 hkη
    obtain ⟨hlen, hord, hadm, hcval, _⟩ := B.bs2_b ⟨η, hηn⟩ hpη hηv
    have hsum : (B.w ⟨η, hηn⟩).lowerWeightSum p ⟨η, hηn⟩ B.c +
        ((B.w ⟨η, hηn⟩).countIdx ⟨η, hηn⟩ : ℝ) / B.c ⟨η, hηn⟩ = 1 := by
      rw [← hcval]
      exact Word.lowerWeightSum_add_div_cVal_eq_one hadm
    exact ⟨⟨Bη, hBη, hWη⟩, hlen, hord, hadm, hadm.2.1, hsum⟩
  -- Step 3: By (BS2)(d) and Corollary 3.5 applied to B_η, ℒ(w'; …) ∂r_1 ∈ Aclass(1 - w'.weightVal Λ.recip; Λ).
  have step3 : ∀ (η : ℕ), p + 1 ≤ η → (hηv : η < v) → P η →
      let ηIdx : Fin n := ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩
      (∀ z ∈ U, B.r ηIdx z = realPartChoice (B.useIm ηIdx)
        (evalListD (cplx B.r1) (Word.realize B.L (B.w ηIdx).tail) z)) ∧
      evalListD (cplx B.r1) (Word.realize B.L (B.w ηIdx).tail) ∈
        Aclass Λ.recip (1 - Word.weightVal Λ.recip (B.w ηIdx).tail) := by
    intro η hpη hηv hP
    dsimp only
    let hηn : η < n := Nat.lt_of_lt_of_le hηv B.hvn
    obtain ⟨⟨Bη, hBη, hWη⟩, hlen, _, hadm, _, _⟩ := step2 η hpη hηv hP
    have hbs2d : ∀ z ∈ U, B.r ⟨η, hηn⟩ z = realPartChoice (B.useIm ⟨η, hηn⟩)
        (evalListD (cplx B.r1) (Word.realize B.L (B.w ⟨η, hηn⟩).tail) z) :=
      B.bs2_d ⟨η, hηn⟩ hpη hηv
    have hfull : Word.IsFullWord η (B.w ⟨η, hηn⟩).tail := by
      cases hw : B.w ⟨η, hηn⟩ with
      | nil =>
        rw [hw] at hlen
        simp at hlen
      | cons a tail =>
        rw [hw] at hlen
        simp only [_root_.List.tail_cons]
        refine ⟨?_, fun x hx => ?_⟩
        · simp only [_root_.List.length_cons] at hlen
          omega
        · have hxw : x ∈ B.w ⟨η, hηn⟩ := by rw [hw]; simp [hx]
          have hrange := hadm.1.2 x hxw
          exact ⟨by omega, hrange.2⟩
    let g : GermConvention n U 0 :=
      GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L ⟨η, hηn⟩)
        (B.Lj_smooth ⟨η, hηn⟩ (show 1 ≤ η by omega) hηv)
    have hg : Bη.toBoundaryData.IsSectionT U p η Bη.hn 0 g := by
      rw [BoundaryData.IsSectionT, hBη]
      exact B.bs2_a ⟨η, hηn⟩ hpη hηv
    have hcor := ((cor35 Λ Bη hWη).2 hηn (B.w ⟨η, hηn⟩).tail g hfull hg).1
    have hr_eq : Bη.r1 = B.r1 := by
      change Bη.r ⟨0, Bη.hn⟩ = B.r ⟨0, B.hn⟩
      have h0 : (⟨0, Bη.hn⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext rfl
      rw [congrArg BoundaryData.r hBη, h0]
    have hL_eq : Bη.L = B.L := congrArg BoundaryData.L hBη
    have hreal : Word.realizeWith Bη.L ⟨η, hηn⟩ g.field (B.w ⟨η, hηn⟩).tail =
        Word.realize B.L (B.w ⟨η, hηn⟩).tail := by
      change Word.realizeWith Bη.L ⟨η, hηn⟩ (B.L ⟨η, hηn⟩) (B.w ⟨η, hηn⟩).tail = _
      rw [hL_eq, Word.realizeWith_self]
    rw [hr_eq, hreal] at hcor
    exact ⟨hbs2d, hcor⟩
  -- Step 4: Since c_k = λ_k for k ≤ η + 1 ≤ v, the class index is 1/λ_{η+1} and Re/Im preserve Aclass, giving P(η + 1).
  have step4 : ∀ (η : ℕ), p + 1 ≤ η → η < v → P η → P (η + 1) := by
    intro η hpη hηv hP
    let hηn : η < n := Nat.lt_of_lt_of_le hηv B.hvn
    obtain ⟨_, hlen, hord, hadm, _, hsum⟩ := step2 η hpη hηv hP
    obtain ⟨hbs2d, hF⟩ := step3 η hpη hηv hP
    have hwt_w : Word.weightVal Λ.recip (B.w ⟨η, hηn⟩) = 1 := by
      rw [weightVal_eq_lowerWeightSum_add Λ B hC (Nat.le_of_lt hηv) hadm,
        recip_eq_inv_c_of_commutatorMultitypeV_eq Λ B hC hpη hηv, ← div_eq_mul_inv]
      exact hsum
    have hidx : 1 - Word.weightVal Λ.recip (B.w ⟨η, hηn⟩).tail = Λ.recip ⟨η, hηn⟩ := by
      cases hw : B.w ⟨η, hηn⟩ with
      | nil =>
        rw [hw] at hlen
        simp at hlen
      | cons a tail =>
        rw [hw] at hord hadm hwt_w
        have ha : a.1 = ⟨η, hηn⟩ := head_fst_eq_of_ordered_admissible hord hadm
        have hcons : Word.weightVal Λ.recip (a :: tail) =
            Λ.recip ⟨η, hηn⟩ + Word.weightVal Λ.recip tail := by
          rw [weightVal_cons, ha]
        simp only [_root_.List.tail_cons]
        linarith
    rw [hidx] at hF
    let F := evalListD (cplx B.r1) (Word.realize B.L (B.w ⟨η, hηn⟩).tail)
    have hre_im := ((Aclass.basic Λ).1 (Λ.recip ⟨η, hηn⟩)).2.2.2.2 F hF
    have hchoice : cplx (fun z => realPartChoice (B.useIm ⟨η, hηn⟩) (F z)) ∈
        Aclass Λ.recip (Λ.recip ⟨η, hηn⟩) := by
      cases B.useIm ⟨η, hηn⟩
      · exact hre_im.1
      · exact hre_im.2
    have hev : cplx (fun z => realPartChoice (B.useIm ⟨η, hηn⟩) (F z)) =ᶠ[nhds 0]
        cplx (B.r ⟨η, hηn⟩) :=
      Filter.eventuallyEq_of_mem (B.isOpen_ambient.mem_nhds B.hz₀) fun z hz =>
        congrArg Complex.ofReal (hbs2d z hz).symm
    have hsm : SmoothNear (cplx (B.r ⟨η, hηn⟩)) 0 :=
      ⟨U, B.isOpen_ambient, B.hz₀,
        Complex.ofRealCLM.contDiff.comp_contDiffOn (B.rk_smooth ⟨η, hηn⟩ hpη hηv)⟩
    have hr_η : cplx (B.r ⟨η, hηn⟩) ∈ Aclass Λ.recip (Λ.recip ⟨η, hηn⟩) :=
      Aclass.congr_of_eventuallyEq hev hsm hchoice
    intro k hk1 hklt
    by_cases hkη : k.val < η
    · exact hP k hk1 hkη
    · have hkeq : k = ⟨η, hηn⟩ := Fin.ext (show k.val = η by omega)
      rw [hkeq]
      exact hr_η
  -- Step 5: By induction on η, P(v) holds.
  have step5 : P v := by
    have hind : ∀ m : ℕ, p + 1 ≤ m → m ≤ v → P m := by
      intro m
      induction m with
      | zero =>
        intro hp0 _
        omega
      | succ η ih =>
        intro hp_succ hle_v
        by_cases hbase : η + 1 = p + 1
        · rw [hbase]
          exact step1
        · have hpη : p + 1 ≤ η := by omega
          have hηv : η < v := by omega
          exact step4 η hpη hηv (ih hpη (Nat.le_of_lt hηv))
    exact hind v B.hpv le_rfl
  -- Step 6: If v < n and c*_{v+1}(B_v; 0) < λ_{v+1}, cStarAttained yields an ordered admissible witness (w, g) nonzero at 0.
  have step6 : ∀ (hv : v < n),
      B.toBoundaryData.cStar U p v 0 < Λ ⟨v, hv⟩ →
      ∃ (w : Word n) (g : GermConvention n U 0),
        w.IsOrdered ∧
        w.IsAdmissible p ⟨v, hv⟩ B.c ∧
        B.toBoundaryData.IsSectionT U p v B.hn 0 g ∧
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) 0 ≠ 0 ∧
        ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v 0 := by
    intro hv hlt
    have hlt_top : B.toBoundaryData.cStar U p v 0 < ⊤ := lt_of_lt_of_le hlt le_top
    exact ((cStarAttained B).1 hv).2.1 hlt_top
  -- Step 7: Total Λ-weight of w is < 1, so Corollary 3.5 forces vanishing at 0, contradicting Step 6; hence λ_{v+1} ≤ c*_{v+1}.
  have step7 : ∀ (hv : v < n), Λ ⟨v, hv⟩ ≤ B.toBoundaryData.cStar U p v 0 := by
    intro hv
    by_contra hnot_le
    have hlt : B.toBoundaryData.cStar U p v 0 < Λ ⟨v, hv⟩ := lt_of_not_ge hnot_le
    obtain ⟨w, g, _, hadm, hsec, hne, hcval_eq⟩ := step6 hv hlt
    let vIdx : Fin n := ⟨v, hv⟩
    let cv : ℝ := w.cVal p vIdx B.c
    have hcv_pos : 0 < cv := Word.cVal_pos hadm
    have hcv_lt : ((cv : ℝ) : WithTop ℝ) < Λ vIdx := by
      change ((w.cVal p vIdx B.c : ℝ) : WithTop ℝ) < Λ vIdx
      rwa [hcval_eq]
    have hrec_lt : Λ.recip vIdx < cv⁻¹ := by
      rw [Weight.recip_apply]
      cases hΛ : Λ vIdx with
      | top =>
        rw [wtRecip_top]
        exact inv_pos.mpr hcv_pos
      | coe r =>
        rw [hΛ] at hcv_lt
        have hr : cv < r := WithTop.coe_lt_coe.mp hcv_lt
        rw [wtRecip_coe]
        exact (inv_lt_inv₀ (by linarith) hcv_pos).mpr hr
    have hcnt_pos : (0 : ℝ) < (w.countIdx vIdx : ℝ) := by
      have h1 : (1 : ℝ) ≤ (w.countIdx vIdx : ℝ) := by exact_mod_cast hadm.2.1
      linarith
    have hmul_lt : (w.countIdx vIdx : ℝ) * Λ.recip vIdx < (w.countIdx vIdx : ℝ) / cv := by
      rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left hrec_lt hcnt_pos
    have hwt_eq : Word.weightVal Λ.recip w =
        w.lowerWeightSum p vIdx B.c + (w.countIdx vIdx : ℝ) * Λ.recip vIdx :=
      weightVal_eq_lowerWeightSum_add Λ B hC le_rfl hadm
    have hsum_one : w.lowerWeightSum p vIdx B.c + (w.countIdx vIdx : ℝ) / cv = 1 :=
      Word.lowerWeightSum_add_div_cVal_eq_one hadm
    have hwt_lt : Word.weightVal Λ.recip w < 1 := by linarith
    have hfull : Word.IsFullWord v w :=
      ⟨hadm.1.1, fun x hx => ⟨by have := (hadm.1.2 x hx).1; omega, (hadm.1.2 x hx).2⟩⟩
    have hWv : HypWv Λ B := HypWv.of_r1_one hW hr1 step5
    have hzero : evalListD (cplx B.r1) (Word.realizeWith B.L vIdx g.field w) 0 = 0 :=
      ((cor35 Λ B hWv).2 hv w g hfull hsec).2 hwt_lt
    exact hne hzero
  exact ⟨step5, step7⟩

end Catlin.C84
