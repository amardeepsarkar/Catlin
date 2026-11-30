import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.BoundarySystemFrames
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.ShortListsVanish
import Catlin.C84.W1a.LowerListsVanish
import Catlin.Cited.RegularValue

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C84

private theorem contDiffOn_cplx {n : ℕ} {U : Set (Cn n)} {r : Cn n → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) : ContDiffOn ℝ ∞ (cplx r) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hr

private theorem contDiffOn_vfield_apply {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L.apply f) U := by
  have hcoeff := (VField.contDiffOn_iff_coeff L U).mp hL
  exact ContDiffOn.sum fun k _ => (hcoeff k).mul (hf.dz hU k)

private theorem contDiffOn_vfield_applyBar {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L.applyBar f) U := by
  have hcoeff := (VField.contDiffOn_iff_coeff L U).mp hL
  exact ContDiffOn.sum fun k _ =>
    (Complex.conjCLE.contDiff.comp_contDiffOn (hcoeff k)).mul (hf.dzbar hU k)

private theorem contDiffOn_cvfield_apply {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {Z : CVField n} (hZ : Z.SmoothOn U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Z.apply f) U :=
  (contDiffOn_vfield_apply hU hZ.1 hf).add (contDiffOn_vfield_applyBar hU hZ.2 hf)

private theorem contDiffOn_cvfield_d_bracket {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (CVField.d f (X.bracket Y)) U := by
  have hXc := (VField.contDiffOn_iff_coeff X.hol U).mp hX.1
  have hYc := (VField.contDiffOn_iff_coeff Y.hol U).mp hY.1
  have heq : CVField.d f (X.bracket Y) =
      fun z => ∑ k : Fin n, dz k f z *
        (X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z) := by
    funext z
    simp [CVField.d, dAt_def, CVField.bracket]
  rw [heq]
  exact ContDiffOn.sum fun k _ => (hf.dz hU k).mul
    ((contDiffOn_cvfield_apply hU hX (hYc k)).sub (contDiffOn_cvfield_apply hU hY (hXc k)))

private theorem contDiffOn_evalListD {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ {Ls : _root_.List (CVField n)}, (∀ L ∈ Ls, L.SmoothOn U) →
      ContDiffOn ℝ ∞ (evalListD f Ls) U
  | [], _ => contDiffOn_const
  | [_], _ => contDiffOn_const
  | [X, Y], hLs => by
    rw [evalListD_pair]
    exact contDiffOn_cvfield_d_bracket hU (hLs X (by simp)) (hLs Y (by simp)) hf
  | L :: M :: N :: rest, hLs => by
    have hlen : 2 ≤ (M :: N :: rest).length := by simp
    rw [evalListD_cons_of_two_le f L hlen]
    exact contDiffOn_cvfield_apply hU (hLs L (by simp))
      (contDiffOn_evalListD hU hf fun K hK => hLs K (by simp [hK]))

private theorem exists_open_list_ne_zero {n : ℕ} {U₀ U₁ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U₀ z₀ p v) (hU₁_open : IsOpen U₁) (hz₀_U₁ : z₀ ∈ U₁) :
    ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₁ ∧
      ∀ z ∈ U, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        evalListD (cplx B.r1) (Word.realize B.L (B.w k)) z ≠ 0 := by
  have hk_ev : ∀ k : Fin n, ∀ᶠ z in nhds z₀,
      p + 1 ≤ k.val → k.val < v →
        evalListD (cplx B.r1) (Word.realize B.L (B.w k)) z ≠ 0 := by
    intro k
    by_cases hk : p + 1 ≤ k.val ∧ k.val < v
    · rcases B.bs2_b k hk.1 hk.2 with ⟨_, _, hadm_k, _, hne0⟩
      have hLs : ∀ L ∈ Word.realize B.L (B.w k), L.SmoothOn U₀ := by
        intro L hL
        rcases _root_.List.mem_map.mp hL with ⟨⟨j, b⟩, hj_mem, rfl⟩
        have hjr : p + 1 ≤ j.val ∧ j.val ≤ k.val := hadm_k.1.2 (j, b) hj_mem
        have hkv : k.val < v := hk.2
        have hj_smooth : ContDiffOn ℝ ∞ (B.L j) U₀ :=
          B.Lj_smooth j (by omega) (by omega)
        cases b
        · exact ⟨hj_smooth, contDiffOn_const⟩
        · exact ⟨contDiffOn_const, hj_smooth⟩
      have hsmooth : ContDiffOn ℝ ∞ (evalListD (cplx B.r1) (Word.realize B.L (B.w k))) U₀ :=
        contDiffOn_evalListD B.isOpen_ambient (contDiffOn_cplx B.r1_def.smooth) hLs
      have hcont : ContinuousAt (evalListD (cplx B.r1) (Word.realize B.L (B.w k))) z₀ :=
        hsmooth.continuousOn.continuousAt (B.isOpen_ambient.mem_nhds B.hz₀)
      exact (hcont.eventually_ne hne0).mono fun z hz _ _ => hz
    · exact Filter.Eventually.of_forall fun _ h1 h2 => False.elim (hk ⟨h1, h2⟩)
  have hall : ∀ᶠ z in nhds z₀, z ∈ U₁ ∧ ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      evalListD (cplx B.r1) (Word.realize B.L (B.w k)) z ≠ 0 :=
    Filter.eventually_and.mpr ⟨hU₁_open.mem_nhds hz₀_U₁, Filter.eventually_all.mpr hk_ev⟩
  rcases mem_nhds_iff.mp hall with ⟨U, hU_sub, hU_open, hz₀_U⟩
  exact ⟨U, hU_open, hz₀_U, fun z hz => (hU_sub hz).1, fun z hz => (hU_sub hz).2⟩

private theorem exists_mem_of_one_le_countIdx {n : ℕ} {w : Word n} {k : Fin n}
    (h : 1 ≤ w.countIdx k) : ∃ x ∈ w, x.1 = k := by
  induction w with
  | nil => simp [Word.countIdx] at h
  | cons a tail ih =>
    by_cases ha : a.1 = k
    · exact ⟨a, by simp, ha⟩
    · simp only [Word.countIdx, _root_.List.filter_cons, ha, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨x, hx, hxk⟩
      exact ⟨x, by simp [hx], hxk⟩

private theorem ne_of_countIdx_eq_zero {n : ℕ} {w : Word n} {k : Fin n}
    (h : w.countIdx k = 0) {x : Fin n × Bool} (hx : x ∈ w) : x.1 ≠ k := by
  induction w with
  | nil => cases hx
  | cons a tail ih =>
    by_cases ha : a.1 = k
    · simp [Word.countIdx, ha] at h
    · simp only [Word.countIdx, _root_.List.filter_cons, ha, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      rcases _root_.List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact ih h hxt

private theorem countIdx_eq_length_of_forall {n : ℕ} {w : Word n} {k : Fin n}
    (h : ∀ x ∈ w, x.1 = k) : w.countIdx k = w.length := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    have ha : a.1 = k := h a (by simp)
    have htail : Word.countIdx tail k = tail.length := ih fun x hx => h x (by simp [hx])
    simp only [Word.countIdx, _root_.List.filter_cons, ha, decide_true, ↓reduceIte,
      _root_.List.length_cons] at htail ⊢
    omega

private theorem lowerWeightSum_p_succ {n : ℕ} (p : ℕ) (hp : p + 1 < n)
    (c : Fin n → ℝ) (w : Word n) :
    w.lowerWeightSum p ⟨p + 1, hp⟩ c = 0 := by
  unfold Word.lowerWeightSum
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · exfalso
    have hj1 : p + 1 ≤ j.val := hj.1
    have hj2 : j.val < p + 1 := hj.2
    omega
  · rfl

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
  simp [Word.countIdx, ha]

private theorem countIdx_cons_of_ne {n : ℕ} {a : Fin n × Bool} {tail : Word n} {k : Fin n}
    (ha : a.1 ≠ k) : Word.countIdx (a :: tail) k = Word.countIdx tail k := by
  simp [Word.countIdx, ha]

private theorem head_eq_of_isOrdered_of_isAdmissible {n : ℕ} {p : ℕ} {k : Fin n}
    {c : Fin n → ℝ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) (hadm : Word.IsAdmissible p k c (a :: tail)) :
    a.1 = k := by
  rcases exists_mem_of_one_le_countIdx hadm.2.1 with ⟨x, hx, hxk⟩
  have hle1 : k.val ≤ a.1.val := by
    have := le_head_of_isOrdered hord hx
    rwa [hxk] at this
  have hle2 : a.1.val ≤ k.val := (hadm.1.2 a (by simp)).2
  exact Fin.ext (le_antisymm hle2 hle1)

private theorem lowerWeightSum_cons_of_eq {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {a : Fin n × Bool} {tail : Word n} (ha : a.1 = k) :
    Word.lowerWeightSum p k c (a :: tail) = Word.lowerWeightSum p k c tail := by
  unfold Word.lowerWeightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have hne : a.1 ≠ j := by
      intro heq
      have : k.val = j.val := by rw [← ha, heq]
      omega
    rw [countIdx_cons_of_ne hne]
  · rfl

private theorem three_le_cStar_p_succ {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U₀ z₀ p v) (hp1n : p + 1 < n) :
    ((3 : ℝ) : WithTop ℝ) ≤ B.toBoundaryData.cStar U₀ p (p + 1) z₀ := by
  rcases shortListsVanish B with ⟨Us, _, hz₀_Us, _, hshort⟩
  have hshort_z₀ := (hshort z₀ hz₀_Us B.r1_zero B.rank_eq).1
  rw [BoundaryData.cStar, ← ennrealToWithTopReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    ennrealToWithTopReal_le_iff]
  have hcond : 0 < n ∧ p + 1 < n := ⟨B.hn, hp1n⟩
  simp only [BoundaryData.cStarENNReal, hcond, and_self, ↓reduceDIte]
  refine le_sInf ?_
  rintro t ⟨w, g, _, hadm, hsec, hne, rfl⟩
  let k1 : Fin n := ⟨p + 1, hp1n⟩
  have hall_k1 : ∀ x ∈ w, x.1 = k1 := by
    intro x hx
    have hxr : p + 1 ≤ x.1.val ∧ x.1.val ≤ p + 1 := hadm.1.2 x hx
    have hk1_val : k1.val = p + 1 := rfl
    exact Fin.ext (by omega)
  have hlen3 : 3 ≤ w.length := by
    have hlen2 : 2 ≤ w.length := hadm.1.1
    by_contra hlt3
    have hlen_eq : w.length = 2 := by omega
    rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hlen_eq
    · simp at hlen_eq
    · have ha1 : a.1 = k1 := hall_k1 a (by simp)
      have hb1 : b.1 = k1 := hall_k1 b (by simp)
      let L₁ : CVField n := if a.2 then CVField.ofBar g.field else CVField.ofHol g.field
      let L₂ : CVField n := if b.2 then CVField.ofBar g.field else CVField.ofHol g.field
      have hL₁ : L₁ = CVField.ofHol g.field ∨ L₁ = CVField.ofBar g.field := by
        by_cases ha2 : a.2 <;> simp [L₁, ha2]
      have hL₂ : L₂ = CVField.ofHol g.field ∨ L₂ = CVField.ofBar g.field := by
        by_cases hb2 : b.2 <;> simp [L₂, hb2]
      have hreal : Word.realizeWith B.L k1 g.field [a, b] = [L₁, L₂] := by
        simp [Word.realizeWith, Word.realize, ha1, hb1, L₁, L₂]
      have hzero : evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
          (Word.realizeWith B.L k1 g.field [a, b]) z₀ = 0 := by
        rw [hreal, evalListD_pair]
        exact hshort_z₀ g g hsec hsec L₁ L₂ hL₁ hL₂
      exact hne hzero
    · simp at hlen_eq
  have hcval_eq : w.cVal p k1 B.c = (w.length : ℝ) := by
    simp [Word.cVal, k1, lowerWeightSum_p_succ p hp1n B.c w,
      countIdx_eq_length_of_forall hall_k1]
  have h3_le : (3 : ℝ) ≤ w.cVal p k1 B.c := by
    rw [hcval_eq]
    exact_mod_cast hlen3
  exact ENNReal.ofReal_le_ofReal h3_le

private theorem three_le_ck_p_succ {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U₀ z₀ p v) (hpv_lt : p + 1 < v) :
    (3 : ℝ) ≤ B.c ⟨p + 1, Nat.lt_of_lt_of_le hpv_lt B.hvn⟩ := by
  have hp1n : p + 1 < n := Nat.lt_of_lt_of_le hpv_lt B.hvn
  let k1 : Fin n := ⟨p + 1, hp1n⟩
  rcases B.bs2_b k1 le_rfl hpv_lt with ⟨hlen, _, hadm, hcval, _⟩
  have hall_k1 : ∀ x ∈ B.w k1, x.1 = k1 := by
    intro x hx
    have hxr : p + 1 ≤ x.1.val ∧ x.1.val ≤ p + 1 := hadm.1.2 x hx
    have hk1_val : k1.val = p + 1 := rfl
    exact Fin.ext (by omega)
  have hcval_len : (B.w k1).cVal p k1 B.c = ((B.w k1).length : ℝ) := by
    simp [Word.cVal, k1, lowerWeightSum_p_succ p hp1n B.c (B.w k1),
      countIdx_eq_length_of_forall hall_k1]
  rw [← hcval, hcval_len]
  exact_mod_cast hlen

private theorem cStar_congr_prefix {n : ℕ} {D' D : BoundaryData n}
    {U' U : Set (Cn n)} {z : Cn n} {p μ : ℕ}
    (hU' : IsOpen U') (hzU' : z ∈ U') (hU : IsOpen U) (hzU : z ∈ U)
    (hpμ : p + 1 ≤ μ)
    (hr0 : ∀ hn : 0 < n, D'.r ⟨0, hn⟩ = D.r ⟨0, hn⟩)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < μ → D'.L j = D.L j)
    (hr : ∀ j : Fin n, p + 1 ≤ j.val → j.val < μ → D'.r j = D.r j)
    (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < μ → D'.c j = D.c j) :
    D'.cStar U' p μ z = D.cStar U p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hμ, and_self, ↓reduceDIte]
    let μIdx : Fin n := ⟨μ, hμ.2⟩
    have hlow : ∀ w : Word n, w.lowerWeightSum p μIdx D'.c = w.lowerWeightSum p μIdx D.c := by
      intro w
      unfold Word.lowerWeightSum
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [hc j hj.1 hj.2]
      · rfl
    have hadm_iff : ∀ w : Word n, w.IsAdmissible p μIdx D'.c ↔ w.IsAdmissible p μIdx D.c := by
      intro w
      simp only [Word.IsAdmissible, hlow w]
    have hcval_eq : ∀ w : Word n, w.cVal p μIdx D'.c = w.cVal p μIdx D.c := by
      intro w
      simp only [Word.cVal, hlow w]
    have hreal_eq : ∀ (w : Word n) (X₀ : VField n), w.IsStepWord p μIdx →
        Word.realizeWith D'.L μIdx X₀ w = Word.realizeWith D.L μIdx X₀ w := by
      intro w X₀ hstep
      unfold Word.realizeWith Word.realize
      refine _root_.List.map_congr_left fun xb hxb => ?_
      by_cases heq : xb.1 = μIdx
      · simp [heq]
      · have hxr : p + 1 ≤ xb.1.val ∧ xb.1.val ≤ μ := hstep.2 xb hxb
        have hj_ne : xb.1.val ≠ μ := fun hv => heq (Fin.ext hv)
        have hLj : D'.L xb.1 = D.L xb.1 := hL xb.1 (by omega) (by omega)
        simp [Function.update, heq, hLj]
    have hsat_iff : ∀ (S : Set (Cn n)) (X : VField n),
        D'.SatisfiesTOn p μ hμ.1 S X ↔ D.SatisfiesTOn p μ hμ.1 S X := by
      intro S X
      unfold BoundaryData.SatisfiesTOn
      rw [hr0 hμ.1]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · refine forall_congr' fun j => imp_congr_right fun hj1 => imp_congr_right fun hjp => ?_
        rw [hL j hj1 (by omega)]
      · refine forall_congr' fun k => imp_congr_right fun hk1 => imp_congr_right fun hkμ => ?_
        rw [hr k hk1 hkμ]
    congr 1
    ext t
    constructor
    · rintro ⟨w, g', hord, hadm', hsec', hne', ht⟩
      have hadm : w.IsAdmissible p μIdx D.c := (hadm_iff w).mp hadm'
      let g : GermConvention n U z :=
        ⟨g'.nhd ∩ U, g'.field, g'.isOpen_nhd.inter hU, ⟨g'.mem_nhd, hzU⟩,
          Set.inter_subset_right, g'.smooth_field.mono Set.inter_subset_left⟩
      have hsec : D.IsSectionT U p μ hμ.1 z g :=
        ((hsat_iff g'.nhd g'.field).mp hsec').mono Set.inter_subset_left
      have hne : evalListD (cplx (D.r ⟨0, hμ.1⟩)) (Word.realizeWith D.L μIdx g.field w) z ≠ 0 := by
        rwa [← hr0 hμ.1, ← hreal_eq w g'.field hadm.1]
      rw [hcval_eq w] at ht
      exact ⟨w, g, hord, hadm, hsec, hne, ht⟩
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      have hadm' : w.IsAdmissible p μIdx D'.c := (hadm_iff w).mpr hadm
      let g' : GermConvention n U' z :=
        ⟨g.nhd ∩ U', g.field, g.isOpen_nhd.inter hU', ⟨g.mem_nhd, hzU'⟩,
          Set.inter_subset_right, g.smooth_field.mono Set.inter_subset_left⟩
      have hsec' : D'.IsSectionT U' p μ hμ.1 z g' :=
        ((hsat_iff g.nhd g.field).mpr hsec).mono Set.inter_subset_left
      have hne' : evalListD (cplx (D'.r ⟨0, hμ.1⟩))
          (Word.realizeWith D'.L μIdx g'.field w) z ≠ 0 := by
        rwa [hr0 hμ.1, hreal_eq w g.field hadm.1]
      rw [← hcval_eq w] at ht
      exact ⟨w, g', hord, hadm', hsec', hne', ht⟩
  · simp only [BoundaryData.cStarENNReal, hμ, ↓reduceDIte]

private theorem mem_pointwiseT_iff {n : ℕ} (D : BoundaryData n) (p μ : ℕ) (z ξ : Cn n) :
    ξ ∈ D.pointwiseT p μ z ↔
      (∀ hn : 0 < n, dAt (cplx (D.r ⟨0, hn⟩)) z ξ = 0) ∧
      (∀ hn : 0 < n, ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        LeviForm (D.r ⟨0, hn⟩) z ξ (D.L j z) = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → dAt (cplx (D.r k)) z ξ = 0) :=
  Iff.rfl

private theorem isSystemAt_extend_step {n : ℕ} {U₀ U₁ U : Set (Cn n)} {z₀ z : Cn n} {p v η : ℕ}
    (B : BoundarySystem n U₀ z₀ p v)
    (hU_open : IsOpen U) (hzU : z ∈ U) (hU_sub_U₁ : U ⊆ U₁) (hU_sub_U₀ : U ⊆ U₀)
    (hU₁_det_ne : ∀ w ∈ U₁,
      (Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx B.r1)
          (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
          (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) w).det ≠ 0 ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (B.L k).apply (cplx (B.r k)) w ≠ 0))
    (hU_list_ne : ∀ w ∈ U, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      evalListD (cplx B.r1) (Word.realize B.L (B.w k)) w ≠ 0)
    (hr1z : B.r1 z = 0) (hrankz : leviRank B.r1 z = p)
    (hpη : p + 1 ≤ η) (hηv : η ≤ v)
    (hcstar : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
      ((B.c k : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p k.val z) :
    B.toBoundaryData.IsSystemAt U z p η := by
  refine ⟨{
    toBoundaryData := B.toBoundaryData
    hn := B.hn
    hpv := hpη
    hvn := le_trans hηv B.hvn
    hz₀ := hzU
    r1_def := B.r1_def.mono hU_open hU_sub_U₀
    r1_zero := hr1z
    rank_eq := hrankz
    rk_smooth := fun k hk1 hkη => (B.rk_smooth k hk1 (lt_of_lt_of_le hkη hηv)).mono hU_sub_U₀
    Lj_smooth := fun j hj1 hjη => (B.Lj_smooth j hj1 (lt_of_lt_of_le hjη hηv)).mono hU_sub_U₀
    ck_pos := fun k hk1 hkη => B.ck_pos k hk1 (lt_of_lt_of_le hkη hηv)
    bs1_tang := fun j hj1 hjp w hw => B.bs1_tang j hj1 hjp w (hU_sub_U₀ hw)
    bs1_inv := isUnit_iff_ne_zero.mpr (hU₁_det_ne z (hU_sub_U₁ hzU)).1
    bs2_a := fun k hk1 hkη => (B.bs2_a k hk1 (lt_of_lt_of_le hkη hηv)).mono hU_sub_U₀
    bs2_b := fun k hk1 hkη => by
      rcases B.bs2_b k hk1 (lt_of_lt_of_le hkη hηv) with ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4, hU_list_ne z hzU k hk1 (lt_of_lt_of_le hkη hηv)⟩
    bs2_c := hcstar
    bs2_d := fun k hk1 hkη w hw => B.bs2_d k hk1 (lt_of_lt_of_le hkη hηv) w (hU_sub_U₀ hw)
    bs2_e := fun k hk1 hkη => (hU₁_det_ne z (hU_sub_U₁ hzU)).2 k hk1 (lt_of_lt_of_le hkη hηv)
  }, rfl⟩

/-- [c84:prop:2.1] Upper semicontinuity trichotomy `(A0)` / `(A1)` / `(B)` of the commutator
multitype near `z₀` and submanifold, CR-dimension, and holomorphic-dimension properties of `M^v`. -/
theorem prop21 {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U₀ z₀ p v) :
    ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₀ ∧
      let Mv : Set (Cn n) :=
        {z ∈ U | B.r1 z = 0 ∧ ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → B.r j z = 0}
      let CaseA0 : Cn n → Prop := fun z =>
        p < leviRank B.r1 z ∧
          ∀ (U' : Set (Cn n)) (p' v' : ℕ), p + 2 ≤ v' →
            ∀ B' : BoundarySystem n U' z p' v', B'.r1 = B.r1 →
              WeightTuple.mk (fun i : Fin (p + 2) => commutatorEntry B' i.val) <
                WeightTuple.mk (fun i : Fin (p + 2) =>
                  if i.val < v then commutatorEntry B i.val else commutatorNextEntry B)
      let CaseA1 : Cn n → Prop := fun z =>
        leviRank B.r1 z = p ∧
          ∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
            B.toBoundaryData.IsSystemAt U z p k.val ∧
            B.toBoundaryData.cStar U p k.val z < ((B.c k : ℝ) : WithTop ℝ) ∧
            ∀ (U' : Set (Cn n)) (v' : ℕ), k.val + 1 ≤ v' →
              ∀ B' : BoundarySystem n U' z p v',
                B'.r ⟨0, B'.hn⟩ = B.r ⟨0, B.hn⟩ →
                (∀ j : Fin n, 1 ≤ j.val → j.val < k.val → B'.L j = B.L j) →
                (∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val →
                  B'.r j = B.r j ∧ B'.c j = B.c j ∧ B'.w j = B.w j ∧
                    B'.useIm j = B.useIm j) →
                WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B' i.val) <
                  WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B i.val)
      let CaseB : Cn n → Prop := fun z =>
        leviRank B.r1 z = p ∧
          B.toBoundaryData.IsSystemAt U z p v ∧
          z ∈ Mv
      (∀ z ∈ U, B.r1 z = 0 → CaseA0 z ∨ CaseA1 z ∨ CaseB z) ∧
      (∀ z ∈ U, B.r1 z = 0 → z ∉ Mv → CaseA0 z ∨ CaseA1 z) ∧
      IsEmbeddedSubmanifoldCodim (v - p) Mv ∧
      HasCRDim Mv (n - v + p) ∧
      holomorphicDim B.r1 Mv = n - v ∧
      (∀ z ∈ Mv, nullTangent B.r1 Mv z ≤ B.toBoundaryData.pointwiseT p v z) ∧
      nullTangent B.r1 Mv z₀ = B.toBoundaryData.pointwiseT p v z₀ := by
  rcases B.frames with ⟨U₁, hU₁_open, hz₀_U₁, hU₁_sub, hU₁_det_ne, hU₁_lin, _, hU₁_levi⟩
  -- Step 1: Choice of open neighbourhood U ⊆ U₁ of z₀ where all lists w_k are nonzero.
  have step1 : ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₁ ∧
      ∀ z ∈ U, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        evalListD (cplx B.r1) (Word.realize B.L (B.w k)) z ≠ 0 :=
    exists_open_list_ne_zero B hU₁_open hz₀_U₁
  rcases step1 with ⟨U, hU_open, hz₀_U, hU_sub_U₁, hU_list_ne⟩
  have hU_sub_U₀ : U ⊆ U₀ := hU_sub_U₁.trans hU₁_sub
  refine ⟨U, hU_open, hz₀_U, hU_sub_U₀, ?_⟩
  intro Mv CaseA0 CaseA1 CaseB
  -- Step 2: Levi rank ≥ p on U ∩ {r₁ = 0}, and CaseA0 holds whenever Levi rank > p.
  have step2 : ∀ z ∈ U, B.r1 z = 0 →
      p ≤ leviRank B.r1 z ∧ (p < leviRank B.r1 z → CaseA0 z) := by
    intro z hzU hr1z
    refine ⟨(hU₁_levi z (hU_sub_U₁ hzU) hr1z).1, fun hp_lt => ⟨hp_lt, ?_⟩⟩
    intro U' p' v' hv' B' hr1'
    have hp' : leviRank B.r1 z = p' := by
      have hr := B'.rank_eq
      change leviRank B'.r1 z = p' at hr
      rwa [hr1'] at hr
    have hpp' : p + 1 ≤ p' := by omega
    have hp1n : p + 1 < n := by have := B'.hvn; omega
    rw [WeightTuple.lt_iff]
    refine ⟨⟨p + 1, Nat.lt_succ_self (p + 1)⟩, fun j hj => ?_, ?_⟩
    · simp only [WeightTuple.get_mk]
      have hj_lt_p1 : j.val < p + 1 := hj
      have hj_lt_v : j.val < v := Nat.lt_of_lt_of_le hj_lt_p1 B.hpv
      rw [ite_eq_left hj_lt_v]
      by_cases hj0 : j.val = 0
      · rw [hj0, commutatorEntry_zero, commutatorEntry_zero]
      · rw [commutatorEntry_of_le_p B' (by omega) (by omega),
          commutatorEntry_of_le_p B (by omega) (by omega)]
    · simp only [WeightTuple.get_mk]
      rw [commutatorEntry_of_le_p B' (by omega) hpp']
      by_cases hpv_lt : p + 1 < v
      · rw [ite_eq_left hpv_lt]
        let k1 : Fin n := ⟨p + 1, Nat.lt_of_lt_of_le hpv_lt B.hvn⟩
        have hentry : commutatorEntry B (p + 1) = ((B.c k1 : ℝ) : WithTop ℝ) :=
          commutatorEntry_of_between B k1 le_rfl hpv_lt
        rw [hentry]
        have h3 : (3 : ℝ) ≤ B.c k1 := three_le_ck_p_succ B hpv_lt
        change ((2 : ℝ) : WithTop ℝ) < ((B.c k1 : ℝ) : WithTop ℝ)
        exact WithTop.coe_lt_coe.mpr (by linarith)
      · rw [ite_eq_right hpv_lt]
        have hv_eq : v = p + 1 := by have := B.hpv; omega
        have hnext : commutatorNextEntry B = B.toBoundaryData.cStar U₀ p (p + 1) z₀ := by
          unfold commutatorNextEntry
          rw [ite_eq_left (hv_eq ▸ hp1n)]
          exact congrArg (fun m => B.toBoundaryData.cStar U₀ p m z₀) hv_eq
        rw [hnext]
        have h23 : (2 : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ) := by
          change ((2 : ℝ) : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ)
          exact WithTop.coe_lt_coe.mpr (by norm_num)
        exact lt_of_lt_of_le h23 (three_le_cStar_p_succ B hp1n)
  let A1Witness : Cn n → ℕ → Prop := fun z η =>
    ∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < η ∧
      B.toBoundaryData.IsSystemAt U z p k.val ∧
      B.toBoundaryData.cStar U p k.val z < ((B.c k : ℝ) : WithTop ℝ)
  let Q : Cn n → ℕ → Prop := fun z η =>
    A1Witness z η ∨
      (B.toBoundaryData.IsSystemAt U z p η ∧
        ∀ j : Fin n, p + 1 ≤ j.val → j.val < η → B.r j z = 0)
  -- Step 3: Base case Q(p + 1) of the induction when Levi rank at z equals p.
  have step3 : ∀ z ∈ U, B.r1 z = 0 → leviRank B.r1 z = p → Q z (p + 1) := by
    intro z hzU hr1z hrankz
    right
    refine ⟨isSystemAt_extend_step B hU_open hzU hU_sub_U₁ hU_sub_U₀ hU₁_det_ne hU_list_ne
      hr1z hrankz le_rfl B.hpv (fun _ h1 h2 => by omega), fun _ h1 h2 => by omega⟩
  -- Step 4: Upper bound c*_{η+1}(ℬ_η; z) ≤ c_{η+1} when ℬ_η is a boundary system at z.
  have step4 : ∀ z ∈ U, ∀ (η : ℕ), p + 1 ≤ η → ∀ (hηv : η < v),
      B.toBoundaryData.IsSystemAt U z p η →
      B.toBoundaryData.cStar U p η z ≤
        ((B.c ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩ : ℝ) : WithTop ℝ) := by
    intro z hzU η hpη hηv _
    let k : Fin n := ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩
    have hk_val : k.val = η := rfl
    rcases B.bs2_b k hpη hηv with ⟨_, hord_k, hadm_k, hcval_k, _⟩
    let gk : GermConvention n U z :=
      GermConvention.ofGlobal hU_open hzU (B.L k)
        ((B.Lj_smooth k (by omega) hηv).mono hU_sub_U₀)
    have hsec_k : B.toBoundaryData.IsSectionT U p η B.hn z gk :=
      (B.bs2_a k hpη hηv).mono hU_sub_U₀
    have hne_k : evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
        (Word.realizeWith B.L k gk.field (B.w k)) z ≠ 0 := by
      have hreal : Word.realizeWith B.L k gk.field (B.w k) = Word.realize B.L (B.w k) :=
        Word.realizeWith_self B.L k (B.w k)
      rw [hreal]
      exact hU_list_ne z hzU k hpη hηv
    have hle := B.toBoundaryData.cStar_le_of_witness B.hn k.isLt hord_k hadm_k hsec_k hne_k
    rwa [hcval_k] at hle
  -- Step 5: Dichotomy c*_{η+1} < c_{η+1} (giving A1Witness) or equality (giving IsSystemAt η+1).
  have step5 : ∀ z ∈ U, B.r1 z = 0 → leviRank B.r1 z = p →
      ∀ (η : ℕ), p + 1 ≤ η → ∀ (hηv : η < v),
      B.toBoundaryData.IsSystemAt U z p η →
      A1Witness z (η + 1) ∨
        (B.toBoundaryData.cStar U p η z =
            ((B.c ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩ : ℝ) : WithTop ℝ) ∧
          B.toBoundaryData.IsSystemAt U z p (η + 1)) := by
    intro z hzU hr1z hrankz η hpη hηv hsys_η
    let k : Fin n := ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩
    have hk_val : k.val = η := rfl
    rcases lt_or_eq_of_le (step4 z hzU η hpη hηv hsys_η) with hlt | heq
    · left
      exact ⟨k, hpη, Nat.lt_succ_self η, hsys_η, hlt⟩
    · right
      refine ⟨heq, ?_⟩
      rcases hsys_η with ⟨Bη, hBη⟩
      refine isSystemAt_extend_step B hU_open hzU hU_sub_U₁ hU_sub_U₀ hU₁_det_ne hU_list_ne
        hr1z hrankz (by omega) (by omega) ?_
      intro j hj1 hj_lt
      by_cases hj_η : j.val < η
      · have hbs2c := Bη.bs2_c j hj1 hj_η
        rwa [hBη] at hbs2c
      · have hj_eq : j = k := Fin.ext (by omega)
        subst hj_eq
        exact heq.symm
  -- Step 6: If r_{η+1}(z) ≠ 0, the tail list F(z) is nonzero and l := countIdx ≥ 1.
  have step6 : ∀ z ∈ U, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      B.r k z ≠ 0 →
      evalListD (cplx B.r1) (Word.realize B.L (B.w k).tail) z ≠ 0 ∧
        1 ≤ (B.w k).countIdx k := by
    intro z hzU k hpk hkv hr_ne
    rcases B.bs2_b k hpk hkv with ⟨_, _, hadm_k, _, _⟩
    refine ⟨?_, hadm_k.2.1⟩
    intro hF0
    apply hr_ne
    rw [B.bs2_d k hpk hkv z (hU_sub_U₀ hzU)]
    change realPartChoice (B.useIm k)
      (evalListD (cplx B.r1) (Word.realize B.L (B.w k).tail) z) = 0
    rw [hF0]
    cases B.useIm k <;> simp [realPartChoice]
  -- Step 7: Case l ≥ 2 contradicts optimality c*_{η+1}(ℬ_η; z) = c_{η+1}.
  have step7 : ∀ z ∈ U, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      B.toBoundaryData.cStar U p k.val z = ((B.c k : ℝ) : WithTop ℝ) →
      2 ≤ (B.w k).countIdx k →
      evalListD (cplx B.r1) (Word.realize B.L (B.w k).tail) z = 0 := by
    intro z hzU k hpk hkv hcstar_eq hge2
    rcases B.bs2_b k hpk hkv with ⟨hlen_k, hord_k, hadm_k, hcval_k, _⟩
    cases hwk : B.w k with
    | nil => rw [hwk] at hlen_k; simp at hlen_k
    | cons a tail =>
      rw [hwk] at hlen_k hord_k hadm_k hcval_k hge2
      have ha : a.1 = k := head_eq_of_isOrdered_of_isAdmissible hord_k hadm_k
      have hord' : Word.IsOrdered tail := isOrdered_cons_tail hord_k
      have hlen' : 2 ≤ tail.length := by
        simp only [_root_.List.length_cons] at hlen_k
        omega
      have hstep' : Word.IsStepWord p k tail :=
        ⟨hlen', fun x hx => hadm_k.1.2 x (by simp [hx])⟩
      have hcnt_eq : Word.countIdx (a :: tail) k = Word.countIdx tail k + 1 :=
        countIdx_cons_of_eq ha
      have hcnt' : 1 ≤ Word.countIdx tail k := by omega
      have hlow_eq : Word.lowerWeightSum p k B.c tail =
          Word.lowerWeightSum p k B.c (a :: tail) :=
        (lowerWeightSum_cons_of_eq ha).symm
      have hlow' : Word.lowerWeightSum p k B.c tail < 1 := by
        rw [hlow_eq]; exact hadm_k.2.2
      have hadm' : Word.IsAdmissible p k B.c tail := ⟨hstep', hcnt', hlow'⟩
      have hcval_lt : Word.cVal p k B.c tail < B.c k := by
        rw [← hcval_k]
        unfold Word.cVal
        rw [hlow_eq]
        have hden : 0 < 1 - Word.lowerWeightSum p k B.c (a :: tail) := by
          have := hadm_k.2.2; linarith
        have hnum : (Word.countIdx tail k : ℝ) < (Word.countIdx (a :: tail) k : ℝ) := by
          exact_mod_cast (by omega : Word.countIdx tail k < Word.countIdx (a :: tail) k)
        rw [div_lt_iff₀ hden, div_mul_cancel₀ _ (ne_of_gt hden)]
        exact hnum
      simp only [_root_.List.tail_cons]
      by_contra hne
      let gk : GermConvention n U z :=
        GermConvention.ofGlobal hU_open hzU (B.L k)
          ((B.Lj_smooth k (by omega) hkv).mono hU_sub_U₀)
      have hsec_k : B.toBoundaryData.IsSectionT U p k.val B.hn z gk :=
        (B.bs2_a k hpk hkv).mono hU_sub_U₀
      have hne' : evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
          (Word.realizeWith B.L k gk.field tail) z ≠ 0 := by
        rwa [show Word.realizeWith B.L k gk.field tail = Word.realize B.L tail from
          Word.realizeWith_self B.L k tail]
      have hcstar_le := B.toBoundaryData.cStar_le_of_witness B.hn k.isLt hord' hadm' hsec_k hne'
      rw [hcstar_eq] at hcstar_le
      have hle : B.c k ≤ Word.cVal p k B.c tail := WithTop.coe_le_coe.mp hcstar_le
      linarith
  -- Step 8: Case l = 1 contradicts lowerListsVanish; hence r_{η+1}(z) = 0 and Q(η + 1) holds.
  have step8 : ∀ z ∈ U, B.r1 z = 0 → leviRank B.r1 z = p →
      ∀ (η : ℕ), p + 1 ≤ η → η < v → Q z η → Q z (η + 1) := by
    intro z hzU hr1z hrankz η hpη hηv hQη
    rcases hQη with ⟨k, hpk, hkη, hsys_k, hlt_k⟩ | ⟨hsys_η, hr_zero⟩
    · left
      exact ⟨k, hpk, by omega, hsys_k, hlt_k⟩
    · rcases step5 z hzU hr1z hrankz η hpη hηv hsys_η with hA1 | ⟨hcstar_eq, hsys_η1⟩
      · exact Or.inl hA1
      · right
        refine ⟨hsys_η1, fun j hj1 hj_lt => ?_⟩
        by_cases hj_η : j.val < η
        · exact hr_zero j hj1 hj_η
        · let k : Fin n := ⟨η, Nat.lt_of_lt_of_le hηv B.hvn⟩
          have hk_val : k.val = η := rfl
          have hjk : j = k := Fin.ext (by omega)
          subst hjk
          by_contra hr_ne
          rcases step6 z hzU k hpη hηv hr_ne with ⟨hF_ne, hcnt_ge1⟩
          by_cases hge2 : 2 ≤ (B.w k).countIdx k
          · exact hF_ne (step7 z hzU k hpη hηv hcstar_eq hge2)
          · have heq1 : (B.w k).countIdx k = 1 := by omega
            rcases hsys_η with ⟨Bη, hBη⟩
            rcases B.bs2_b k hpη hηv with ⟨hlen_k, hord_k, hadm_k, _, _⟩
            cases hwk : B.w k with
            | nil => rw [hwk] at hlen_k; simp at hlen_k
            | cons a tail =>
              rw [hwk] at hlen_k hord_k hadm_k heq1 hF_ne
              simp only [_root_.List.tail_cons] at hF_ne
              have ha : a.1 = k := head_eq_of_isOrdered_of_isAdmissible hord_k hadm_k
              have hord' : Word.IsOrdered tail := isOrdered_cons_tail hord_k
              have hlen' : 2 ≤ tail.length := by
                simp only [_root_.List.length_cons] at hlen_k; omega
              have hcnt_eq : Word.countIdx (a :: tail) k = Word.countIdx tail k + 1 :=
                countIdx_cons_of_eq ha
              have hcnt0 : Word.countIdx tail k = 0 := by omega
              have hrange' : Word.IsRangeWord (p + 1) (η - 1) tail := by
                refine ⟨hlen', fun x hx => ?_⟩
                have hxr : p + 1 ≤ x.1.val ∧ x.1.val ≤ η := hadm_k.1.2 x (by simp [hx])
                have hne_fin : x.1 ≠ k := ne_of_countIdx_eq_zero hcnt0 hx
                have hne_val : x.1.val ≠ η := fun hv => hne_fin (Fin.ext hv)
                exact ⟨hxr.1, by omega⟩
              have hlow_eq : Word.lowerWeightSum p k B.c tail =
                  Word.lowerWeightSum p k B.c (a :: tail) :=
                (lowerWeightSum_cons_of_eq ha).symm
              have hsum_eq : Word.lowerWeightSum p k B.c tail =
                  1 - 1 / Word.cVal p k B.c (a :: tail) := by
                have hcat := Word.lowerWeightSum_add_div_cVal_eq_one hadm_k
                rw [heq1, Nat.cast_one] at hcat
                linarith [hlow_eq]
              have hBη_c : Bη.c = B.c := congrArg BoundaryData.c hBη
              have hBη_L : Bη.L = B.L := congrArg BoundaryData.L hBη
              have hBη_r : Bη.r = B.r := congrArg BoundaryData.r hBη
              have hsum' : (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val ∧ m.val < η),
                  (Word.countIdx tail m : ℝ) / Bη.c m) < 1 := by
                rw [hBη_c, Finset.sum_filter]
                change Word.lowerWeightSum p k B.c tail < 1
                have hcpos : 0 < Word.cVal p k B.c (a :: tail) := Word.cVal_pos hadm_k
                have hrec_pos : 0 < 1 / Word.cVal p k B.c (a :: tail) := one_div_pos.mpr hcpos
                linarith [hsum_eq]
              have hF0 := (lowerListsVanish Bη).1 tail hrange' hord' hsum'
              have hr1_eq : Bη.r1 = B.r1 := by
                unfold BoundarySystem.r1
                have hfin : (⟨0, Bη.hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
                rw [hBη_r, hfin]
              rw [hr1_eq, hBη_L] at hF0
              exact hF_ne hF0
  -- Step 9: Induction gives Q(v), and the lexicographic clause of CaseA1 completes (1) and (2).
  have step9 :
      (∀ z ∈ U, B.r1 z = 0 → CaseA0 z ∨ CaseA1 z ∨ CaseB z) ∧
      (∀ z ∈ U, B.r1 z = 0 → z ∉ Mv → CaseA0 z ∨ CaseA1 z) := by
    have hpart1 : ∀ z ∈ U, B.r1 z = 0 → CaseA0 z ∨ CaseA1 z ∨ CaseB z := by
      intro z hzU hr1z
      rcases step2 z hzU hr1z with ⟨hle_rank, hA0_of_lt⟩
      rcases lt_or_eq_of_le hle_rank with hlt_rank | heq_rank
      · exact Or.inl (hA0_of_lt hlt_rank)
      · have hrankz : leviRank B.r1 z = p := heq_rank.symm
        have hQv : ∀ η : ℕ, p + 1 ≤ η → η ≤ v → Q z η := by
          intro η hpη hηv
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpη
          induction d with
          | zero => simpa using step3 z hzU hr1z hrankz
          | succ d ih =>
            have hQd : Q z (p + 1 + d) := ih (by omega) (by omega)
            simpa [Nat.add_assoc] using
              step8 z hzU hr1z hrankz (p + 1 + d) (by omega) (by omega) hQd
        rcases hQv v B.hpv le_rfl with ⟨k, hpk, hkv, hsys_k, hcstar_lt⟩ | ⟨hsys_v, hr_zero⟩
        · right; left
          refine ⟨hrankz, k, hpk, hkv, hsys_k, hcstar_lt, ?_⟩
          intro U' v' hkv' B' hr0_eq hL_eq hrc_eq
          rw [WeightTuple.lt_iff]
          refine ⟨⟨k.val, Nat.lt_succ_self k.val⟩, fun j hj => ?_, ?_⟩
          · simp only [WeightTuple.get_mk]
            have hj_lt_k : j.val < k.val := hj
            by_cases hj0 : j.val = 0
            · rw [hj0, commutatorEntry_zero, commutatorEntry_zero]
            · by_cases hjp : j.val ≤ p
              · rw [commutatorEntry_of_le_p B' (by omega) hjp,
                  commutatorEntry_of_le_p B (by omega) hjp]
              · let jFin : Fin n := ⟨j.val, Nat.lt_trans hj_lt_k k.isLt⟩
                have hj_lo : p + 1 ≤ jFin.val := by change p + 1 ≤ j.val; omega
                rw [commutatorEntry_of_between B' jFin hj_lo (by change j.val < v'; omega),
                  commutatorEntry_of_between B jFin hj_lo (Nat.lt_trans hj_lt_k hkv),
                  (hrc_eq jFin hj_lo hj_lt_k).2.1]
          · simp only [WeightTuple.get_mk]
            rw [commutatorEntry_of_between B' k hpk (by omega),
              commutatorEntry_of_between B k hpk hkv, B'.bs2_c k hpk (by omega)]
            have hcstar_congr :
                B'.toBoundaryData.cStar U' p k.val z = B.toBoundaryData.cStar U p k.val z :=
              cStar_congr_prefix B'.isOpen_ambient B'.hz₀ hU_open hzU hpk
                (fun _ => hr0_eq)
                hL_eq
                (fun j hj1 hjk => (hrc_eq j hj1 hjk).1)
                (fun j hj1 hjk => (hrc_eq j hj1 hjk).2.1)
            rwa [hcstar_congr]
        · right; right
          exact ⟨hrankz, hsys_v, hzU, hr1z, hr_zero⟩
    refine ⟨hpart1, fun z hzU hr1z hz_not_Mv => ?_⟩
    rcases hpart1 z hzU hr1z with hA0 | hA1 | hB
    · exact Or.inl hA0
    · exact Or.inr hA1
    · exact False.elim (hz_not_Mv hB.2.2)
  let idx : Fin (v - p) → Fin n := fun i =>
    if i.val = 0 then ⟨0, B.hn⟩
    else ⟨p + i.val, by have := B.hpv; have := B.hvn; omega⟩
  let f : Fin (v - p) → Cn n → ℝ := fun i => B.r (idx i)
  -- Step 10: Independence of differentials, embedded submanifold M^v of codimension v - p, and T_z M^v.
  have step10 :
      (∀ z ∈ U, LinearIndependent ℂ (fun i : Fin (v - p) => Catlin.Cited.dAtCLM (cplx (f i)) z)) ∧
      IsEmbeddedSubmanifoldCodim (v - p) Mv ∧
      (∀ z ∈ Mv, ∀ ξ : Cn n, ξ ∈ realTangent Mv z ↔ ∀ i : Fin (v - p), fderiv ℝ (f i) z ξ = 0) := by
    have hMv_eq : Mv = {w ∈ U | ∀ i : Fin (v - p), f i w = 0} := by
      ext w
      simp only [Mv, Set.mem_sep_iff]
      refine ⟨fun ⟨hwU, hr1, hrj⟩ => ⟨hwU, fun i => ?_⟩,
        fun ⟨hwU, hfi⟩ => ⟨hwU, ?_, fun j hjp hjv => ?_⟩⟩
      · by_cases hi0 : i.val = 0
        · simp only [f, idx, hi0, ↓reduceIte]
          exact hr1
        · simp only [f, idx, hi0, ↓reduceIte]
          let jIdx : Fin n := ⟨p + i.val, by have := B.hpv; have := B.hvn; omega⟩
          have hj_val : jIdx.val = p + i.val := rfl
          exact hrj jIdx (by omega) (by have := i.isLt; omega)
      · have h0lt : 0 < v - p := by have := B.hpv; omega
        simpa [f, idx, BoundarySystem.r1] using hfi ⟨0, h0lt⟩
      · have hilt : j.val - p < v - p := by omega
        have hi0 : (⟨j.val - p, hilt⟩ : Fin (v - p)).val ≠ 0 := by simp; omega
        have hidx : idx ⟨j.val - p, hilt⟩ = j := by
          ext
          simp only [idx, hi0, ↓reduceIte]
          omega
        simpa [f, hidx] using hfi ⟨j.val - p, hilt⟩
    have hf_smooth : ∀ i : Fin (v - p), ContDiffOn ℝ ∞ (f i) U := by
      intro i
      by_cases hi0 : i.val = 0
      · simp only [f, idx, hi0, ↓reduceIte]
        exact B.r1_def.smooth.mono hU_sub_U₀
      · simp only [f, idx, hi0, ↓reduceIte]
        let jIdx : Fin n := ⟨p + i.val, by have := B.hpv; have := B.hvn; omega⟩
        have hj_val : jIdx.val = p + i.val := rfl
        exact (B.rk_smooth jIdx (by omega) (by have := i.isLt; omega)).mono hU_sub_U₀
    have hdAt_lin : ∀ z ∈ U,
        LinearIndependent ℂ (fun i : Fin (v - p) => Catlin.Cited.dAtCLM (cplx (f i)) z) := by
      intro z hzU
      have hFv := (hU₁_lin v B.hpv le_rfl z (hU_sub_U₁ hzU)).1
      let emb : Fin (v - p) → Fin v := fun i =>
        if i.val = 0 then ⟨0, by have := B.hpv; omega⟩
        else ⟨p + i.val, by have := i.isLt; omega⟩
      have hemb_inj : Function.Injective emb := by
        intro i₁ i₂ heq
        have hval := congrArg Fin.val heq
        by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0 <;>
          simp only [emb, h1, h2, ↓reduceIte] at hval <;>
          exact Fin.ext (by omega)
      have hsub := hFv.comp emb hemb_inj
      have hsub_eq : (fun i : Fin (v - p) => fun ξ : Cn n => dAt (cplx (f i)) z ξ) =
          ((fun m : Fin v => fun ξ : Cn n =>
            if m.val = 0 then dAt (cplx B.r1) z ξ
            else if m.val ≤ p then
              LeviForm B.r1 z ξ (B.L ⟨m.val, Nat.lt_of_lt_of_le m.isLt B.hvn⟩ z)
            else dAt (cplx (B.r ⟨m.val, Nat.lt_of_lt_of_le m.isLt B.hvn⟩)) z ξ) ∘ emb) := by
        funext i ξ
        by_cases hi0 : i.val = 0
        · simp [Function.comp, emb, f, idx, hi0, BoundarySystem.r1]
        · have hnle : ¬ p + i.val ≤ p := by omega
          simp [Function.comp, emb, f, idx, hi0, hnle]
      rw [← hsub_eq] at hsub
      rw [Fintype.linearIndependent_iff] at hsub ⊢
      intro g hg
      apply hsub g
      funext ξ
      simpa using congrArg (fun L : Cn n →L[ℂ] ℂ => L ξ) hg
    have hf_lin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin (v - p) => fderiv ℝ (f i) z) :=
      fun z hzU => Catlin.Cited.linearIndependent_fderiv_of_dAtCLM (hdAt_lin z hzU)
    have hsubmfd : IsEmbeddedSubmanifoldCodim (v - p) Mv := by
      intro z hzMv
      refine ⟨U, f, hU_open, hzMv.1, hf_smooth, hf_lin, ?_⟩
      rw [hMv_eq]
      ext w
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.1⟩⟩
    have htan : ∀ z ∈ Mv, ∀ ξ : Cn n,
        ξ ∈ realTangent Mv z ↔ ∀ i : Fin (v - p), fderiv ℝ (f i) z ξ = 0 := by
      intro z hzMv ξ
      have hz' : z ∈ {w ∈ U | ∀ i : Fin (v - p), f i w = 0} := hMv_eq ▸ hzMv
      have hvan := Catlin.Cited.regularValue_tangent_vanishing hU_open hf_smooth hf_lin hz' ξ
      rw [← hMv_eq] at hvan
      exact hvan.symm
    exact ⟨hdAt_lin, hsubmfd, htan⟩
  -- Step 11: Description of T^{1,0}_z M^v and constant CR dimension n - v + p.
  have step11 :
      (∀ z ∈ Mv, ∀ ξ : Cn n, ξ ∈ crTangent Mv z ↔ ∀ i : Fin (v - p), dAt (cplx (f i)) z ξ = 0) ∧
      HasCRDim Mv (n - v + p) := by
    have hcr_iff : ∀ z ∈ Mv, ∀ ξ : Cn n,
        ξ ∈ crTangent Mv z ↔ ∀ i : Fin (v - p), dAt (cplx (f i)) z ξ = 0 := by
      intro z hzMv ξ
      change ξ ∈ realTangent Mv z ∧ Complex.I • ξ ∈ realTangent Mv z ↔ _
      rw [step10.2.2 z hzMv ξ, step10.2.2 z hzMv (Complex.I • ξ),
        Catlin.Cited.mem_crKer_iff_dAt_eq_zero]
    refine ⟨hcr_iff, ?_⟩
    intro z hzMv
    have hker_eq : crTangent Mv z =
        (⨅ i : Fin (v - p),
          LinearMap.ker (Catlin.Cited.dAtCLM (cplx (f i)) z).toLinearMap :
            Submodule ℂ (Cn n)) := by
      ext ξ
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Catlin.Cited.dAtCLM_apply]
      exact hcr_iff z hzMv ξ
    have hrn := (Catlin.Cited.finrank_dAtCLM_ker_add (step10.1 z hzMv.1)).2
    rw [← hker_eq, Fintype.card_fin] at hrn
    unfold crDim
    have := B.hpv; have := B.hvn
    omega
  -- Step 12: Inclusion T^N_z M^v ≤ T_{v+1,z} for all z ∈ M^v.
  have step12 :
      (∀ z ∈ Mv,
        crTangent Mv z ⊓ B.toBoundaryData.pointwiseT p (p + 1) z =
          B.toBoundaryData.pointwiseT p v z) ∧
      (∀ z ∈ Mv, nullTangent B.r1 Mv z ≤ B.toBoundaryData.pointwiseT p v z) := by
    have hinf_eq : ∀ z ∈ Mv,
        crTangent Mv z ⊓ B.toBoundaryData.pointwiseT p (p + 1) z =
          B.toBoundaryData.pointwiseT p v z := by
      intro z hzMv
      ext ξ
      rw [Submodule.mem_inf, step11.1 z hzMv ξ, mem_pointwiseT_iff, mem_pointwiseT_iff]
      constructor
      · rintro ⟨hcr, h0, hL, _⟩
        refine ⟨h0, hL, fun k hpk hkv => ?_⟩
        have hilt : k.val - p < v - p := by omega
        have hi0 : (⟨k.val - p, hilt⟩ : Fin (v - p)).val ≠ 0 := by simp; omega
        have hidx : idx ⟨k.val - p, hilt⟩ = k := by
          ext; simp only [idx, hi0, ↓reduceIte]; omega
        simpa [f, hidx] using hcr ⟨k.val - p, hilt⟩
      · rintro ⟨h0, hL, hr⟩
        refine ⟨fun i => ?_, h0, hL, fun _ h1 h2 => by omega⟩
        by_cases hi0 : i.val = 0
        · simp only [f, idx, hi0, ↓reduceIte]
          exact h0 B.hn
        · simp only [f, idx, hi0, ↓reduceIte]
          let jIdx : Fin n := ⟨p + i.val, by have := B.hpv; have := B.hvn; omega⟩
          have hj_val : jIdx.val = p + i.val := rfl
          exact hr jIdx (by omega) (by have := i.isLt; omega)
    refine ⟨hinf_eq, fun z hzMv => ?_⟩
    have hlevi_le : leviNull B.r1 z ≤ B.toBoundaryData.pointwiseT p (p + 1) z := by
      intro ξ hξ
      rw [mem_leviNull_iff] at hξ
      rw [mem_pointwiseT_iff]
      refine ⟨fun hn => hξ.1, fun hn j hj1 hjp => ?_, fun _ h1 h2 => by omega⟩
      have hLj_hol : B.L j z ∈ holTangent B.r1 z := by
        rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
        exact B.bs1_tang j hj1 hjp z (hU_sub_U₀ hzMv.1)
      exact hξ.2 (B.L j z) hLj_hol
    calc nullTangent B.r1 Mv z
        = crTangent Mv z ⊓ leviNull B.r1 z := rfl
      _ ≤ crTangent Mv z ⊓ B.toBoundaryData.pointwiseT p (p + 1) z :=
          inf_le_inf_left _ hlevi_le
      _ = B.toBoundaryData.pointwiseT p v z := hinf_eq z hzMv
  -- Step 13: Equality T^N_{z₀} M^v = T_{v+1,z₀} at z₀ and holomorphic dimension n - v.
  have step13 :
      nullTangent B.r1 Mv z₀ = B.toBoundaryData.pointwiseT p v z₀ ∧
      holomorphicDim B.r1 Mv = n - v := by
    have hz₀_Mv : z₀ ∈ Mv := by
      rcases step9.1 z₀ hz₀_U B.r1_zero with hA0 | hA1 | hB
      · exfalso
        have hlt0 := hA0.1
        have hrank0 : leviRank B.r1 z₀ = p := B.rank_eq
        omega
      · exfalso
        rcases hA1.2 with ⟨k, hpk, hkv, _, hcstar_lt, _⟩
        have hcstar_eq :
            B.toBoundaryData.cStar U p k.val z₀ = B.toBoundaryData.cStar U₀ p k.val z₀ :=
          cStar_congr_prefix hU_open hz₀_U B.isOpen_ambient B.hz₀ hpk
            (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        rw [hcstar_eq, ← B.bs2_c k hpk hkv] at hcstar_lt
        exact lt_irrefl _ hcstar_lt
      · exact hB.2.2
    have hnull_z₀ : nullTangent B.r1 Mv z₀ = B.toBoundaryData.pointwiseT p v z₀ := by
      have hlevi_z₀ := (hU₁_levi z₀ hz₀_U₁ B.r1_zero).2 B.rank_eq
      unfold nullTangent
      rw [hlevi_z₀, step12.1 z₀ hz₀_Mv]
    refine ⟨hnull_z₀, le_antisymm ?_ ?_⟩
    · refine holomorphicDim_le B.r1 fun z hzMv => ?_
      calc Module.finrank ℂ (nullTangent B.r1 Mv z)
          ≤ Module.finrank ℂ (B.toBoundaryData.pointwiseT p v z) :=
            Submodule.finrank_mono (step12.2 z hzMv)
        _ = n - v := (hU₁_lin v B.hpv le_rfl z (hU_sub_U₁ hzMv.1)).2
    · calc n - v
          = Module.finrank ℂ (B.toBoundaryData.pointwiseT p v z₀) :=
            ((hU₁_lin v B.hpv le_rfl z₀ hz₀_U₁).2).symm
        _ = Module.finrank ℂ (nullTangent B.r1 Mv z₀) := by rw [hnull_z₀]
        _ ≤ holomorphicDim B.r1 Mv := finrank_nullTangent_le_holomorphicDim B.r1 hz₀_Mv
  exact ⟨step9.1, step9.2, step10.2.1, step11.2, step13.2, step12.2, step13.1⟩

end Catlin.C84
