import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.ShortListsVanish

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C84

private theorem countIdx_eq_length_of_forall {n : ℕ} {k : Fin n} {w : Word n}
    (hall : ∀ x ∈ w, x.1 = k) : Word.countIdx w k = w.length := by
  simp [Word.countIdx]
  exact fun a => ⟨fun h => hall (a, false) h, fun h => hall (a, true) h⟩

private theorem cVal_eq_length_of_val_eq {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {w : Word n} (hk : k.val = p + 1) (hadm : w.IsAdmissible p k c) :
    w.cVal p k c = (w.length : ℝ) := by
  have hsum : w.lowerWeightSum p k c = 0 := by
    unfold Word.lowerWeightSum
    refine Finset.sum_eq_zero fun j _ => ?_
    exact ite_eq_right (by omega)
  have hcnt : w.countIdx k = w.length := by
    refine countIdx_eq_length_of_forall fun x hx => ?_
    have hrange := hadm.1.2 x hx
    exact Fin.ext (by omega)
  unfold Word.cVal
  rw [hsum, hcnt]
  ring

private theorem realizeWith_letter_cases {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p μ : ℕ}
    (B : BoundarySystem n U z p μ) (hμ : μ < n) {g : GermConvention n U z}
    (hsec : B.toBoundaryData.IsSectionT U p μ B.hn z g)
    (x : Fin n × Bool) (hx : p + 1 ≤ x.1.val ∧ x.1.val ≤ μ) :
    let Lx : CVField n :=
      if x.2 then CVField.ofBar (Function.update B.L ⟨μ, hμ⟩ g.field x.1)
      else CVField.ofHol (Function.update B.L ⟨μ, hμ⟩ g.field x.1)
    (∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < μ ∧
        (Lx = CVField.ofHol (B.L k) ∨ Lx = CVField.ofBar (B.L k))) ∨
      (∃ (μ' : ℕ) (g' : GermConvention n U z), p + 1 ≤ μ' ∧ μ' ≤ μ ∧ μ' < n ∧
        B.toBoundaryData.IsSectionT U p μ' B.hn z g' ∧
        (Lx = CVField.ofHol g'.field ∨ Lx = CVField.ofBar g'.field)) := by
  dsimp only
  by_cases hlt : x.1.val < μ
  · have hne : x.1 ≠ ⟨μ, hμ⟩ := fun heq => by
      have : x.1.val = μ := congrArg Fin.val heq
      omega
    left
    refine ⟨x.1, hx.1, hlt, ?_⟩
    cases hxb : x.2 <;> simp [hne]
  · have heq : x.1 = ⟨μ, hμ⟩ := Fin.ext (by
      have hle := hx.2
      dsimp
      omega)
    right
    refine ⟨μ, g, B.hpv, le_rfl, hμ, hsec, ?_⟩
    cases hxb : x.2 <;> simp [heq]

/-- [c84:aux:W1-inf-attained] Finiteness of bounded admissible `c(w)` values, attainment and
minimum length `3` for `c*_{μ+1}`, and `c*_{p+2} ∈ {3, 4, …} ∪ {∞}` (so `c_{p+2} ≥ 3`). -/
theorem cStarAttained {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p μ : ℕ}
    (B : BoundarySystem n U z p μ) :
    (∀ hμ : μ < n,
      (∀ T : ℝ,
        ({t : ℝ | ∃ w : Word n,
            w.IsOrdered ∧ w.IsAdmissible p ⟨μ, hμ⟩ B.c ∧ t = w.cVal p ⟨μ, hμ⟩ B.c} ∩
          Set.Ioc 0 T).Finite) ∧
      (B.toBoundaryData.cStar U p μ z < ⊤ →
        ∃ (w : Word n) (g : GermConvention n U z),
          w.IsOrdered ∧
          w.IsAdmissible p ⟨μ, hμ⟩ B.c ∧
          B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
          evalListD (cplx B.r1) (Word.realizeWith B.L ⟨μ, hμ⟩ g.field w) z ≠ 0 ∧
          ((w.cVal p ⟨μ, hμ⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p μ z) ∧
      (∀ (w : Word n) (g : GermConvention n U z),
        w.IsOrdered →
        w.IsAdmissible p ⟨μ, hμ⟩ B.c →
        B.toBoundaryData.IsSectionT U p μ B.hn z g →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨μ, hμ⟩ g.field w) z ≠ 0 →
        ((w.cVal p ⟨μ, hμ⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p μ z →
        3 ≤ w.length) ∧
      (μ = p + 1 →
        B.toBoundaryData.cStar U p μ z = ⊤ ∨
          ∃ m : ℕ, 3 ≤ m ∧ B.toBoundaryData.cStar U p μ z = ((m : ℝ) : WithTop ℝ))) ∧
    (∀ hp : p + 1 < μ, (3 : ℝ) ≤ B.c ⟨p + 1, Nat.lt_of_lt_of_le hp B.hvn⟩) := by
  let termOf : (Fin n → ℕ) → Fin n → ℝ := fun l j =>
    if p + 1 ≤ j.val ∧ j.val < μ then (l j : ℝ) / B.c j else 0
  let sumOf : (Fin n → ℕ) → ℝ := fun l => ∑ j : Fin n, termOf l j
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ l : Fin n → ℕ, s = sumOf l}
  have hterm_nonneg : ∀ (l : Fin n → ℕ) (j : Fin n), 0 ≤ termOf l j := by
    intro l j
    dsimp only [termOf]
    by_cases hj : p + 1 ≤ j.val ∧ j.val < μ
    · rw [ite_eq_left hj]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (B.ck_pos j hj.1 hj.2))
    · rw [ite_eq_right hj]
  -- Step 1: S = {∑_{k = p+2}^μ l_k / c_k < 1 : l_k ∈ ℕ} is finite since each l_k < c_k.
  have step1 : S.Finite ∧
      ∀ (hμ : μ < n) (w : Word n),
        w.IsAdmissible p ⟨μ, hμ⟩ B.c → w.lowerWeightSum p ⟨μ, hμ⟩ B.c ∈ S := by
    constructor
    · let bound : Fin n → ℕ := fun j =>
        if p + 1 ≤ j.val ∧ j.val < μ then Nat.floor (B.c j) else 0
      let box : Set (Fin n → ℕ) := Set.pi Set.univ fun j => Set.Iic (bound j)
      have hbox_fin : box.Finite := Set.Finite.pi fun j => Set.finite_le_nat (bound j)
      refine (hbox_fin.image sumOf).subset ?_
      rintro s ⟨_, hs1, l, rfl⟩
      let l' : Fin n → ℕ := fun j => if p + 1 ≤ j.val ∧ j.val < μ then l j else 0
      refine ⟨l', ?_, ?_⟩
      · intro j _
        dsimp only [l', bound]
        by_cases hj : p + 1 ≤ j.val ∧ j.val < μ
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hsingle : termOf l j ≤ sumOf l :=
            Finset.single_le_sum (fun i _ => hterm_nonneg l i) (Finset.mem_univ j)
          have hdiv_lt : (l j : ℝ) / B.c j < 1 := by
            have htj : termOf l j = (l j : ℝ) / B.c j := ite_eq_left hj
            linarith
          have hpos_c : 0 < B.c j := B.ck_pos j hj.1 hj.2
          have hlt : (l j : ℝ) * (B.c j)⁻¹ < 1 := by
            rwa [← div_eq_mul_inv]
          have hmul := mul_lt_mul_of_pos_right hlt hpos_c
          rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos_c), mul_one, one_mul] at hmul
          exact Nat.le_floor (le_of_lt hmul)
        · rw [ite_eq_right hj, ite_eq_right hj]
          exact Set.mem_Iic.mpr le_rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : p + 1 ≤ j.val ∧ j.val < μ
        · simp only [termOf, l', ite_eq_left hj]
        · simp only [termOf, l', ite_eq_right hj]
    · intro hμ w hadm
      exact ⟨Finset.sum_nonneg fun j _ => hterm_nonneg w.countIdx j, hadm.2.2, w.countIdx, rfl⟩
  -- Step 2: c(w) = l_{μ+1} / (1 - s) with s ∈ S and 1 ≤ l_{μ+1} ≤ T when c(w) ≤ T, so (1) is finite.
  have step2 : ∀ (hμ : μ < n) (T : ℝ),
      ({t : ℝ | ∃ w : Word n,
          w.IsOrdered ∧ w.IsAdmissible p ⟨μ, hμ⟩ B.c ∧ t = w.cVal p ⟨μ, hμ⟩ B.c} ∩
        Set.Ioc 0 T).Finite := by
    intro hμ T
    refine (((Set.finite_Icc 1 (Nat.floor T)).prod step1.1).image
      (fun q : ℕ × ℝ => (q.1 : ℝ) / (1 - q.2))).subset ?_
    rintro t ⟨⟨w, _, hadm, rfl⟩, ht0, htT⟩
    let s : ℝ := w.lowerWeightSum p ⟨μ, hμ⟩ B.c
    let l : ℕ := w.countIdx ⟨μ, hμ⟩
    have hs_mem : s ∈ S := step1.2 hμ w hadm
    have hs0 : 0 ≤ s := hs_mem.1
    have hs1 : s < 1 := hs_mem.2.1
    have h1s_pos : 0 < 1 - s := by linarith
    have h1s_le1 : 1 - s ≤ 1 := by linarith
    have hl_eq : w.cVal p ⟨μ, hμ⟩ B.c * (1 - s) = (l : ℝ) := by
      unfold Word.cVal
      exact div_mul_cancel₀ (l : ℝ) (ne_of_gt h1s_pos)
    have hl_le : (l : ℝ) ≤ T := calc
      (l : ℝ) = w.cVal p ⟨μ, hμ⟩ B.c * (1 - s) := hl_eq.symm
      _ ≤ w.cVal p ⟨μ, hμ⟩ B.c * 1 := mul_le_mul_of_nonneg_left h1s_le1 (le_of_lt ht0)
      _ = w.cVal p ⟨μ, hμ⟩ B.c := mul_one _
      _ ≤ T := htT
    exact ⟨(l, s), ⟨⟨hadm.2.1, Nat.le_floor hl_le⟩, hs_mem⟩, rfl⟩
  -- Step 3: when c* < ∞, the nonempty finite set of bounded nonvanishing c-values has a minimum = c*.
  have step3 : ∀ (hμ : μ < n),
      B.toBoundaryData.cStar U p μ z < ⊤ →
        ∃ (w : Word n) (g : GermConvention n U z),
          w.IsOrdered ∧
          w.IsAdmissible p ⟨μ, hμ⟩ B.c ∧
          B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
          evalListD (cplx B.r1) (Word.realizeWith B.L ⟨μ, hμ⟩ g.field w) z ≠ 0 ∧
          ((w.cVal p ⟨μ, hμ⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p μ z := by
    intro hμ hc
    let μIdx : Fin n := ⟨μ, hμ⟩
    let Pred : Word n → GermConvention n U z → Prop := fun w g =>
      w.IsOrdered ∧
      w.IsAdmissible p μIdx B.c ∧
      B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
      evalListD (cplx B.r1) (Word.realizeWith B.L μIdx g.field w) z ≠ 0
    let E : Set ℝ≥0∞ := {e : ℝ≥0∞ | ∃ (w : Word n) (g : GermConvention n U z),
      Pred w g ∧ e = ENNReal.ofReal (w.cVal p μIdx B.c)}
    have hcENN : B.toBoundaryData.cStarENNReal U p μ z = sInf E := by
      have hcond : 0 < n ∧ μ < n := ⟨B.hn, hμ⟩
      simp only [BoundaryData.cStarENNReal, hcond, and_self, ↓reduceDIte]
      congr 1
      ext t
      simp only [Set.mem_ofPred_eq, E, Pred, μIdx, BoundarySystem.r1, and_assoc]
    have hne_top : sInf E ≠ ⊤ := by
      intro htop
      have hc_top : B.toBoundaryData.cStar U p μ z = ⊤ := by
        rw [BoundaryData.cStar, hcENN, htop, ennrealToWithTopReal_top]
      exact (ne_of_lt hc) hc_top
    have hE_ne : E.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, sInf_empty] at hne_top
      exact hne_top rfl
    rcases hE_ne with ⟨_, w₀, g₀, hP₀, rfl⟩
    let T₀ : ℝ := w₀.cVal p μIdx B.c
    have hT₀_pos : 0 < T₀ := Word.cVal_pos hP₀.2.1
    let V : Set ℝ :=
      {t : ℝ | ∃ (w : Word n) (g : GermConvention n U z), Pred w g ∧ t = w.cVal p μIdx B.c} ∩
        Set.Ioc 0 T₀
    have hV_ne : V.Nonempty := ⟨T₀, ⟨w₀, g₀, hP₀, rfl⟩, hT₀_pos, le_rfl⟩
    have hV_fin : V.Finite :=
      (step2 hμ T₀).subset fun t ⟨⟨w, _, hP, ht⟩, hIoc⟩ => ⟨⟨w, hP.1, hP.2.1, ht⟩, hIoc⟩
    let VF : Finset ℝ := hV_fin.toFinset
    have hVF_ne : VF.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
    let t_min : ℝ := VF.min' hVF_ne
    have ht_min_mem : t_min ∈ V := hV_fin.mem_toFinset.mp (VF.min'_mem hVF_ne)
    have ht_min_le : ∀ t ∈ V, t_min ≤ t :=
      fun t ht => VF.min'_le t (hV_fin.mem_toFinset.mpr ht)
    rcases ht_min_mem with ⟨⟨w, g, ⟨hord, hadm, hsec, hne⟩, ht_eq⟩, ht_pos, ht_le_T₀⟩
    have hge : B.toBoundaryData.cStar U p μ z ≤ ((w.cVal p μIdx B.c : ℝ) : WithTop ℝ) :=
      B.toBoundaryData.cStar_le_of_witness B.hn hμ hord hadm hsec hne
    have hle : ((w.cVal p μIdx B.c : ℝ) : WithTop ℝ) ≤ B.toBoundaryData.cStar U p μ z := by
      rw [← ht_eq, ← ennrealToWithTopReal_ofReal (le_of_lt ht_pos),
        BoundaryData.cStar, hcENN, ennrealToWithTopReal_le_iff]
      refine le_sInf ?_
      rintro _ ⟨w', g', hP', rfl⟩
      apply ENNReal.ofReal_le_ofReal
      by_cases hle_T₀ : w'.cVal p μIdx B.c ≤ T₀
      · exact ht_min_le _ ⟨⟨w', g', hP', rfl⟩, Word.cVal_pos hP'.2.1, hle_T₀⟩
      · linarith
    exact ⟨w, g, hord, hadm, hsec, hne, le_antisymm hle hge⟩
  -- Step 4: any nonvanishing admissible word at z cannot have length 2, so has length ≥ 3.
  have step4 : ∀ (hμ : μ < n) (w : Word n) (g : GermConvention n U z),
      w.IsOrdered →
      w.IsAdmissible p ⟨μ, hμ⟩ B.c →
      B.toBoundaryData.IsSectionT U p μ B.hn z g →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨μ, hμ⟩ g.field w) z ≠ 0 →
      ((w.cVal p ⟨μ, hμ⟩ B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p μ z →
      3 ≤ w.length := by
    intro hμ w g _ hadm hsec hne _
    by_contra hn3
    rcases shortListsVanish B with ⟨U₁, _, hzU₁, _, hvan⟩
    have hvan2 := (hvan z hzU₁ B.r1_zero B.rank_eq).2
    have h2 : 2 ≤ w.length := hadm.1.1
    match w, h2, hn3, hadm, hne with
    | [], h2, _, _, _ => exact absurd h2 (by simp)
    | [_], h2, _, _, _ => exact absurd h2 (by simp)
    | _ :: _ :: _ :: _, _, hn3, _, _ => exact hn3 (by simp)
    | [x₁, x₂], _, _, hadm, hne =>
      have hx₁ := hadm.1.2 x₁ (_root_.List.mem_cons.mpr (Or.inl rfl))
      have hx₂ := hadm.1.2 x₂
        (_root_.List.mem_cons.mpr (Or.inr (_root_.List.mem_cons.mpr (Or.inl rfl))))
      have hL₁ := realizeWith_letter_cases B hμ hsec x₁ hx₁
      have hL₂ := realizeWith_letter_cases B hμ hsec x₂ hx₂
      exact hne (by simpa [Word.realizeWith, Word.realize] using hvan2 _ _ hL₁ hL₂)
  -- Step 5: for μ = p + 1, c(w) = length(w), so c* ∈ {3, 4, …} ∪ {∞} and c_{p+2} ≥ 3.
  have step5 :
      (∀ (hμ : μ < n), μ = p + 1 →
        B.toBoundaryData.cStar U p μ z = ⊤ ∨
          ∃ m : ℕ, 3 ≤ m ∧ B.toBoundaryData.cStar U p μ z = ((m : ℝ) : WithTop ℝ)) ∧
      (∀ hp : p + 1 < μ, (3 : ℝ) ≤ B.c ⟨p + 1, Nat.lt_of_lt_of_le hp B.hvn⟩) := by
    constructor
    · intro hμ hμp
      by_cases hc : B.toBoundaryData.cStar U p μ z = ⊤
      · exact Or.inl hc
      · right
        have hlt : B.toBoundaryData.cStar U p μ z < ⊤ := lt_top_iff_ne_top.mpr hc
        rcases step3 hμ hlt with ⟨w, g, hord, hadm, hsec, hne, hc_eq⟩
        have hlen : 3 ≤ w.length := step4 hμ w g hord hadm hsec hne hc_eq
        have hcval : w.cVal p ⟨μ, hμ⟩ B.c = (w.length : ℝ) :=
          cVal_eq_length_of_val_eq hμp hadm
        refine ⟨w.length, hlen, ?_⟩
        rw [← hc_eq, hcval]
    · intro hp
      let k₀ : Fin n := ⟨p + 1, Nat.lt_of_lt_of_le hp B.hvn⟩
      rcases B.bs2_b k₀ le_rfl hp with ⟨hlen, _, hadm, hcval, _⟩
      have hc_len : (B.w k₀).cVal p k₀ B.c = ((B.w k₀).length : ℝ) :=
        cVal_eq_length_of_val_eq rfl hadm
      have h3 : (3 : ℝ) ≤ ((B.w k₀).length : ℝ) := by exact_mod_cast hlen
      linarith
  exact ⟨fun hμ => ⟨step2 hμ, step3 hμ, step4 hμ, step5.1 hμ⟩, step5.2⟩

end Catlin.C84
