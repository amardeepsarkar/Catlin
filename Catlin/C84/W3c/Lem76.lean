import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.Bprime
import Catlin.C84.W1a.LowerListsVanish
import Catlin.C84.W4b.ListWeight

set_option autoImplicit false

open Catlin Catlin.C84.W3

namespace Catlin.C84

section Lem76Helpers

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofHol L ∈ HclassVF μ s := by
  intro k
  refine ⟨hL k, ?_⟩
  exact ⟨0, zero_mem_Hclass μ (μ k - s), by
    funext z
    simp [CVField.coeffBar, Poly.toFn, Poly.zeval]⟩

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofBar L ∈ HclassVF μ s := by
  intro k
  refine ⟨?_, ?_⟩
  · exact ⟨0, zero_mem_Hclass μ (μ k - s), by
      funext z
      simp [CVField.coeff, VField.coeff, Poly.toFn, Poly.zeval]⟩
  · exact W4.HclassFn.conj (hL k)

private theorem realize_append {n : ℕ} (X : Fin n → VField n) (w₁ w₂ : Word n) :
    Word.realize X (w₁ ++ w₂) = Word.realize X w₁ ++ Word.realize X w₂ := by
  unfold Word.realize
  exact _root_.List.map_append

private theorem evalListD_append_applyList {n : ℕ} (f : Cn n → ℂ)
    (Ps Ls : _root_.List (CVField n)) (hLs : 2 ≤ Ls.length) :
    evalListD f (Ps ++ Ls) = CVField.applyList Ps (evalListD f Ls) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    have hlen : 2 ≤ (Ps ++ Ls).length := by
      rw [_root_.List.length_append]
      omega
    rw [_root_.List.cons_append, evalListD_cons_of_two_le f P hlen, ih, CVField.applyList_cons]

private theorem exists_word_realize_of_mem {n : ℕ} (L : Fin n → VField n)
    (k : Fin n) (X : VField n) (hLk : L k = X) (Ps : _root_.List (CVField n))
    (hPs : ∀ P ∈ Ps, P = CVField.ofHol X ∨ P = CVField.ofBar X) :
    ∃ wP : Word n,
      wP.length = Ps.length ∧
      (∀ x ∈ wP, x.1 = k) ∧
      Word.realize L wP = Ps := by
  induction Ps with
  | nil =>
    exact ⟨[], rfl, by simp, rfl⟩
  | cons P rest ih =>
    rcases ih (fun Q hQ => hPs Q (_root_.List.mem_cons_of_mem P hQ)) with
      ⟨wrest, hlen, hk, hreal⟩
    rcases hPs P _root_.List.mem_cons_self with rfl | rfl
    · refine ⟨(k, false) :: wrest, by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases _root_.List.mem_cons.mp hx with rfl | hxr
        · rfl
        · exact hk x hxr
      · simp [Word.realize_cons, hLk, hreal]
    · refine ⟨(k, true) :: wrest, by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases _root_.List.mem_cons.mp hx with rfl | hxr
        · rfl
        · exact hk x hxr
      · simp [Word.realize_cons, hLk, hreal]

private theorem word_isOrdered_append_of_const_ge {n : ℕ} {k : Fin n}
    (w₁ w₂ : Word n) (hw₁ : ∀ x ∈ w₁, x.1 = k)
    (hw₂ : ∀ x ∈ w₂, x.1.val ≤ k.val) (hord₂ : w₂.IsOrdered) :
    (w₁ ++ w₂).IsOrdered := by
  induction w₁ with
  | nil => exact hord₂
  | cons a rest ih =>
    have ha : a.1 = k := hw₁ a _root_.List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 = k := fun x hx => hw₁ x (_root_.List.mem_cons_of_mem a hx)
    have htail := ih hrest
    rw [_root_.List.cons_append]
    unfold Word.IsOrdered at htail ⊢
    rw [_root_.List.map_cons, _root_.List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro j hj
    rcases _root_.List.mem_map.mp hj with ⟨y, hy, rfl⟩
    rcases _root_.List.mem_append.mp hy with hy1 | hy2
    · rw [ha, hrest y hy1]
    · exact ha ▸ hw₂ y hy2

private theorem countIdx_append {n : ℕ} (w₁ w₂ : Word n) (j : Fin n) :
    (w₁ ++ w₂).countIdx j = w₁.countIdx j + w₂.countIdx j := by
  simp [Word.countIdx, _root_.List.filter_append]

private theorem countIdx_eq_zero_of_forall_ne {n : ℕ} (w : Word n) (j : Fin n)
    (hw : ∀ x ∈ w, x.1 ≠ j) : w.countIdx j = 0 := by
  unfold Word.countIdx
  rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
  intro x hx
  simpa using hw x hx

private theorem ne_of_countIdx_eq_zero {n : ℕ} {w : Word n} {k : Fin n}
    (h : w.countIdx k = 0) {x : Fin n × Bool} (hx : x ∈ w) : x.1 ≠ k := by
  unfold Word.countIdx at h
  rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff] at h
  have := h x hx
  simpa using this

private theorem one_le_countIdx_of_nonempty_const {n : ℕ} {w : Word n} {k : Fin n}
    (hne : w ≠ []) (hw : ∀ x ∈ w, x.1 = k) : 1 ≤ w.countIdx k := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : a.1 = k := hw a _root_.List.mem_cons_self
    simp [Word.countIdx, ha]

private theorem lowerWeightSum_append_of_eq_last {n : ℕ} (p : ℕ) {k : Fin n} (c : Fin n → ℝ)
    (w₁ w₂ : Word n) (hw₁ : ∀ x ∈ w₁, x.1 = k) :
    (w₁ ++ w₂).lowerWeightSum p k c = w₂.lowerWeightSum p k c := by
  unfold Word.lowerWeightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p + 1 ≤ j.val ∧ j.val < k.val
  · have hne : ∀ x ∈ w₁, x.1 ≠ j := by
      intro x hx hxj
      rw [hw₁ x hx] at hxj
      rw [hxj] at hj
      exact Nat.lt_irrefl _ hj.2
    rw [ite_eq_left hj, ite_eq_left hj, countIdx_append,
      countIdx_eq_zero_of_forall_ne w₁ j hne, zero_add]
  · rw [ite_eq_right hj, ite_eq_right hj]

private theorem lowerWeightSum_le_weightVal {n : ℕ} (p : ℕ) (k : Fin n)
    (Λ : Weight n) (w : Word n) :
    w.lowerWeightSum p k Λ.toRealTuple ≤ w.weightVal Λ.recip := by
  unfold Word.lowerWeightSum Word.weightVal
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : p + 1 ≤ j.val ∧ j.val < k.val
  · simp [hj, Weight.toRealTuple, div_inv_eq_mul]
  · simp only [hj, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (Λ.recip_nonneg j)

end Lem76Helpers

/-- [c84:lem:7.6] Catlin's Lemma 7.6: for any ordered list `ℒ = {L^1, …, L^l}` (`l ≥ 2`) in `{L'_{p+2}, L̄'_{p+2}, …, L'_n, L̄'_n}` with `∑_{k=p+2}^n l_k / λ_k < 1`, `ℒ ∂ρ_1(w) = 0` for all `w ∈ M'`. -/
theorem lem76 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    ∀ w_word : Word n,
      2 ≤ w_word.length →
      (∀ x ∈ w_word, p + 1 ≤ x.1.val) →
      w_word.IsOrdered →
      w_word.weightVal Λ.recip < 1 →
      ∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
        evalListD (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))
          (Word.realize (fieldLPrime B.toBoundaryData Λ.recip L_n) w_word) w = 0 := by
  intro w_word hlen hrng hord hwt w hw
  let D' := bPrimeData B.toBoundaryData Λ.recip L_n
  let ρ := rhoFn B.toBoundaryData Λ.recip L_n
  let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
  let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
  let M' := orbitMPrime B.toBoundaryData Λ.recip L_n
  let lastIdx : Fin n := ⟨n - 1, hT.hv⟩
  have hBp := Bprime B Λ hT L_n hLn hm
  obtain ⟨B', hB'_data, _, _, hB'_comm, hB'_vanish⟩ := hBp.1.1
  have hL'_last : L' lastIdx = L'_n :=
    fieldLPrime_last B.hn B.toBoundaryData Λ.recip L_n
  have hL'_homog : L'_n ∈ HclassVF10 Λ.recip (Λ.recip lastIdx) := by
    rw [← hL'_last]
    have h1 : 1 ≤ lastIdx.val := by
      have := B.hpv
      dsimp [lastIdx]
      omega
    exact hBp.1.2.2.1 lastIdx h1
  have hL'_sat : B'.toBoundaryData.SatisfiesTOn p (n - 1) (Nat.zero_lt_of_lt hT.hv) Set.univ L'_n := by
    rw [hB'_data]
    exact hBp.1.2.2.2.1
  have hreal_update : ∀ u : Word n,
      Word.realizeWith B'.toBoundaryData.L lastIdx L'_n u = Word.realize L' u := by
    intro u
    unfold Word.realizeWith Word.realize
    refine _root_.List.map_congr_left fun x _ => ?_
    by_cases hx : x.1 = lastIdx
    · rw [hx, Function.update_self, hL'_last]
    · have hne_val : x.1.val ≠ n - 1 := fun heq => hx (Fin.ext heq)
      have hlt : x.1.val + 1 < n := by
        have := x.1.isLt
        omega
      have hBL : B'.toBoundaryData.L x.1 = L' x.1 := by
        rw [hB'_data]
        change (B.toBoundaryData.pullback (mapPhi B.toBoundaryData Λ.recip L_n)).L x.1 =
          fieldLPrime B.toBoundaryData Λ.recip L_n x.1
        rw [BoundaryData.pullback_L, fieldLPrime_of_lt B.toBoundaryData Λ.recip L_n hlt]
      rw [Function.update_of_ne hx, hBL]
  have hρ0_eq : cplx (B'.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hT.hv⟩) =
      cplx (ρ ⟨0, B.hn⟩) := by
    have hr : B'.toBoundaryData.r = D'.r := congrArg BoundaryData.r hB'_data
    funext z
    simp [ρ, rhoFn, D', hr]
  -- Step 1: For any nonempty word `P` in `{L'_n, L̄'_n}`, `P(ℒ ∂ρ_1)(0) = ℒ' ∂ρ_1(0) = 0` by (T5) for `ℬ'`.
  have step1 : ∀ Ps : _root_.List (CVField n),
      Ps ≠ [] →
      (∀ P ∈ Ps, P = CVField.ofHol L'_n ∨ P = CVField.ofBar L'_n) →
      CVField.applyList Ps (evalListD (cplx (ρ ⟨0, B.hn⟩)) (Word.realize L' w_word)) 0 = 0 := by
    intro Ps hPs_ne hPs
    rcases exists_word_realize_of_mem L' lastIdx L'_n hL'_last Ps hPs with
      ⟨wP, hwP_len, hwP_idx, hwP_real⟩
    let W : Word n := wP ++ w_word
    have hW_ord : W.IsOrdered :=
      word_isOrdered_append_of_const_ge wP w_word hwP_idx
        (fun x _ => Nat.le_pred_of_lt x.1.isLt) hord
    have hW_step : W.IsStepWord p lastIdx := by
      refine ⟨?_, ?_⟩
      · simp only [W, _root_.List.length_append]
        omega
      · intro x hx
        rcases _root_.List.mem_append.mp hx with hxP | hxw
        · rw [hwP_idx x hxP]
          exact ⟨B.hpv, le_rfl⟩
        · exact ⟨hrng x hxw, Nat.le_pred_of_lt x.1.isLt⟩
    have hW_cnt : 1 ≤ W.countIdx lastIdx := by
      have hwP_ne : wP ≠ [] := by
        intro hemp
        rw [hemp] at hwP_len
        exact hPs_ne (_root_.List.length_eq_zero_iff.mp hwP_len.symm)
      have h1 := one_le_countIdx_of_nonempty_const hwP_ne hwP_idx
      rw [countIdx_append]
      omega
    have hW_wt : W.lowerWeightSum p lastIdx Λ.toRealTuple < 1 := by
      rw [lowerWeightSum_append_of_eq_last p Λ.toRealTuple wP w_word hwP_idx]
      exact lt_of_le_of_lt (lowerWeightSum_le_weightVal p lastIdx Λ w_word) hwt
    have hW_adm : W.IsAdmissible p lastIdx Λ.toRealTuple :=
      ⟨hW_step, hW_cnt, hW_wt⟩
    have hvan := hB'_vanish hT.hv W L'_n hW_ord hW_adm hL'_homog hL'_sat
    have hLs_len : 2 ≤ (Word.realize L' w_word).length := by
      simpa [Word.length_realize] using hlen
    rw [hρ0_eq, hreal_update W, realize_append, hwP_real,
      evalListD_append_applyList (cplx (ρ ⟨0, B.hn⟩)) Ps (Word.realize L' w_word) hLs_len] at hvan
    exact hvan
  -- Step 2: For `q = 0`, `ℒ ∂ρ_1(0) = 0` by `n`-admissibility (`(T5)` for `ℬ'`) or defining property of `ℬ'`,
  -- and Lemma 7.3 for `ℬ'` gives `ℒ ∂ρ_1(w) = 0` for all `w ∈ M'`.
  have step2 : evalListD (cplx (ρ ⟨0, B.hn⟩)) (Word.realize L' w_word) w = 0 := by
    have hq0 : evalListD (cplx (ρ ⟨0, B.hn⟩)) (Word.realize L' w_word) 0 = 0 := by
      by_cases hcnt0 : w_word.countIdx lastIdx = 0
      · have hrange : w_word.IsRangeWord (p + 1) ((n - 1) - 1) := by
          refine ⟨hlen, fun x hx => ?_⟩
          have hne : x.1 ≠ lastIdx := ne_of_countIdx_eq_zero hcnt0 hx
          have hne_val : x.1.val ≠ n - 1 := fun heq => hne (Fin.ext heq)
          have hlt := x.1.isLt
          exact ⟨hrng x hx, by omega⟩
        have hsum_c :
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < n - 1),
              (w_word.countIdx k : ℝ) / B'.c k) < 1 := by
          rw [Finset.sum_filter]
          change w_word.lowerWeightSum p lastIdx B'.c < 1
          rw [W4.lowerWeightSum_congr (fun j hj1 hj2 =>
            W4.c_eq_toRealTuple_of_commutatorMultitypeV hT.isStandard.isFinite hB'_comm
              hj1 hj2) w_word]
          exact lt_of_le_of_lt (lowerWeightSum_le_weightVal p lastIdx Λ w_word) hwt
        have hvan0 := (lowerListsVanish B').1 w_word hrange hord hsum_c
        have hreal_B' : Word.realize B'.L w_word = Word.realize L' w_word := by
          rw [← hreal_update w_word]
          unfold Word.realizeWith Word.realize
          refine _root_.List.map_congr_left fun x hx => ?_
          have hne : x.1 ≠ lastIdx := ne_of_countIdx_eq_zero hcnt0 hx
          simp [Function.update_of_ne hne]
        have hr1_eq : cplx B'.r1 = cplx (ρ ⟨0, B.hn⟩) := hρ0_eq
        rwa [hr1_eq, hreal_B'] at hvan0
      · have hcnt : 1 ≤ w_word.countIdx lastIdx := Nat.one_le_iff_ne_zero.mpr hcnt0
        have hadm : w_word.IsAdmissible p lastIdx Λ.toRealTuple := by
          refine ⟨⟨hlen, fun x hx => ⟨hrng x hx, Nat.le_pred_of_lt x.1.isLt⟩⟩, hcnt, ?_⟩
          exact lt_of_le_of_lt (lowerWeightSum_le_weightVal p lastIdx Λ w_word) hwt
        have hvan := hB'_vanish hT.hv w_word L'_n hord hadm hL'_homog hL'_sat
        rwa [hρ0_eq, hreal_update w_word] at hvan
    have hρ1_mem : cplx (ρ ⟨0, B.hn⟩) ∈ HclassFn Λ.recip 1 := by
      have hlam0 : Λ ⟨0, B.hn⟩ = 1 := hT.isStandard.hasBaseWeights.1 B.hn
      have hrec0 : Λ.recip ⟨0, B.hn⟩ = 1 := by simp [Weight.recip_apply, hlam0]
      rw [← hrec0]
      exact hBp.1.2.1 ⟨0, B.hn⟩ (Or.inl rfl)
    let Ls : _root_.List (CVField n) := Word.realize L' w_word
    have hLs_len : 2 ≤ Ls.length := by
      simpa [Ls, Word.length_realize] using hlen
    let σ : Fin Ls.length → ℝ := fun i =>
      Λ.recip (w_word.get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
    have hLs_mem : ∀ i : Fin Ls.length,
        Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure := by
      intro i
      let idx : Fin w_word.length := ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩
      let x : Fin n × Bool := w_word.get idx
      have hx_mem : x ∈ w_word := _root_.List.get_mem w_word idx
      have hx_rng := hrng x hx_mem
      have hLx : L' x.1 ∈ HclassVF10 Λ.recip (Λ.recip x.1) :=
        hBp.1.2.2.1 x.1 (by omega)
      have hget : Ls.get i =
          if x.2 then CVField.ofBar (L' x.1) else CVField.ofHol (L' x.1) := by
        rw [_root_.List.get_eq_getElem]
        simp only [Ls, Word.realize, _root_.List.getElem_map]
        dsimp [x, idx]
      rw [hget]
      cases hx2 : x.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨ofHol_mem_HclassVF hLx, CVField.isPure_ofHol (L' x.1)⟩
      · simp only [↓reduceIte]
        exact ⟨ofBar_mem_HclassVF hLx, CVField.isPure_ofBar (L' x.1)⟩
    have heval_mem : evalListD (cplx (ρ ⟨0, B.hn⟩)) Ls ∈
        HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) :=
      (W4.listWeight Λ hT.isStandard.isFinite hρ1_mem Ls hLs_len σ hLs_mem).1
    rcases heval_mem with ⟨g, _, hg⟩
    have hkill : ∀ Ps : _root_.List (CVField n),
        (∀ P ∈ Ps, P = CVField.ofHol L'_n ∨ P = CVField.ofBar L'_n) →
        CVField.applyList Ps (Poly.toFn g) 0 = 0 := by
      intro Ps hPs
      rw [← hg]
      cases Ps with
      | nil =>
        rw [CVField.applyList_nil]
        exact hq0
      | cons P Ps' =>
        exact step1 (P :: Ps') (by simp) hPs
    have hg_w : Poly.toFn g w = 0 := (hBp.2.2.2.1 g).mpr hkill w hw
    rwa [← hg] at hg_w
  exact step2

end Catlin.C84
