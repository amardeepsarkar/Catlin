import Mathlib
import Catlin.C84.W1a.LowerListsVanish
import Catlin.C84.W3a.Cartan
import Catlin.C84.W3a.Lem73
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4b.ListWeight

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem applyBar_cplx_eq_zero_of_apply {n : ℕ} {L : VField n} {r : Cn n → ℝ}
    (hr : ∀ z : Cn n, L.apply (cplx r) z = 0) (z : Cn n) :
    L.applyBar (cplx r) z = 0 := by
  have hconj := L.conj_apply (cplx r) z
  have hreal : (fun y : Cn n => conj (cplx r y)) = cplx r := by
    funext y
    simp [cplx]
  rw [hreal, hr z, map_zero] at hconj
  exact hconj.symm

private theorem applyList_cons_eq_zero_of_kill {n : ℕ} {L_n : VField n} {f : Cn n → ℂ}
    (hhol : ∀ z : Cn n, L_n.apply f z = 0) (hbar : ∀ z : Cn n, L_n.applyBar f z = 0) :
    ∀ (rest : _root_.List (CVField n)) (L : CVField n),
      (∀ K ∈ L :: rest, K = CVField.ofHol L_n ∨ K = CVField.ofBar L_n) →
      ∀ z : Cn n, CVField.applyList (L :: rest) f z = 0 := by
  intro rest
  induction rest with
  | nil =>
    intro L hL z
    rw [CVField.applyList_cons, CVField.applyList_nil]
    rcases hL L _root_.List.mem_cons_self with rfl | rfl
    · rw [CVField.apply_ofHol]
      exact hhol z
    · rw [CVField.apply_ofBar]
      exact hbar z
  | cons M rest' ih =>
    intro L hL z
    have hrest_zero : CVField.applyList (M :: rest') f = fun _ => 0 := by
      funext w
      exact ih M (fun K hK => hL K (_root_.List.mem_cons_of_mem L hK)) w
    rw [CVField.applyList_cons, hrest_zero]
    exact L.apply_const 0 z

private theorem applyList_eq_zero_of_kill {n : ℕ} {L_n : VField n} {f : Cn n → ℂ}
    (hf0 : f 0 = 0) (hhol : ∀ z : Cn n, L_n.apply f z = 0)
    (hbar : ∀ z : Cn n, L_n.applyBar f z = 0)
    (Ls : _root_.List (CVField n))
    (hLs : ∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) :
    CVField.applyList Ls f 0 = 0 := by
  cases Ls with
  | nil =>
    rw [CVField.applyList_nil]
    exact hf0
  | cons L rest =>
    exact applyList_cons_eq_zero_of_kill hhol hbar rest L hLs 0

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

private theorem exists_word_realize_of_mem_L {n : ℕ} (L₀ : Fin n → VField n)
    (k : Fin n) (X : VField n) (Ps : _root_.List (CVField n))
    (hPs : ∀ P ∈ Ps, P = CVField.ofHol X ∨ P = CVField.ofBar X) :
    ∃ wP : Word n,
      wP.length = Ps.length ∧
      (∀ x ∈ wP, x.1 = k) ∧
      Word.realize (Function.update L₀ k X) wP = Ps := by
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
      · simp [Word.realize_cons, Function.update_self, hreal]
    · refine ⟨(k, true) :: wrest, by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases _root_.List.mem_cons.mp hx with rfl | hxr
        · rfl
        · exact hk x hxr
      · simp [Word.realize_cons, Function.update_self, hreal]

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
      have := hw₁ x hx
      rw [this] at hxj
      rw [hxj] at hj
      exact Nat.lt_irrefl _ hj.2
    rw [ite_eq_left hj, ite_eq_left hj, countIdx_append,
      countIdx_eq_zero_of_forall_ne w₁ j hne, zero_add]
  · rw [ite_eq_right hj, ite_eq_right hj]

private theorem realize_update_eq_realize_of_lt {n : ℕ} (L : Fin n → VField n)
    (k : Fin n) (X : VField n) (w : Word n) (hw : ∀ x ∈ w, x.1.val < k.val) :
    Word.realize (Function.update L k X) w = Word.realize L w := by
  unfold Word.realize
  refine _root_.List.map_congr_left fun x hx => ?_
  have hne : x.1 ≠ k := Fin.ne_of_val_ne (Nat.ne_of_lt (hw x hx))
  simp [Function.update, hne]

/-- [c84:aux:W3-levi-on-M] Vanishing of `∂∂̄r_1(L_n, L̄_n) = ∂r_1([L_n, L̄_n])`, the active defining
functions `r_1, r_{p+2}, …, r_{n-1}`, and ordered sub-unit-weight list evaluations `ℒ ∂r_1` along
the orbit manifold `M` (Catlin 1984, p. 562). -/
theorem leviOnM {n p : ℕ}
    {B : BoundarySystem n Set.univ 0 p (n - 1)} {Λ : Weight n}
    (h : W4.Thm61Hyp p (n - 1) Λ B)
    {L_n : VField n} (hL : IsCodimOneTField B.toBoundaryData p Λ L_n) :
    let M : Set (Cn n) := orbitMOfWeight Λ L_n
    (∀ z ∈ M,
      CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z =
        CVField.d (cplx B.r1) ((CVField.ofHol L_n).bracket (CVField.ofBar L_n)) z ∧
      CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z = 0) ∧
    (∀ k : Fin n, W4.IsActiveSystemIdx p (n - 1) k → ∀ z ∈ M, B.r k z = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ z ∈ M,
      (B.L k).apply (cplx B.r1) z = 0 ∧ (B.L k).applyBar (cplx B.r1) z = 0) ∧
    (∀ w : Word n, 2 ≤ w.length →
      (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
      w.IsOrdered →
      w.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple < 1 →
      ∀ z ∈ M, evalListD (cplx B.r1) (Word.realize B.L w) z = 0) := by
  dsimp only
  set M : Set (Cn n) := orbitMOfWeight Λ L_n
  have hHomog_univ := (isHomogRelativeTo_univ_iff Λ B).mp h.isHomog.2
  -- Step 1: L_n r_k ≡ 0 and r_k(0) = 0 for k ∈ {1, p+2, …, n-1}, so r_k|_M = 0 by Lemma 7.3.
  have step1 : ∀ k : Fin n, W4.IsActiveSystemIdx p (n - 1) k → ∀ z ∈ M, B.r k z = 0 := by
    intro k hk z hz
    have hData : cplx (B.r k) ∈ HclassFn Λ.recip (Λ.recip k) ∧
        (∀ w : Cn n, L_n.apply (cplx (B.r k)) w = 0) ∧
        B.r k 0 = 0 := by
      rcases hk with hk0 | ⟨hk1, hk2⟩
      · have hk_eq : k = ⟨0, B.hn⟩ := Fin.ext hk0
        subst hk_eq
        exact ⟨hHomog_univ.1, fun w => hL.satisfiesT.1 w (Set.mem_univ w), B.r1_zero⟩
      · have hcplx : cplx (B.r k) ∈ HclassFn Λ.recip (Λ.recip k) := hHomog_univ.2.1 k hk1 hk2
        have hpos : 0 < Λ.recip k := (Λ.isFinite_iff_recip_pos.mp h.isStandard.isFinite) k
        have h0c : cplx (B.r k) 0 = 0 :=
          (W4.Hcalculus Λ h.isStandard.isFinite).2.2.2.1 (Λ.recip k) hpos |>.2
            (cplx (B.r k)) hcplx
        exact ⟨hcplx, fun w => hL.satisfiesT.2.2 k hk1 hk2 w (Set.mem_univ w),
          Complex.ofReal_eq_zero.mp h0c⟩
    rcases hData with ⟨hcplx, hhol, hr0⟩
    rcases hcplx with ⟨g, _, hg⟩
    have hbar : ∀ w : Cn n, L_n.applyBar (cplx (B.r k)) w = 0 :=
      applyBar_cplx_eq_zero_of_apply hhol
    have hkill : ∀ Ls : _root_.List (CVField n),
        (∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) →
        CVField.applyList Ls (Poly.toFn g) 0 = 0 := by
      intro Ls hLs
      rw [← hg]
      exact applyList_eq_zero_of_kill (by simp [cplx, hr0]) hhol hbar Ls hLs
    have hg_z : Poly.toFn g z = 0 :=
      (lem73 hL.toIsCodimOneField g).mpr hkill z hz
    rw [← hg] at hg_z
    exact Complex.ofReal_eq_zero.mp hg_z
  -- Step 2: Length-1 (B.L k) r_1 ≡ 0, ordered sub-unit lists vanish on M via (T4),(T5) and Lemma 7.3,
  -- and {L_n, L̄_n} with Cartan's formula yields ∂∂̄r_1(L_n, L̄_n) = ∂r_1([L_n, L̄_n]) = 0 on M.
  have step2 :
      (∀ z ∈ M,
        CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z =
          CVField.d (cplx B.r1) ((CVField.ofHol L_n).bracket (CVField.ofBar L_n)) z ∧
        CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ z ∈ M,
        (B.L k).apply (cplx B.r1) z = 0 ∧ (B.L k).applyBar (cplx B.r1) z = 0) ∧
      (∀ w : Word n, 2 ≤ w.length →
        (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
        w.IsOrdered →
        w.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple < 1 →
        ∀ z ∈ M, evalListD (cplx B.r1) (Word.realize B.L w) z = 0) := by
    have hr1_mem : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
      have hr1' := hHomog_univ.1
      have hlam0 : Λ ⟨0, B.hn⟩ = 1 := h.isStandard.hasBaseWeights.1 B.hn
      have hrec0 : Λ.recip ⟨0, B.hn⟩ = 1 := by simp [Weight.recip_apply, hlam0]
      change cplx (B.r ⟨0, B.hn⟩) ∈ HclassFn Λ.recip 1
      rwa [← hrec0]
    have hL_homog' : L_n ∈ HclassVF10 Λ.recip (Λ.recip ⟨n - 1, h.hv⟩) := hL.L_homog
    have hL_sat' : B.toBoundaryData.SatisfiesTOn p (n - 1) (Nat.zero_lt_of_lt h.hv) Set.univ L_n :=
      hL.satisfiesT
    have h_len1 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ z ∈ M,
        (B.L k).apply (cplx B.r1) z = 0 ∧ (B.L k).applyBar (cplx B.r1) z = 0 := by
      intro k hk1 hk2 z _
      have hhol : ∀ w : Cn n, (B.L k).apply (cplx B.r1) w = 0 := fun w =>
        (B.bs2_a k hk1 hk2).1 w (Set.mem_univ w)
      exact ⟨hhol z, applyBar_cplx_eq_zero_of_apply hhol z⟩
    have h_sub_unit : ∀ w : Word n, 2 ≤ w.length →
        (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
        w.IsOrdered →
        w.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple < 1 →
        ∀ z ∈ M, evalListD (cplx B.r1) (Word.realize B.L w) z = 0 := by
      intro w hlen hrng hord hwt z hz
      let Ls : _root_.List (CVField n) := Word.realize B.L w
      have hLs_len : 2 ≤ Ls.length := by simpa [Ls, Word.length_realize] using hlen
      let σ : Fin Ls.length → ℝ := fun i =>
        Λ.recip (w.get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
      have hLs_mem : ∀ i : Fin Ls.length,
          Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure := by
        intro i
        let idx : Fin w.length := ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩
        let x : Fin n × Bool := w.get idx
        have hx_mem : x ∈ w := _root_.List.get_mem w idx
        have hx_rng := hrng x hx_mem
        have hLx : B.L x.1 ∈ HclassVF10 Λ.recip (Λ.recip x.1) :=
          hHomog_univ.2.2 x.1 (by omega) hx_rng.2
        have hget : Ls.get i =
            if x.2 then CVField.ofBar (B.L x.1) else CVField.ofHol (B.L x.1) := by
          rw [_root_.List.get_eq_getElem]
          simp only [Ls, Word.realize, _root_.List.getElem_map]
          dsimp [x, idx]
        rw [hget]
        cases hx2 : x.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨ofHol_mem_HclassVF hLx, CVField.isPure_ofHol (B.L x.1)⟩
        · simp only [↓reduceIte]
          exact ⟨ofBar_mem_HclassVF hLx, CVField.isPure_ofBar (B.L x.1)⟩
      have heval_mem : evalListD (cplx B.r1) Ls ∈
          HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) :=
        (W4.listWeight Λ h.isStandard.isFinite hr1_mem Ls hLs_len σ hLs_mem).1
      rcases heval_mem with ⟨g, _, hg⟩
      have hkill : ∀ Ps : _root_.List (CVField n),
          (∀ P ∈ Ps, P = CVField.ofHol L_n ∨ P = CVField.ofBar L_n) →
          CVField.applyList Ps (Poly.toFn g) 0 = 0 := by
        intro Ps hPs
        rw [← hg]
        cases Ps with
        | nil =>
          rw [CVField.applyList_nil]
          have hrange : w.IsRangeWord (p + 1) ((n - 1) - 1) := by
            refine ⟨hlen, fun x hx => ?_⟩
            have := hrng x hx
            exact ⟨this.1, by omega⟩
          have hsum_c : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < n - 1),
              (w.countIdx k : ℝ) / B.c k) < 1 := by
            rw [Finset.sum_filter]
            change w.lowerWeightSum p ⟨n - 1, h.hv⟩ B.c < 1
            rw [W4.lowerWeightSum_congr (fun j hj1 hj2 =>
              W4.c_eq_toRealTuple_of_commutatorMultitypeV h.isStandard.isFinite h.commutator_eq
                hj1 hj2) w]
            exact hwt
          exact (lowerListsVanish B).1 w hrange hord hsum_c
        | cons P Ps' =>
          rcases exists_word_realize_of_mem_L B.L ⟨n - 1, h.hv⟩ L_n (P :: Ps') hPs with
            ⟨wP, hwP_len, hwP_idx, hwP_real⟩
          let W : Word n := wP ++ w
          have hW_ord : W.IsOrdered :=
            word_isOrdered_append_of_const_ge wP w hwP_idx
              (fun x hx => Nat.le_of_lt (hrng x hx).2) hord
          have hW_step : W.IsStepWord p ⟨n - 1, h.hv⟩ := by
            refine ⟨?_, ?_⟩
            · simp only [W, _root_.List.length_append]
              omega
            · intro x hx
              rcases _root_.List.mem_append.mp hx with hxP | hxw
              · have hx_eq := hwP_idx x hxP
                have hpv := B.hpv
                rw [hx_eq]
                exact ⟨hpv, le_rfl⟩
              · have := hrng x hxw
                exact ⟨this.1, Nat.le_of_lt this.2⟩
          have hW_cnt : 1 ≤ W.countIdx ⟨n - 1, h.hv⟩ := by
            have hwP_ne : wP ≠ [] := by
              intro hemp
              rw [hemp] at hwP_len
              simp at hwP_len
            have h1 := one_le_countIdx_of_nonempty_const hwP_ne hwP_idx
            rw [show W = wP ++ w from rfl, countIdx_append]
            omega
          have hW_wt : W.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple < 1 := by
            rw [show W = wP ++ w from rfl, lowerWeightSum_append_of_eq_last p _ wP w hwP_idx]
            exact hwt
          have hW_adm : W.IsAdmissible p ⟨n - 1, h.hv⟩ Λ.toRealTuple :=
            ⟨hW_step, hW_cnt, hW_wt⟩
          have hvan := h.lists_vanish h.hv W L_n hW_ord hW_adm hL_homog' hL_sat'
          have hrealW : Word.realizeWith B.L ⟨n - 1, h.hv⟩ L_n W = (P :: Ps') ++ Ls := by
            change Word.realize (Function.update B.L ⟨n - 1, h.hv⟩ L_n) (wP ++ w) =
              (P :: Ps') ++ Ls
            rw [realize_append, hwP_real,
              realize_update_eq_realize_of_lt B.L ⟨n - 1, h.hv⟩ L_n w
                (fun x hx => (hrng x hx).2)]
          rw [hrealW, evalListD_append_applyList (cplx (B.toBoundaryData.r ⟨0, _⟩))
            (P :: Ps') Ls hLs_len] at hvan
          exact hvan
      have hg_z : Poly.toFn g z = 0 := (lem73 hL.toIsCodimOneField g).mpr hkill z hz
      rw [← hg] at hg_z
      exact hg_z
    have h_Ln_pair : ∀ z ∈ M,
        CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z =
          CVField.d (cplx B.r1) ((CVField.ofHol L_n).bracket (CVField.ofBar L_n)) z ∧
        CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z = 0 := by
      have hcartan := cartan (n := n) (U := Set.univ) isOpen_univ
        (B.r1_def.smooth.of_le (by simp))
        (hL.toIsCodimOneField.contDiff_L.contDiffOn.of_le (by simp))
        (hL.toIsCodimOneField.contDiff_L.contDiffOn.of_le (by simp))
        (fun w _ => hL.satisfiesT.1 w (Set.mem_univ w))
        (fun w _ => hL.satisfiesT.1 w (Set.mem_univ w))
      let Ls₀ : _root_.List (CVField n) := [CVField.ofHol L_n, CVField.ofBar L_n]
      have hLs₀_len : 2 ≤ Ls₀.length := by simp [Ls₀]
      let σ₀ : Fin Ls₀.length → ℝ := fun _ => Λ.recip ⟨n - 1, h.hv⟩
      have hLs₀_mem : ∀ i : Fin Ls₀.length,
          Ls₀.get i ∈ HclassVF Λ.recip (σ₀ i) ∧ (Ls₀.get i).IsPure := by
        intro i
        fin_cases i
        · exact ⟨ofHol_mem_HclassVF hL_homog', CVField.isPure_ofHol L_n⟩
        · exact ⟨ofBar_mem_HclassVF hL_homog', CVField.isPure_ofBar L_n⟩
      have heval₀_mem : evalListD (cplx B.r1) Ls₀ ∈
          HclassFn Λ.recip (1 - ∑ i : Fin Ls₀.length, σ₀ i) :=
        (W4.listWeight Λ h.isStandard.isFinite hr1_mem Ls₀ hLs₀_len σ₀ hLs₀_mem).1
      rcases heval₀_mem with ⟨g₀, _, hg₀⟩
      have hkill₀ : ∀ Ps : _root_.List (CVField n),
          (∀ P ∈ Ps, P = CVField.ofHol L_n ∨ P = CVField.ofBar L_n) →
          CVField.applyList Ps (Poly.toFn g₀) 0 = 0 := by
        intro Ps hPs
        rw [← hg₀]
        rcases exists_word_realize_of_mem_L B.L ⟨n - 1, h.hv⟩ L_n Ps hPs with
          ⟨wP, _, hwP_idx, hwP_real⟩
        let w₀ : Word n := [(⟨n - 1, h.hv⟩, false), (⟨n - 1, h.hv⟩, true)]
        let W₀ : Word n := wP ++ w₀
        have hw₀_idx : ∀ x ∈ w₀, x.1 = ⟨n - 1, h.hv⟩ := by
          intro x hx
          simp only [w₀, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
        have hW₀_idx : ∀ x ∈ W₀, x.1 = ⟨n - 1, h.hv⟩ := by
          intro x hx
          rcases _root_.List.mem_append.mp hx with hxP | hx0
          · exact hwP_idx x hxP
          · exact hw₀_idx x hx0
        have hW₀_ord : W₀.IsOrdered :=
          word_isOrdered_append_of_const_ge wP w₀ hwP_idx
            (fun x hx => by rw [hw₀_idx x hx])
            (by simp [w₀, Word.IsOrdered])
        have hW₀_step : W₀.IsStepWord p ⟨n - 1, h.hv⟩ := by
          refine ⟨?_, ?_⟩
          · simp only [W₀, w₀, _root_.List.length_append, _root_.List.length_cons,
              _root_.List.length_nil]
            omega
          · intro x hx
            rw [hW₀_idx x hx]
            exact ⟨B.hpv, le_rfl⟩
        have hW₀_cnt : 1 ≤ W₀.countIdx ⟨n - 1, h.hv⟩ := by
          have hne : W₀ ≠ [] := by
            intro hemp
            have hlen0 : W₀.length = 0 := by rw [hemp]; rfl
            simp [W₀, w₀] at hlen0
          exact one_le_countIdx_of_nonempty_const hne hW₀_idx
        have hW₀_wt : W₀.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple < 1 := by
          have h0 : W₀.lowerWeightSum p ⟨n - 1, h.hv⟩ Λ.toRealTuple = 0 := by
            unfold Word.lowerWeightSum
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hj
            · have hne : ∀ x ∈ W₀, x.1 ≠ j := by
                intro x hx hxj
                rw [hW₀_idx x hx] at hxj
                rw [hxj] at hj
                exact Nat.lt_irrefl _ hj.2
              rw [countIdx_eq_zero_of_forall_ne W₀ j hne]
              simp
            · rfl
          linarith
        have hW₀_adm : W₀.IsAdmissible p ⟨n - 1, h.hv⟩ Λ.toRealTuple :=
          ⟨hW₀_step, hW₀_cnt, hW₀_wt⟩
        have hvan₀ := h.lists_vanish h.hv W₀ L_n hW₀_ord hW₀_adm hL_homog' hL_sat'
        have hrealW₀ : Word.realizeWith B.L ⟨n - 1, h.hv⟩ L_n W₀ = Ps ++ Ls₀ := by
          change Word.realize (Function.update B.L ⟨n - 1, h.hv⟩ L_n) (wP ++ w₀) = Ps ++ Ls₀
          rw [realize_append, hwP_real]
          congr 1
          simp [w₀, Ls₀, Word.realize, Function.update_self]
        rw [hrealW₀, evalListD_append_applyList (cplx (B.toBoundaryData.r ⟨0, _⟩))
          Ps Ls₀ hLs₀_len] at hvan₀
        exact hvan₀
      intro z hz
      have hc : CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) z =
          CVField.d (cplx B.r1) ((CVField.ofHol L_n).bracket (CVField.ofBar L_n)) z :=
        (hcartan z (Set.mem_univ z)).1.symm
      have hg₀_z : Poly.toFn g₀ z = 0 := (lem73 hL.toIsCodimOneField g₀).mpr hkill₀ z hz
      rw [← hg₀, evalListD_pair] at hg₀_z
      exact ⟨hc, hc.trans hg₀_z⟩
    exact ⟨h_Ln_pair, h_len1, h_sub_unit⟩
  exact ⟨step2.1, step1, step2.2.1, step2.2.2⟩

end Catlin.C84.W3
