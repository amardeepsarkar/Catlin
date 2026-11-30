import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.BoundarySystemFrames
import Catlin.C84.W4b.LeibnizReduction

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem evalListD_congr_on_open {n : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {f₁ f₂ : Cn n → ℂ} (hf : ∀ y ∈ W, f₁ y = f₂ y)
    {Ls₁ Ls₂ : _root_.List (CVField n)}
    (hLs : _root_.List.Forall₂
      (fun Z₁ Z₂ => ∀ y ∈ W, Z₁.hol y = Z₂.hol y ∧ Z₁.bar y = Z₂.bar y) Ls₁ Ls₂) :
    ∀ y ∈ W, evalListD f₁ Ls₁ y = evalListD f₂ Ls₂ y := by
  induction hLs with
  | nil => intro _ _; rfl
  | @cons L₁ L₂ rest₁ rest₂ hL hrest ih =>
    cases hrest with
    | nil => intro _ _; rfl
    | @cons M₁ M₂ tail₁ tail₂ hM htail =>
      cases htail with
      | nil =>
        intro y hy
        simp only [evalListD_pair, CVField.d, dAt_def]
        have hf_ev : f₁ =ᶠ[nhds y] f₂ := by
          filter_upwards [hW.mem_nhds hy] with x hx
          exact hf x hx
        have hL_ev : L₁.hol =ᶠ[nhds y] L₂.hol ∧ L₁.bar =ᶠ[nhds y] L₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).2⟩
        have hM_ev : M₁.hol =ᶠ[nhds y] M₂.hol ∧ M₁.bar =ᶠ[nhds y] M₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hM x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hM x hx).2⟩
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdz : dz k f₁ y = dz k f₂ y := dz_congr_of_eventuallyEq hf_ev k
        have hMc : M₁.hol.coeff k =ᶠ[nhds y] M₂.hol.coeff k := by
          filter_upwards [hM_ev.1] with x hx
          exact congrArg (fun v : Cn n => v k) hx
        have hLc : L₁.hol.coeff k =ᶠ[nhds y] L₂.hol.coeff k := by
          filter_upwards [hL_ev.1] with x hx
          exact congrArg (fun v : Cn n => v k) hx
        have h1 : L₁.apply (M₁.hol.coeff k) y = L₂.apply (M₂.hol.coeff k) y :=
          (cvfield_apply_eventuallyEq hL_ev hMc).eq_of_nhds
        have h2 : M₁.apply (L₁.hol.coeff k) y = M₂.apply (L₂.hol.coeff k) y :=
          (cvfield_apply_eventuallyEq hM_ev hLc).eq_of_nhds
        simp only [CVField.bracket, VField.ofCoeff_apply, hdz, h1, h2]
      | @cons N₁ N₂ tail₁' tail₂' _ _ =>
        have hlen₁ : 2 ≤ (M₁ :: N₁ :: tail₁').length := by simp
        have hlen₂ : 2 ≤ (M₂ :: N₂ :: tail₂').length := by simp
        intro y hy
        rw [evalListD_cons_of_two_le f₁ L₁ hlen₁, evalListD_cons_of_two_le f₂ L₂ hlen₂]
        have hL_ev : L₁.hol =ᶠ[nhds y] L₂.hol ∧ L₁.bar =ᶠ[nhds y] L₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).2⟩
        have hrest_ev : evalListD f₁ (M₁ :: N₁ :: tail₁') =ᶠ[nhds y]
            evalListD f₂ (M₂ :: N₂ :: tail₂') := by
          filter_upwards [hW.mem_nhds hy] with x hx
          exact ih x hx
        exact (cvfield_apply_eventuallyEq hL_ev hrest_ev).eq_of_nhds

private theorem realizeWith_congr_on_open {n : ℕ} {W : Set (Cn n)}
    (L : Fin n → VField n) (k : Fin n) {X₁ X₂ : VField n}
    (hX : ∀ y ∈ W, X₁ y = X₂ y) (w : Word n) :
    _root_.List.Forall₂
      (fun Z₁ Z₂ => ∀ y ∈ W, Z₁.hol y = Z₂.hol y ∧ Z₁.bar y = Z₂.bar y)
      (Word.realizeWith L k X₁ w) (Word.realizeWith L k X₂ w) := by
  induction w with
  | nil => simp [Word.realizeWith]
  | cons xb rest ih =>
    refine _root_.List.Forall₂.cons ?_ ih
    intro y hy
    by_cases hxk : xb.1 = k
    · cases hxb : xb.2 <;>
        simp [hxk, hxb, CVField.ofHol, CVField.ofBar, hX y hy]
    · cases hxb : xb.2 <;>
        simp [hxk, hxb, CVField.ofHol, CVField.ofBar]

private theorem word_split_of_isOrdered {n : ℕ} {vIdx : Fin n} {w : Word n}
    (hord : w.IsOrdered) (hle : ∀ x ∈ w, x.1 ≤ vIdx) :
    w = w.filter (fun x => decide (x.1 = vIdx)) ++ w.filter (fun x => decide (x.1 ≠ vIdx)) := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
    have htail_ord : Word.IsOrdered tail := hord.2
    have htail_le : ∀ x ∈ tail, x.1 ≤ vIdx := fun x hx => hle x (_root_.List.mem_cons_of_mem a hx)
    have ha_le : a.1 ≤ vIdx := hle a _root_.List.mem_cons_self
    by_cases ha : a.1 = vIdx
    · have ih' := ih htail_ord htail_le
      simp only [_root_.List.filter_cons, ha, decide_true, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, _root_.List.cons_append]
      exact congrArg (a :: ·) ih'
    · have ha_lt : a.1 < vIdx := lt_of_le_of_ne ha_le ha
      have hnone : ∀ x ∈ tail, x.1 ≠ vIdx := fun x hx heq => by
        have hx_le : x.1 ≤ a.1 := hord.1 x.1 (_root_.List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact absurd (heq ▸ hx_le) (not_le_of_gt ha_lt)
      have hfilt1 : (a :: tail).filter (fun x => decide (x.1 = vIdx)) = [] := by
        rw [_root_.List.filter_eq_nil_iff]
        intro x hx
        rcases _root_.List.mem_cons.mp hx with rfl | hxt
        · simp [ha]
        · simp [hnone x hxt]
      have hfilt2 : (a :: tail).filter (fun x => decide (x.1 ≠ vIdx)) = a :: tail := by
        rw [_root_.List.filter_eq_self]
        intro x hx
        rcases _root_.List.mem_cons.mp hx with rfl | hxt
        · simp [ha]
        · simp [hnone x hxt]
      rw [hfilt1, hfilt2, _root_.List.nil_append]

private theorem countIdx_append {n : ℕ} (w₁ w₂ : Word n) (k : Fin n) :
    (w₁ ++ w₂).countIdx k = w₁.countIdx k + w₂.countIdx k := by
  simp [Word.countIdx, _root_.List.filter_append]

private theorem countIdx_eq_zero_of_forall_ne {n : ℕ} {w : Word n} {k : Fin n}
    (hne : ∀ x ∈ w, x.1 ≠ k) : w.countIdx k = 0 := by
  unfold Word.countIdx
  rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
  intro x hx
  simp [hne x hx]

private theorem countIdx_eq_length_of_forall_eq {n : ℕ} {w : Word n} {k : Fin n}
    (heq : ∀ x ∈ w, x.1 = k) : w.countIdx k = w.length := by
  unfold Word.countIdx
  rw [_root_.List.filter_eq_self.mpr]
  intro x hx
  simp [heq x hx]

private theorem length_finRange_filter_mem {a : ℕ} (S : Finset (Fin a)) :
    ((_root_.List.finRange a).filter (fun i => decide (i ∈ S))).length = S.card := by
  have hnd : ((_root_.List.finRange a).filter (fun i => decide (i ∈ S))).Nodup :=
    (_root_.List.nodup_finRange a).filter _
  have hset : ((_root_.List.finRange a).filter (fun i => decide (i ∈ S))).toFinset = S := by
    ext i
    simp
  rw [← _root_.List.toFinset_card_of_nodup hnd, hset]

private theorem pairwise_ge_const {n : ℕ} {α : Type*} (l : _root_.List α) (vIdx : Fin n) :
    (l.map (fun _ => vIdx)).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [_root_.List.map_cons, _root_.List.pairwise_cons, _root_.List.mem_map]
    refine ⟨?_, ih⟩
    rintro _ ⟨_, _, rfl⟩
    exact le_rfl

private theorem realizeWith_append {n : ℕ} (L : Fin n → VField n) (k : Fin n) (X₀ : VField n)
    (w₁ w₂ : Word n) :
    Word.realizeWith L k X₀ (w₁ ++ w₂) =
      Word.realizeWith L k X₀ w₁ ++ Word.realizeWith L k X₀ w₂ := by
  simp [Word.realizeWith, Word.realize]

private theorem realizeWith_of_forall_eq {n : ℕ} (L : Fin n → VField n) (k : Fin n)
    (X₀ : VField n) (w_top : Word n) (htop : ∀ x ∈ w_top, x.1 = k) :
    Word.realizeWith L k X₀ w_top =
      _root_.List.ofFn fun i : Fin w_top.length =>
        if (w_top.get i).2 then CVField.ofBar X₀ else CVField.ofHol X₀ := by
  apply _root_.List.ext_getElem
  · simp [Word.realizeWith, Word.realize]
  · intro i hi₁ hi₂
    have hi_len : i < w_top.length := by simpa [Word.realizeWith, Word.realize] using hi₁
    simp only [Word.realizeWith, Word.realize, _root_.List.getElem_map, _root_.List.getElem_ofFn,
      _root_.List.get_eq_getElem]
    have hmem : w_top[i]'hi_len ∈ w_top := _root_.List.getElem_mem hi_len
    rw [htop (w_top[i]'hi_len) hmem, Function.update_self]

private theorem realizeWith_of_forall_ne {n : ℕ} (L : Fin n → VField n) (k : Fin n)
    (X₀ : VField n) (w_bot : Word n) (hbot : ∀ x ∈ w_bot, x.1 ≠ k) :
    Word.realizeWith L k X₀ w_bot =
      _root_.List.ofFn fun j : Fin w_bot.length =>
        if (w_bot.get j).2 then CVField.ofBar (L (w_bot.get j).1)
        else CVField.ofHol (L (w_bot.get j).1) := by
  apply _root_.List.ext_getElem
  · simp [Word.realizeWith, Word.realize]
  · intro i hi₁ hi₂
    have hi_len : i < w_bot.length := by simpa [Word.realizeWith, Word.realize] using hi₁
    simp only [Word.realizeWith, Word.realize, _root_.List.getElem_map, _root_.List.getElem_ofFn,
      _root_.List.get_eq_getElem]
    have hmem : w_bot[i]'hi_len ∈ w_bot := _root_.List.getElem_mem hi_len
    rw [Function.update_of_ne (hbot (w_bot[i]'hi_len) hmem)]

/-- [c84:aux:W4-codim-one-criterion] Codimension-one criterion for `c*_{v+1}(ℬ_v; z₀) ≥ λ`
(`n = v + 1`) using a single smooth `(1,0)` field `M` near `z₀` satisfying `𝒯_{v+1}(ℬ_v)` with
`M(z₀) ≠ 0`. -/
theorem codimOneCriterion {n p v : ℕ} (hcodim : n = v + 1)
    {U : Set (Cn n)} {z₀ : Cn n} (B : BoundarySystem n U z₀ p v)
    (lam : Fin v → ℝ)
    (hC : commutatorMultitypeV B = WeightTuple.mk fun i : Fin v => (lam i : WithTop ℝ))
    {V : Set (Cn n)} (hV : IsOpen V) (hz₀V : z₀ ∈ V)
    {M : VField n} (hM_sm : ContDiffOn ℝ ∞ M V)
    (hM_T : B.toBoundaryData.SatisfiesTOn p v B.hn V M)
    (hM_ne : M z₀ ≠ 0)
    (μ : WithTop ℝ) (hμ : ((0 : ℝ) : WithTop ℝ) < μ)
    (hvanish : ∀ w : Word n,
      w.IsStepWord p ⟨v, by omega⟩ →
      w.IsOrdered →
      1 ≤ w.countIdx ⟨v, by omega⟩ →
      (∑ i : Fin v,
          if p + 1 ≤ i.val then
            (w.countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
          else 0) +
        (w.countIdx ⟨v, by omega⟩ : ℝ) * wtRecip μ < 1 →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, by omega⟩ M w) z₀ = 0) :
    μ ≤ B.toBoundaryData.cStar U p v z₀ := by
  have hv_lt : v < n := by omega
  let vIdx : Fin n := ⟨v, hv_lt⟩
  have hlam_eq : ∀ i : Fin v, p + 1 ≤ i.val →
      lam i = B.c ⟨i.val, by have := i.isLt; omega⟩ := by
    intro i hi
    have hget := congrArg (fun T => WeightTuple.get T i) hC
    rw [commutatorMultitypeV_get,
      commutatorEntry_of_between B ⟨i.val, by have := i.isLt; omega⟩ hi i.isLt,
      WeightTuple.get_mk] at hget
    exact (WithTop.coe_eq_coe.mp hget).symm
  have hlow_eq : ∀ w : Word n,
      w.lowerWeightSum p vIdx B.c =
        ∑ i : Fin v,
          if p + 1 ≤ i.val then
            (w.countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
          else 0 := by
    intro w
    unfold Word.lowerWeightSum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ vIdx)]
    have hv_zero : (if p + 1 ≤ vIdx.val ∧ vIdx.val < v then
        (w.countIdx vIdx : ℝ) / B.c vIdx else 0) = 0 := by
      simp [vIdx]
    rw [hv_zero, zero_add]
    symm
    refine Finset.sum_bij (fun (i : Fin v) _ => (⟨i.val, by have := i.isLt; omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval : i.val = v := congrArg (Fin.val : Fin n → ℕ) heq
      exact absurd hval (ne_of_lt i.isLt)
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro j hj
      have hj_ne : j ≠ vIdx := (Finset.mem_erase.mp hj).1
      have hj_val_ne : j.val ≠ v := fun hval => hj_ne (Fin.ext hval)
      have hj_lt : j.val < v := by have := j.isLt; omega
      exact ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      by_cases hi : p + 1 ≤ i.val
      · rw [ite_eq_left hi, ite_eq_left ⟨hi, i.isLt⟩, hlam_eq i hi]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]
  -- Step 1: Near z₀, dim T_{v+1,z} = 1 and M spans it; any germ Y ∈ 𝒯_{v+1}(ℬ_v)_{z₀} equals fM near z₀.
  have step1 : ∀ Y : GermConvention n U z₀,
      B.toBoundaryData.IsSectionT U p v B.hn z₀ Y →
      ∃ (W : Set (Cn n)) (f : Cn n → ℂ),
        IsOpen W ∧ z₀ ∈ W ∧ W ⊆ V ∧ W ⊆ U ∧
        ContDiffOn ℝ ∞ f W ∧ ∀ w ∈ W, Y.field w = f w • M w := by
    rcases B.frames with ⟨U₁, hU₁_open, hz₀U₁, hU₁_sub, _, hdim, hrep, _⟩
    have hdim1 : Module.finrank ℂ (B.toBoundaryData.pointwiseT p v z₀) = 1 := by
      have h := (hdim v B.hpv le_rfl z₀ hz₀U₁).2
      omega
    rcases hrep v B.hpv le_rfl hv_lt with ⟨X, _, _, hX_germ, _⟩
    let i₀ : Fin (n - v) := ⟨0, by omega⟩
    let X₀ : VField n := X i₀
    have hfin1 : ∀ i : Fin (n - v), i = i₀ := fun i => Fin.ext (by omega)
    let Mg : GermConvention n U z₀ := {
      nhd := V ∩ U₁
      field := M
      isOpen_nhd := hV.inter hU₁_open
      mem_nhd := ⟨hz₀V, hz₀U₁⟩
      nhd_subset := Set.inter_subset_right.trans hU₁_sub
      smooth_field := hM_sm.mono Set.inter_subset_left
    }
    have hMg_sec : B.toBoundaryData.IsSectionT U p v B.hn z₀ Mg :=
      hM_T.mono Set.inter_subset_left
    rcases hX_germ z₀ hz₀U₁ Mg hMg_sec with ⟨W_M, g_M, hW_M, hz₀W_M, hg_M, hM_eq⟩
    let α : Cn n → ℂ := g_M i₀
    have hM_eq' : ∀ w ∈ W_M, M w = α w • X₀ w := by
      intro w hw
      have h := hM_eq w hw
      rw [Finset.sum_eq_single i₀ (fun i _ hi => absurd (hfin1 i) hi)
        (fun h => absurd (Finset.mem_univ i₀) h)] at h
      exact h
    have hα_z₀ : α z₀ ≠ 0 := by
      intro h0
      have hMz := hM_eq' z₀ hz₀W_M
      rw [h0, zero_smul] at hMz
      exact hM_ne hMz
    let W_α : Set (Cn n) := W_M ∩ α ⁻¹' ({(0 : ℂ)}ᶜ)
    have hW_α : IsOpen W_α :=
      (hg_M i₀).continuousOn.isOpen_inter_preimage hW_M isOpen_compl_singleton
    have hz₀W_α : z₀ ∈ W_α := ⟨hz₀W_M, hα_z₀⟩
    have hα_ne : ∀ w ∈ W_α, α w ≠ 0 := fun _ hw => hw.2
    have hα_inv_sm : ContDiffOn ℝ ∞ (fun w => (α w)⁻¹) W_α :=
      ((hg_M i₀).mono Set.inter_subset_left).inv hα_ne
    intro Y hY
    rcases hX_germ z₀ hz₀U₁ Y hY with ⟨W_Y, g_Y, hW_Y, hz₀W_Y, hg_Y, hY_eq⟩
    let W : Set (Cn n) := V ∩ U₁ ∩ W_α ∩ W_Y
    let f : Cn n → ℂ := fun w => g_Y i₀ w * (α w)⁻¹
    refine ⟨W, f, ((hV.inter hU₁_open).inter hW_α).inter hW_Y,
      ⟨⟨⟨hz₀V, hz₀U₁⟩, hz₀W_α⟩, hz₀W_Y⟩,
      fun _ hw => hw.1.1.1, fun _ hw => hU₁_sub hw.1.1.2, ?_, ?_⟩
    · exact ((hg_Y i₀).mono (fun _ hw => hw.2)).mul (hα_inv_sm.mono (fun _ hw => hw.1.2))
    · intro w hw
      have hY_w := hY_eq w hw.2
      rw [Finset.sum_eq_single i₀ (fun i _ hi => absurd (hfin1 i) hi)
        (fun h => absurd (Finset.mem_univ i₀) h)] at hY_w
      have hM_w := hM_eq' w hw.1.2.1
      have hα_w := hα_ne w hw.1.2
      calc Y.field w = g_Y i₀ w • X₀ w := hY_w
        _ = g_Y i₀ w • ((1 : ℂ) • X₀ w) := by rw [one_smul]
        _ = g_Y i₀ w • (((α w)⁻¹ * α w) • X₀ w) := by rw [inv_mul_cancel₀ hα_w]
        _ = g_Y i₀ w • ((α w)⁻¹ • (α w • X₀ w)) := by rw [mul_smul]
        _ = (g_Y i₀ w * (α w)⁻¹) • M w := by rw [← hM_w, smul_smul]
  -- Step 2: If w is ordered, (v+1)-admissible, and c(w) < μ, then the μ-weight sum of w is < 1.
  have step2 : ∀ w : Word n,
      w.IsOrdered →
      w.IsAdmissible p vIdx B.c →
      ((w.cVal p vIdx B.c : ℝ) : WithTop ℝ) < μ →
      (∑ i : Fin v,
          if p + 1 ≤ i.val then
            (w.countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
          else 0) +
        (w.countIdx vIdx : ℝ) * wtRecip μ < 1 := by
    intro w _ hadm hc_lt
    rw [← hlow_eq w]
    have hsum1 := Word.lowerWeightSum_add_div_cVal_eq_one hadm
    have hc_pos : 0 < w.cVal p vIdx B.c := Word.cVal_pos hadm
    have hcnt_pos : (0 : ℝ) < (w.countIdx vIdx : ℝ) := by
      have : (1 : ℝ) ≤ (w.countIdx vIdx : ℝ) := by exact_mod_cast hadm.2.1
      linarith
    have hlt_term : (w.countIdx vIdx : ℝ) * wtRecip μ <
        (w.countIdx vIdx : ℝ) / w.cVal p vIdx B.c := by
      cases hμ_eq : μ with
      | top =>
        rw [wtRecip_top, mul_zero]
        exact div_pos hcnt_pos hc_pos
      | coe r =>
        rw [hμ_eq] at hμ hc_lt
        have hr_pos : 0 < r := WithTop.coe_lt_coe.mp hμ
        have hcr : w.cVal p vIdx B.c < r := WithTop.coe_lt_coe.mp hc_lt
        rw [wtRecip_coe, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hr_pos hc_pos).mpr hcr) hcnt_pos
    linarith
  -- Step 3: Leibniz reduction expresses ℒ(w; ..., fM) ∂r₁ at z₀ as ∑ c_S ℒ(w_S; ..., M) ∂r₁
  -- with each w_S an ordered (v+1)-word of length ≥ 2, 1 ≤ l_{v+1}(w_S) ≤ l_{v+1}(w), and same lower counts.
  have step3 : ∀ (w : Word n) (W : Set (Cn n)) (f : Cn n → ℂ),
      IsOpen W → z₀ ∈ W → W ⊆ V → W ⊆ U → ContDiffOn ℝ ∞ f W →
      w.IsOrdered →
      w.IsAdmissible p vIdx B.c →
      ∃ (ℱ : Finset (Finset (Fin (w.countIdx vIdx))))
        (c : Finset (Fin (w.countIdx vIdx)) → Cn n → ℂ)
        (wS : Finset (Fin (w.countIdx vIdx)) → Word n),
        (∀ S ∈ ℱ,
          (wS S).IsStepWord p vIdx ∧
          (wS S).IsOrdered ∧
          1 ≤ (wS S).countIdx vIdx ∧
          (wS S).countIdx vIdx ≤ w.countIdx vIdx ∧
          (∀ i : Fin v, p + 1 ≤ i.val →
            (wS S).countIdx ⟨i.val, by have := i.isLt; omega⟩ =
              w.countIdx ⟨i.val, by have := i.isLt; omega⟩)) ∧
        evalListD (cplx B.r1) (Word.realizeWith B.L vIdx (fun z => f z • M z) w) z₀ =
          ∑ S ∈ ℱ, c S z₀ * evalListD (cplx B.r1) (Word.realizeWith B.L vIdx M (wS S)) z₀ := by
    intro w W f hW hz₀W hWV hWU hf hord hadm
    let w_top : Word n := w.filter (fun x => decide (x.1 = vIdx))
    let w_bot : Word n := w.filter (fun x => decide (x.1 ≠ vIdx))
    have ha_eq : w_top.length = w.countIdx vIdx := rfl
    have hw_le : ∀ x ∈ w, x.1 ≤ vIdx := fun x hx =>
      Fin.le_iff_val_le_val.mpr (hadm.1.2 x hx).2
    have hw_split : w = w_top ++ w_bot := word_split_of_isOrdered hord hw_le
    have ha : 1 ≤ w.countIdx vIdx := hadm.2.1
    have hab : 2 ≤ w.countIdx vIdx + w_bot.length := by
      have hlen : 2 ≤ w.length := hadm.1.1
      rw [hw_split, _root_.List.length_append, ha_eq] at hlen
      exact hlen
    have htop_mem : ∀ x ∈ w_top, x.1 = vIdx := fun x hx =>
      of_decide_eq_true (_root_.List.mem_filter.mp hx).2
    have hbot_mem : ∀ x ∈ w_bot, x.1 ≠ vIdx := fun x hx =>
      of_decide_eq_true (_root_.List.mem_filter.mp hx).2
    have hbot_sub : ∀ x ∈ w_bot, x ∈ w := fun x hx =>
      (_root_.List.mem_filter.mp hx).1
    let pBar : Fin (w.countIdx vIdx) → Bool := fun i => (w_top.get (i.cast ha_eq.symm)).2
    let Q : Fin w_bot.length → CVField n := fun j =>
      let x := w_bot.get j
      if x.2 then CVField.ofBar (B.L x.1) else CVField.ofHol (B.L x.1)
    have hQ : ∀ j : Fin w_bot.length,
        ∃ N : VField n, ContDiffOn ℝ ∞ N W ∧
          (∀ z ∈ W, N.apply (cplx B.r1) z = 0) ∧
          (Q j = CVField.ofHol N ∨ Q j = CVField.ofBar N) := by
      intro j
      let x := w_bot.get j
      have hxw : x ∈ w := hbot_sub x (_root_.List.get_mem _ _)
      have hxr := hadm.1.2 x hxw
      have hxne : x.1 ≠ vIdx := hbot_mem x (_root_.List.get_mem _ _)
      have hxk_lo : p + 1 ≤ x.1.val := hxr.1
      have hxk_hi : x.1.val < v := by
        have : x.1.val ≠ v := fun heq => hxne (Fin.ext heq)
        have : x.1.val ≤ v := hxr.2
        omega
      refine ⟨B.L x.1, (B.Lj_smooth x.1 (by omega) hxk_hi).mono hWU,
        fun z hz => (B.bs2_a x.1 hxk_lo hxk_hi).1 z (hWU hz), ?_⟩
      dsimp only [Q, x]
      cases (w_bot.get j).2 <;> simp
    have hMρ : ∀ z ∈ W, M.apply (cplx B.r1) z = 0 :=
      fun z hz => hM_T.1 z (hWV hz)
    obtain ⟨ℱ, c, hℱ, hleibniz⟩ :=
      leibnizReduction ha hab hW (B.r1_def.smooth.mono hWU) (hM_sm.mono hWV) hMρ hf Q hQ pBar
    let wS : Finset (Fin (w.countIdx vIdx)) → Word n := fun S =>
      ((_root_.List.finRange (w.countIdx vIdx)).filter (fun i => decide (i ∈ S))).map
        (fun i => (vIdx, pBar i)) ++ w_bot
    refine ⟨ℱ, c, wS, ?_, ?_⟩
    · intro S hS
      rcases hℱ S hS with ⟨hS1, hS2, _⟩
      let wStop : Word n :=
        ((_root_.List.finRange (w.countIdx vIdx)).filter (fun i => decide (i ∈ S))).map
          (fun i => (vIdx, pBar i))
      have hwStop_len : wStop.length = S.card := by
        rw [_root_.List.length_map, length_finRange_filter_mem]
      have hwStop_mem : ∀ x ∈ wStop, x.1 = vIdx := by
        rintro x hx
        rcases _root_.List.mem_map.mp hx with ⟨i, _, rfl⟩
        rfl
      have hwS_step : (wS S).IsStepWord p vIdx := by
        refine ⟨?_, ?_⟩
        · change 2 ≤ (wStop ++ w_bot).length
          rw [_root_.List.length_append, hwStop_len]
          exact hS2
        · intro x hx
          rcases _root_.List.mem_append.mp hx with hxtop | hxbot
          · rw [hwStop_mem x hxtop]
            exact ⟨B.hpv, le_rfl⟩
          · exact hadm.1.2 x (hbot_sub x hxbot)
      have hwS_ord : (wS S).IsOrdered := by
        change ((wStop ++ w_bot).map Prod.fst).Pairwise (· ≥ ·)
        rw [_root_.List.map_append, _root_.List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · have hmap : wStop.map Prod.fst =
              ((_root_.List.finRange (w.countIdx vIdx)).filter
                (fun i => decide (i ∈ S))).map (fun _ => vIdx) := by
            dsimp only [wStop]
            rw [_root_.List.map_map]
            rfl
          rw [hmap]
          exact pairwise_ge_const _ vIdx
        · have hsub : _root_.List.Sublist (w_bot.map Prod.fst) (w.map Prod.fst) :=
            (_root_.List.filter_sublist).map Prod.fst
          exact hord.sublist hsub
        · intro a' ha' b' hb'
          rcases _root_.List.mem_map.mp ha' with ⟨x, hx, rfl⟩
          rcases _root_.List.mem_map.mp hb' with ⟨y, hy, rfl⟩
          rw [hwStop_mem x hx]
          exact hw_le y (hbot_sub y hy)
      have hwStop_cnt : wStop.countIdx vIdx = S.card := by
        rw [countIdx_eq_length_of_forall_eq hwStop_mem, hwStop_len]
      have hwbot_cnt : w_bot.countIdx vIdx = 0 :=
        countIdx_eq_zero_of_forall_ne hbot_mem
      have hwS_cnt : (wS S).countIdx vIdx = S.card := by
        change (wStop ++ w_bot).countIdx vIdx = S.card
        rw [countIdx_append, hwStop_cnt, hwbot_cnt, add_zero]
      have hwS_cnt_le : (wS S).countIdx vIdx ≤ w.countIdx vIdx := by
        rw [hwS_cnt]
        simpa using Finset.card_le_univ S
      refine ⟨hwS_step, hwS_ord, hwS_cnt ▸ hS1, hwS_cnt_le, ?_⟩
      intro i _
      let iIdx : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      have hi_ne : iIdx ≠ vIdx := fun heq => by
        have hval : i.val = v := congrArg (Fin.val : Fin n → ℕ) heq
        exact absurd hval (ne_of_lt i.isLt)
      have hwStop_i : wStop.countIdx iIdx = 0 :=
        countIdx_eq_zero_of_forall_ne fun x hx => (hwStop_mem x hx).symm ▸ hi_ne.symm
      have hwtop_i : w_top.countIdx iIdx = 0 :=
        countIdx_eq_zero_of_forall_ne fun x hx => (htop_mem x hx).symm ▸ hi_ne.symm
      change (wStop ++ w_bot).countIdx iIdx = w.countIdx iIdx
      rw [countIdx_append, hwStop_i, zero_add]
      conv_rhs => rw [hw_split, countIdx_append, hwtop_i, zero_add]
    · let L : VField n := fun z => f z • M z
      let P : Fin (w.countIdx vIdx) → CVField n := fun i =>
        if pBar i then CVField.ofBar L else CVField.ofHol L
      let E : Fin (w.countIdx vIdx) → CVField n := fun i =>
        if pBar i then CVField.ofBar M else CVField.ofHol M
      have hLHS : Word.realizeWith B.L vIdx L w = _root_.List.ofFn P ++ _root_.List.ofFn Q := by
        conv_lhs => rw [hw_split, realizeWith_append]
        congr 1
        · rw [realizeWith_of_forall_eq B.L vIdx L w_top htop_mem]
          apply _root_.List.ext_getElem
          · simp [ha_eq]
          · intro i hi₁ hi₂
            simp only [_root_.List.getElem_ofFn, P, pBar]
            rfl
        · exact realizeWith_of_forall_ne B.L vIdx L w_bot hbot_mem
      have hRHS : ∀ S,
          Word.realizeWith B.L vIdx M (wS S) =
            ((_root_.List.finRange (w.countIdx vIdx)).filter (fun i => decide (i ∈ S))).map E ++
              _root_.List.ofFn Q := by
        intro S
        dsimp only [wS]
        rw [realizeWith_append]
        congr 1
        · simp only [Word.realizeWith, Word.realize, _root_.List.map_map]
          refine _root_.List.map_congr_left fun i _ => ?_
          simp [E, Function.update_self]
        · exact realizeWith_of_forall_ne B.L vIdx M w_bot hbot_mem
      change evalListD (cplx (B.r ⟨0, B.hn⟩)) (Word.realizeWith B.L vIdx L w) z₀ = _
      rw [hLHS]
      have hleibniz0 := hleibniz z₀ hz₀W
      change evalListD (cplx (B.r ⟨0, B.hn⟩)) (_root_.List.ofFn P ++ _root_.List.ofFn Q) z₀ =
        ∑ S ∈ ℱ, c S z₀ * evalListD (cplx (B.r ⟨0, B.hn⟩))
          (((_root_.List.finRange (w.countIdx vIdx)).filter (fun i => decide (i ∈ S))).map E ++
            _root_.List.ofFn Q) z₀ at hleibniz0
      rw [hleibniz0]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hRHS S]
      rfl
  -- Step 4: Every nonvanishing ordered (v+1)-admissible witness satisfies μ ≤ c(w), hence μ ≤ c*_{v+1}.
  have step4 : μ ≤ B.toBoundaryData.cStar U p v z₀ := by
    by_contra hnot
    have hlt : B.toBoundaryData.cStar U p v z₀ < μ := lt_of_not_ge hnot
    have hcond : 0 < n ∧ v < n := ⟨B.hn, hv_lt⟩
    have hwitness : ∃ (w : Word n) (g : GermConvention n U z₀),
        w.IsOrdered ∧
        w.IsAdmissible p vIdx B.c ∧
        B.toBoundaryData.IsSectionT U p v B.hn z₀ g ∧
        evalListD (cplx B.r1) (Word.realizeWith B.L vIdx g.field w) z₀ ≠ 0 ∧
        ((w.cVal p vIdx B.c : ℝ) : WithTop ℝ) < μ := by
      cases hμ_eq : μ with
      | top =>
        rw [hμ_eq] at hlt
        have hlt_enn : B.toBoundaryData.cStarENNReal U p v z₀ < ⊤ := by
          rw [BoundaryData.cStar] at hlt
          by_contra hge
          have htop : B.toBoundaryData.cStarENNReal U p v z₀ = ⊤ := top_le_iff.mp (le_of_not_gt hge)
          rw [htop, ennrealToWithTopReal_top] at hlt
          exact (lt_irrefl ⊤) hlt
        rw [BoundaryData.cStarENNReal] at hlt_enn
        simp only [hcond, and_self, ↓reduceDIte] at hlt_enn
        have hne_sInf : {t : ENNReal | ∃ (w : Word n) (g : GermConvention n U z₀),
            w.IsOrdered ∧ w.IsAdmissible p vIdx B.c ∧
            B.toBoundaryData.IsSectionT U p v B.hn z₀ g ∧
            evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
              (Word.realizeWith B.L vIdx g.field w) z₀ ≠ 0 ∧
            t = ENNReal.ofReal (w.cVal p vIdx B.c)}.Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hemp
          rw [hemp, sInf_empty] at hlt_enn
          exact (lt_irrefl ⊤) hlt_enn
        rcases hne_sInf with ⟨_, w, g, hord, hadm, hsec, hne, rfl⟩
        exact ⟨w, g, hord, hadm, hsec, hne, WithTop.coe_lt_top _⟩
      | coe r =>
        rw [hμ_eq] at hμ hlt
        have hr_pos : 0 < r := WithTop.coe_lt_coe.mp hμ
        have hlt_enn : B.toBoundaryData.cStarENNReal U p v z₀ < ENNReal.ofReal r := by
          rw [BoundaryData.cStar, ← ennrealToWithTopReal_ofReal (le_of_lt hr_pos),
            ennrealToWithTopReal_lt_iff] at hlt
          exact hlt
        rw [BoundaryData.cStarENNReal] at hlt_enn
        simp only [hcond, and_self, ↓reduceDIte] at hlt_enn
        have hex : ∃ t ∈ {t : ENNReal | ∃ (w : Word n) (g : GermConvention n U z₀),
            w.IsOrdered ∧ w.IsAdmissible p vIdx B.c ∧
            B.toBoundaryData.IsSectionT U p v B.hn z₀ g ∧
            evalListD (cplx (B.toBoundaryData.r ⟨0, B.hn⟩))
              (Word.realizeWith B.L vIdx g.field w) z₀ ≠ 0 ∧
            t = ENNReal.ofReal (w.cVal p vIdx B.c)}, t < ENNReal.ofReal r := by
          by_contra hno
          exact (not_le_of_gt hlt_enn) (le_sInf fun t ht => not_lt.mp fun htlt => hno ⟨t, ht, htlt⟩)
        rcases hex with ⟨_, ⟨w, g, hord, hadm, hsec, hne, rfl⟩, ht_lt⟩
        have hc_lt : w.cVal p vIdx B.c < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp ht_lt
        exact ⟨w, g, hord, hadm, hsec, hne, WithTop.coe_lt_coe.mpr hc_lt⟩
    rcases hwitness with ⟨w, g, hord, hadm, hsec, hne, hc_lt⟩
    rcases step1 g hsec with ⟨W, f, hW, hz₀W, hWV, hWU, hf, hgf⟩
    have hwt_lt := step2 w hord hadm hc_lt
    rcases step3 w W f hW hz₀W hWV hWU hf hord hadm with ⟨ℱ, c, wS, hwS_props, hleibniz⟩
    have hrecip_nonneg : 0 ≤ wtRecip μ := by
      cases hμ_eq : μ with
      | top => simp
      | coe r =>
        rw [hμ_eq] at hμ
        have hr_pos : 0 < r := WithTop.coe_lt_coe.mp hμ
        rw [wtRecip_coe]
        exact inv_nonneg.mpr (le_of_lt hr_pos)
    have hsum_zero :
        evalListD (cplx B.r1) (Word.realizeWith B.L vIdx (fun z => f z • M z) w) z₀ = 0 := by
      rw [hleibniz]
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases hwS_props S hS with ⟨hwS_step, hwS_ord, hwS_cnt1, hwS_cnt_le, hwS_low⟩
      have hwS_wt :
          (∑ i : Fin v,
              if p + 1 ≤ i.val then
                ((wS S).countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
              else 0) +
            ((wS S).countIdx vIdx : ℝ) * wtRecip μ < 1 := by
        have hlow_sum_eq :
            (∑ i : Fin v,
                if p + 1 ≤ i.val then
                  ((wS S).countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
                else 0) =
              ∑ i : Fin v,
                if p + 1 ≤ i.val then
                  (w.countIdx ⟨i.val, by have := i.isLt; omega⟩ : ℝ) / lam i
                else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · rw [hwS_low i hi]
          · rfl
        have hcnt_le_r : ((wS S).countIdx vIdx : ℝ) ≤ (w.countIdx vIdx : ℝ) := by
          exact_mod_cast hwS_cnt_le
        have hmul_le : ((wS S).countIdx vIdx : ℝ) * wtRecip μ ≤
            (w.countIdx vIdx : ℝ) * wtRecip μ :=
          mul_le_mul_of_nonneg_right hcnt_le_r hrecip_nonneg
        linarith
      rw [hvanish (wS S) hwS_step hwS_ord hwS_cnt1 hwS_wt, mul_zero]
    have hcongr :
        evalListD (cplx B.r1) (Word.realizeWith B.L vIdx g.field w) z₀ =
          evalListD (cplx B.r1) (Word.realizeWith B.L vIdx (fun z => f z • M z) w) z₀ :=
      evalListD_congr_on_open hW (fun _ _ => rfl)
        (realizeWith_congr_on_open B.L vIdx hgf w) z₀ hz₀W
    exact hne (hcongr.trans hsum_zero)
  exact step4

end Catlin.C84.W4
