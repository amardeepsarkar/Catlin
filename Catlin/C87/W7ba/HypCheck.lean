import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.Interface1984
import Catlin.C87.W7ba.CommutatorForm
import Catlin.C87.W7ba.ListWeight
import Catlin.C87.W7ba.Naturality
import Catlin.C87.W7ba.LimitField
import Catlin.C87.W7ba.Normalization
import Catlin.C87.W7ba.TruncatedStructure
import Catlin.C84.W4a.Thm63
import Catlin.C84.W1c.Prop44
import Catlin.C84.W2a.Lem52
import Catlin.C84.W4a.Interface1987
import Catlin.Cited.WirtingerChainRule
import Catlin.Cited.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

private theorem vclass_ofHol {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ C84.Vclass10 μ w) : CVField.ofHol L ∈ C84.Vclass μ w := by
  intro k
  refine ⟨hL k, ?_⟩
  have h0 : (CVField.ofHol L).coeffBar k = 0 := by
    funext z
    simp [CVField.coeffBar]
  rw [h0]
  exact C84.zero_mem_Aclass μ (μ k - w)

private theorem vclass_ofBar {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ)
    {w : ℝ} {L : VField n} (hL : L ∈ C84.Vclass10 μ w) :
    CVField.ofBar L ∈ C84.Vclass μ w := by
  have hRules := weightedRules hW
  intro k
  refine ⟨?_, ?_⟩
  · have h0 : (CVField.ofBar L).coeff k = 0 := rfl
    rw [h0]
    exact C84.zero_mem_Aclass μ (μ k - w)
  · have hbar : (CVField.ofBar L).coeffBar k = fun z => conj (L.coeff k z) := by
      funext z
      simp [CVField.coeffBar, VField.coeff_apply]
    rw [hbar]
    exact (hRules.1 (hL k)).2.2.1

private theorem truncVF_ofHol_aux {n : ℕ} {μ : Fin n → ℝ} (w : ℝ) (L : VField n) :
    truncVF μ w (CVField.ofHol L) = CVField.ofHol (truncVF10 μ w L) := by
  have hpi0 : ∀ t : ℝ, C84.piFn μ t 0 = 0 := fun t =>
    truncFn_eq_zero_of_mem_AclassPlus (zero_mem_AclassPlus μ t)
  ext z k
  · rfl
  · have hbar0 : (CVField.ofHol L).coeffBar k = (0 : Cn n → ℂ) := by
      funext y
      simp [CVField.ofHol, CVField.coeffBar]
    change conj (C84.piFn μ (μ k - w) ((CVField.ofHol L).coeffBar k) z) = 0
    rw [hbar0, hpi0, Pi.zero_apply, map_zero]

private theorem truncVF_ofBar_aux {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ)
    {w : ℝ} {L : VField n} (hL : L ∈ C84.Vclass10 μ w) :
    truncVF μ w (CVField.ofBar L) = CVField.ofBar (truncVF10 μ w L) := by
  have hRules := weightedRules hW
  have hpi0 : ∀ t : ℝ, C84.piFn μ t 0 = 0 := fun t =>
    truncFn_eq_zero_of_mem_AclassPlus (zero_mem_AclassPlus μ t)
  ext z k
  · simp only [truncVF, C84.piVF, C84.cvfieldOfCoeffs, CVField.ofBar, CVField.coeff]
    change C84.piFn μ (μ k - w) (fun _ => 0) z = 0
    rw [show (fun _ : Cn n => (0 : ℂ)) = (0 : Cn n → ℂ) from rfl, hpi0, Pi.zero_apply]
  · have hbar : (CVField.ofBar L).coeffBar k = fun y => conj (L.coeff k y) := by
      funext y
      simp [CVField.coeffBar, VField.coeff_apply]
    have hconj := (hRules.1 (hL k)).2.2.2.2
    have hcz := congrFun hconj z
    simp only [truncVF, C84.piVF, C84.cvfieldOfCoeffs, truncFn] at hcz ⊢
    change conj (C84.piFn μ (μ k - w) (fun y => conj (L.coeff k y)) z) =
      (truncVF10 μ w L) z k
    rw [hcz, Complex.conj_conj]
    rfl

private theorem ddbar_ofHol_ofBar_conj {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (X Y : VField n) {z : Cn n} (hz : z ∈ U) :
    CVField.ddbar (cplx f) (CVField.ofHol X) (CVField.ofBar Y) z =
      conj (CVField.ddbar (cplx f) (CVField.ofHol Y) (CVField.ofBar X) z) := by
  have hf2 : ContDiffAt ℝ 2 f z := (hf.of_le (by simp)).contDiffAt (hU.mem_nhds hz)
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar,
    ← Catlin.conj_leviAt_cplx hf2 (Y z) (X z)]

private theorem cplx_two_re_eq_aux {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => 2 * (w i).re) = fun w => w i + conj (w i) := by
  funext w
  apply Complex.ext <;> (simp; try ring)

private theorem cplx_normSq_eq_aux {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => ‖w i‖ ^ 2) = fun w => w i * conj (w i) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dz_coord_conj_aux {n : ℕ} (j i : Fin n) (x : Cn n) :
    dz j (fun w : Cn n => conj (w i)) x = 0 := by
  rw [← Complex.conj_conj (dz j (fun w : Cn n => conj (w i)) x), conj_dz]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dzbar_coord, map_zero]

private theorem dz_two_re_aux {n : ℕ} (k i : Fin n) (x : Cn n) :
    dz k (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = k then 1 else 0 := by
  rw [cplx_two_re_eq_aux]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dz k ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dz_add k h1 h2, dz_coord, dz_coord_conj_aux, add_zero]

private theorem dz_norm_sq_zero_aux {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) 0 = 0 := by
  rw [cplx_normSq_eq_aux]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) 0 :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) 0 :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 h1
  have hdz := dz_mul (j := k) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dz k (fun y : Cn n => y i * starRingEnd ℂ (y i)) 0 = 0
  rw [hdz, dz_coord, dz_coord_conj_aux]
  simp

private theorem dz_sum_aux {n : ℕ} {ι : Type*} (j : Fin n) (s : Finset ι)
    (f : ι → Cn n → ℂ) {x : Cn n} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    dz j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dz j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dz_const]
  | @insert a s ha ih =>
    have hf_a : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hf_s : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = (f a + fun y => ∑ i ∈ s, f i y) := by
      funext y; exact Finset.sum_insert ha
    rw [heq, dz_add j hf_a hf_s, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private theorem dz_cplx_R1_zero_aux {n : ℕ} {R₁ : Cn n → ℝ} (hR₁ : fderiv ℝ R₁ 0 = 0)
    (j : Fin n) : dz j (cplx R₁) 0 = 0 := by
  change dzDir (Cn.e j) (cplx R₁) 0 = 0
  simp only [dzDir, C84.fderiv_cplx, hR₁, zero_apply, Complex.ofReal_zero,
    mul_zero, sub_self]

private theorem gammaPrime_ge3_aux {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hlam_ge3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v))
    {w_sys : Fin n → C84.Word n}
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1) :
    (3 : ℝ) ≤ Λ_ext[p + 1]'(by rw [hΛ_len]; omega) ∧
    (∀ r : Fin n, p + 1 ≤ r.val → 3 ≤ tildeLambdaVec n Λ_ext r) ∧
    (∀ s : Fin n, v ≤ s.val → listRecip n Λ_ext s = listRecip n Λ_ext ⟨v, hvn⟩) ∧
    listRecip n Λ_ext ⟨0, Nat.zero_lt_of_lt hvn⟩ = 1 := by
  have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
  have hv_len : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
  have hp1_len : p + 1 < Λ_ext.length := by rw [hΛ_len]; omega
  have hge3_p1 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := by
    by_cases heq : p + 1 = v
    · subst heq; exact hlam_ge3
    · have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_ne hpv heq
      let k₀ : Fin n := ⟨p + 1, Nat.lt_trans hp1_lt_v hvn⟩
      have hk₀_lt : k₀.val < v := hp1_lt_v
      have hrange := (hS6_alpha k₀ le_rfl hk₀_lt).2
      have hcnt : (w_sys k₀).countIdx k₀ = (w_sys k₀).length := by
        simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
        intro x hx
        have hxb := hrange x hx
        exact Fin.ext (Nat.le_antisymm hxb.2 hxb.1)
      have hgamma := (hS6_gamma k₀ le_rfl hk₀_lt).2
      have hsum_eq :
          (∑ μ : Fin n,
            if p + 1 ≤ μ.val ∧ μ ≤ k₀ then
              ((w_sys k₀).countIdx μ : ℝ) / Λ_ext.getD μ.val 0
            else 0) =
            ((w_sys k₀).countIdx k₀ : ℝ) / Λ_ext.getD k₀.val 0 := by
        refine (Finset.sum_eq_single k₀
          (fun μ _ hμne => ite_eq_right (fun ⟨h1, h2⟩ =>
            absurd (Fin.ext (Nat.le_antisymm (Fin.le_iff_val_le_val.mp h2) h1)) hμne))
          (fun hmem => absurd (Finset.mem_univ k₀) hmem)).trans ?_
        have hk_cond : p + 1 ≤ k₀.val ∧ k₀ ≤ k₀ := ⟨le_rfl, le_rfl⟩
        simp [hk_cond]
      have hgetD : Λ_ext.getD k₀.val 0 = Λ_ext[p + 1]'hp1_len := by
        change Λ_ext.getD (p + 1) 0 = Λ_ext[p + 1]'hp1_len
        simp [hp1_len]
      rw [hsum_eq, hcnt, hgetD] at hgamma
      have hlen3 : 3 ≤ (w_sys k₀).length := hS6_len k₀ le_rfl hk₀_lt
      have hpos : 0 < Λ_ext[p + 1]'hp1_len :=
        entry_pos_of_mem_GammaPrime hΛ_mem (p + 1) hp1_len
      have heq_len : Λ_ext[p + 1]'hp1_len = ((w_sys k₀).length : ℝ) := by
        have hdiv := (div_eq_iff hpos.ne').mp hgamma
        rw [one_mul] at hdiv
        exact hdiv.symm
      rw [heq_len]
      exact_mod_cast hlen3
  have htail : ∀ r : Fin n, p + 1 ≤ r.val → 3 ≤ tildeLambdaVec n Λ_ext r := by
    intro r hr
    by_cases hr_len : r.val < Λ_ext.length
    · rw [tildeLambdaVec_of_lt Λ_ext hr_len]
      exact hge3_p1.trans (mono_of_mem_GammaPrime hΛ_mem hp1_len hr_len hr)
    · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hr_len), _root_.List.getLast_eq_getElem hne]
      simpa [hΛ_len] using hlam_ge3
  have hrec_tail : ∀ s : Fin n, v ≤ s.val →
      listRecip n Λ_ext s = listRecip n Λ_ext ⟨v, hvn⟩ := by
    intro s hs
    by_cases hs_lt : s.val < Λ_ext.length
    · have hsv : s.val = v := by rw [hΛ_len] at hs_lt; omega
      have hseq : s = ⟨v, hvn⟩ := Fin.ext hsv
      rw [hseq]
    · rw [listRecip_of_ge Λ_ext hne (Nat.le_of_not_lt hs_lt),
        listRecip_of_lt Λ_ext hv_len, _root_.List.getLast_eq_getElem hne]
      have hlen_eq : Λ_ext.length - 1 = v := by rw [hΛ_len]; omega
      simp [hlen_eq]
  have hrec0 : listRecip n Λ_ext ⟨0, Nat.zero_lt_of_lt hvn⟩ = 1 := by
    have h0_len : 0 < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
    rw [listRecip_of_lt Λ_ext h0_len, hΛ_mem.2.2.1 h0_len, inv_one]
  exact ⟨hge3_p1, htail, hrec_tail, hrec0⟩

private theorem countIdx_eq_zero_of_forall_ne_aux {n : ℕ} {w : C84.Word n} {j : Fin n}
    (hne : ∀ x ∈ w, x.1 ≠ j) : C84.Word.countIdx w j = 0 := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    have ha : a.1 ≠ j := hne a (by simp)
    have htail : C84.Word.countIdx tail j = 0 :=
      ih fun x hx => hne x (by simp [hx])
    simpa [C84.Word.countIdx, ha] using htail

private theorem exists_mem_of_one_le_countIdx_aux {n : ℕ} {w : C84.Word n} {k : Fin n}
    (hcnt : 1 ≤ C84.Word.countIdx w k) : ∃ x ∈ w, x.1 = k := by
  by_contra hall
  have h0 : C84.Word.countIdx w k = 0 :=
    countIdx_eq_zero_of_forall_ne_aux fun x hx hxk => hall ⟨x, hx, hxk⟩
  omega

private theorem sum_get_eq_sum_countIdx_aux {n : ℕ} (w : C84.Word n) (f : Fin n → ℝ) :
    (∑ i : Fin w.length, f (w.get i).1) = ∑ k : Fin n, (C84.Word.countIdx w k : ℝ) * f k := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons a tail ih =>
    calc (∑ i : Fin (a :: tail).length, f ((a :: tail).get i).1)
        = f a.1 + ∑ i : Fin tail.length, f (tail.get i).1 := by
          simp only [_root_.List.length_cons, Fin.sum_univ_succ]
          rfl
      _ = f a.1 + ∑ k : Fin n, (C84.Word.countIdx tail k : ℝ) * f k := by rw [ih]
      _ = ∑ k : Fin n, ((if k = a.1 then f a.1 else 0) + (C84.Word.countIdx tail k : ℝ) * f k) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
      _ = ∑ k : Fin n, (C84.Word.countIdx (a :: tail) k : ℝ) * f k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : a.1 = k
          · subst hk
            simp [C84.Word.countIdx, add_mul, add_comm]
          · simp [C84.Word.countIdx, hk, Ne.symm hk]

private theorem realize_congr_aux {n : ℕ} {L₁ L₂ : Fin n → VField n} {w : C84.Word n}
    (h : ∀ x ∈ w, L₁ x.1 = L₂ x.1) :
    C84.Word.realize L₁ w = C84.Word.realize L₂ w := by
  unfold C84.Word.realize
  exact _root_.List.map_congr_left fun x hx => by rw [h x hx]

private theorem realizeWith_congr_aux {n : ℕ} {L₁ L₂ : Fin n → VField n} {k : Fin n}
    {X : VField n} {w : C84.Word n}
    (h : ∀ x ∈ w, x.1 ≠ k → L₁ x.1 = L₂ x.1) :
    C84.Word.realizeWith L₁ k X w = C84.Word.realizeWith L₂ k X w := by
  unfold C84.Word.realizeWith
  refine realize_congr_aux fun x hx => ?_
  by_cases hxk : x.1 = k
  · simp [hxk]
  · simp [hxk, h x hx hxk]

private theorem isPureFieldList_of_realize_aux {n : ℕ} {U : Set (Cn n)} {L : Fin n → VField n}
    {w : C84.Word n} (hlen : 2 ≤ w.length) (hsm : ∀ x ∈ w, ContDiffOn ℝ ∞ (L x.1) U) :
    C84.IsPureFieldList U (C84.Word.realize L w) := by
  refine ⟨by simpa using hlen, fun Z hZ => ?_⟩
  rcases _root_.List.mem_map.mp hZ with ⟨x, hx, rfl⟩
  cases xb : x.2
  · exact ⟨⟨hsm x hx, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
  · exact ⟨⟨contDiffOn_const, hsm x hx⟩, CVField.isPure_ofBar _⟩

private theorem tangent_of_realize_aux {n : ℕ} {U : Set (Cn n)} {S₁ : Cn n → ℝ}
    {L : Fin n → VField n} {w : C84.Word n}
    (htan : ∀ x ∈ w, ∀ z ∈ U, (L x.1).apply (cplx S₁) z = 0) :
    ∀ Z ∈ C84.Word.realize L w,
      (Z.IsHol → ∀ z ∈ U, Z.apply (cplx S₁) z = 0) ∧
      (Z.IsAntiHol → ∀ z ∈ U, Z.conjugate.apply (cplx S₁) z = 0) := by
  intro Z hZ
  rcases _root_.List.mem_map.mp hZ with ⟨x, hx, rfl⟩
  cases x.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ z hz => by simpa [CVField.apply_ofHol] using htan x hx z hz, ?_⟩
    intro ha z hz
    have hL0 : L x.1 = 0 := ha
    simp [hL0, CVField.conjugate_ofHol, CVField.apply_ofBar, VField.applyBar_def]
  · simp only [↓reduceIte]
    refine ⟨?_, fun _ z hz => by simpa [CVField.conjugate_ofBar, CVField.apply_ofHol] using htan x hx z hz⟩
    intro hh z hz
    have hL0 : L x.1 = 0 := hh
    simp [hL0, CVField.apply_ofBar, VField.applyBar_def]

private theorem evalListDdbar_eq_zero_of_zero_mem_aux {n : ℕ} (f : Cn n → ℂ)
    (Ls : _root_.List (CVField n)) (h0 : (⟨0, 0⟩ : CVField n) ∈ Ls) (z : Cn n) :
    C84.evalListDdbar f Ls z = 0 := by
  induction Ls generalizing z with
  | nil => simp at h0
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · rfl
    · rcases tail with _ | ⟨N, tail'⟩
      · rw [C84.evalListDdbar_pair]
        rcases _root_.List.mem_cons.mp h0 with rfl | h0'
        · simp [CVField.ddbar, leviAt_def]
        · have hM : M = ⟨0, 0⟩ := by simpa [eq_comm] using h0'
          subst hM
          simp [CVField.ddbar, leviAt_def]
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [C84.evalListDdbar_cons_of_two_le f L hlen]
        rcases _root_.List.mem_cons.mp h0 with rfl | h0'
        · simp [CVField.apply, VField.apply_def, VField.applyBar_def]
        · have heq : C84.evalListDdbar f (M :: N :: tail') = fun _ => 0 := by
            funext w
            exact ih h0' w
          rw [heq]
          simp [CVField.apply, VField.apply_def, VField.applyBar_def, dz_const, dzbar_const]

private def scaleRealCV_aux {n : ℕ} (r : ℝ) (Z : CVField n) : CVField n :=
  ⟨(r : ℂ) • Z.hol, (r : ℂ) • Z.bar⟩

private theorem scaleRealCV_ofHol_aux {n : ℕ} (r : ℝ) (L : VField n) :
    scaleRealCV_aux r (CVField.ofHol L) = CVField.ofHol ((r : ℂ) • L) := by
  simp [scaleRealCV_aux, CVField.ofHol]

private theorem scaleRealCV_ofBar_aux {n : ℕ} (r : ℝ) (L : VField n) :
    scaleRealCV_aux r (CVField.ofBar L) = CVField.ofBar ((r : ℂ) • L) := by
  simp [scaleRealCV_aux, CVField.ofBar]

private theorem scaleRealCV_apply_aux {n : ℕ} (r : ℝ) (Z : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    (scaleRealCV_aux r Z).apply f z = (r : ℂ) * Z.apply f z := by
  simp only [scaleRealCV_aux, CVField.apply, VField.apply_def, VField.applyBar_def,
    Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  have hbar : ∀ k : Fin n, conj ((r : ℂ) * Z.bar z k) = (r : ℂ) * conj (Z.bar z k) := by
    intro k
    rw [map_mul, Complex.conj_ofReal]
  simp_rw [hbar]
  simp only [← Finset.mul_sum, mul_assoc]
  ring

private theorem scaleRealCV_ddbar_left_aux {n : ℕ} (r : ℝ) (f : Cn n → ℂ) (X Y : CVField n)
    (z : Cn n) :
    CVField.ddbar f (scaleRealCV_aux r X) Y z = (r : ℂ) * CVField.ddbar f X Y z := by
  simp only [CVField.ddbar, leviAt_def, scaleRealCV_aux, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal]
  have h1 :
      (∑ j, ∑ k, dz j (dzbar k f) z * ((r : ℂ) * (X.hol z).ofLp j) * conj ((Y.bar z).ofLp k)) =
        (r : ℂ) * ∑ j, ∑ k, dz j (dzbar k f) z * (X.hol z).ofLp j * conj ((Y.bar z).ofLp k) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 :
      (∑ j, ∑ k, dz j (dzbar k f) z * (Y.hol z).ofLp j * ((r : ℂ) * conj ((X.bar z).ofLp k))) =
        (r : ℂ) * ∑ j, ∑ k, dz j (dzbar k f) z * (Y.hol z).ofLp j * conj ((X.bar z).ofLp k) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, ← mul_sub]

private theorem scaleRealCV_ddbar_right_aux {n : ℕ} (r : ℝ) (f : Cn n → ℂ) (X Y : CVField n)
    (z : Cn n) :
    CVField.ddbar f X (scaleRealCV_aux r Y) z = (r : ℂ) * CVField.ddbar f X Y z := by
  rw [CVField.ddbar_antisymm, scaleRealCV_ddbar_left_aux, CVField.ddbar_antisymm]
  ring

private theorem evalListDdbar_realizeWith_smul_real_aux {n : ℕ} (f : Cn n → ℂ)
    (L : Fin n → VField n) (k : Fin n) (r : ℝ) (X : VField n) (w : C84.Word n) (z : Cn n) :
    C84.evalListDdbar f (C84.Word.realizeWith L k ((r : ℂ) • X) w) z =
      (r : ℂ) ^ (C84.Word.countIdx w k) *
        C84.evalListDdbar f (C84.Word.realizeWith L k X w) z := by
  let step : C84.Word n → _root_.List (CVField n × Bool) := fun u =>
    u.map fun xb =>
      (if xb.2 then CVField.ofBar (Function.update L k X xb.1)
        else CVField.ofHol (Function.update L k X xb.1),
       decide (xb.1 = k))
  have hmap_fst : ∀ u : C84.Word n,
      (step u).map Prod.fst = C84.Word.realizeWith L k X u := by
    intro u
    simp [step, C84.Word.realizeWith, C84.Word.realize]
  have hmap_sc : ∀ u : C84.Word n,
      (step u).map (fun p => if p.2 then scaleRealCV_aux r p.1 else p.1) =
        C84.Word.realizeWith L k ((r : ℂ) • X) u := by
    intro u
    simp only [step, _root_.List.map_map, C84.Word.realizeWith, C84.Word.realize]
    refine _root_.List.map_congr_left fun ⟨x1, xb2⟩ _ => ?_
    by_cases hxk : x1 = k
    · cases xb2
      · simp [hxk, scaleRealCV_ofHol_aux]
      · simp [hxk, scaleRealCV_ofBar_aux]
    · cases xb2 <;> simp [hxk]
  have hcnt : ∀ u : C84.Word n,
      ((step u).countP Prod.snd) = C84.Word.countIdx u k := by
    intro u
    induction u with
    | nil => rfl
    | cons a tl ih =>
      have hstep : step (a :: tl) =
          (if a.2 then CVField.ofBar (Function.update L k X a.1)
            else CVField.ofHol (Function.update L k X a.1), decide (a.1 = k)) :: step tl := rfl
      rw [hstep, _root_.List.countP_cons, ih]
      by_cases hak : a.1 = k
      · simp [C84.Word.countIdx, hak, add_comm]
      · simp [C84.Word.countIdx, hak]
  have hgen : ∀ (ps : _root_.List (CVField n × Bool)) (y : Cn n),
      C84.evalListDdbar f (ps.map fun p => if p.2 then scaleRealCV_aux r p.1 else p.1) y =
        (r : ℂ) ^ (ps.countP Prod.snd) * C84.evalListDdbar f (ps.map Prod.fst) y := by
    intro ps
    induction ps with
    | nil => intro y; simp
    | cons a rest ih =>
      rcases rest with _ | ⟨b, tail⟩
      · intro y; simp
      · rcases tail with _ | ⟨c, tail'⟩
        · intro y
          rcases a with ⟨a1, ba⟩
          rcases b with ⟨b1, bb⟩
          simp only [_root_.List.map_cons, _root_.List.map_nil, C84.evalListDdbar_pair,
            _root_.List.countP_cons]
          (cases ba <;> cases bb <;>
            simp [scaleRealCV_ddbar_left_aux, scaleRealCV_ddbar_right_aux])
          ring
        · intro y
          have hlen1 : 2 ≤ ((b :: c :: tail').map
              (fun p => if p.2 then scaleRealCV_aux r p.1 else p.1)).length := by simp
          have hlen2 : 2 ≤ ((b :: c :: tail').map Prod.fst).length := by simp
          have hmap1 :
              (a :: b :: c :: tail').map (fun p => if p.2 then scaleRealCV_aux r p.1 else p.1) =
                (if a.2 then scaleRealCV_aux r a.1 else a.1) ::
                  ((b :: c :: tail').map fun p => if p.2 then scaleRealCV_aux r p.1 else p.1) := rfl
          have hmap2 : (a :: b :: c :: tail').map Prod.fst =
              a.1 :: ((b :: c :: tail').map Prod.fst) := rfl
          rw [hmap1, hmap2, C84.evalListDdbar_cons_of_two_le f _ hlen1,
            C84.evalListDdbar_cons_of_two_le f _ hlen2]
          have hih : C84.evalListDdbar f
              ((b :: c :: tail').map (fun p => if p.2 then scaleRealCV_aux r p.1 else p.1)) =
              fun u => (r : ℂ) ^ ((b :: c :: tail').countP Prod.snd) *
                C84.evalListDdbar f ((b :: c :: tail').map Prod.fst) u := by
            funext u; exact ih u
          rw [hih]
          have hcnt_l : (b :: c :: tail').countP Prod.snd =
              (c :: tail').countP Prod.snd + (if b.2 = true then 1 else 0) :=
            _root_.List.countP_cons ..
          have hcnt_r : (a :: b :: c :: tail').countP Prod.snd =
              (c :: tail').countP Prod.snd + (if b.2 = true then 1 else 0) +
                (if a.2 = true then 1 else 0) := by
            rw [_root_.List.countP_cons, _root_.List.countP_cons]
          rw [hcnt_l, hcnt_r]
          have hconst_apply : ∀ (Z : CVField n) (C : ℂ) (g : Cn n → ℂ),
              Z.apply (fun u => C * g u) y = C * Z.apply g y := by
            intro Z C g
            simp only [CVField.apply, VField.apply_def, VField.applyBar_def]
            have hdz : ∀ j : Fin n, dz j (fun v => C * g v) y = C * dz j g y := by
              intro j
              change dzDir (Cn.e j) (fun v => C * g v) y = C * dzDir (Cn.e j) g y
              simp only [dzDir]
              have hf : (fun v : Cn n => C * g v) = C • g := rfl
              by_cases hg : DifferentiableAt ℝ g y
              · have hs : fderiv ℝ (C • g) y = C • fderiv ℝ g y :=
                  (hg.hasFDerivAt.const_smul C).fderiv
                rw [hf, hs]
                simp [smul_eq_mul]
                ring
              · by_cases hC : C = 0
                · subst hC; simp
                · have hng : ¬ DifferentiableAt ℝ (C • g) y := by
                    intro hcg
                    have hid : C⁻¹ • (C • g) = g := by
                      funext v
                      simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hC]
                    exact hg (hid ▸ hcg.const_smul C⁻¹)
                  rw [hf, fderiv_zero_of_not_differentiableAt hg,
                    fderiv_zero_of_not_differentiableAt hng]
                  simp
            have hdzbar : ∀ j : Fin n, dzbar j (fun v => C * g v) y = C * dzbar j g y := by
              intro j
              change dzbarDir (Cn.e j) (fun v => C * g v) y = C * dzbarDir (Cn.e j) g y
              simp only [dzbarDir]
              have hf : (fun v : Cn n => C * g v) = C • g := rfl
              by_cases hg : DifferentiableAt ℝ g y
              · have hs : fderiv ℝ (C • g) y = C • fderiv ℝ g y :=
                  (hg.hasFDerivAt.const_smul C).fderiv
                rw [hf, hs]
                simp [smul_eq_mul]
                ring
              · by_cases hC : C = 0
                · subst hC; simp
                · have hng : ¬ DifferentiableAt ℝ (C • g) y := by
                    intro hcg
                    have hid : C⁻¹ • (C • g) = g := by
                      funext v
                      simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hC]
                    exact hg (hid ▸ hcg.const_smul C⁻¹)
                  rw [hf, fderiv_zero_of_not_differentiableAt hg,
                    fderiv_zero_of_not_differentiableAt hng]
                  simp
            simp_rw [hdz, hdzbar]
            have hf1 : ∀ x : Fin n,
                (Z.hol y).ofLp x * (C * dz x g y) = C * ((Z.hol y).ofLp x * dz x g y) :=
              fun x => by ring
            have hf2 : ∀ x : Fin n,
                conj ((Z.bar y).ofLp x) * (C * dzbar x g y) =
                  C * (conj ((Z.bar y).ofLp x) * dzbar x g y) := fun x => by ring
            simp_rw [hf1, hf2, ← Finset.mul_sum]
            ring
          cases a.2
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hconst_apply]
          · simp only [↓reduceIte]
            rw [scaleRealCV_apply_aux, hconst_apply, pow_succ, pow_add]
            ring
  have hres := hgen (step w) z
  rw [hmap_sc, hmap_fst, hcnt] at hres
  exact hres

private theorem hclassVF10_pullback_kmaps_aux {n : ℕ} {Λ : C84.Weight n} (hfin : Λ.IsFinite)
    {Ψ : Cn n → Cn n} (hΨ : Ψ ∈ Λ.kmaps) {s : ℝ} {L : VField n}
    (hL : L ∈ C84.HclassVF10 Λ.recip s) :
    VField.pullback Ψ L ∈ C84.HclassVF10 Λ.recip s := by
  let Ls : C84.W2.ParamWeight n := C84.W2.ParamWeight.ofWeight hfin zero_lt_one
  have hrec : Ls.recip = Λ.recip := C84.W2.ParamWeight.recip_ofWeight hfin zero_lt_one
  let F : Cn n × Cn 0 → Cn n := fun x => Ψ x.1
  have hF_slice : paramSlice F 0 = Ψ := rfl
  have hF : F ∈ Ls.kmaps 0 :=
    (C84.mem_KmapsParam_zero_iff Ls.base.recip_pos Ls.eps F).mpr
      (by rw [hF_slice]; change Ψ ∈ C84.Kmaps Ls.recip; rwa [hrec])
  have hLP : ∀ j : Fin n, (fun x : Cn n × Cn 0 => L x.1 j) ∈ Ls.hclassFn 0 (Ls.recip j - s) := by
    intro j
    refine (C84.mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip j - s) _).mpr ?_
    change L.coeff j ∈ C84.HclassFn Ls.recip (Ls.recip j - s)
    rw [hrec]
    exact hL j
  obtain ⟨hb_eq, hb_mem⟩ := (C84.W2.pullbackClasses Ls hF).2 s (fun x => L x.1) hLP
  intro l
  have hbl := (C84.mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip l - s) _).mp (hb_mem l)
  rw [hrec] at hbl
  convert hbl using 1
  funext w
  exact hb_eq 0 w l

private theorem contDiffOn_of_mem_HclassVF10_aux {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {X : VField n}
    (hX : X ∈ C84.HclassVF10 μ s) : ContDiffOn ℝ ∞ X Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  obtain ⟨q, _, hq_fn⟩ := hX k
  rw [hq_fn]
  exact (Poly.contDiff_toFn q).contDiffOn

/-- [c87:aux:W7b-hyp-check] Verification of all hypotheses `(a)`–`(e)` of Catlin 1984, Theorem 6.1 (via `c84:aux:W4-interface-for-1987`) for the normalized truncation `ℬ̃' = Φ'* ℬ*` of a limit system with `λ_{v+1} ≥ 3` satisfying `(7.5)`. -/
theorem hypCheck {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hlam_ge3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v))
    {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    {w_sys : Fin n → C84.Word n} {useIm_sys : Fin n → Bool}
    (hS1_smooth : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hSi_smooth : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
      ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hS1_bound_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β))
    (hS1_bound_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β))
    (hS2_zero : S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (hS2_R1 : ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β)))
    (hS3_Rk : ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
          ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β)))
    (hS4_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
      (K 0)⁻¹ ≤
        (CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys k)) (CVField.ofBar (L_sys k)) 0).re)
    (hS4_det :
      (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖)
    (hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0)
    (hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0)
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w_sys k).IsOrdered)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (hS6_amp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤
        ‖C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k)) 0‖)
    (hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k).tail) z))
    (hS7_piv : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤ ‖(L_sys k).apply (cplx (S_sys k)) 0‖)
    (hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i))
    (hS8_b : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j))
    {U_psc : Set (Cn n)} (hU_psc_open : IsOpen U_psc) (h0_psc : (0 : Cn n) ∈ U_psc)
    (hU_psc_sub : U_psc ⊆ unitPolydisc n)
    (h_psc : LeviPscOn (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U_psc)
    {U_θ : Set (Cn n)} (hU_θ_open : IsOpen U_θ) (h0_U_θ : (0 : Cn n) ∈ U_θ)
    (hU_θ_sub : U_θ ⊆ unitPolydisc n) {L_lim : Cn n → VField n}
    (hL_lim : ∀ θ : Cn n,
      ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w ∈ U_θ, (L_lim θ).apply (cplx (S_sys i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ U_θ,
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j)) w = 0))
    (h75 : ∀ (θ : Cn n) (w : C84.Word n),
      (∀ j : Fin n, j.val < v → θ j = 0) →
      ‖θ‖ = 1 →
      2 ≤ w.length →
      w.IsRangeWord (p + 1) v →
      w.IsOrdered →
      1 ≤ w.countIdx ⟨v, hvn⟩ →
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
        (w.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
      C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w) 0 = 0) :
    let Λ_c84 : C84.Weight n := c84WeightOfGammaPrime hΛ_mem
    let D_lim : C84.BoundaryData n :=
      { r := S_sys
        L := L_sys
        c := tildeLambdaVec n Λ_ext
        w := w_sys
        useIm := useIm_sys }
    let U_mat : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j =>
        if p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧
            tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
          dz j (cplx (S_sys i)) 0
        else 0
    let Φ' : Cn n → Cn n :=
      fun ζ => Cn.mk (((1 : Matrix (Fin n) (Fin n) ℂ) +
        ∑ m ∈ Finset.Ico 1 n, (-U_mat) ^ m).mulVec fun k => ζ k)
    (∃ (U₀ : Set (Cn n)) (B_lim : C84.BoundarySystem n U₀ 0 p v)
      (B_star B_norm : C84.BoundarySystem n Set.univ 0 p v),
      (IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧ U₀ ⊆ unitPolydisc n ∧
        B_lim.toBoundaryData = D_lim ∧
        C84.commutatorMultitypeV B_lim = Λ_c84.prefixTuple v) ∧
      (B_star.toBoundaryData = C84.truncation Λ_c84 D_lim ∧
        B_star ∈ C84.HomogeneousSystem p v Λ_c84 ∧
        C84.commutatorMultitypeV B_star = Λ_c84.prefixTuple v ∧
        IsPshOn Set.univ B_star.r1 ∧
        B_norm.toBoundaryData = B_star.toBoundaryData.pullback Φ' ∧
        B_norm ∈ C84.HomogeneousSystem p v Λ_c84 ∧
        C84.commutatorMultitypeV B_norm = Λ_c84.prefixTuple v ∧
        IsPshOn Set.univ B_norm.r1) ∧
      C84.Normalized p v B_norm.toBoundaryData ∧
      ((∀ (w : C84.Word n) (X : VField n),
          w.IsOrdered →
          w.IsAdmissible p ⟨v, hvn⟩ Λ_c84.toRealTuple →
          X ∈ C84.HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) →
          B_norm.toBoundaryData.SatisfiesTOn p v B_norm.hn Set.univ X →
          C84.evalListDdbar (cplx B_norm.r1)
            (C84.Word.realizeWith B_norm.L ⟨v, hvn⟩ X w) 0 = 0) ∧
        WeightOneHomogListsVanishDdbar p v Λ_c84 B_norm.toBoundaryData) ∧
      (p + 1 ≤ v ∧ v ≤ n - 1)) := by
  intro Λ_c84 D_lim U_mat Φ'
  let _ := hS1_bound_s
  let _ := hS1_bound_b
  let _ := hU_psc_sub
  let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  let S₁ : Cn n → ℝ := S_sys j₀
  let μ : Fin n → ℝ := listRecip n Λ_ext
  let L_aug : Fin n → VField n := fun j => if j.val < v then L_sys j else L_lim (Cn.e j)
  let D_aug : C84.BoundaryData n :=
    { r := S_sys
      L := L_aug
      c := tildeLambdaVec n Λ_ext
      w := w_sys
      useIm := useIm_sys }
  have hW : weightedDefs n μ := weightedDefs.ofGammaPrime hΛ_mem
  have hS2_R1' : ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧ R₁ 0 = 0 ∧ fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n, S_sys j₀ w = 2 * (w j₀).re +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α j₀ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0) := by
    obtain ⟨R₁, h1, h2, h3, h4, h5, h6, h7, _⟩ := hS2_R1
    exact ⟨R₁, h1, h2, h3, h4, h5, h6, h7⟩
  have hS3_Rk' : ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) := by
    obtain ⟨Rk, h1, h2, h3, h4, _⟩ := hS3_Rk
    exact ⟨Rk, h1, h2, h3, h4⟩
  obtain ⟨hge3_p1, hlam_ge3_tail, hrec_tail, hrec0⟩ :=
    gammaPrime_ge3_aux hpv hvn hΛ_len hΛ_mem hlam_ge3 hS6_len hS6_alpha hS6_gamma
  have hΛ_inGammaNV : Λ_c84.InGammaNV (v + 1) := by
    rw [← hΛ_len]
    exact c84WeightOfGammaPrime_inGammaNV hΛ_mem
  have hΛ_std : C84.IsStandardWeight p Λ_c84 :=
    c84WeightOfGammaPrime_isStandardWeight hΛ_mem (by omega) hΛ_two hge3_p1
  have hΛ_fin : Λ_c84.IsFinite := c84WeightOfGammaPrime_isFinite hΛ_mem
  have hΛ_recip : Λ_c84.recip = μ := c84WeightOfGammaPrime_recip hΛ_mem
  have hΛ_real : Λ_c84.toRealTuple = tildeLambdaVec n Λ_ext :=
    c84WeightOfGammaPrime_toRealTuple hΛ_mem
  have hLF := limitField hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3 hK
    hS1_smooth hSi_smooth hL_smooth hS2_zero hS2_R1' hS3_Rk' hS4_det
    hS5_tang hS5_orth hS6_len hS6_alpha hS6_beta hS6_gamma hS6_xii
    hS8_s hS8_b hU_θ_open h0_U_θ hU_θ_sub hL_lim
  -- Step 1 (Conventions): commutatorForm on `unitPolydisc n` equates `evalListD` and `evalListDdbar` for pure tangent fields.
  have step1_comm :
      ∀ {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ unitPolydisc n)
        (Ls : _root_.List (CVField n)),
        C84.IsPureFieldList U Ls →
        (∀ L ∈ Ls,
          (L.IsHol → ∀ z ∈ U, L.apply (cplx S₁) z = 0) ∧
          (L.IsAntiHol → ∀ z ∈ U, L.conjugate.apply (cplx S₁) z = 0)) →
        ∀ z ∈ U, C84.evalListD (cplx S₁) Ls z = C84.evalListDdbar (cplx S₁) Ls z := by
    intro U hU hU_sub Ls hPure hTan z hz
    exact (commutatorForm hU (hS1_smooth.mono hU_sub)).2 Ls hPure hTan z hz
  -- Step 2 (Fields `L_{v+1}, …, L_n`): `L_aug j` belongs to `Vclass10` and satisfies tangency/orthogonality on `U_θ`.
  have step2_fields :
      (∀ j : Fin n, 1 ≤ j.val → L_aug j ∈ C84.Vclass10 μ (μ j)) ∧
      (∀ j : Fin n, v ≤ j.val → ContDiffOn ℝ ∞ (L_aug j) U_θ) ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_aug s).coeff s w = 1 ∧
        ∀ k : Fin n, k ≠ s → v ≤ k.val → (L_aug s).coeff k w = 0) ∧
      (∀ (i k : Fin n), v ≤ i.val →
        (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) →
        ∀ w ∈ U_θ, (L_aug i).apply (cplx (S_sys k)) w = 0) ∧
      (∀ (i j : Fin n), v ≤ i.val → 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ U_θ, CVField.ddbar (cplx S₁) (CVField.ofHol (L_aug i)) (CVField.ofBar (L_sys j)) w = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1
      by_cases hjv : j.val < v
      · simp only [L_aug, hjv, ↓reduceIte]
        exact hS8_b j hj1 hjv
      · have hvj : v ≤ j.val := Nat.le_of_not_lt hjv
        simp only [L_aug, hjv, ↓reduceIte]
        have hmem := (hLF.2.1 (Cn.e j)).1
        change L_lim (Cn.e j) ∈ C84.Vclass10 μ (listRecip n Λ_ext ⟨v, hvn⟩) at hmem
        rw [← hrec_tail j hvj] at hmem
        exact hmem
    · intro j hjv
      have hj_not : ¬ j.val < v := Nat.not_lt.mpr hjv
      simp only [L_aug, hj_not, ↓reduceIte]
      exact (hL_lim (Cn.e j)).1
    · intro s hsv w hw
      have hs_not : ¬ s.val < v := Nat.not_lt.mpr hsv
      simp only [L_aug, hs_not, ↓reduceIte]
      refine ⟨?_, fun k hks hkv => ?_⟩
      · rw [(hL_lim (Cn.e s)).2.1 s hsv w hw]
        simp
      · rw [(hL_lim (Cn.e s)).2.1 k hkv w hw]
        simp [hks.symm]
    · intro i k hiv hk w hw
      have hi_not : ¬ i.val < v := Nat.not_lt.mpr hiv
      simp only [L_aug, hi_not, ↓reduceIte]
      exact (hL_lim (Cn.e i)).2.2.1 k hk w hw
    · intro i j hiv hj1 hjp w hw
      have hi_not : ¬ i.val < v := Nat.not_lt.mpr hiv
      simp only [L_aug, hi_not, ↓reduceIte]
      exact (hL_lim (Cn.e i)).2.2.2 j hj1 hjp w hw
  -- Step 3 ((a), hypothesis (1) of 1984 Thm. 6.3): `U₀`, `IsLocalDefining`, `LeviPscNear`, Levi invertibility and vanishing.
  have step3_hyp1 :
      ∃ U₀ : Set (Cn n),
        IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧ U₀ ⊆ unitPolydisc n ∧ U₀ ⊆ U_psc ∧ U₀ ⊆ U_θ ∧
        IsLocalDefining U₀ S₁ ∧
        LeviPscNear U₀ S₁ 0 ∧
        IsUnit (Matrix.of fun (i j : Fin p) =>
          CVField.ddbar (cplx S₁)
            (CVField.ofHol (L_aug ⟨i.val + 1, by omega⟩))
            (CVField.ofBar (L_aug ⟨j.val + 1, by omega⟩)) 0).det ∧
        (∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val → (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
          CVField.ddbar (cplx S₁) (CVField.ofHol (L_aug i)) (CVField.ofBar (L_aug j)) 0 = 0) ∧
        (∀ i j : Fin n, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ z ∈ U₀,
          CVField.ddbar (cplx S₁) (CVField.ofHol (L_aug i)) (CVField.ofBar (L_aug j)) z = 0) := by
    let U_def : Set (Cn n) := {z ∈ unitPolydisc n | fderiv ℝ S₁ z ≠ 0}
    let U₀ : Set (Cn n) := U_def ∩ U_psc ∩ U_θ
    have hU_def_open : IsOpen U_def := by
      have hfc : ContinuousOn (fderiv ℝ S₁) (unitPolydisc n) :=
        hS1_smooth.continuousOn_fderiv_of_isOpen isOpen_unitPolydisc (by simp)
      exact hfc.isOpen_inter_preimage isOpen_unitPolydisc isOpen_compl_singleton
    have h0_U_def : (0 : Cn n) ∈ U_def := by
      refine ⟨zero_mem_unitPolydisc, ?_⟩
      obtain ⟨R₁, hR1_sm, _, hR1_df, hS1_eq, _, _, _, _⟩ := hS2_R1
      let leviSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => 1 ≤ k.val ∧ k.val ≤ p
      have hS1_ev : cplx S₁ =ᶠ[nhds 0]
          fun w => cplx (fun y : Cn n => 2 * (y j₀).re) w +
            (∑ k ∈ leviSet, cplx (fun y : Cn n => ‖y k‖ ^ 2) w) + cplx R₁ w := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
        dsimp only [S₁]
        rw [cplx_apply, hS1_eq w hw]
        simp only [cplx_apply, Complex.ofReal_add, Complex.ofReal_sum, leviSet, Finset.sum_filter]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      have hdz1 : dz j₀ (cplx S₁) 0 = 1 := by
        rw [dz_congr_of_eventuallyEq hS1_ev j₀]
        have hd1 : DifferentiableAt ℝ (fun w : Cn n => cplx (fun y => 2 * (y j₀).re) w) 0 := by
          rw [cplx_two_re_eq_aux]
          have ha : DifferentiableAt ℝ (fun w : Cn n => w j₀) 0 :=
            ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
          exact ha.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 ha)
        have hd_term : ∀ k : Fin n,
            DifferentiableAt ℝ (fun w : Cn n => cplx (fun y : Cn n => ‖y k‖ ^ 2) w) 0 := by
          intro k
          rw [cplx_normSq_eq_aux]
          have ha : DifferentiableAt ℝ (fun w : Cn n => w k) 0 :=
            ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
          exact ha.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 ha)
        have hd2 : DifferentiableAt ℝ (fun w : Cn n => ∑ k ∈ leviSet, cplx (fun y => ‖y k‖ ^ 2) w) 0 :=
          DifferentiableAt.fun_sum fun k _ => hd_term k
        have hd3 : DifferentiableAt ℝ (cplx R₁) 0 :=
          Complex.ofRealCLM.differentiableAt.comp 0
            ((hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
              (by simp))
        have hd12 : DifferentiableAt ℝ
            (fun w : Cn n => cplx (fun y => 2 * (y j₀).re) w +
              ∑ k ∈ leviSet, cplx (fun y => ‖y k‖ ^ 2) w) 0 := hd1.add hd2
        change dz j₀
          ((fun w => cplx (fun y => 2 * (y j₀).re) w +
            ∑ k ∈ leviSet, cplx (fun y => ‖y k‖ ^ 2) w) + cplx R₁) 0 = 1
        rw [dz_add j₀ hd12 hd3, dz_cplx_R1_zero_aux hR1_df j₀, add_zero]
        change dz j₀
          ((fun w => cplx (fun y => 2 * (y j₀).re) w) +
            (fun w => ∑ k ∈ leviSet, cplx (fun y => ‖y k‖ ^ 2) w)) 0 = 1
        rw [dz_add j₀ hd1 hd2, dz_two_re_aux j₀ j₀ 0,
          dz_sum_aux j₀ leviSet (fun k w => cplx (fun y => ‖y k‖ ^ 2) w) (fun k _ => hd_term k),
          Finset.sum_eq_zero (fun k _ => dz_norm_sq_zero_aux j₀ k), add_zero, ite_eq_left rfl]
      exact (C84.fderiv_ne_zero_iff_exists_dz_ne_zero S₁ 0).mpr ⟨j₀, by rw [hdz1]; exact one_ne_zero⟩
    have hU₀_open : IsOpen U₀ := (hU_def_open.inter hU_psc_open).inter hU_θ_open
    have h0_U₀ : (0 : Cn n) ∈ U₀ := ⟨⟨h0_U_def, h0_psc⟩, h0_U_θ⟩
    have hU₀_unit : U₀ ⊆ unitPolydisc n := fun z hz => hz.1.1.1
    have hU₀_psc : U₀ ⊆ U_psc := fun z hz => hz.1.2
    have hU₀_θ : U₀ ⊆ U_θ := fun z hz => hz.2
    have hS₁_def : IsLocalDefining U₀ S₁ := ⟨hU₀_open, hS1_smooth.mono hU₀_unit, fun z hz => hz.1.1.2⟩
    have hS₁_psc : LeviPscNear U₀ S₁ 0 := ⟨U₀, hU₀_open, h0_U₀, Set.Subset.rfl, h_psc.mono hU₀_psc⟩
    have hK0_inv_pos : 0 < (K 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK.2)
    have hlevi_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx S₁)
          (CVField.ofHol (L_aug ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (L_aug ⟨j.val + 1, by omega⟩)) 0).det := by
      let d : Fin p → ℂ := fun i =>
        CVField.ddbar (cplx S₁)
          (CVField.ofHol (L_sys ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩))
          (CVField.ofBar (L_sys ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩)) 0
      have hmat :
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx S₁)
              (CVField.ofHol (L_aug ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (L_aug ⟨j.val + 1, by omega⟩)) 0) = Matrix.diagonal d := by
        ext i j
        let i' : Fin n := ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt)
          (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩
        let j' : Fin n := ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt)
          (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩
        have hiv : i'.val < v := Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) hpv
        have hjv : j'.val < v := Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) hpv
        have hi'_eq : (⟨i.val + 1, by omega⟩ : Fin n) = i' := rfl
        have hj'_eq : (⟨j.val + 1, by omega⟩ : Fin n) = j' := rfl
        simp only [Matrix.of_apply, Matrix.diagonal_apply, hi'_eq, hj'_eq]
        have hLi : L_aug i' = L_sys i' := by simp [L_aug, hiv]
        have hLj : L_aug j' = L_sys j' := by simp [L_aug, hjv]
        rw [hLi, hLj]
        by_cases hij : i = j
        · subst hij; simp [d, i', j']
        · have hne : i' ≠ j' := fun h => hij (Fin.ext (by
            have hv := congrArg Fin.val h
            change i.val + 1 = j.val + 1 at hv
            omega))
          simp only [hij, ↓reduceIte]
          exact hS5_orth i' j' (Nat.succ_le_succ (Nat.zero_le _)) j.isLt
            (Nat.succ_le_succ (Nat.zero_le _)) hiv hne 0 zero_mem_unitPolydisc
      rw [hmat, Matrix.det_diagonal]
      refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      let i' : Fin n := ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt)
        (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩
      have hre := hS4_levi i' (Nat.succ_le_succ (Nat.zero_le _)) i.isLt
      intro h0
      have hre0 : (d i).re = 0 := by rw [h0, Complex.zero_re]
      linarith
    have hlevi_mixed_on : ∀ i j : Fin n, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ z ∈ U₀,
        CVField.ddbar (cplx S₁) (CVField.ofHol (L_aug i)) (CVField.ofBar (L_aug j)) z = 0 := by
      intro i j hi hj1 hjp z hz
      have hjv : j.val < v := by omega
      have hLj : L_aug j = L_sys j := by simp [L_aug, hjv]
      rw [hLj]
      by_cases hiv : i.val < v
      · have hLi : L_aug i = L_sys i := by simp [L_aug, hiv]
        have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
        rw [hLi]
        exact hS5_orth i j hj1 hjp (by omega) hiv hij z (hU₀_unit hz)
      · exact step2_fields.2.2.2.2 i j (Nat.le_of_not_lt hiv) hj1 hjp z (hU₀_θ hz)
    have hlevi_zero_at : ∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val → (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
        CVField.ddbar (cplx S₁) (CVField.ofHol (L_aug i)) (CVField.ofBar (L_aug j)) 0 = 0 := by
      intro i j hi1 hj1 hij
      rcases hij with hi_ge | hj_ge
      · by_cases hjp : j.val ≤ p
        · exact hlevi_mixed_on i j hi_ge hj1 hjp 0 h0_U₀
        · have hj_ge' : p + 1 ≤ j.val := by omega
          have hwt_lt : μ i + μ j < 1 := by
            have hi3 := hlam_ge3_tail i hi_ge
            have hj3 := hlam_ge3_tail j hj_ge'
            have hμi : μ i ≤ (3 : ℝ)⁻¹ := by
              change listRecip n Λ_ext i ≤ (3 : ℝ)⁻¹
              rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ_mem) i]
              exact inv_anti₀ (by norm_num) hi3
            have hμj : μ j ≤ (3 : ℝ)⁻¹ := by
              change listRecip n Λ_ext j ≤ (3 : ℝ)⁻¹
              rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ_mem) j]
              exact inv_anti₀ (by norm_num) hj3
            linarith
          let Ls : _root_.List (CVField n) := [CVField.ofHol (L_aug i), CVField.ofBar (L_aug j)]
          let wt : Fin Ls.length → ℝ := fun idx => if idx.val = 0 then μ i else μ j
          have hLs : ∀ idx : Fin Ls.length, Ls.get idx ∈ C84.Vclass μ (wt idx) ∧ (Ls.get idx).IsPure := by
            intro idx
            fin_cases idx
            · exact ⟨vclass_ofHol (step2_fields.1 i hi1), CVField.isPure_ofHol _⟩
            · exact ⟨vclass_ofBar hW (step2_fields.1 j hj1), CVField.isPure_ofBar _⟩
          have hLW := listWeight hW (hS8_s j₀ (Or.inl rfl)) (by simp [Ls]) wt hLs
          have hW_lt : (∑ idx : Fin Ls.length, wt idx) < μ j₀ := by
            change (∑ idx : Fin 2, wt idx) < μ j₀
            have hμ0 : μ j₀ = 1 := hrec0
            rw [Fin.sum_univ_two, hμ0]
            simpa [wt] using hwt_lt
          exact hLW.2.2.1 hW_lt
      · by_cases hip : i.val ≤ p
        · rw [ddbar_ofHol_ofBar_conj isOpen_unitPolydisc hS1_smooth (L_aug i) (L_aug j) zero_mem_unitPolydisc,
            hlevi_mixed_on j i hj_ge hi1 hip 0 h0_U₀, map_zero]
        · have hi_ge' : p + 1 ≤ i.val := by omega
          have hwt_lt : μ i + μ j < 1 := by
            have hi3 := hlam_ge3_tail i hi_ge'
            have hj3 := hlam_ge3_tail j hj_ge
            have hμi : μ i ≤ (3 : ℝ)⁻¹ := by
              change listRecip n Λ_ext i ≤ (3 : ℝ)⁻¹
              rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ_mem) i]
              exact inv_anti₀ (by norm_num) hi3
            have hμj : μ j ≤ (3 : ℝ)⁻¹ := by
              change listRecip n Λ_ext j ≤ (3 : ℝ)⁻¹
              rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ_mem) j]
              exact inv_anti₀ (by norm_num) hj3
            linarith
          let Ls : _root_.List (CVField n) := [CVField.ofHol (L_aug i), CVField.ofBar (L_aug j)]
          let wt : Fin Ls.length → ℝ := fun idx => if idx.val = 0 then μ i else μ j
          have hLs : ∀ idx : Fin Ls.length, Ls.get idx ∈ C84.Vclass μ (wt idx) ∧ (Ls.get idx).IsPure := by
            intro idx
            fin_cases idx
            · exact ⟨vclass_ofHol (step2_fields.1 i hi1), CVField.isPure_ofHol _⟩
            · exact ⟨vclass_ofBar hW (step2_fields.1 j hj1), CVField.isPure_ofBar _⟩
          have hLW := listWeight hW (hS8_s j₀ (Or.inl rfl)) (by simp [Ls]) wt hLs
          have hW_lt : (∑ idx : Fin Ls.length, wt idx) < μ j₀ := by
            change (∑ idx : Fin 2, wt idx) < μ j₀
            have hμ0 : μ j₀ = 1 := hrec0
            rw [Fin.sum_univ_two, hμ0]
            simpa [wt] using hwt_lt
          exact hLW.2.2.1 hW_lt
    exact ⟨U₀, hU₀_open, h0_U₀, hU₀_unit, hU₀_psc, hU₀_θ, hS₁_def, hS₁_psc,
      hlevi_inv, hlevi_zero_at, hlevi_mixed_on⟩
  obtain ⟨U₀, hU₀_open, h0_U₀, hU₀_unit, hU₀_psc, hU₀_θ, hS₁_def, hS₁_psc, hlevi_inv,
    hlevi_zero_at, hlevi_mixed_on⟩ := step3_hyp1
  -- Step 4 (Hypothesis (2)): tangentiality `L_aug j (S_sys k) ≡ 0` for `k < j` and linear independence at `0`.
  have step4_hyp2 :
      (∀ k j : Fin n, W4.IsActiveSystemIdx p v k → 1 ≤ j.val → k.val < j.val →
        ∀ z ∈ U₀, (L_aug j).apply (cplx (S_sys k)) z = 0) ∧
      LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => L_aug i.1 0) := by
    have htang : ∀ k j : Fin n, W4.IsActiveSystemIdx p v k → 1 ≤ j.val → k.val < j.val →
        ∀ z ∈ U₀, (L_aug j).apply (cplx (S_sys k)) z = 0 := by
      intro k j hk hj1 hkj z hz
      by_cases hjv : j.val < v
      · simp only [L_aug, hjv, ↓reduceIte]
        exact hS5_tang j k hj1 hjv hk hkj z (hU₀_unit hz)
      · exact step2_fields.2.2.2.1 j k (Nat.le_of_not_lt hjv) hk z (hU₀_θ hz)
    have hlin : LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => L_aug i.1 0) := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      let φ : ∀ k : {j : Fin n // 1 ≤ j.val}, Cn n →ₗ[ℂ] ℂ := fun k =>
        if hk_p : k.1.val ≤ p then
          { toFun := fun ξ => C84.LeviForm S₁ 0 ξ (L_sys k.1 0)
            map_add' := fun ξ₁ ξ₂ => C84.LeviForm_add_left S₁ 0 ξ₁ ξ₂ (L_sys k.1 0)
            map_smul' := fun r ξ => by simpa using C84.LeviForm_smul_left S₁ 0 r ξ (L_sys k.1 0) }
        else if hk_v : k.1.val < v then
          { toFun := fun ξ => dAt (cplx (S_sys k.1)) 0 ξ
            map_add' := fun ξ₁ ξ₂ => by
              simp only [dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r ξ => by
              simp only [dAt_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring }
        else
          (EuclideanSpace.proj k.1 : Cn n →L[ℂ] ℂ).toLinearMap
      have hφ_tri : ∀ k i : {j : Fin n // 1 ≤ j.val}, k.1.val < i.1.val → φ k (L_aug i.1 0) = 0 := by
        intro k i hki
        dsimp only [φ]
        split_ifs with hkp hkv
        · have hk1 := k.2
          have hi1 := i.2
          have hkv' : k.1.val < v := by omega
          by_cases hiv : i.1.val < v
          · change C84.LeviForm S₁ 0 (L_aug i.1 0) (L_sys k.1 0) = 0
            rw [C84.LeviForm, ← CVField.ddbar_ofHol_ofBar]
            by_cases hip : i.1.val ≤ p
            · have hLi : L_aug i.1 = L_sys i.1 := by simp [L_aug, hiv]
              have hne : i.1 ≠ k.1 := fun h => by have := congrArg Fin.val h; omega
              rw [hLi]
              exact hS5_orth i.1 k.1 hk1 hkp hi1 hiv hne 0 zero_mem_unitPolydisc
            · have hLk : L_aug k.1 = L_sys k.1 := by simp [L_aug, hkv']
              rw [← hLk]
              exact hlevi_zero_at i.1 k.1 hi1 hk1 (Or.inl (by omega))
          · change C84.LeviForm S₁ 0 (L_aug i.1 0) (L_sys k.1 0) = 0
            rw [C84.LeviForm, ← CVField.ddbar_ofHol_ofBar]
            exact step2_fields.2.2.2.2 i.1 k.1 (Nat.le_of_not_lt hiv) hk1 hkp 0 h0_U_θ
        · have hk_act : W4.IsActiveSystemIdx p v k.1 := Or.inr ⟨by omega, hkv⟩
          have happ := htang k.1 i.1 hk_act i.2 hki 0 h0_U₀
          change dAt (cplx (S_sys k.1)) 0 (L_aug i.1 0) = 0
          simpa [VField.apply_eq_dzDir, ← dAt_eq_dzDir] using happ
        · have hiv : v ≤ i.1.val := by omega
          have hkv' : v ≤ k.1.val := by omega
          have hne : k.1 ≠ i.1 := fun h => by have := congrArg Fin.val h; omega
          exact (step2_fields.2.2.1 i.1 hiv 0 h0_U_θ).2 k.1 hne hkv'
      have hφ_diag : ∀ k : {j : Fin n // 1 ≤ j.val}, φ k (L_aug k.1 0) ≠ 0 := by
        intro k
        have hK0_pos : 0 < (K 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK.2)
        dsimp only [φ]
        split_ifs with hkp hkv
        · have hkv' : k.1.val < v := by omega
          have hLk : L_aug k.1 = L_sys k.1 := by simp [L_aug, hkv']
          change C84.LeviForm S₁ 0 (L_aug k.1 0) (L_sys k.1 0) ≠ 0
          rw [C84.LeviForm, hLk, ← CVField.ddbar_ofHol_ofBar]
          have hre := hS4_levi k.1 k.2 hkp
          intro h0
          have hre0 : (CVField.ddbar (cplx S₁) (CVField.ofHol (L_sys k.1))
              (CVField.ofBar (L_sys k.1)) 0).re = 0 := by rw [h0, Complex.zero_re]
          linarith
        · have hLk : L_aug k.1 = L_sys k.1 := by simp [L_aug, hkv]
          have hpiv := hS7_piv k.1 (by omega) hkv
          change dAt (cplx (S_sys k.1)) 0 (L_aug k.1 0) ≠ 0
          rw [hLk, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
          intro h0
          rw [h0, norm_zero] at hpiv
          linarith
        · have hkv' : v ≤ k.1.val := by omega
          have h1 := (step2_fields.2.2.1 k.1 hkv' 0 h0_U_θ).1
          change L_aug k.1 0 k.1 ≠ 0
          change (L_aug k.1).coeff k.1 0 ≠ 0
          rw [h1]
          exact one_ne_zero
      have hzero_aux : ∀ m : ℕ, ∀ k : {j : Fin n // 1 ≤ j.val}, k.1.val = m → c k = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro k hkm
          have hmap : φ k (∑ i : {j : Fin n // 1 ≤ j.val}, c i • L_aug i.1 0) = 0 := by
            rw [hsum, map_zero]
          rw [map_sum] at hmap
          have hsum_k :
              (∑ i : {j : Fin n // 1 ≤ j.val}, φ k (c i • L_aug i.1 0)) =
                c k * φ k (L_aug k.1 0) := by
            refine (Finset.sum_eq_single k (fun i _ hik => ?_)
              (fun hmem => absurd (Finset.mem_univ k) hmem)).trans ?_
            · rw [LinearMap.map_smul, smul_eq_mul]
              rcases lt_trichotomy i.1.val k.1.val with hilt | hieq | higt
              · have hci : c i = 0 := ih i.1.val (by omega) i rfl
                rw [hci, zero_mul]
              · exact False.elim (hik (Subtype.ext (Fin.ext hieq)))
              · rw [hφ_tri k i higt, mul_zero]
            · rw [LinearMap.map_smul, smul_eq_mul]
          rw [hsum_k] at hmap
          exact (mul_eq_zero.mp hmap).resolve_right (hφ_diag k)
      intro k
      exact hzero_aux k.1.val k rfl
    exact ⟨htang, hlin⟩
  -- Step 5 (Hypotheses (3) and (3')): `Λ_c84 ∈ Γ_{n,v+1}` standard, word properties, `S_j = ε_j ℒ'_j ∂S_1`, pivot `(L_j S_j)(0) ≠ 0`.
  have step5_hyp3 :
      Λ_c84.InGammaNV (v + 1) ∧
      C84.IsStandardWeight p Λ_c84 ∧
      (∀ j : Fin n, p + 1 ≤ j.val → j.val < v → D_aug.c j = Λ_c84.toRealTuple j) ∧
      (∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
        (D_aug.w j).IsStepWord p j ∧
        (D_aug.w j).IsOrdered ∧
        (D_aug.w j).head?.map Prod.fst = some j ∧
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
          ((D_aug.w j).countIdx k : ℝ) * Λ_c84.recip k) = 1) ∧
      (∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
        C84.evalListD (cplx S₁) (C84.Word.realize D_aug.L (D_aug.w j)) 0 ≠ 0) ∧
      (∀ j : Fin n, p + 1 ≤ j.val → j.val < v → ∀ z ∈ U₀,
        D_aug.r j z = C84.realPartChoice (D_aug.useIm j)
          (C84.evalListD (cplx S₁) (C84.Word.realize D_aug.L (D_aug.w j).tail) z)) ∧
      (∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
        (D_aug.L j).apply (cplx (D_aug.r j)) 0 ≠ 0) := by
    refine ⟨hΛ_inGammaNV, hΛ_std, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _ _
      exact hΛ_real.symm ▸ rfl
    · intro j hj1 hjv
      have hlen3 := hS6_len j hj1 hjv
      have halpha := hS6_alpha j hj1 hjv
      have hbeta := hS6_beta j hj1 hjv
      have hgamma := hS6_gamma j hj1 hjv
      have hhead : (w_sys j).head?.map Prod.fst = some j := by
        cases hw : w_sys j with
        | nil =>
          rw [hw] at hlen3
          simp at hlen3
        | cons xb tl =>
          have hxb_in : xb ∈ w_sys j := by rw [hw]; simp
          have hxb_le : xb.1.val ≤ j.val := (halpha.2 xb hxb_in).2
          have hj_mem : j ∈ ((xb :: tl).map Prod.fst) := by
            by_contra hnot
            have h0 : C84.Word.countIdx (xb :: tl) j = 0 :=
              countIdx_eq_zero_of_forall_ne_aux fun x hx hxj =>
                hnot (_root_.List.mem_map.mpr ⟨x, hx, hxj⟩)
            have hcnt := hgamma.1
            rw [hw] at hcnt
            omega
          rw [_root_.List.map_cons] at hj_mem
          have hxb_eq : xb.1 = j := by
            rcases _root_.List.mem_cons.mp hj_mem with h1 | htl_mem
            · exact h1.symm
            · have hord : (xb.1 :: tl.map Prod.fst).Pairwise (· ≥ ·) := by
                rw [← _root_.List.map_cons, ← hw]; exact hbeta
              have hxb_ge : xb.1 ≥ j := (_root_.List.pairwise_cons.mp hord).1 j htl_mem
              exact Fin.le_antisymm (Fin.le_def.mpr hxb_le) hxb_ge
          simp [hxb_eq]
      have hsum_eq :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
            ((w_sys j).countIdx k : ℝ) * Λ_c84.recip k) = 1 := by
        rw [Finset.sum_filter, hΛ_recip]
        calc (∑ k : Fin n, if p + 1 ≤ k.val ∧ k.val ≤ j.val then
              ((w_sys j).countIdx k : ℝ) * μ k else 0)
            = ∑ k : Fin n, if p + 1 ≤ k.val ∧ k ≤ j then
                ((w_sys j).countIdx k : ℝ) / Λ_ext.getD k.val 0 else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : p + 1 ≤ k.val ∧ k.val ≤ j.val
              · have hk' : p + 1 ≤ k.val ∧ k ≤ j := ⟨hk.1, Fin.le_def.mpr hk.2⟩
                have hk_len : k.val < Λ_ext.length := by rw [hΛ_len]; omega
                have hget : Λ_ext.getD k.val 0 = Λ_ext[k.val]'hk_len := by simp [hk_len]
                have hμk : μ k = (Λ_ext.getD k.val 0)⁻¹ := by
                  change listRecip n Λ_ext k = _
                  rw [listRecip_of_lt Λ_ext hk_len, hget]
                simp only [hk, hk', hμk, div_eq_mul_inv]
              · have hk' : ¬ (p + 1 ≤ k.val ∧ k ≤ j) := fun h => hk ⟨h.1, Fin.le_def.mp h.2⟩
                rw [ite_eq_right hk', ite_eq_right hk]
          _ = 1 := hgamma.2
      exact ⟨halpha, hbeta, hhead, hsum_eq⟩
    · intro j hj1 hjv
      have hreal : C84.Word.realize D_aug.L (w_sys j) = C84.Word.realize L_sys (w_sys j) := by
        refine realize_congr_aux fun x hx => ?_
        have hxv : x.1.val < v := lt_of_le_of_lt ((hS6_alpha j hj1 hjv).2 x hx).2 hjv
        simp [D_aug, L_aug, hxv]
      have hPure : C84.IsPureFieldList (unitPolydisc n) (C84.Word.realize L_sys (w_sys j)) := by
        refine isPureFieldList_of_realize_aux (by have := hS6_len j hj1 hjv; omega) fun x hx => ?_
        rcases (hS6_alpha j hj1 hjv).2 x hx with ⟨hx1, hxj⟩
        exact hL_smooth x.1 (by omega) (by omega)
      have hTan : ∀ Z ∈ C84.Word.realize L_sys (w_sys j),
          (Z.IsHol → ∀ z ∈ unitPolydisc n, Z.apply (cplx S₁) z = 0) ∧
          (Z.IsAntiHol → ∀ z ∈ unitPolydisc n, Z.conjugate.apply (cplx S₁) z = 0) := by
        refine tangent_of_realize_aux fun x hx z hz => ?_
        rcases (hS6_alpha j hj1 hjv).2 x hx with ⟨hx1, hxj⟩
        exact hS5_tang x.1 j₀ (by omega) (by omega) (Or.inl rfl)
          (Fin.lt_def.mpr (by change 0 < x.1.val; omega)) z hz
      rw [hreal, step1_comm isOpen_unitPolydisc Set.Subset.rfl _ hPure hTan 0 zero_mem_unitPolydisc]
      have hamp := hS6_amp j hj1 hjv
      have hK0_pos : 0 < (K 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK.2)
      exact norm_pos_iff.mp (lt_of_lt_of_le hK0_pos hamp)
    · intro j hj1 hjv z hz
      have hlen3 := hS6_len j hj1 hjv
      have htl_len : 2 ≤ (w_sys j).tail.length := by
        rw [_root_.List.length_tail]; omega
      have htl_mem : ∀ x ∈ (w_sys j).tail, x ∈ w_sys j :=
        fun x hx => _root_.List.mem_of_mem_tail hx
      have hreal : C84.Word.realize D_aug.L (w_sys j).tail =
          C84.Word.realize L_sys (w_sys j).tail := by
        refine realize_congr_aux fun x hx => ?_
        have hxv : x.1.val < v :=
          lt_of_le_of_lt ((hS6_alpha j hj1 hjv).2 x (htl_mem x hx)).2 hjv
        simp [D_aug, L_aug, hxv]
      have hPure : C84.IsPureFieldList (unitPolydisc n) (C84.Word.realize L_sys (w_sys j).tail) := by
        refine isPureFieldList_of_realize_aux htl_len fun x hx => ?_
        rcases (hS6_alpha j hj1 hjv).2 x (htl_mem x hx) with ⟨hx1, hxj⟩
        exact hL_smooth x.1 (by omega) (by omega)
      have hTan : ∀ Z ∈ C84.Word.realize L_sys (w_sys j).tail,
          (Z.IsHol → ∀ w ∈ unitPolydisc n, Z.apply (cplx S₁) w = 0) ∧
          (Z.IsAntiHol → ∀ w ∈ unitPolydisc n, Z.conjugate.apply (cplx S₁) w = 0) := by
        refine tangent_of_realize_aux fun x hx w hw => ?_
        rcases (hS6_alpha j hj1 hjv).2 x (htl_mem x hx) with ⟨hx1, hxj⟩
        exact hS5_tang x.1 j₀ (by omega) (by omega) (Or.inl rfl)
          (Fin.lt_def.mpr (by change 0 < x.1.val; omega)) w hw
      rw [hreal, step1_comm isOpen_unitPolydisc Set.Subset.rfl _ hPure hTan z (hU₀_unit hz)]
      exact hS6_xii j hj1 hjv z (hU₀_unit hz)
    · intro j hj1 hjv
      have hLj : D_aug.L j = L_sys j := by simp [D_aug, L_aug, hjv]
      rw [hLj]
      have hpiv := hS7_piv j hj1 hjv
      have hK0_pos : 0 < (K 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK.2)
      exact norm_pos_iff.mp (lt_of_lt_of_le hK0_pos hpiv)
  -- Step 6 (Hypothesis (4)): sub-weight-1 ordered `[p+2, n]`-words vanish at `0`.
  have step6_hyp4 :
      ∀ w : C84.Word n,
        w.IsRangeWord (p + 1) (n - 1) →
        w.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λ_c84.recip k) < 1 →
        C84.evalListD (cplx S₁) (C84.Word.realize D_aug.L w) 0 = 0 := by
    intro w hrng _ hwt_lt
    have hPure : C84.IsPureFieldList U₀ (C84.Word.realize D_aug.L w) := by
      refine isPureFieldList_of_realize_aux hrng.1 fun x hx => ?_
      have hx1 : 1 ≤ x.1.val := by have := (hrng.2 x hx).1; omega
      by_cases hxv : x.1.val < v
      · simp only [D_aug, L_aug, hxv, ↓reduceIte]
        exact (hL_smooth x.1 hx1 hxv).mono hU₀_unit
      · change ContDiffOn ℝ ∞ (L_aug x.1) U₀
        exact (step2_fields.2.1 x.1 (Nat.le_of_not_lt hxv)).mono hU₀_θ
    have hTan : ∀ Z ∈ C84.Word.realize D_aug.L w,
        (Z.IsHol → ∀ z ∈ U₀, Z.apply (cplx S₁) z = 0) ∧
        (Z.IsAntiHol → ∀ z ∈ U₀, Z.conjugate.apply (cplx S₁) z = 0) := by
      refine tangent_of_realize_aux fun x hx z hz => ?_
      have hx_ge : p + 1 ≤ x.1.val := (hrng.2 x hx).1
      exact step4_hyp2.1 j₀ x.1 (Or.inl rfl) (by omega)
        (Fin.lt_def.mpr (by change 0 < x.1.val; omega)) z hz
    rw [step1_comm hU₀_open hU₀_unit _ hPure hTan 0 h0_U₀]
    let Ls : _root_.List (CVField n) := C84.Word.realize D_aug.L w
    have hLs_len : 2 ≤ Ls.length := by simpa [Ls] using hrng.1
    have hlen_eq : Ls.length = w.length := C84.Word.length_realize D_aug.L w
    let wt : Fin Ls.length → ℝ := fun i => μ (w.get ⟨i.val, i.isLt.trans_eq hlen_eq⟩).1
    have hLs : ∀ i : Fin Ls.length, Ls.get i ∈ C84.Vclass μ (wt i) ∧ (Ls.get i).IsPure := by
      intro i
      let idx : Fin w.length := ⟨i.val, i.isLt.trans_eq hlen_eq⟩
      let x := w.get idx
      have hx : x ∈ w := _root_.List.get_mem w idx
      have hx1 : 1 ≤ x.1.val := by have := (hrng.2 x hx).1; omega
      have hLx : D_aug.L x.1 ∈ C84.Vclass10 μ (μ x.1) := step2_fields.1 x.1 hx1
      have hget : Ls.get i =
          (if x.2 then CVField.ofBar (D_aug.L x.1) else CVField.ofHol (D_aug.L x.1)) := by
        change (C84.Word.realize D_aug.L w)[i.val] = _
        simp [C84.Word.realize, x, idx]
      rw [hget]
      cases x.2
      · exact ⟨vclass_ofHol hLx, CVField.isPure_ofHol _⟩
      · exact ⟨vclass_ofBar hW hLx, CVField.isPure_ofBar _⟩
    have hLW := listWeight hW (hS8_s j₀ (Or.inl rfl)) hLs_len wt hLs
    have hW_eq : (∑ i : Fin Ls.length, wt i) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λ_c84.recip k := by
      have hreidx : (∑ i : Fin Ls.length, wt i) = ∑ i : Fin w.length, μ (w.get i).1 :=
        Fintype.sum_equiv (finCongr hlen_eq) _ _ fun i => rfl
      rw [hreidx, sum_get_eq_sum_countIdx_aux w μ, Finset.sum_filter, hΛ_recip]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : p + 1 ≤ k.val
      · simp [hk]
      · have h0 : C84.Word.countIdx w k = 0 :=
          countIdx_eq_zero_of_forall_ne_aux fun x hx hxk =>
            hk (by rw [← hxk]; exact (hrng.2 x hx).1)
        simp [hk, h0]
    rw [hW_eq] at hLW
    exact hLW.2.2.1 (by rw [hrec0]; exact hwt_lt)
  -- Step 7 ((a) holds): apply `C84.thm63` to `D_aug` and extract `B_lim` with `B_lim.toBoundaryData = D_lim`.
  have step7_a :
      ∃ B_lim : C84.BoundarySystem n U₀ 0 p v,
        B_lim.toBoundaryData = D_lim ∧
        C84.commutatorMultitypeV B_lim = Λ_c84.prefixTuple v := by
    have hLj_sm : ∀ j : Fin n, 1 ≤ j.val → ContDiffOn ℝ ∞ (D_aug.L j) U₀ := by
      intro j hj1
      by_cases hjv : j.val < v
      · simp only [D_aug, L_aug, hjv, ↓reduceIte]
        exact (hL_smooth j hj1 hjv).mono hU₀_unit
      · change ContDiffOn ℝ ∞ (L_aug j) U₀
        exact (step2_fields.2.1 j (Nat.le_of_not_lt hjv)).mono hU₀_θ
    obtain ⟨B_aug, hB_aug_data, hB_aug_comm, _⟩ :=
      C84.thm63 U₀ 0 p v hpv (Nat.le_of_lt hvn) h0_U₀ Λ_c84 D_aug
        (fun k hk1 hkv => (hSi_smooth k hk1 hkv).mono hU₀_unit)
        hLj_sm
        step5_hyp3.1
        step5_hyp3.2.1
        step5_hyp3.2.2.1
        hS2_zero
        hS₁_def
        hS₁_psc
        hlevi_inv
        hlevi_zero_at
        hlevi_mixed_on
        step4_hyp2.1
        step4_hyp2.2
        step5_hyp3.2.2.2.1
        step5_hyp3.2.2.2.2.1
        step5_hyp3.2.2.2.2.2.1
        step5_hyp3.2.2.2.2.2.2
        step6_hyp4
    have hD_r : B_aug.r = D_lim.r := by
      change B_aug.toBoundaryData.r = D_aug.r
      exact congrArg BoundaryData.r hB_aug_data
    have hD_c : B_aug.c = D_lim.c := by
      change B_aug.toBoundaryData.c = D_aug.c
      exact congrArg BoundaryData.c hB_aug_data
    have hD_w : B_aug.w = D_lim.w := by
      change B_aug.toBoundaryData.w = D_aug.w
      exact congrArg BoundaryData.w hB_aug_data
    have hD_useIm : B_aug.useIm = D_lim.useIm := by
      change B_aug.toBoundaryData.useIm = D_aug.useIm
      exact congrArg BoundaryData.useIm hB_aug_data
    have hD_L_lt : ∀ j : Fin n, j.val < v → D_lim.L j = B_aug.L j := by
      intro j hjv
      have := congrFun (congrArg BoundaryData.L hB_aug_data) j
      simpa [D_aug, L_aug, D_lim, hjv] using this.symm
    have hcStar_eq : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        D_lim.cStar U₀ p k.val 0 = B_aug.toBoundaryData.cStar U₀ p k.val 0 := by
      intro k hk1 hkv
      have hcond : 0 < n ∧ k.val < n := ⟨B_aug.hn, k.isLt⟩
      have hENN : D_lim.cStarENNReal U₀ p k.val 0 =
          B_aug.toBoundaryData.cStarENNReal U₀ p k.val 0 := by
        unfold BoundaryData.cStarENNReal
        rw [dite_eq_left hcond, dite_eq_left hcond]
        refine congrArg sInf (Set.ext fun t => ?_)
        have hsec_iff : ∀ g : C84.GermConvention n U₀ 0,
            D_lim.IsSectionT U₀ p k.val B_aug.hn 0 g ↔
              B_aug.toBoundaryData.IsSectionT U₀ p k.val B_aug.hn 0 g := by
          intro g
          simp only [BoundaryData.IsSectionT, BoundaryData.SatisfiesTOn]
          constructor <;> rintro ⟨h1, h2, h3⟩
          · refine ⟨?_, ?_, ?_⟩
            · intro z hz; rw [hD_r]; exact h1 z hz
            · intro j hj1 hjp z hz
              rw [hD_r, ← hD_L_lt j (by omega)]
              exact h2 j hj1 hjp z hz
            · intro m hm1 hmk z hz
              rw [hD_r]
              exact h3 m hm1 hmk z hz
          · refine ⟨?_, ?_, ?_⟩
            · intro z hz; rw [← hD_r]; exact h1 z hz
            · intro j hj1 hjp z hz
              rw [← hD_r, hD_L_lt j (by omega)]
              exact h2 j hj1 hjp z hz
            · intro m hm1 hmk z hz
              rw [← hD_r]
              exact h3 m hm1 hmk z hz
        have hreal_eq : ∀ (w : C84.Word n) (g : C84.GermConvention n U₀ 0),
            w.IsAdmissible p ⟨k.val, k.isLt⟩ D_lim.c →
            C84.Word.realizeWith D_lim.L ⟨k.val, k.isLt⟩ g.field w =
              C84.Word.realizeWith B_aug.L ⟨k.val, k.isLt⟩ g.field w := by
          intro w g hadm
          refine realizeWith_congr_aux fun x hx _ => ?_
          have hxv : x.1.val < v := lt_of_le_of_lt (hadm.1.2 x hx).2 hkv
          exact hD_L_lt x.1 hxv
        constructor
        · rintro ⟨w, g, hord, hadm, hsec, hne, rfl⟩
          have hadm' : w.IsAdmissible p ⟨k.val, k.isLt⟩ B_aug.c := by simpa [hD_c] using hadm
          have hne' : C84.evalListD (cplx (B_aug.r ⟨0, B_aug.hn⟩))
              (C84.Word.realizeWith B_aug.L ⟨k.val, k.isLt⟩ g.field w) 0 ≠ 0 := by
            rw [hD_r, ← hreal_eq w g hadm]
            exact hne
          exact ⟨w, g, hord, hadm', (hsec_iff g).mp hsec, hne', by simp [hD_c]⟩
        · rintro ⟨w, g, hord, hadm, hsec, hne, rfl⟩
          have hadm' : w.IsAdmissible p ⟨k.val, k.isLt⟩ D_lim.c := by simpa [← hD_c] using hadm
          have hne' : C84.evalListD (cplx (D_lim.r ⟨0, B_aug.hn⟩))
              (C84.Word.realizeWith D_lim.L ⟨k.val, k.isLt⟩ g.field w) 0 ≠ 0 := by
            rw [← hD_r, hreal_eq w g hadm']
            exact hne
          exact ⟨w, g, hord, hadm', (hsec_iff g).mpr hsec, hne', by simp [hD_c]⟩
      simp only [BoundaryData.cStar, hENN]
    let B_lim : C84.BoundarySystem n U₀ 0 p v :=
      { toBoundaryData := D_lim
        hn := B_aug.hn
        hpv := B_aug.hpv
        hvn := B_aug.hvn
        hz₀ := B_aug.hz₀
        r1_def := by simpa [hD_r] using B_aug.r1_def
        r1_zero := by simpa [hD_r] using B_aug.r1_zero
        rank_eq := by simpa [hD_r] using B_aug.rank_eq
        rk_smooth := by simpa [hD_r] using B_aug.rk_smooth
        Lj_smooth := fun j hj1 hjv => by
          simpa [hD_L_lt j hjv] using B_aug.Lj_smooth j hj1 hjv
        ck_pos := by simpa [hD_c] using B_aug.ck_pos
        bs1_tang := fun j hj1 hjp z hz => by
          simpa [hD_r, hD_L_lt j (by omega)] using B_aug.bs1_tang j hj1 hjp z hz
        bs1_inv := by
          have hmat :
              (Matrix.of fun (i j : Fin p) =>
                CVField.ddbar (cplx (D_lim.r ⟨0, B_aug.hn⟩))
                  (CVField.ofHol (D_lim.L ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt)
                    (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩))
                  (CVField.ofBar (D_lim.L ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt)
                    (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩)) 0) =
              (Matrix.of fun (i j : Fin p) =>
                CVField.ddbar (cplx (B_aug.r ⟨0, B_aug.hn⟩))
                  (CVField.ofHol (B_aug.L ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt)
                    (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩))
                  (CVField.ofBar (B_aug.L ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt)
                    (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩)) 0) := by
            ext i j
            simp only [Matrix.of_apply]
            rw [← hD_r, hD_L_lt _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) hpv),
              hD_L_lt _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) hpv)]
          convert B_aug.bs1_inv using 2
        bs2_a := fun k hk1 hkv => by
          have ha := B_aug.bs2_a k hk1 hkv
          refine ⟨fun z hz => ?_, fun j hj1 hjp z hz => ?_, fun m hm1 hmk z hz => ?_⟩
          · simpa [hD_r, hD_L_lt k hkv] using ha.1 z hz
          · simpa [hD_r, hD_L_lt k hkv, hD_L_lt j (by omega)] using ha.2.1 j hj1 hjp z hz
          · simpa [hD_r, hD_L_lt k hkv] using ha.2.2 m hm1 hmk z hz
        bs2_b := fun k hk1 hkv => by
          have hb := B_aug.bs2_b k hk1 hkv
          have hreal_w : C84.Word.realize D_lim.L (D_lim.w k) =
              C84.Word.realize B_aug.L (B_aug.w k) := by
            rw [← hD_w]
            refine realize_congr_aux fun x hx => ?_
            have hxv : x.1.val < v := lt_of_le_of_lt (hb.2.2.1.1.2 x hx).2 hkv
            exact hD_L_lt x.1 hxv
          simpa [hD_r, hD_c, hD_w, hreal_w] using hb
        bs2_c := fun k hk1 hkv => by
          rw [hcStar_eq k hk1 hkv, ← hD_c]
          exact B_aug.bs2_c k hk1 hkv
        bs2_d := fun k hk1 hkv z hz => by
          have hb := B_aug.bs2_b k hk1 hkv
          have hreal_tl : C84.Word.realize D_lim.L (D_lim.w k).tail =
              C84.Word.realize B_aug.L (B_aug.w k).tail := by
            rw [← hD_w]
            refine realize_congr_aux fun x hx => ?_
            have hx_in : x ∈ B_aug.w k := _root_.List.mem_of_mem_tail hx
            have hxv : x.1.val < v := lt_of_le_of_lt (hb.2.2.1.1.2 x hx_in).2 hkv
            exact hD_L_lt x.1 hxv
          simpa [hD_r, hD_w, hD_useIm, hreal_tl] using B_aug.bs2_d k hk1 hkv z hz
        bs2_e := fun k hk1 hkv => by
          simpa [hD_r, hD_L_lt k hkv] using B_aug.bs2_e k hk1 hkv }
    have hcomm : C84.commutatorMultitypeV B_lim = Λ_c84.prefixTuple v := by
      rw [← hB_aug_comm]
      apply WeightTuple.ext
      intro i
      simp only [C84.commutatorMultitypeV_get, C84.commutatorEntry]
      split_ifs with h0 hp hv
      · rfl
      · rfl
      · have hci := congrFun hD_c ⟨i.val, Nat.lt_trans hv hvn⟩
        change ((B_lim.c ⟨i.val, Nat.lt_of_lt_of_le hv B_lim.hvn⟩ : ℝ) : WithTop ℝ) =
          ((B_aug.c ⟨i.val, Nat.lt_of_lt_of_le hv B_aug.hvn⟩ : ℝ) : WithTop ℝ)
        rw [← hci]
      · rfl
    exact ⟨B_lim, rfl, hcomm⟩
  obtain ⟨B_lim, hB_lim_data, hB_lim_comm⟩ := step7_a
  -- Step 8 ((b), `B_star`): apply `C84.prop44` to `B_lim`.
  have step8_b1 :
      ∃ B_star : C84.BoundarySystem n Set.univ 0 p v,
        B_star.toBoundaryData = C84.truncation Λ_c84 D_lim ∧
        B_star ∈ C84.HomogeneousSystem p v Λ_c84 ∧
        C84.commutatorMultitypeV B_star = Λ_c84.prefixTuple v ∧
        IsPshOn Set.univ B_star.r1 := by
    have h1 : Λ_c84 ⟨0, B_lim.hn⟩ = 1 := hΛ_std.hasBaseWeights.1 B_lim.hn
    have h2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ_c84 j = 2 := hΛ_std.hasBaseWeights.2
    have h3 : ∀ i : Fin n, p + 1 ≤ i.val → (3 : WithTop ℝ) ≤ Λ_c84 i :=
      fun i hi => hΛ_std.three_le hi
    have hA : B_lim ∈ C84.AclassSystem U₀ p v Λ_c84 := by
      refine ⟨hΛ_std.hasBaseWeights, ?_, ?_⟩
      · have hr0 : B_lim.r ⟨0, B_lim.hn⟩ = S_sys j₀ :=
          congrFun (congrArg BoundaryData.r hB_lim_data) ⟨0, B_lim.hn⟩
        rw [hr0, hΛ_recip]
        exact hS8_s j₀ (Or.inl rfl)
      · intro k hk1 hkv
        have hrk : B_lim.r k = S_sys k :=
          congrFun (congrArg BoundaryData.r hB_lim_data) k
        rw [hrk, hΛ_recip]
        exact hS8_s k (Or.inr ⟨hk1, hkv⟩)
    obtain ⟨B_star, hB_star_data, hB_star_homog, hB_star_comm, _, _, hB_star_psc⟩ :=
      C84.prop44 B_lim Λ_c84 hΛ_fin (fun _ => hΛ_inGammaNV) h1 h2 h3 hA hB_lim_comm
    have hpsc : LeviPscNear U₀ B_lim.r1 0 := by
      have hr1 : B_lim.r1 = S₁ := by
        unfold BoundarySystem.r1
        exact congrFun (congrArg BoundaryData.r hB_lim_data) ⟨0, B_lim.hn⟩
      rwa [hr1]
    exact ⟨B_star, hB_lim_data ▸ hB_star_data, hB_star_homog, hB_star_comm, (hB_star_psc hpsc).1⟩
  obtain ⟨B_star, hB_star_data, hB_star_homog, hB_star_comm, hB_star_psh⟩ := step8_b1
  have hNormRes := normalization hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3
    hS1_smooth hSi_smooth hL_smooth hS2_zero hS2_R1' hS3_Rk'
    hS5_tang hS5_orth hS6_len hS6_alpha hS6_beta hS6_gamma hS6_xii hS8_s hS8_b
  have hΦ'_bi : IsBiholomorphOn Φ' Set.univ Set.univ := hNormRes.2.2.1
  have hΦ'_zero : Φ' 0 = 0 := hNormRes.2.2.2.2.2.1
  have hΦ'_mem : Φ' ∈ Λ_c84.kmaps := hNormRes.2.2.2.2.2.2.1
  -- Step 9 ((b), `B_norm`): apply `normalization` and `C84.lem52` to `B_star` along `Φ'`.
  have step9_b2 :
      ∃ B_norm : C84.BoundarySystem n Set.univ 0 p v,
        B_norm.toBoundaryData = B_star.toBoundaryData.pullback Φ' ∧
        B_norm ∈ C84.HomogeneousSystem p v Λ_c84 ∧
        C84.commutatorMultitypeV B_norm = Λ_c84.prefixTuple v ∧
        IsPshOn Set.univ B_norm.r1 := by
    obtain ⟨B_norm, hB_norm_data, hB_norm_homog, hB_norm_commFull, _, hB_norm_psh⟩ :=
      (C84.lem52 hΛ_fin hΛ_std.hasBaseWeights).1 B_star hB_star_homog Φ' hΦ'_mem
    have hB_norm_comm : C84.commutatorMultitypeV B_norm = Λ_c84.prefixTuple v := by
      rw [← hB_star_comm]
      apply WeightTuple.ext
      intro i
      have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, Nat.lt_trans i.isLt hvn⟩)
        hB_norm_commFull
      simpa [C84.commutatorMultitypeV_get, C84.commutatorMultitype_get] using hget
    exact ⟨B_norm, hB_norm_data, hB_norm_homog, hB_norm_comm, hB_norm_psh hB_star_psh⟩
  obtain ⟨B_norm, hB_norm_data, hB_norm_homog, hB_norm_comm, hB_norm_psh⟩ := step9_b2
  -- Step 10 ((c)): `B_norm` is normalized.
  have step10_c : C84.Normalized p v B_norm.toBoundaryData := by
    rw [hB_norm_data, hB_star_data]
    exact hNormRes.2.2.2.2.2.2.2.2.2.1
  -- Step 11 ((d), homogeneous fields in `𝒯_{v+1}`): pull back `X` to `B_star` and identify with `L*_c`.
  have step11_Tv1 :
      ∀ (X : VField n),
        X ∈ C84.HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) →
        B_norm.toBoundaryData.SatisfiesTOn p v B_norm.hn Set.univ X →
        ∃ (X_star : VField n) (c : Cn n),
          VField.pullback Φ' X_star = X ∧
          (∀ j : Fin n, j.val < v → c j = 0) ∧
          X_star = truncVF10List Λ_ext (listRecip n Λ_ext ⟨v, hvn⟩) (L_lim c) := by
    intro X hX_hom hX_T
    let W : C84.W2.CnWeight n := C84.W2.CnWeight.ofWeight hΛ_fin
    have hΦ'W : Φ' ∈ W.kmaps := by rwa [C84.W2.CnWeight.kmaps_ofWeight]
    obtain ⟨hBij, hΨW⟩ := (C84.lem51 W).2 Φ' hΦ'W
    let Ψ : Cn n → Cn n := kmapInvCn Φ'
    have hΨ_mem : Ψ ∈ Λ_c84.kmaps := by rwa [C84.W2.CnWeight.kmaps_ofWeight] at hΨW
    have hLeft : ∀ w : Cn n, Ψ (Φ' w) = w := kmapInvCn_apply_self hBij
    have hRight : ∀ z : Cn n, Φ' (Ψ z) = z := apply_kmapInvCn_self hBij
    let X_star : VField n := VField.pullback Ψ X
    have hpull_X : VField.pullback Φ' X_star = X := by
      funext y
      exact VField.pullback_inv_cancel isOpen_univ isOpen_univ
        (C84.Kmaps.differentiable hΦ'_mem).differentiableOn
        (C84.Kmaps.differentiable hΨ_mem).differentiableOn
        (Set.mapsTo_univ Φ' Set.univ) (Set.mapsTo_univ Ψ Set.univ)
        (fun u _ => hLeft u) (fun z _ => hRight z) X (Set.mem_univ y)
    have hX_star_hom : X_star ∈ C84.HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) :=
      hclassVF10_pullback_kmaps_aux hΛ_fin hΨ_mem hX_hom
    have hX_star_T : B_star.toBoundaryData.SatisfiesTOn p v B_star.hn Set.univ X_star := by
      have hr0_cplx : ContDiffOn ℝ ∞ (cplx (B_star.r ⟨0, B_star.hn⟩)) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn B_star.r1_def.smooth
      have hr0_pull : cplx (B_norm.r ⟨0, B_norm.hn⟩) = cplx (B_star.r ⟨0, B_star.hn⟩) ∘ Φ' := by
        rw [congrArg BoundaryData.r hB_norm_data]; rfl
      have hLj_pull : ∀ j : Fin n, B_norm.L j = VField.pullback Φ' (B_star.L j) := by
        intro j; rw [congrArg BoundaryData.L hB_norm_data]; rfl
      have hrk_pull : ∀ k : Fin n, cplx (B_norm.r k) = cplx (B_star.r k) ∘ Φ' := by
        intro k; rw [congrArg BoundaryData.r hB_norm_data]; rfl
      refine ⟨fun z _ => ?_, fun j hj1 hjp z _ => ?_, fun k hk1 hkv z _ => ?_⟩
      · let y : Cn n := Ψ z
        have hy : Φ' y = z := hRight z
        have hr_diff : DifferentiableAt ℝ (cplx (B_star.r ⟨0, B_star.hn⟩)) (Φ' y) :=
          (hr0_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
        rw [← hy, ← VField.pullback_apply hΦ'_bi X_star (Set.mem_univ y) hr_diff, hpull_X, ← hr0_pull]
        exact hX_T.1 y (Set.mem_univ y)
      · let y : Cn n := Ψ z
        have hy : Φ' y = z := hRight z
        have hr_c2 : ContDiffAt ℝ 2 (cplx (B_star.r ⟨0, B_star.hn⟩)) (Φ' y) :=
          (hr0_cplx.of_le (by simp)).contDiffAt Filter.univ_mem
        rw [← hy, ← CVField.pullback_ddbar hΦ'_bi _ _ (Set.mem_univ y) hr_c2,
          CVField.pullback_ofHol, hpull_X, CVField.pullback_ofBar, ← hr0_pull, ← hLj_pull j]
        exact hX_T.2.1 j hj1 hjp y (Set.mem_univ y)
      · let y : Cn n := Ψ z
        have hy : Φ' y = z := hRight z
        have hrk_cplx : ContDiffOn ℝ ∞ (cplx (B_star.r k)) Set.univ :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (B_star.rk_smooth k hk1 hkv)
        have hr_diff : DifferentiableAt ℝ (cplx (B_star.r k)) (Φ' y) :=
          (hrk_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
        rw [← hy, ← VField.pullback_apply hΦ'_bi X_star (Set.mem_univ y) hr_diff, hpull_X, ← hrk_pull k]
        exact hX_T.2.2 k hk1 hkv y (Set.mem_univ y)
    have hSr_eq : ∀ i : Fin n, B_star.r i = fun w =>
        (truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i)) w).re := by
      intro i
      rw [congrArg BoundaryData.r hB_star_data]
      change truncFunR Λ_c84 D_lim i = _
      funext w
      simp only [truncFunR, truncPolyR, truncFnList, C84.piFn, hΛ_recip]
      rfl
    have hSL_eq : ∀ j : Fin n, B_star.L j =
        truncVF10List Λ_ext (listRecip n Λ_ext j) (L_sys j) := by
      intro j
      rw [congrArg BoundaryData.L hB_star_data]
      change truncSpecialField Λ_c84 D_lim j = _
      simp only [truncSpecialField, truncVF10List, hΛ_recip]
      rfl
    have hX_star_hom' : X_star ∈ C84.HclassVF10 (listRecip n Λ_ext) (listRecip n Λ_ext ⟨v, hvn⟩) := by
      change X_star ∈ C84.HclassVF10 μ (μ ⟨v, hvn⟩)
      rwa [← hΛ_recip]
    have hX_star_S : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w : Cn n, X_star.apply (cplx (fun z =>
          (truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i)) z).re)) w = 0 := by
      intro i hi w
      rw [← hSr_eq i]
      rcases hi with hi0 | ⟨hi1, hiv⟩
      · have hi_eq : i = ⟨0, B_star.hn⟩ := Fin.ext hi0
        rw [hi_eq]
        exact hX_star_T.1 w (Set.mem_univ w)
      · exact hX_star_T.2.2 i hi1 hiv w (Set.mem_univ w)
    have hX_star_dd : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w : Cn n,
          CVField.ddbar (cplx (fun z =>
            (truncFnList Λ_ext (listRecip n Λ_ext j₀) (cplx (S_sys j₀)) z).re))
            (CVField.ofHol X_star)
            (CVField.ofBar (truncVF10List Λ_ext (listRecip n Λ_ext j) (L_sys j))) w = 0 := by
      intro j hj1 hjp w
      rw [← hSr_eq j₀, ← hSL_eq j]
      exact hX_star_T.2.1 j hj1 hjp w (Set.mem_univ w)
    obtain ⟨c, hc_lt, _, hX_star_eq⟩ := hLF.2.2 X_star hX_star_hom' hX_star_S hX_star_dd
    exact ⟨X_star, c, hpull_X, hc_lt, hX_star_eq⟩
  -- Steps 12-13 ((d), weight-1 values): `WeightOneHomogListsVanishDdbar` via scaling, `naturality`, `listWeight`, `h75`.
  have step12_13_wt1 : WeightOneHomogListsVanishDdbar p v Λ_c84 B_norm.toBoundaryData := by
    have hTS := truncatedStructure hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3
      hS1_smooth hSi_smooth hL_smooth hS2_zero hS2_R1' hS3_Rk' hS5_tang hS5_orth
      hS6_len hS6_alpha hS6_beta hS6_gamma hS6_xii hS8_s hS8_b
    have hS_star_cplx : cplx B_star.r1 = truncFn μ (μ j₀) (cplx S₁) := by
      have hSr0 : B_star.r1 = fun w =>
          (truncFnList Λ_ext (listRecip n Λ_ext j₀) (cplx (S_sys j₀)) w).re := by
        unfold BoundarySystem.r1
        rw [congrArg BoundaryData.r hB_star_data]
        funext w
        simp only [C84.truncation_r, truncFunR, truncPolyR, truncFnList, C84.piFn, hΛ_recip]
        rfl
      rw [hSr0]
      exact hTS.1 j₀ (Or.inl rfl)
    have hB_star_L : ∀ j : Fin n, B_star.L j = truncVF10 μ (μ j) (L_sys j) := by
      intro j
      rw [congrArg BoundaryData.L hB_star_data]
      simp only [C84.truncation_L, C84.truncSpecialField, truncVF10, hΛ_recip]
      rfl
    intro hv w X hlen hord hadm hcVal hX_hom hX_T
    obtain ⟨X_star, c, hpull_X, hc_lt, hX_star_eq⟩ := step11_Tv1 X hX_hom hX_T
    have hX_star_hom : X_star ∈ C84.HclassVF10 μ (μ ⟨v, hvn⟩) := by
      rw [hX_star_eq]
      have hmem := C84.piVF10_mem_HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) (L_lim c)
      rw [hΛ_recip] at hmem
      exact hmem
    have hPure_star : C84.IsPureFieldList Set.univ (C84.Word.realizeWith B_star.L ⟨v, hv⟩ X_star w) := by
      refine isPureFieldList_of_realize_aux hlen fun x hx => ?_
      rcases hadm.1.2 x hx with ⟨hx1, hxv_le⟩
      change p + 1 ≤ x.1.val at hx1
      change x.1.val ≤ v at hxv_le
      by_cases hxv : x.1 = ⟨v, hv⟩
      · simp only [hxv, Function.update_self]
        exact contDiffOn_of_mem_HclassVF10_aux hX_star_hom
      · simp only [Function.update_of_ne hxv]
        have hx_lt : x.1.val < v := by
          have hne : x.1.val ≠ v := fun h => hxv (Fin.ext h)
          omega
        exact B_star.Lj_smooth x.1 (by omega) hx_lt
    have hreal_pull :
        C84.Word.realizeWith B_norm.L ⟨v, hv⟩ X w =
          (C84.Word.realizeWith B_star.L ⟨v, hv⟩ X_star w).map (CVField.pullback Φ') := by
      have hBL : B_norm.L = fun j => VField.pullback Φ' (B_star.L j) := by
        rw [congrArg BoundaryData.L hB_norm_data]; rfl
      have hupd : Function.update (fun j => VField.pullback Φ' (B_star.L j)) ⟨v, hv⟩
          (VField.pullback Φ' X_star) =
          fun j => VField.pullback Φ' (Function.update B_star.L ⟨v, hv⟩ X_star j) := by
        funext j
        by_cases hj : j = ⟨v, hv⟩
        · subst hj; simp
        · simp [hj]
      unfold C84.Word.realizeWith C84.Word.realize
      rw [hBL, ← hpull_X, hupd, _root_.List.map_map]
      refine _root_.List.map_congr_left fun ⟨x1, xb2⟩ _ => ?_
      cases xb2 <;> simp
    have hr1_pull : cplx B_norm.r1 = cplx B_star.r1 ∘ Φ' := by
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hB_norm_data]
      rfl
    have hr1_cplx : ContDiffOn ℝ ∞ (cplx B_star.r1) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn B_star.r1_def.smooth
    have hNat := naturality.1 hΦ'_bi hr1_cplx hPure_star 0 (Set.mem_univ 0)
    rw [hΦ'_zero] at hNat
    change C84.evalListDdbar (cplx B_norm.r1)
      (C84.Word.realizeWith B_norm.L ⟨v, hv⟩ X w) 0 = 0
    rw [hr1_pull, hreal_pull, hNat]
    by_cases hc0 : c = 0
    · have hX_star_zero : X_star = 0 := by
        have huniq := (hLF.2.1 0).2.2.2.2.2.1 0
          (fun s _ _ => by simp)
          (fun i _ _ => by simp [VField.apply_def])
          (fun j _ _ _ => by simp [CVField.ddbar, leviAt_def])
        rw [hX_star_eq, hc0]
        exact huniq.symm
      obtain ⟨x, hx, hxv⟩ := exists_mem_of_one_le_countIdx_aux hadm.2.1
      have h0_mem : (⟨0, 0⟩ : CVField n) ∈ C84.Word.realizeWith B_star.L ⟨v, hv⟩ X_star w := by
        unfold C84.Word.realizeWith C84.Word.realize
        refine _root_.List.mem_map.mpr ⟨x, hx, ?_⟩
        rw [hxv, Function.update_self, hX_star_zero]
        cases x.2 <;> rfl
      exact evalListDdbar_eq_zero_of_zero_mem_aux (cplx B_star.r1) _ h0_mem 0
    · let r : ℝ := ‖c‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hc0
      let θ : Cn n := ((r⁻¹ : ℝ) : ℂ) • c
      have hθ_lt : ∀ j : Fin n, j.val < v → θ j = 0 := fun j hj => by
        simp [θ, hc_lt j hj]
      have hθ_norm : ‖θ‖ = 1 := by
        dsimp only [θ]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      let L_star_θ : VField n := truncVF10List Λ_ext (listRecip n Λ_ext ⟨v, hvn⟩) (L_lim θ)
      have hX_star_smul : X_star = (r : ℂ) • L_star_θ := by
        have hLθ := hLF.2.1 θ
        have huniq := (hLF.2.1 c).2.2.2.2.2.1 ((r : ℂ) • L_star_θ)
          (fun s hsv w => by
            change (r : ℂ) * L_star_θ.coeff s w = c s
            rw [hLθ.2.2.1 s hsv w]
            dsimp only [θ]
            simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul])
          (fun i hi w => by
            have happ : ∀ f : Cn n → ℂ, ((r : ℂ) • L_star_θ).apply f w =
                (r : ℂ) * L_star_θ.apply f w := fun f => by
              simp only [VField.apply_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
                mul_assoc, ← Finset.mul_sum]
            change ((r : ℂ) • L_star_θ).apply _ w = 0
            rw [happ _]
            dsimp only
            rw [hLθ.2.2.2.1 i hi w, mul_zero])
          (fun j hj1 hjp w => by
            have hdd : ∀ (f : Cn n → ℂ) (Y : VField n),
                CVField.ddbar f (CVField.ofHol ((r : ℂ) • L_star_θ)) (CVField.ofBar Y) w =
                  (r : ℂ) * CVField.ddbar f (CVField.ofHol L_star_θ) (CVField.ofBar Y) w :=
              fun f Y => by rw [← scaleRealCV_ofHol_aux, scaleRealCV_ddbar_left_aux]
            rw [hdd _ _]
            dsimp only
            rw [hLθ.2.2.2.2.1 j hj1 hjp w, mul_zero])
        rw [hX_star_eq]
        exact huniq.symm
      rw [hX_star_smul, evalListDdbar_realizeWith_smul_real_aux]
      let Ls : _root_.List (CVField n) := C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w
      have hLs_len : 2 ≤ Ls.length := by simpa [Ls] using hlen
      have hlen_eq : Ls.length = w.length := C84.Word.length_realize _ w
      let wt : Fin Ls.length → ℝ := fun i => μ (w.get ⟨i.val, i.isLt.trans_eq hlen_eq⟩).1
      have hL_θ_mem : L_lim θ ∈ C84.Vclass10 μ (μ ⟨v, hvn⟩) := (hLF.2.1 θ).1
      have hLs_mem : ∀ i : Fin Ls.length, Ls.get i ∈ C84.Vclass μ (wt i) ∧ (Ls.get i).IsPure := by
        intro i
        let idx : Fin w.length := ⟨i.val, i.isLt.trans_eq hlen_eq⟩
        let x := w.get idx
        have hx : x ∈ w := _root_.List.get_mem w idx
        rcases hadm.1.2 x hx with ⟨hx1, hxv_le⟩
        change p + 1 ≤ x.1.val at hx1
        change x.1.val ≤ v at hxv_le
        have hLx : sharpFieldOf v L_sys (L_lim θ) x.1 ∈ C84.Vclass10 μ (wt i) := by
          change sharpFieldOf v L_sys (L_lim θ) x.1 ∈ C84.Vclass10 μ (μ x.1)
          by_cases hxv : x.1.val = v
          · have hxeq : x.1 = ⟨v, hvn⟩ := Fin.ext hxv
            have hsh : sharpFieldOf v L_sys (L_lim θ) x.1 = L_lim θ := ite_eq_left hxv
            rw [hsh, hxeq]
            exact hL_θ_mem
          · have hx_lt : x.1.val < v := by omega
            have hsh : sharpFieldOf v L_sys (L_lim θ) x.1 = L_sys x.1 := ite_eq_right hxv
            rw [hsh]
            exact hS8_b x.1 (by omega) hx_lt
        have hget : Ls.get i =
            (if x.2 then CVField.ofBar (sharpFieldOf v L_sys (L_lim θ) x.1)
              else CVField.ofHol (sharpFieldOf v L_sys (L_lim θ) x.1)) := by
          change (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w)[i.val] = _
          simp [C84.Word.realize, x, idx]
        rw [hget]
        cases x.2
        · exact ⟨vclass_ofHol hLx, CVField.isPure_ofHol _⟩
        · exact ⟨vclass_ofBar hW hLx, CVField.isPure_ofBar _⟩
      have hLW := listWeight hW (hS8_s j₀ (Or.inl rfl)) hLs_len wt hLs_mem
      have hLsStar_eq :
          (_root_.List.ofFn fun i : Fin Ls.length => truncVF μ (wt i) (Ls.get i)) =
            C84.Word.realizeWith B_star.L ⟨v, hv⟩ L_star_θ w := by
        apply _root_.List.ext_getElem
        · simp [Ls, C84.Word.realizeWith]
        · intro i h1 h2
          simp only [_root_.List.getElem_ofFn]
          let idx : Fin w.length := ⟨i, by simpa [Ls] using h1⟩
          let x := w.get idx
          have hx : x ∈ w := _root_.List.get_mem w idx
          rcases hadm.1.2 x hx with ⟨hx1, hxv_le⟩
          change p + 1 ≤ x.1.val at hx1
          change x.1.val ≤ v at hxv_le
          have hLs_get : Ls.get ⟨i, by simpa [Ls] using h1⟩ =
              (if x.2 then CVField.ofBar (sharpFieldOf v L_sys (L_lim θ) x.1)
                else CVField.ofHol (sharpFieldOf v L_sys (L_lim θ) x.1)) := by
            change (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w)[i]'(by simpa [Ls] using h1) = _
            simp [C84.Word.realize, x, idx]
          have hR_get : (C84.Word.realizeWith B_star.L ⟨v, hv⟩ L_star_θ w)[i]'h2 =
              (if x.2 then CVField.ofBar (Function.update B_star.L ⟨v, hv⟩ L_star_θ x.1)
                else CVField.ofHol (Function.update B_star.L ⟨v, hv⟩ L_star_θ x.1)) := by
            simp [C84.Word.realizeWith, C84.Word.realize, idx, x]
          rw [hLs_get, hR_get]
          by_cases hxv : x.1.val = v
          · have hxeq : x.1 = ⟨v, hvn⟩ := Fin.ext hxv
            have hxeq' : x.1 = ⟨v, hv⟩ := Fin.ext hxv
            have hwt_eq : wt ⟨i, by simpa [Ls] using h1⟩ = μ ⟨v, hvn⟩ := by
              change μ x.1 = μ ⟨v, hvn⟩; rw [hxeq]
            have hsharp : sharpFieldOf v L_sys (L_lim θ) x.1 = L_lim θ := ite_eq_left hxv
            have hupd : Function.update B_star.L ⟨v, hv⟩ L_star_θ x.1 = L_star_θ := by
              simp [hxeq']
            rw [hwt_eq, hsharp, hupd]
            cases x.2
            · exact truncVF_ofHol_aux (μ ⟨v, hvn⟩) (L_lim θ)
            · exact truncVF_ofBar_aux hW hL_θ_mem
          · have hx_lt : x.1.val < v := by omega
            have hne' : x.1 ≠ ⟨v, hv⟩ := fun h => hxv (congrArg Fin.val h)
            have hwt_eq : wt ⟨i, by simpa [Ls] using h1⟩ = μ x.1 := rfl
            have hsharp : sharpFieldOf v L_sys (L_lim θ) x.1 = L_sys x.1 := ite_eq_right hxv
            have hupd : Function.update B_star.L ⟨v, hv⟩ L_star_θ x.1 = B_star.L x.1 := by
              simp [hne']
            have hLx_mem : L_sys x.1 ∈ C84.Vclass10 μ (μ x.1) := hS8_b x.1 (by omega) hx_lt
            rw [hwt_eq, hsharp, hupd, hB_star_L x.1]
            cases x.2
            · exact truncVF_ofHol_aux (μ x.1) (L_sys x.1)
            · exact truncVF_ofBar_aux hW hLx_mem
      have hW_sum_1 :
          (∑ μ' : Fin n, if p + 1 ≤ μ'.val ∧ μ'.val ≤ v then
            (w.countIdx μ' : ℝ) / Λ_ext.getD μ'.val 0 else 0) = 1 := by
        have hrel := C84.Word.lowerWeightSum_add_div_cVal_eq_one hadm
        rw [hcVal] at hrel
        rw [← hrel]
        have hv_len : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
        have hsplit :
            (∑ μ' : Fin n, if p + 1 ≤ μ'.val ∧ μ'.val ≤ v then
              (w.countIdx μ' : ℝ) / Λ_ext.getD μ'.val 0 else 0) =
            (∑ μ' : Fin n, if p + 1 ≤ μ'.val ∧ μ'.val < v then
              (w.countIdx μ' : ℝ) / Λ_ext.getD μ'.val 0 else 0) +
              (w.countIdx ⟨v, hv⟩ : ℝ) / Λ_ext.getD v 0 := by
          have hitem : ∀ μ' : Fin n,
              (if p + 1 ≤ μ'.val ∧ μ'.val ≤ v then
                (w.countIdx μ' : ℝ) / Λ_ext.getD μ'.val 0 else 0) =
              (if p + 1 ≤ μ'.val ∧ μ'.val < v then
                (w.countIdx μ' : ℝ) / Λ_ext.getD μ'.val 0 else 0) +
              (if μ' = ⟨v, hv⟩ then (w.countIdx ⟨v, hv⟩ : ℝ) / Λ_ext.getD v 0 else 0) := by
            intro μ'
            by_cases hμv : μ' = ⟨v, hv⟩
            · subst hμv
              rw [ite_eq_left ⟨hpv, le_rfl⟩, ite_eq_right (fun h => Nat.lt_irrefl v h.2),
                ite_eq_left rfl, zero_add]
            · have hne : μ'.val ≠ v := fun h => hμv (Fin.ext h)
              by_cases h1 : p + 1 ≤ μ'.val ∧ μ'.val < v
              · have h2 : p + 1 ≤ μ'.val ∧ μ'.val ≤ v := ⟨h1.1, le_of_lt h1.2⟩
                rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right hμv, add_zero]
              · have h2 : ¬ (p + 1 ≤ μ'.val ∧ μ'.val ≤ v) := fun h =>
                  h1 ⟨h.1, lt_of_le_of_ne h.2 hne⟩
                rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right hμv, add_zero]
          simp_rw [hitem]
          simp [Finset.sum_add_distrib]
        rw [hsplit]
        congr 1
        · unfold C84.Word.lowerWeightSum
          refine Finset.sum_congr rfl fun μ' _ => ?_
          by_cases hμ' : p + 1 ≤ μ'.val ∧ μ'.val < v
          · have hμ_len : μ'.val < Λ_ext.length := by rw [hΛ_len]; omega
            have hget : Λ_ext.getD μ'.val 0 = Λ_ext[μ'.val]'hμ_len := by simp [hμ_len]
            have hreal : Λ_c84.toRealTuple μ' = Λ_ext.getD μ'.val 0 := by
              rw [hΛ_real, tildeLambdaVec_of_lt Λ_ext hμ_len, hget]
            rw [ite_eq_left hμ', ite_eq_left hμ', hreal]
          · rw [ite_eq_right hμ', ite_eq_right hμ']
        · have hget : Λ_ext.getD v 0 = Λ_ext[v]'hv_len := by simp [hv_len]
          have hreal : Λ_c84.toRealTuple ⟨v, hv⟩ = Λ_ext.getD v 0 := by
            rw [hΛ_real, tildeLambdaVec_of_lt Λ_ext hv_len, hget]
          rw [hreal]
      have hW_eq : (∑ i : Fin Ls.length, wt i) = μ j₀ := by
        have hreidx : (∑ i : Fin Ls.length, wt i) = ∑ i : Fin w.length, μ (w.get i).1 :=
          Fintype.sum_equiv (finCongr hlen_eq) _ _ fun i => rfl
        have hμ0 : μ j₀ = 1 := hrec0
        rw [hreidx, sum_get_eq_sum_countIdx_aux w μ, hμ0, ← hW_sum_1]
        refine Finset.sum_congr rfl fun μ' _ => ?_
        by_cases hμ' : p + 1 ≤ μ'.val ∧ μ'.val ≤ v
        · have hμ_len : μ'.val < Λ_ext.length := by rw [hΛ_len]; omega
          have hget : Λ_ext.getD μ'.val 0 = Λ_ext[μ'.val]'hμ_len := by simp [hμ_len]
          have hμ_val : μ μ' = (Λ_ext.getD μ'.val 0)⁻¹ := by
            change listRecip n Λ_ext μ' = _
            rw [listRecip_of_lt Λ_ext hμ_len, hget]
          simp [hμ', hμ_val, div_eq_mul_inv]
        · have h0 : C84.Word.countIdx w μ' = 0 :=
            countIdx_eq_zero_of_forall_ne_aux fun x hx hxm =>
              hμ' (by rw [← hxm]; exact hadm.1.2 x hx)
          rw [h0, ite_eq_right hμ']
          simp
      have hEq := hLW.2.2.2.1 hW_eq 0
      rw [hLsStar_eq, ← hS_star_cplx] at hEq
      have h75_app := h75 θ w hθ_lt hθ_norm hlen hadm.1 hord hadm.2.1 hW_sum_1
      rw [hEq, show Ls = C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w from rfl,
        h75_app, mul_zero]
  -- Step 14 ((d), all weights): apply `C84.W4.interface1987`.
  have step14_d :
      ∀ (w : C84.Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hvn⟩ Λ_c84.toRealTuple →
        X ∈ C84.HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) →
        B_norm.toBoundaryData.SatisfiesTOn p v B_norm.hn Set.univ X →
        C84.evalListDdbar (cplx B_norm.r1)
          (C84.Word.realizeWith B_norm.L ⟨v, hvn⟩ X w) 0 = 0 := by
    have hWt1 :
        ∀ (w : C84.Word n) (X : VField n),
          w.IsOrdered →
          w.IsAdmissible p ⟨v, hvn⟩ Λ_c84.toRealTuple →
          w.lowerWeightSum p ⟨v, hvn⟩ Λ_c84.toRealTuple +
              (w.countIdx ⟨v, hvn⟩ : ℝ) / Λ_c84.toRealTuple ⟨v, hvn⟩ = 1 →
          X ∈ C84.HclassVF10 Λ_c84.recip (Λ_c84.recip ⟨v, hvn⟩) →
          B_norm.toBoundaryData.SatisfiesTOn p v B_norm.hn Set.univ X →
          C84.evalListDdbar (cplx B_norm.r1)
            (C84.Word.realizeWith B_norm.L ⟨v, hvn⟩ X w) 0 = 0 := by
      intro w X hord hadm hsum hX_hom hX_T
      have hcVal : w.cVal p ⟨v, hvn⟩ Λ_c84.toRealTuple = Λ_c84.toRealTuple ⟨v, hvn⟩ := by
        have hrel := C84.Word.lowerWeightSum_add_div_cVal_eq_one hadm
        have hdiv : (w.countIdx ⟨v, hvn⟩ : ℝ) / w.cVal p ⟨v, hvn⟩ Λ_c84.toRealTuple =
            (w.countIdx ⟨v, hvn⟩ : ℝ) / Λ_c84.toRealTuple ⟨v, hvn⟩ := by linarith
        have hcnt_pos : (0 : ℝ) < (w.countIdx ⟨v, hvn⟩ : ℝ) := by
          have : (1 : ℝ) ≤ (w.countIdx ⟨v, hvn⟩ : ℝ) := by exact_mod_cast hadm.2.1
          linarith
        have hdiv' : (w.countIdx ⟨v, hvn⟩ : ℝ) * (w.cVal p ⟨v, hvn⟩ Λ_c84.toRealTuple)⁻¹ =
            (w.countIdx ⟨v, hvn⟩ : ℝ) * (Λ_c84.toRealTuple ⟨v, hvn⟩)⁻¹ := by
          simpa [div_eq_mul_inv] using hdiv
        exact inv_inj.mp (mul_left_cancel₀ hcnt_pos.ne' hdiv')
      exact step12_13_wt1 hvn w X hadm.1.1 hord hadm hcVal hX_hom hX_T
    exact (C84.W4.interface1987 hvn Λ_c84 hΛ_inGammaNV hΛ_std B_norm
      hB_norm_homog step10_c hB_norm_psh hB_norm_comm hWt1).1.2
  -- Step 15 ((e)): `p + 1 ≤ v ∧ v ≤ n - 1`.
  have step15_e : p + 1 ≤ v ∧ v ≤ n - 1 := ⟨hpv, Nat.le_sub_one_of_lt hvn⟩
  exact ⟨U₀, B_lim, B_star, B_norm,
    ⟨hU₀_open, h0_U₀, hU₀_unit, hB_lim_data, hB_lim_comm⟩,
    ⟨hB_star_data, hB_star_homog, hB_star_comm, hB_star_psh,
      hB_norm_data, hB_norm_homog, hB_norm_comm, hB_norm_psh⟩,
    step10_c,
    ⟨step14_d, step12_13_wt1⟩,
    step15_e⟩

end Catlin.C87.W7b
