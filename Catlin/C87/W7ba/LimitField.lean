import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.Rescaling
import Catlin.C87.W7ba.TruncatedStructure
import Catlin.C87.W7ba.WeightedRules
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.Cramer
import Catlin.Cited.Pullback
import Catlin.Cited.LeibnizWirtinger

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Filter Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

section Helpers

/-! ### 1. Weight properties and truncated-system linear algebra -/

private theorem lf_weight_props {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hlam_ge3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v))
    {w_sys : Fin n → C84.Word n}
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1) :
    let μ : Fin n → ℝ := listRecip n Λ_ext
    let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
    let w_next : ℝ := μ ⟨v, hvn⟩
    Λ_ext ≠ [] ∧
    μ i₀ = 1 ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → tildeLambdaVec n Λ_ext j = 2 ∧ μ j = 1 / 2) ∧
    (∀ r : Fin n, p + 1 ≤ r.val → 3 ≤ tildeLambdaVec n Λ_ext r ∧ μ r ≤ 1 / 3) ∧
    (∀ r : Fin n, 1 ≤ tildeLambdaVec n Λ_ext r ∧
      tildeLambdaVec n Λ_ext r ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) ∧
      tildeLambdaVec n Λ_ext r ≤ (T : ℝ)) ∧
    3 ≤ T ∧
    (∀ r : Fin n, (T : ℝ)⁻¹ ≤ μ r ∧ μ r ≤ 1) ∧
    (∀ a b : Fin n, a ≤ b → tildeLambdaVec n Λ_ext a ≤ tildeLambdaVec n Λ_ext b ∧ μ b ≤ μ a) ∧
    (∀ s : Fin n, v ≤ s.val →
      tildeLambdaVec n Λ_ext s = Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) ∧
      μ s = w_next) ∧
    (∀ k : Fin n, k.val < v → w_next ≤ μ k) ∧
    (∀ k : Fin n, k.val ≤ p → w_next < μ k) ∧
    (0 < w_next ∧ w_next ≤ 1 / 3) := by
  intro μ i₀ w_next
  have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
  have hv_len : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
  have hμ0 : μ i₀ = 1 := by
    have h0len : i₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
    change listRecip n Λ_ext i₀ = 1
    rw [listRecip_of_lt Λ_ext h0len, hΛ_mem.2.2.1 h0len, inv_one]
  have hlam_two : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      tildeLambdaVec n Λ_ext j = 2 ∧ μ j = 1 / 2 := by
    intro j hj1 hjp
    have hj_len : j.val < Λ_ext.length := by rw [hΛ_len]; omega
    have ht : tildeLambdaVec n Λ_ext j = 2 := by
      rw [tildeLambdaVec_of_lt Λ_ext hj_len]
      exact hΛ_two j.val hj_len hj1 hjp
    refine ⟨ht, ?_⟩
    change listRecip n Λ_ext j = 1 / 2
    rw [← inv_tildeLambdaVec_eq_listRecip hne j, ht]
    norm_num
  have hlam_ge3_lt : ∀ (k : ℕ), p + 1 ≤ k → ∀ (hkv : k < v),
      3 ≤ Λ_ext[k]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hkv) := by
    intro k hk hkv
    let k₀ : Fin n := ⟨p + 1, by omega⟩
    have hk₀_lt : k₀.val < v := by change p + 1 < v; omega
    have hp1_len : p + 1 < Λ_ext.length := by rw [hΛ_len]; omega
    have hrange := (hS6_alpha k₀ le_rfl hk₀_lt).2
    have hcnt : (w_sys k₀).countIdx k₀ = (w_sys k₀).length := by
      simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
      intro x hx
      have hxb := hrange x hx
      exact Fin.ext (Nat.le_antisymm hxb.2 hxb.1)
    have hgamma := (hS6_gamma k₀ le_rfl hk₀_lt).2
    have hsum_eq :
        (∑ m : Fin n,
          if p + 1 ≤ m.val ∧ m ≤ k₀ then
            ((w_sys k₀).countIdx m : ℝ) / Λ_ext.getD m.val 0
          else 0) =
          ((w_sys k₀).countIdx k₀ : ℝ) / Λ_ext.getD k₀.val 0 := by
      refine (Finset.sum_eq_single k₀
        (fun m _ hmne => ite_eq_right (fun ⟨h1, h2⟩ =>
          absurd (Fin.ext (Nat.le_antisymm (Fin.le_iff_val_le_val.mp h2) h1)) hmne))
        (fun hmem => absurd (Finset.mem_univ k₀) hmem)).trans ?_
      have hk_cond : p + 1 ≤ k₀.val ∧ k₀ ≤ k₀ := ⟨le_rfl, le_rfl⟩
      simp [hk_cond]
    have hgetD : Λ_ext.getD k₀.val 0 = Λ_ext[p + 1]'hp1_len := by
      change Λ_ext.getD (p + 1) 0 = Λ_ext[p + 1]'hp1_len
      simp [hp1_len]
    rw [hsum_eq, hcnt, hgetD] at hgamma
    have hlen3 : 3 ≤ (w_sys k₀).length := hS6_len k₀ le_rfl hk₀_lt
    have hpos : 0 < Λ_ext[p + 1]'hp1_len := entry_pos_of_mem_GammaPrime hΛ_mem (p + 1) hp1_len
    have heq_len : Λ_ext[p + 1]'hp1_len = ((w_sys k₀).length : ℝ) := by
      have hdiv := (div_eq_iff hpos.ne').mp hgamma
      rw [one_mul] at hdiv
      exact hdiv.symm
    have hge3_p1 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := by
      rw [heq_len]; exact_mod_cast hlen3
    have hk_len : k < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_of_lt hkv
    exact hge3_p1.trans (mono_of_mem_GammaPrime hΛ_mem hp1_len hk_len hk)
  have hlam_ge3_tail : ∀ r : Fin n, p + 1 ≤ r.val →
      3 ≤ tildeLambdaVec n Λ_ext r ∧ μ r ≤ 1 / 3 := by
    intro r hr
    have h3 : 3 ≤ tildeLambdaVec n Λ_ext r := by
      by_cases hrv : r.val < v
      · have hr_len : r.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_of_lt hrv
        rw [tildeLambdaVec_of_lt Λ_ext hr_len]
        exact hlam_ge3_lt r.val hr hrv
      · by_cases hr_len : r.val < Λ_ext.length
        · rw [tildeLambdaVec_of_lt Λ_ext hr_len]
          have hrv_eq : r.val = v := by rw [hΛ_len] at hr_len; omega
          simpa [hrv_eq] using hlam_ge3
        · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hr_len), _root_.List.getLast_eq_getElem hne]
          simpa [hΛ_len] using hlam_ge3
    refine ⟨h3, ?_⟩
    change listRecip n Λ_ext r ≤ 1 / 3
    rw [← inv_tildeLambdaVec_eq_listRecip hne r, one_div]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h3
  have hlam_bounds : ∀ r : Fin n, 1 ≤ tildeLambdaVec n Λ_ext r ∧
      tildeLambdaVec n Λ_ext r ≤ Λ_ext[v]'hv_len ∧
      tildeLambdaVec n Λ_ext r ≤ (T : ℝ) := by
    intro r
    have h1 : 1 ≤ tildeLambdaVec n Λ_ext r := one_le_tildeLambdaVec_of_mem_GammaPrime hΛ_mem r
    have hv_le : tildeLambdaVec n Λ_ext r ≤ Λ_ext[v]'hv_len := by
      by_cases hr_len : r.val < Λ_ext.length
      · rw [tildeLambdaVec_of_lt Λ_ext hr_len]
        by_cases hr0 : r.val = 0
        · have h0len : 0 < Λ_ext.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hr_len
          have h01 : Λ_ext[r.val]'hr_len = 1 := by simpa [hr0] using hΛ_mem.2.2.1 h0len
          rw [h01]
          exact one_le_entry_of_mem_GammaPrime hΛ_mem v hv_len
        · exact mono_of_mem_GammaPrime hΛ_mem hr_len hv_len (by rw [hΛ_len] at hr_len; omega)
      · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hr_len), _root_.List.getLast_eq_getElem hne]
        simp [hΛ_len]
    have hv_T : Λ_ext[v]'hv_len ≤ (T : ℝ) := (hΛ_mem.2.2.2.1 v hv_len (by omega)).2
    exact ⟨h1, hv_le, hv_le.trans hv_T⟩
  have hT3 : 3 ≤ T := by
    have hv_T : Λ_ext[v]'hv_len ≤ (T : ℝ) := (hΛ_mem.2.2.2.1 v hv_len (by omega)).2
    exact_mod_cast (hlam_ge3.trans hv_T)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hμ_bounds : ∀ r : Fin n, (T : ℝ)⁻¹ ≤ μ r ∧ μ r ≤ 1 := by
    intro r
    change (T : ℝ)⁻¹ ≤ listRecip n Λ_ext r ∧ listRecip n Λ_ext r ≤ 1
    rw [← inv_tildeLambdaVec_eq_listRecip hne r]
    have hr := hlam_bounds r
    exact ⟨(inv_le_inv₀ hTpos (by linarith [hr.1])).mpr hr.2.2,
      inv_le_one_of_one_le₀ hr.1⟩
  have hmono : ∀ a b : Fin n, a ≤ b →
      tildeLambdaVec n Λ_ext a ≤ tildeLambdaVec n Λ_ext b ∧ μ b ≤ μ a := by
    intro a b hab
    have hle : tildeLambdaVec n Λ_ext a ≤ tildeLambdaVec n Λ_ext b := by
      have hwt := (isWeightTuple_of_mem_GammaPrime hΛ_mem).2.1 hab
      exact WithTop.coe_le_coe.mp hwt
    refine ⟨hle, ?_⟩
    change listRecip n Λ_ext b ≤ listRecip n Λ_ext a
    rw [← inv_tildeLambdaVec_eq_listRecip hne b, ← inv_tildeLambdaVec_eq_listRecip hne a]
    exact (inv_le_inv₀ (by linarith [(hlam_bounds b).1]) (by linarith [(hlam_bounds a).1])).mpr hle
  have htail : ∀ s : Fin n, v ≤ s.val →
      tildeLambdaVec n Λ_ext s = Λ_ext[v]'hv_len ∧ μ s = w_next := by
    intro s hs
    have hts : tildeLambdaVec n Λ_ext s = Λ_ext[v]'hv_len := by
      by_cases hslen : s.val < Λ_ext.length
      · rw [tildeLambdaVec_of_lt Λ_ext hslen]
        have heq : s.val = v := by rw [hΛ_len] at hslen; omega
        simp [heq]
      · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hslen), _root_.List.getLast_eq_getElem hne]
        simp [hΛ_len]
    refine ⟨hts, ?_⟩
    change listRecip n Λ_ext s = listRecip n Λ_ext ⟨v, hvn⟩
    rw [← inv_tildeLambdaVec_eq_listRecip hne s, ← inv_tildeLambdaVec_eq_listRecip hne ⟨v, hvn⟩,
      hts, tildeLambdaVec_of_lt Λ_ext hv_len]
  have hlt_v : ∀ k : Fin n, k.val < v → w_next ≤ μ k := fun k hk =>
    (hmono k ⟨v, hvn⟩ (Fin.mk_le_mk.mpr hk.le)).2
  have hle_p : ∀ k : Fin n, k.val ≤ p → w_next < μ k := by
    intro k hk
    have hw_le : w_next ≤ 1 / 3 := (hlam_ge3_tail ⟨v, hvn⟩ (by change p + 1 ≤ v; exact hpv)).2
    by_cases hk0 : k.val = 0
    · have hk_eq : k = i₀ := Fin.ext hk0
      rw [hk_eq, hμ0]
      linarith
    · have hμk := (hlam_two k (Nat.pos_of_ne_zero hk0) hk).2
      linarith
  have hw_pos : 0 < w_next := by
    have hT := (hμ_bounds ⟨v, hvn⟩).1
    exact lt_of_lt_of_le (inv_pos.mpr hTpos) hT
  have hw_le : w_next ≤ 1 / 3 := (hlam_ge3_tail ⟨v, hvn⟩ (by change p + 1 ≤ v; exact hpv)).2
  exact ⟨hne, hμ0, hlam_two, hlam_ge3_tail, hlam_bounds, hT3, hμ_bounds, hmono, htail,
    hlt_v, hle_p, hw_pos, hw_le⟩

private noncomputable def lfSysMatrix {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (w : Cn n) : Matrix (Fin v) (Fin v) ℂ :=
  Matrix.of fun i k =>
    let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
    let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hvn⟩
    if i.val = 0 then
      dz k' (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w
    else if i.val ≤ p then
      CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (VField.coord k')) (CVField.ofBar (L_sys i')) w
    else
      dz k' (cplx (S_sys i')) w

private noncomputable def lfSysRHSBasis {n : ℕ} (S_sys : Fin n → Cn n → ℝ)
    (L_sys : Fin n → VField n) (v p : ℕ) (hvn : v < n) (s : Fin n) (w : Cn n) : Fin v → ℂ :=
  fun i =>
    let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
    if i.val = 0 then
      dz s (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w
    else if i.val ≤ p then
      CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (VField.coord s)) (CVField.ofBar (L_sys i')) w
    else
      dz s (cplx (S_sys i')) w

private noncomputable def lfSysRHS {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (θ : Cn n) (w : Cn n) : Fin v → ℂ :=
  - ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
      θ s • lfSysRHSBasis S_sys L_sys v p hvn s w

private theorem lf_sum_fin_split_v {n v : ℕ} (hvn : v < n) (f : Fin n → ℂ) :
    (∑ k : Fin n, f k) =
      (∑ k : Fin v, f ⟨k.val, Nat.lt_trans k.isLt hvn⟩) +
        ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val), f s := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun k : Fin n => k.val < v) f]
  congr 1
  · refine (Finset.sum_bij (fun k _ => ⟨k.val, Nat.lt_trans k.isLt hvn⟩) ?_ ?_ ?_ ?_).symm
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro y hy; exact ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _; rfl
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private theorem lf_ddbar_coord_ofBar_eq_sum {n : ℕ} (f : Cn n → ℂ) (k : Fin n) (M : VField n)
    (w : Cn n) :
    CVField.ddbar f (CVField.ofHol (VField.coord k)) (CVField.ofBar M) w =
      ∑ m : Fin n, dz k (dzbar m f) w * conj (M.coeff m w) := by
  rw [ddbar_ofHol_ofBar_sum, Finset.sum_eq_single k]
  · simp [VField.coord]
  · intro j _ hjk
    refine Finset.sum_eq_zero fun m _ => ?_
    have hcoeff : (VField.coord k).coeff j w = 0 := by
      simp [VField.coord, VField.coeff, hjk]
    change dz j (dzbar m f) w * (VField.coord k).coeff j w * conj (M.coeff m w) = 0
    rw [hcoeff, mul_zero, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem lf_sysMatrix_mulVec_iff {n v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (θ : Cn n) (L' : VField n) (w : Cn n) :
    ((∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        L'.apply (cplx (S_sys i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0)) ↔
    ((∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) ∧
      (lfSysMatrix S_sys L_sys v p hvn w).mulVec
        (fun k : Fin v => L'.coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w) =
        lfSysRHS S_sys L_sys v p hvn θ w) := by
  refine and_congr_right fun htail => ?_
  let a : Fin v → ℂ := fun k => L'.coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w
  have hrow0 :
      L'.apply (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w = 0 ↔
        (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨0, Nat.zero_lt_of_lt hpv⟩ =
          lfSysRHS S_sys L_sys v p hvn θ w ⟨0, Nat.zero_lt_of_lt hpv⟩ := by
    have happ :
        L'.apply (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w =
          (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨0, Nat.zero_lt_of_lt hpv⟩ -
            lfSysRHS S_sys L_sys v p hvn θ w ⟨0, Nat.zero_lt_of_lt hpv⟩ := by
      rw [VField.apply_def]
      change (∑ k : Fin n, L'.coeff k w * dz k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w) = _
      rw [lf_sum_fin_split_v hvn]
      simp only [Matrix.mulVec, dotProduct, lfSysMatrix, Matrix.of_apply, ↓reduceIte,
        lfSysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lfSysRHSBasis,
        sub_neg_eq_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [htail s (Finset.mem_filter.mp hs).2]
    rw [happ, sub_eq_zero]
  have hrow_lev :
      ∀ (j : Fin n) (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p),
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0 ↔
          (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨j.val, by omega⟩ =
            lfSysRHS S_sys L_sys v p hvn θ w ⟨j.val, by omega⟩ := by
    intro j hj1 hjp
    have hdd :
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol L') (CVField.ofBar (L_sys j)) w =
          (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨j.val, by omega⟩ -
            lfSysRHS S_sys L_sys v p hvn θ w ⟨j.val, by omega⟩ := by
      rw [ddbar_ofHol_ofBar_sum]
      have hswap :
          (∑ k : Fin n, ∑ m : Fin n,
              dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) w *
                L'.coeff k w * conj ((L_sys j).coeff m w)) =
            ∑ k : Fin n, L'.coeff k w *
              CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                (CVField.ofHol (VField.coord k)) (CVField.ofBar (L_sys j)) w := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lf_ddbar_coord_ofBar_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        change _ = L'.coeff k w * _
        ring
      rw [hswap, lf_sum_fin_split_v hvn]
      have hj0 : j.val ≠ 0 := by omega
      simp only [Matrix.mulVec, dotProduct, lfSysMatrix, Matrix.of_apply, hj0, ↓reduceIte, hjp,
        lfSysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lfSysRHSBasis,
        sub_neg_eq_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [htail s (Finset.mem_filter.mp hs).2]
    rw [hdd, sub_eq_zero]
  have hrow_tail :
      ∀ (i : Fin n) (hi1 : p + 1 ≤ i.val) (hiv : i.val < v),
        L'.apply (cplx (S_sys i)) w = 0 ↔
          (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨i.val, hiv⟩ =
            lfSysRHS S_sys L_sys v p hvn θ w ⟨i.val, hiv⟩ := by
    intro i hi1 hiv
    have happ :
        L'.apply (cplx (S_sys i)) w =
          (lfSysMatrix S_sys L_sys v p hvn w).mulVec a ⟨i.val, hiv⟩ -
            lfSysRHS S_sys L_sys v p hvn θ w ⟨i.val, hiv⟩ := by
      rw [VField.apply_def]
      change (∑ k : Fin n, L'.coeff k w * dz k (cplx (S_sys i)) w) = _
      rw [lf_sum_fin_split_v hvn]
      have hi0 : i.val ≠ 0 := by omega
      have hip : ¬ i.val ≤ p := by omega
      simp only [Matrix.mulVec, dotProduct, lfSysMatrix, Matrix.of_apply, hi0, ↓reduceIte, hip,
        lfSysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lfSysRHSBasis,
        sub_neg_eq_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [htail s (Finset.mem_filter.mp hs).2]
    rw [happ, sub_eq_zero]
  constructor
  · rintro ⟨hs_eq, hdd⟩
    funext i
    have hi_lt : i.val < v := i.isLt
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hpv⟩ := Fin.ext hi0
      rw [hi_eq]
      exact hrow0.mp (hs_eq ⟨0, Nat.zero_lt_of_lt hvn⟩ (Or.inl rfl))
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      by_cases hip : i.val ≤ p
      · exact (hrow_lev ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hi1 hip).mp
          (hdd ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hi1 hip)
      · have hip1 : p + 1 ≤ i.val := by omega
        exact (hrow_tail ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hip1 hi_lt).mp
          (hs_eq ⟨i.val, Nat.lt_trans hi_lt hvn⟩ (Or.inr ⟨hip1, hi_lt⟩))
  · intro hmv
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases hi with hi0 | ⟨hi1, hiv⟩
      · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext hi0
        rw [hi_eq]
        exact hrow0.mpr (congrFun hmv ⟨0, Nat.zero_lt_of_lt hpv⟩)
      · exact (hrow_tail i hi1 hiv).mpr (congrFun hmv ⟨i.val, hiv⟩)
    · intro j hj1 hjp
      exact (hrow_lev j hj1 hjp).mpr (congrFun hmv ⟨j.val, by omega⟩)

private def lfFinAddEquiv {a b c : ℕ} (h : a + b = c) : Fin a ⊕ Fin b ≃ Fin c :=
  finSumFinEquiv.trans ⟨Fin.cast h, Fin.cast h.symm, fun _ => rfl, fun _ => rfl⟩

@[simp] private theorem lfFinAddEquiv_inl {a b c : ℕ} (h : a + b = c) (i : Fin a) :
    lfFinAddEquiv h (Sum.inl i) = ⟨i.val, by omega⟩ := rfl

@[simp] private theorem lfFinAddEquiv_inr {a b c : ℕ} (h : a + b = c) (j : Fin b) :
    lfFinAddEquiv h (Sum.inr j) = ⟨a + j.val, by omega⟩ := by
  simp [lfFinAddEquiv, Fin.cast]

private theorem lf_det_blockTriangular_lowerUnit {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℂ) (blk : Fin m → ℝ)
    (hU_blk : U.BlockTriangular blk)
    (hU_low : ∀ i j : Fin m, blk i = blk j → i < j → U i j = 0)
    (hU_diag : ∀ i : Fin m, U i i = 1) :
    U.det = 1 := by
  rw [Catlin.Cited.blockTriangularDet hU_blk]
  refine Finset.prod_eq_one fun a _ => ?_
  exact @Catlin.Cited.det_eq_one_of_isLowerTriangular ℂ _ {i : Fin m // blk i = a} _
    (LinearOrder.lift' Subtype.val Subtype.val_injective) (U.toSquareBlock blk a)
    (fun i j hij => hU_low i.1 j.1 (i.2.trans j.2.symm) hij)
    (fun i => hU_diag i.1)

/-! ### 2. Origin Wirtinger derivatives and truncation helpers -/

private theorem lf_cplx_two_re_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => 2 * (w i).re) = fun w => w i + conj (w i) := by
  funext w
  apply Complex.ext <;> (simp; try ring)

private theorem lf_cplx_normSq_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => ‖w i‖ ^ 2) = fun w => w i * conj (w i) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem lf_dz_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dz j (fun w : Cn n => conj (w i)) x = 0 := by
  rw [← Complex.conj_conj (dz j (fun w : Cn n => conj (w i)) x), conj_dz]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by funext y; simp
  rw [hid, dzbar_coord, map_zero]

private theorem lf_dzbar_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dzbar j (fun w : Cn n => conj (w i)) x = if i = j then 1 else 0 := by
  rw [← Complex.conj_conj (dzbar j (fun w : Cn n => conj (w i)) x), conj_dzbar]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by funext y; simp
  rw [hid, dz_coord]
  by_cases hij : i = j <;> simp [hij]

private theorem lf_dz_two_re {n : ℕ} (k i : Fin n) (x : Cn n) :
    dz k (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = k then 1 else 0 := by
  rw [lf_cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dz k ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dz_add k h1 h2, dz_coord, lf_dz_coord_conj, add_zero]

private theorem lf_dz_norm_sq_zero {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) 0 = 0 := by
  rw [lf_cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) (0 : Cn n) :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) (0 : Cn n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 h1
  simpa using dz_mul (j := k) h1 h2

private theorem lf_dzbar_norm_sq_eq {n : ℕ} (m i : Fin n) :
    dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = m then w i else 0 := by
  funext w
  rw [lf_cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdzbar := dzbar_mul (j := m) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dzbar m (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdzbar, dzbar_coord, lf_dzbar_coord_conj]
  by_cases him : i = m <;> simp [him]

private theorem lf_dz_dzbar_norm_sq {n : ℕ} (k m i : Fin n) (x : Cn n) :
    dz k (dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2))) x = if i = m ∧ i = k then 1 else 0 := by
  rw [lf_dzbar_norm_sq_eq]
  by_cases him : i = m
  · simp [him, dz_coord]
  · simp only [him, false_and, ↓reduceIte]
    exact dz_const k 0 x

private theorem lf_truncFn_eq_zero_of_neg {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ)
    {t : ℝ} (ht : t < 0) (f : Cn n → ℂ) :
    truncFn μ t f = 0 := by
  have hP : truncPoly μ t f = 0 :=
    ((weightedRules hW).2.2.2.2.2.1 (truncPoly_mem_Hclass μ t f)).2 ht
  change Poly.toFn (truncPoly μ t f) = 0
  rw [hP]
  funext z
  simp

private theorem lf_truncFn_eq_zero_of_eventuallyEq_zero {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ) {f : Cn n → ℂ} (hf : f =ᶠ[nhds 0] 0) :
    truncFn μ s f = 0 := by
  have hpoly : truncPoly μ s f = 0 := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_zero]
    change Poly.zcoeff (C84.pi μ s f) α β = 0
    rw [C84.zcoeff_pi hμ]
    split_ifs
    · have hw : wirt α β f 0 = wirt α β (0 : Cn n → ℂ) 0 := wirt_congr_of_eventuallyEq α β hf
      have hw0 : wirt α β (0 : Cn n → ℂ) 0 = 0 := by
        have hz : (0 : Cn n → ℂ) = fun _ => 0 := rfl
        rw [hz]
        by_cases h0 : midxAbs α + midxAbs β = 0
        · have hα0 : α = 0 := by
            ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs α = 0) i (Finset.mem_univ i)
          have hβ0 : β = 0 := by
            ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs β = 0) i (Finset.mem_univ i)
          subst hα0; subst hβ0; simp [wirt_zero]
        · exact Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero 0 (Nat.pos_of_ne_zero h0) 0
      rw [hw, hw0, zero_div]
    · rfl
  change Poly.toFn (truncPoly μ s f) = 0
  rw [hpoly]
  funext z
  simp

private theorem lf_origin_s1_derivs {n T p : ℕ} (hn : 0 < n) (hT : 2 ≤ T)
    {S1 R₁ : Cn n → ℝ}
    (hR1_sm : ContDiffOn ℝ ∞ R₁ (unitPolydisc n))
    (hR1_df : fderiv ℝ R₁ 0 = 0)
    (hs1_eq : ∀ w ∈ unitPolydisc n,
      S1 w = 2 * (w ⟨0, hn⟩).re + (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w)
    (hR1_vb : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0)
    (hR1_vc : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
      midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
      wirt α 0 (dzbar j (cplx R₁)) 0 = 0) :
    dz ⟨0, hn⟩ (cplx S1) 0 = 1 ∧
    (∀ k m : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ m.val → m.val ≤ p →
      dz k (dzbar m (cplx S1)) 0 = if k = m then 1 else 0) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hR1_diff : DifferentiableAt ℝ (cplx R₁) 0 :=
    (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
      (by simp)
  have hR1_df_cplx : fderiv ℝ (cplx R₁) 0 = 0 := by
    have hd : DifferentiableAt ℝ R₁ 0 :=
      (hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
    change fderiv ℝ (cplx R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ R₁ 0) at hc
    rw [hc, hR1_df]
    ext w; simp
  have hdz_R1 : dz i₀ (cplx R₁) 0 = 0 := by
    simp [dz, dzDir, hR1_df_cplx]
  have hs1_ev : cplx S1 =ᶠ[nhds 0]
      cplx (fun w : Cn n => 2 * (w i₀).re) +
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
        cplx R₁ := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    rw [cplx_apply, hs1_eq w hw]
    simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have hre_cd : ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w i₀).re)) := by
    rw [lf_cplx_two_re_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w i₀) :=
      ((EuclideanSpace.proj i₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
  have hnorm_cd : ∀ r : Fin n, ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w r‖ ^ 2)) := fun r => by
    rw [lf_cplx_normSq_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
      ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact h1.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
  have hquad_cd : ContDiff ℝ ∞
      (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) := by
    have hfn :
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
          fun w => ∑ r : Fin n,
            (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
      funext w; simp
    rw [hfn]
    exact ContDiff.sum fun r _ => by
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
      · simp only [hr, and_self, ↓reduceIte]; exact hnorm_cd r
      · simp only [hr, ↓reduceIte]; exact contDiff_const
  have hdz0 : dz i₀ (cplx S1) 0 = 1 := by
    rw [dz_congr_of_eventuallyEq hs1_ev i₀,
      dz_add i₀ ((hre_cd.contDiffAt.differentiableAt (by simp)).add
        (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_diff,
      dz_add i₀ (hre_cd.contDiffAt.differentiableAt (by simp))
        (hquad_cd.contDiffAt.differentiableAt (by simp)),
      hdz_R1, add_zero, lf_dz_two_re i₀ i₀ 0, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hquad0 :
        dz i₀ (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
      have hsum_eq :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) w := by
        funext w; simp
      rw [hsum_eq, ← wirt_unitMidx_left i₀,
        wirt_sum_on (unitMidx i₀) 0 Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [wirt_unitMidx_left i₀]
      split_ifs
      · exact lf_dz_norm_sq_zero i₀ r
      · exact dz_const i₀ 0 0
    rw [hquad0, add_zero]
  have hR1_conj : ∀ a b : Fin n, conj (dz a (dzbar b (cplx R₁)) 0) = dz b (dzbar a (cplx R₁)) 0 := by
    intro a b
    have h1 : dz a (dzbar b (cplx R₁)) 0 = wirt (unitMidx a) (unitMidx b) (cplx R₁) 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
    have h2 : dz b (dzbar a (cplx R₁)) 0 = wirt (unitMidx b) (unitMidx a) (cplx R₁) 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
    rw [h1, h2]
    exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hR1_sm
      (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
  have hR1_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → m < k →
      dz k (dzbar m (cplx R₁)) 0 = 0 := by
    intro m k hm1 hmp hmk
    have hzero : ∀ i : Fin n, i ≤ m → unitMidx k i = 0 := fun i him =>
      unitMidx_ne (ne_of_lt (lt_of_le_of_lt him hmk))
    have habs : midxAbs (unitMidx k) ≤ T - 1 := by
      rw [midxAbs_unitMidx]; omega
    have hvc := hR1_vc m (unitMidx k) hm1 hmp habs hzero
    rwa [wirt_unitMidx_left] at hvc
  refine ⟨hdz0, fun k m hk1 hkp hm1 hmp => ?_⟩
  have hdzbar_ev : dzbar m (cplx S1) =ᶠ[nhds 0]
      dzbar m (cplx (fun w : Cn n => 2 * (w i₀).re)) +
        dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
        dzbar m (cplx R₁) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    have hR1_w : DifferentiableAt ℝ (cplx R₁) w :=
      (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds hw)).differentiableAt (by simp)
    have hev_w : cplx S1 =ᶠ[nhds w]
        cplx (fun w : Cn n => 2 * (w i₀).re) +
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
          cplx R₁ := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with y hy
      rw [cplx_apply, hs1_eq y hy]
      simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [dzbar_congr_of_eventuallyEq hev_w m]
    simp only [Pi.add_apply]
    rw [dzbar_add m ((hre_cd.contDiffAt.differentiableAt (by simp)).add
        (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_w,
      dzbar_add m (hre_cd.contDiffAt.differentiableAt (by simp))
        (hquad_cd.contDiffAt.differentiableAt (by simp))]
  rw [dz_congr_of_eventuallyEq hdzbar_ev k]
  have h1 : DifferentiableAt ℝ (dzbar m (cplx (fun w : Cn n => 2 * (w i₀).re))) 0 :=
    ((hre_cd.contDiffOn.dzbar isOpen_univ m).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ 0))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
      cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0)) 0 :=
    ((hquad_cd.contDiffOn.dzbar isOpen_univ m).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ 0))).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (dzbar m (cplx R₁)) 0 :=
    ((hR1_sm.cplx.dzbar isOpen_unitPolydisc m).contDiffAt
      (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
  rw [dz_add k (h1.add h2) h3, dz_add k h1 h2]
  have hre0 : dz k (dzbar m (cplx (fun w : Cn n => 2 * (w i₀).re))) 0 = 0 := by
    have hconst : dzbar m (cplx (fun w : Cn n => 2 * (w i₀).re)) =
        fun _ => if i₀ = m then (1 : ℂ) else 0 := by
      funext w
      rw [lf_cplx_two_re_eq]
      have ha : DifferentiableAt ℝ (fun y : Cn n => y i₀) w :=
        ((EuclideanSpace.proj i₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
      have hb : DifferentiableAt ℝ (fun y : Cn n => conj (y i₀)) w :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w ha
      change dzbar m ((fun y => y i₀) + (fun y => conj (y i₀))) w = _
      rw [dzbar_add m ha hb, dzbar_coord, lf_dzbar_coord_conj, zero_add]
    rw [hconst]
    exact dz_const k _ 0
  have hquad1 : dz k (dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
      cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0)) 0 = if k = m then 1 else 0 := by
    have hsum_eq : dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
        cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
        fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
          dzbar m (cplx (fun w : Cn n => ‖w r‖ ^ 2)) else 0) w := by
      funext w
      have hfn' :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun y => ∑ r : Fin n,
              (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun z : Cn n => ‖z r‖ ^ 2) else 0) y := by
        funext y; simp
      rw [hfn', ← wirt_unitMidx_right m,
        wirt_sum_on 0 (unitMidx m) Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ w)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [wirt_unitMidx_right m]
      split_ifs
      · rfl
      · exact dzbar_const m 0 w
    rw [hsum_eq, ← wirt_unitMidx_left k,
      wirt_sum_on (unitMidx k) 0 Finset.univ (fun r _ => by
        split_ifs
        · exact (hnorm_cd r).contDiffOn.dzbar isOpen_univ m
        · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
    have hsingle : ∀ r : Fin n,
        wirt (unitMidx k) 0 (if 1 ≤ r.val ∧ r.val ≤ p then
          dzbar m (cplx (fun w : Cn n => ‖w r‖ ^ 2)) else 0) 0 =
          if r = m ∧ k = m then (1 : ℂ) else 0 := by
      intro r
      rw [wirt_unitMidx_left k]
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
      · simp only [hr, and_self, ↓reduceIte, lf_dz_dzbar_norm_sq]
        by_cases hrm : r = m <;> by_cases hkm : k = m
        · subst hrm; subst hkm; simp
        · subst hrm; simp [hkm, Ne.symm hkm]
        · subst hkm; simp [hrm]
        · simp [hrm, hkm]
      · simp only [hr, ↓reduceIte]
        by_cases hrm : r = m
        · subst hrm; exact absurd ⟨hm1, hmp⟩ hr
        · simp only [hrm, false_and, ↓reduceIte]
          exact dz_const k (0 : ℂ) 0
    simp_rw [hsingle]
    rw [Finset.sum_eq_single m]
    · by_cases hkm : k = m <;> simp [hkm]
    · intro r _ hrm; simp [hrm]
    · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ m))
  have hR1_km : dz k (dzbar m (cplx R₁)) 0 = 0 := by
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · rw [← Complex.conj_conj (dz k (dzbar m (cplx R₁)) 0), hR1_conj k m,
        hR1_off k m hk1 hkp hkm, map_zero]
    · exact hR1_vb k hk1 hkp
    · exact hR1_off m k hm1 hmp hmk
  rw [hre0, zero_add, hquad1, hR1_km, add_zero]

/-! ### 3. Polydisc, rescaling, pullback, and uniform convergence helpers -/

private theorem lf_polydiscR_subset_of_open {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ polydiscR n ρ ⊆ U := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨min 1 (r / ((n : ℝ) + 1)), lt_min zero_lt_one (div_pos hr_pos (by positivity)),
    min_le_left _ _, fun z hz => hr_ball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  set ρ := min 1 (r / ((n : ℝ) + 1))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hr_pos (by positivity))
  have hρ_le : ρ ≤ r / ((n : ℝ) + 1) := min_le_right _ _
  have hsq : ‖z‖ ^ 2 < r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le : (∑ i : Fin n, ‖z i‖ ^ 2) ≤ (n : ℝ) * ρ ^ 2 := by
      calc (∑ i : Fin n, ‖z i‖ ^ 2)
          ≤ ∑ _ : Fin n, ρ ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              sq_le_sq' (by linarith [norm_nonneg (z i), hρ_pos]) (hz i).le
        _ = (n : ℝ) * ρ ^ 2 := by simp
    have hn_lt : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul1 : (n : ℝ) * ρ ^ 2 < ((n : ℝ) + 1) ^ 2 * ρ ^ 2 :=
      mul_lt_mul_of_pos_right hn_lt (sq_pos_of_pos hρ_pos)
    have hmul2 : ((n : ℝ) + 1) ^ 2 * ρ ^ 2 ≤ r ^ 2 := by
      have h1 : ((n : ℝ) + 1) * ρ ≤ r := by
        calc ((n : ℝ) + 1) * ρ ≤ ((n : ℝ) + 1) * (r / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hρ_le (by positivity)
          _ = r := mul_div_cancel₀ r (by positivity)
      calc ((n : ℝ) + 1) ^ 2 * ρ ^ 2 = (((n : ℝ) + 1) * ρ) ^ 2 := by ring
        _ ≤ r ^ 2 := sq_le_sq' (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hρ_pos.le]) h1
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le hsq

private theorem lf_dilationWt_mapsTo_polydiscR {n T : ℕ} {μ : Fin n → ℝ}
    (hT : 0 < T) (hμ : ∀ i : Fin n, (T : ℝ)⁻¹ ≤ μ i)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ (ρ / 2) ^ T) :
    Set.MapsTo (dilationWt μ t) (polydiscR n (3 / 2)) (polydiscR n ρ) := by
  intro w hw i
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
  have hρ2_lt1 : ρ / 2 < 1 := by linarith
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le (pow_lt_one₀ hρ2_pos.le hρ2_lt1 hT.ne')
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTinv_nn : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr hTpos.le
  have hpow1 : Real.rpow t (μ i) ≤ Real.rpow t ((T : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht_lt1.le (hμ i)
  have hpow2 : Real.rpow t ((T : ℝ)⁻¹) ≤ Real.rpow ((ρ / 2) ^ T) ((T : ℝ)⁻¹) :=
    Real.rpow_le_rpow ht0.le ht_le hTinv_nn
  have hpow3 : Real.rpow ((ρ / 2) ^ T) ((T : ℝ)⁻¹) = ρ / 2 := by
    have hnat : (ρ / 2) ^ T = Real.rpow (ρ / 2) (T : ℝ) := (Real.rpow_natCast (ρ / 2) T).symm
    have hmul : Real.rpow (Real.rpow (ρ / 2) (T : ℝ)) ((T : ℝ)⁻¹) =
        Real.rpow (ρ / 2) ((T : ℝ) * (T : ℝ)⁻¹) :=
      (Real.rpow_mul hρ2_pos.le (T : ℝ) ((T : ℝ)⁻¹)).symm
    rw [hnat, hmul, mul_inv_cancel₀ hTpos.ne']
    exact Real.rpow_one (ρ / 2)
  have hpow_le : Real.rpow t (μ i) ≤ ρ / 2 := hpow1.trans (hpow2.trans_eq hpow3)
  have hpow_pos : 0 < Real.rpow t (μ i) := Real.rpow_pos_of_pos ht0 (μ i)
  change ‖((Real.rpow t (μ i) : ℝ) : ℂ) * w i‖ < ρ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
  calc Real.rpow t (μ i) * ‖w i‖
      < Real.rpow t (μ i) * (3 / 2) := mul_lt_mul_of_pos_left (hw i) hpow_pos
    _ ≤ (ρ / 2) * (3 / 2) := mul_le_mul_of_nonneg_right hpow_le (by norm_num)
    _ < ρ := by linarith

private noncomputable def lfDilationCLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →L[ℂ] Cn n :=
  ({ toFun := dilationWt μ t
     map_add' := fun x y => by apply Cn.ext; intro i; simp [dilationWt, C84.weightDilation, mul_add]
     map_smul' := fun c x => by
       apply Cn.ext; intro i
       simp only [dilationWt, C84.weightDilation_apply, RingHom.id_apply, PiLp.smul_apply,
         smul_eq_mul]
       ring } : Cn n →ₗ[ℂ] Cn n).toContinuousLinearMap

private theorem lf_contDiff_dilationWt {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (dilationWt μ t) :=
  ((lfDilationCLM μ t).restrictScalars ℝ).contDiff

private theorem lf_wirt_sub_on {n : ℕ} (α β : Fin n → ℕ) {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) {x : Cn n} (hx : x ∈ U) :
    wirt α β (f - g) x = wirt α β f x - wirt α β g x := by
  have heq : f - g = f + (fun y => (-1 : ℂ) * g y) := by funext y; simp [sub_eq_add_neg]
  rw [heq, wirt_add_on α β hf (contDiffOn_const.mul hg) hU (by simp) hx,
    congrFun (wirt_const_mul α β (-1 : ℂ) g) x]
  ring

private theorem lf_norm_wirt_le_fullCTnormScalar_one {n m : ℕ} {g : Cn n → ℂ}
    (hg : ContDiffOn ℝ ∞ g (polydiscR n (3 / 2)))
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ m)
    {z : Cn n} (hz : z ∈ closedPolydiscR n 1) :
    ‖wirt α β g z‖ ≤ fullCTnormScalar m (closedPolydiscR n 1) g := by
  have hsub : closedPolydiscR n 1 ⊆ polydiscR n (3 / 2) := fun _ hw j =>
    lt_of_le_of_lt (hw j) (by norm_num)
  have hbdd : BddAbove ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n 1) :=
    bddAbove_wirt_image_of_contDiffOn (isCompact_closedPolydiscR 1) (isOpen_polydiscR (3 / 2))
      hsub (hg.of_le (by simp))
  have hle_sup : ‖wirt α β g z‖ ≤
      sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n 1) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n 1) :=
    (norm_nonneg _).trans hle_sup
  have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n m :=
    Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
  have h1 : Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n 1)) ≤
      (Catlin.Standard.Calculus.biMidxLe n m).sup fun p =>
        Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' closedPolydiscR n 1)) :=
    Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' closedPolydiscR n 1))) hmem
  have hcoe :
      (Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n 1)) : ℝ) ≤
        fullCTnormScalar m (closedPolydiscR n 1) g := by
    exact_mod_cast h1
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

private theorem lf_tendsto_wirt_uniform_closedOne {n m : ℕ}
    {φ : ℝ → Cn n → ℂ} {ψ : Cn n → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hφ_cd : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ContDiffOn ℝ ∞ (φ t) (polydiscR n (3 / 2)))
    (hψ_cd : ContDiffOn ℝ ∞ ψ (polydiscR n (3 / 2)))
    (hlim : Tendsto (fun t : ℝ => fullCTnormScalar m (closedPolydiscR n 1) (φ t - ψ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) :
    ∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ w ∈ closedPolydiscR n 1,
        ‖wirt α β (φ t) w - wirt α β ψ w‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨min t₁ (δ₀ / 2), lt_min ht₁ (half_pos hδ₀_pos), fun t ht w hw => ?_⟩
  have ht_t1 : t ∈ Set.Ioc (0 : ℝ) t₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hw_open : w ∈ polydiscR n (3 / 2) := fun j => lt_of_le_of_lt (hw j) (by norm_num)
  have hsub_eq : wirt α β (φ t) w - wirt α β ψ w = wirt α β (φ t - ψ) w :=
    (lf_wirt_sub_on α β (hφ_cd t ht_t1) hψ_cd (isOpen_polydiscR (3 / 2)) hw_open).symm
  rw [hsub_eq]
  have hbd := lf_norm_wirt_le_fullCTnormScalar_one ((hφ_cd t ht_t1).sub hψ_cd) hαβ hw
  have hdist : dist (fullCTnormScalar m (closedPolydiscR n 1) (φ t - ψ)) 0 < ε := by
    apply hδ₀ ht.1
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hδ₀_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (fullCTnormScalar_nonneg _ _ _)] at hdist
  exact hbd.trans hdist.le

private theorem lf_uniform_conj_mul {n : ℕ} {a_t b_t : ℝ → Cn n → ℂ} {a_s b_s : Cn n → ℂ}
    {C_a C_b : ℝ} (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_bd : ∀ w ∈ closedPolydiscR n 1, ‖a_s w‖ ≤ C_a)
    (hb_bd : ∀ w ∈ closedPolydiscR n 1, ‖b_s w‖ ≤ C_b)
    (ha_conv : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      ∀ w ∈ closedPolydiscR n 1, ‖a_t t w - a_s w‖ ≤ ε)
    (hb_conv : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      ∀ w ∈ closedPolydiscR n 1, ‖b_t t w - b_s w‖ ≤ ε) :
    ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      ∀ w ∈ closedPolydiscR n 1,
        ‖a_t t w * conj (b_t t w) - a_s w * conj (b_s w)‖ ≤ ε := by
  intro ε hε
  let η : ℝ := min 1 (ε / (C_a + C_b + 2))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by linarith))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le_div : η ≤ ε / (C_a + C_b + 2) := min_le_right _ _
  obtain ⟨δ₁, hδ₁, ha⟩ := ha_conv hη_pos
  obtain ⟨δ₂, hδ₂, hb⟩ := hb_conv hη_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht w hw => ?_⟩
  have ha' := ha t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ w hw
  have hb' := hb t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ w hw
  have hb_t_bd : ‖b_t t w‖ ≤ C_b + 1 := by
    calc ‖b_t t w‖ = ‖b_s w + (b_t t w - b_s w)‖ := by ring_nf
      _ ≤ ‖b_s w‖ + ‖b_t t w - b_s w‖ := norm_add_le _ _
      _ ≤ C_b + 1 := add_le_add (hb_bd w hw) (hb'.trans hη_le1)
  have hsplit : a_t t w * conj (b_t t w) - a_s w * conj (b_s w) =
      (a_t t w - a_s w) * conj (b_t t w) + a_s w * conj (b_t t w - b_s w) := by
    rw [map_sub]; ring
  rw [hsplit]
  calc ‖(a_t t w - a_s w) * conj (b_t t w) + a_s w * conj (b_t t w - b_s w)‖
      ≤ ‖(a_t t w - a_s w) * conj (b_t t w)‖ + ‖a_s w * conj (b_t t w - b_s w)‖ :=
        norm_add_le _ _
    _ = ‖a_t t w - a_s w‖ * ‖b_t t w‖ + ‖a_s w‖ * ‖b_t t w - b_s w‖ := by
        simp only [norm_mul, RCLike.norm_conj]
    _ ≤ η * (C_b + 1) + C_a * η := by
        exact add_le_add
          (mul_le_mul ha' hb_t_bd (norm_nonneg _) hη_pos.le)
          (mul_le_mul (ha_bd w hw) hb' (norm_nonneg _) hCa)
    _ = (C_a + C_b + 1) * η := by ring
    _ ≤ (C_a + C_b + 2) * (ε / (C_a + C_b + 2)) := by
        exact mul_le_mul (by linarith) hη_le_div hη_pos.le (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem lf_uniform_fin_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F_t : ι → ℝ → Cn n → ℂ} {F_s : ι → Cn n → ℂ}
    (hconv : ∀ q ∈ S, ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      ∀ w ∈ closedPolydiscR n 1, ‖F_t q t w - F_s q w‖ ≤ ε) :
    ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      ∀ w ∈ closedPolydiscR n 1,
        ‖(∑ q ∈ S, F_t q t w) - ∑ q ∈ S, F_s q w‖ ≤ ε := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ _ => by simp [hε.le]⟩
  | @insert a s ha ih =>
    intro ε hε
    obtain ⟨δ₁, hδ₁, ha_conv⟩ := hconv a (Finset.mem_insert_self a s) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hs_conv⟩ := ih (fun q hq => hconv q (Finset.mem_insert_of_mem hq)) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht w hw => ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by
      linarith [ha_conv t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ w hw,
        hs_conv t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ w hw])

private theorem lf_forall_fin_Ioc {ι : Type*} (S : Finset ι) {P : ι → ℝ → Prop}
    (hP : ∀ q ∈ S, ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ, P q t) :
    ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ q ∈ S, P q t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ h => by simp at h⟩
  | @insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, ha_P⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨δ₂, hδ₂, hs_P⟩ := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact ha_P t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    · exact hs_P t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ q hqs

private theorem lf_pullback_apply_scale {n : ℕ} (c d : ℂ) (L : VField n) (g : Cn n → ℂ) (w : Cn n) :
    VField.apply (fun y : Cn n => c • L y) (fun y => d * g y) w = c * d * L.apply g w := by
  rw [VField.apply_def, VField.apply_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (c * L w k) * dz k (fun y => d * g y) w = _
  rw [dz_const_mul]
  ring

private theorem lf_pullback_ddbar_scale {n : ℕ} (c₁ : ℂ) (c₂ : ℝ) (d : ℂ)
    (L₁ L₂ : VField n) (g : Cn n → ℂ) (w : Cn n) :
    CVField.ddbar (fun y => d * g y)
        (CVField.ofHol (fun y => c₁ • L₁ y))
        (CVField.ofBar (fun y => (c₂ : ℂ) • L₂ y)) w =
      c₁ * (c₂ : ℂ) * d * CVField.ddbar g (CVField.ofHol L₁) (CVField.ofBar L₂) w := by
  rw [ddbar_ofHol_ofBar_sum, ddbar_ofHol_ofBar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdzbar : dzbar m (fun y => d * g y) = fun y => d * dzbar m g y := by
    funext y; exact dzbar_const_mul m d g y
  rw [hdzbar, dz_const_mul]
  change (d * dz k (dzbar m g) w) * (c₁ * L₁.coeff k w) * conj ((c₂ : ℂ) * L₂.coeff m w) = _
  rw [map_mul, Complex.conj_ofReal]
  ring

private theorem lf_cvfield_ofHol_pullback {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    (Δ : Cn n → Cn n) (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) (L : VField n) :
    CVField.ofHol (VField.pullback Δ L) = CVField.pullback Δ (CVField.ofHol L) := by
  apply CVField.ext
  · rfl
  · funext w
    apply Cn.ext
    intro k
    change 0 = (VField.pullback Δ 0 w) k
    rw [Catlin.Cited.pullback_of_eq_diagReal_vf hd hΔ 0 w]
    simp

private theorem lf_cvfield_ofBar_pullback {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    (Δ : Cn n → Cn n) (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) (L : VField n) :
    CVField.ofBar (VField.pullback Δ L) = CVField.pullback Δ (CVField.ofBar L) := by
  apply CVField.ext
  · funext w
    apply Cn.ext
    intro k
    change 0 = (VField.pullback Δ 0 w) k
    rw [Catlin.Cited.pullback_of_eq_diagReal_vf hd hΔ 0 w]
    simp
  · rfl

private theorem lf_continuousOn_bound_closedOne {n : ℕ} {f : Cn n → ℂ}
    (hf : ContinuousOn f (closedPolydiscR n 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedPolydiscR n 1, ‖f w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedPolydiscR (n := n) 1).exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩

end Helpers

/-- [c87:aux:W7b-limit-field] Global invertibility of the truncated system matrix `M*(w)` on `ℂⁿ`, weighted filtration `L^∞_θ ∈ 𝒱(1/λ_{v+1}; Λ̃)`, polynomial truncation `L*_θ = H^{\mathrm{vf}}_{1/λ_{v+1}} L^∞_θ`, and uniqueness of homogeneous solutions when `λ_{v+1} ≥ 3`. -/
theorem limitField {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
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
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0))
    (hS3_Rk : ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0))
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
    (hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k).tail) z))
    (hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i))
    (hS8_b : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j))
    {U_θ : Set (Cn n)} (hU_open : IsOpen U_θ) (h0_U : (0 : Cn n) ∈ U_θ)
    (hU_sub : U_θ ⊆ unitPolydisc n) {L_lim : Cn n → VField n}
    (hL_lim : ∀ θ : Cn n,
      ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w ∈ U_θ, (L_lim θ).apply (cplx (S_sys i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ U_θ,
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j)) w = 0)) :
    let S_star : Fin n → Cn n → ℝ := fun i w =>
      (truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i)) w).re
    let L_star : Fin n → VField n := fun j =>
      truncVF10List Λ_ext (listRecip n Λ_ext j) (L_sys j)
    let w_next : ℝ := listRecip n Λ_ext ⟨v, hvn⟩
    let M_star : Cn n → Matrix (Fin v) (Fin v) ℂ := fun w =>
      Matrix.of fun i k =>
        let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
        let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hvn⟩
        if i.val = 0 then
          dz k' (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩)) w
        else if i.val ≤ p then
          CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (VField.coord k')) (CVField.ofBar (L_star i')) w
        else
          dz k' (cplx (S_star i')) w
    let B_conj : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun j m =>
        conj ((L_sys ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt)
          (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩).coeff
          ⟨m.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ m.isLt)
            (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩ 0)
    (∀ w : Cn n, (M_star w).det = B_conj.det ∧ (M_star w).det ≠ 0) ∧
    (∀ θ : Cn n,
      L_lim θ ∈ vclass10List n Λ_ext w_next ∧
      let L_star_θ : VField n := truncVF10List Λ_ext w_next (L_lim θ)
      L_star_θ ∈ C84.HclassVF10 (listRecip n Λ_ext) w_next ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L_star_θ.coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w : Cn n, L_star_θ.apply (cplx (S_star i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w : Cn n,
          CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol L_star_θ) (CVField.ofBar (L_star j)) w = 0) ∧
      (∀ L' : VField n,
        (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L'.coeff s w = θ s) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w : Cn n, L'.apply (cplx (S_star i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w : Cn n,
            CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol L') (CVField.ofBar (L_star j)) w = 0) →
        L' = L_star_θ) ∧
      (∀ k : Fin n, L_star_θ.coeff k 0 = if v ≤ k.val then θ k else 0)) ∧
    (∀ L : VField n,
      L ∈ C84.HclassVF10 (listRecip n Λ_ext) w_next →
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w : Cn n, L.apply (cplx (S_star i)) w = 0) →
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w : Cn n,
          CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol L) (CVField.ofBar (L_star j)) w = 0) →
      ∃ c : Cn n,
        (∀ j : Fin n, j.val < v → c j = 0) ∧
        (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L.coeff s w = c s) ∧
        L = truncVF10List Λ_ext w_next (L_lim c)) := by
  intro S_star L_star w_next M_star B_conj
  let μ : Fin n → ℝ := listRecip n Λ_ext
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  have hW : weightedDefs n μ := weightedDefs.ofGammaPrime hΛ_mem
  have hμ_pos : ∀ i : Fin n, 0 < μ i := hW.recip_pos
  have hRules := weightedRules hW
  have hwt := lf_weight_props hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3 hS6_len hS6_alpha hS6_gamma
  rcases hwt with ⟨hne_list, hμ0, hlam_two, hlam_ge3_tail, hlam_bounds, hT3, hμ_bounds,
    hmono, htail, hlt_v, hle_p, hw_pos, hw_le⟩
  have hTS := truncatedStructure hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3
    hS1_smooth hSi_smooth hL_smooth hS2_zero hS2_R1 hS3_Rk hS5_tang hS5_orth
    hS6_len hS6_alpha hS6_beta hS6_gamma hS6_xii hS8_s hS8_b
  have hS_real : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_star i) = truncFn μ (μ i) (cplx (S_sys i)) := hTS.1
  rcases hS2_R1 with ⟨R₁, hR1_sm, _, hR1_df, hs1_eq, _, hR1_vb, hR1_vc⟩
  have hOrig := lf_origin_s1_derivs (Nat.zero_lt_of_lt hvn) (by omega)
    hR1_sm hR1_df hs1_eq hR1_vb hR1_vc
  -- Part (a): det (M_star w) = B_conj.det and (M_star w).det ≠ 0 for all w
  have part_a : ∀ w : Cn n, (M_star w).det = B_conj.det ∧ (M_star w).det ≠ 0 := by
    intro w
    let e1 : Fin 1 ⊕ Fin (v - 1) ≃ Fin v := lfFinAddEquiv (by omega)
    let M1 : Matrix (Fin 1 ⊕ Fin (v - 1)) (Fin 1 ⊕ Fin (v - 1)) ℂ :=
      (M_star w).reindex e1.symm e1.symm
    have hdet1 : (M_star w).det = M1.det := (Matrix.det_reindex_self e1.symm (M_star w)).symm
    have h11 : M1.toBlocks₁₁ = 1 := by
      ext i j
      fin_cases i; fin_cases j
      change (M_star w) (e1 (Sum.inl 0)) (e1 (Sum.inl 0)) = 1
      simp only [e1, lfFinAddEquiv_inl, M_star, Matrix.of_apply]
      have hi0_eq : (⟨(0 : Fin 1).val, Nat.lt_trans (by omega : 0 < v) hvn⟩ : Fin n) = i₀ := rfl
      change dz ⟨(0 : Fin 1).val, _⟩ (cplx (S_star ⟨0, _⟩)) w = 1
      rw [hi0_eq]
      have hdz_eq : dz i₀ (cplx (S_star i₀)) =
          truncFn μ (μ i₀ - μ i₀) (dz i₀ (cplx (S_sys i₀))) := by
        dsimp only [μ]
        rw [hS_real i₀ (Or.inl rfl)]
        exact ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) i₀).2.2.2.1).symm
      rw [hdz_eq]
      dsimp only [μ]
      rw [hμ0, sub_self, (hRules.2.2.2.2.2.2 _).2 w]
      exact hOrig.1
    have h21 : M1.toBlocks₂₁ = 0 := by
      ext i j
      fin_cases j
      change (M_star w) (e1 (Sum.inr i)) (e1 (Sum.inl 0)) = 0
      have hi0 : 1 + i.val ≠ 0 := by omega
      simp only [e1, lfFinAddEquiv_inr, lfFinAddEquiv_inl, M_star, Matrix.of_apply, hi0,
        ↓reduceIte]
      let i' : Fin n := ⟨1 + i.val, by omega⟩
      have hi0_eq : (⟨(0 : Fin 1).val, Nat.lt_trans (by omega : 0 < v) hvn⟩ : Fin n) = i₀ := rfl
      by_cases hip : 1 + i.val ≤ p
      · simp only [hip, ↓reduceIte]
        rw [hi0_eq, lf_ddbar_coord_ofBar_eq_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hdzbar : dzbar m (cplx (S_star i₀)) =
            truncFn μ (μ i₀ - μ m) (dzbar m (cplx (S_sys i₀))) := by
          dsimp only [μ]
          rw [hS_real i₀ (Or.inl rfl)]
          exact ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) m).2.2.2.2.2).symm
        have hdz : dz i₀ (dzbar m (cplx (S_star i₀))) =
            truncFn μ (μ i₀ - μ m - μ i₀) (dz i₀ (dzbar m (cplx (S_sys i₀)))) := by
          rw [hdzbar]
          exact ((hRules.2.1 ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) m).2.1) i₀).2.2.2.1).symm
        have hneg : μ i₀ - μ m - μ i₀ < 0 := by linarith [hμ_pos m]
        have h0 : dz i₀ (dzbar m (cplx (S_star i₀))) w = 0 := by
          change _ = (0 : Cn n → ℂ) w
          rw [hdz, lf_truncFn_eq_zero_of_neg hW hneg]
        change dz i₀ (dzbar m (cplx (S_star i₀))) w * conj ((L_star i').coeff m w) = 0
        rw [h0, zero_mul]
      · simp only [hip, ↓reduceIte]
        have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
        have hi'v : i'.val < v := by dsimp [i']; omega
        have hdz : dz i₀ (cplx (S_star i')) =
            truncFn μ (μ i' - μ i₀) (dz i₀ (cplx (S_sys i'))) := by
          dsimp only [μ]
          rw [hS_real i' (Or.inr ⟨hi'1, hi'v⟩)]
          exact ((hRules.2.1 (hS8_s i' (Or.inr ⟨hi'1, hi'v⟩)) i₀).2.2.2.1).symm
        have hμi'_le : μ i' ≤ 1 / 3 := (hlam_ge3_tail i' hi'1).2
        have hneg : μ i' - μ i₀ < 0 := by
          dsimp only [μ]; linarith [hμ0, hμi'_le]
        change dz i₀ (cplx (S_star i')) w = 0
        rw [hdz, lf_truncFn_eq_zero_of_neg hW hneg]
        rfl
    have hM1_eq : M1 = Matrix.fromBlocks M1.toBlocks₁₁ M1.toBlocks₁₂ M1.toBlocks₂₁ M1.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M1).symm
    have hM_D1 : (M_star w).det = M1.toBlocks₂₂.det := by
      calc (M_star w).det = M1.det := hdet1
        _ = (Matrix.fromBlocks 1 M1.toBlocks₁₂ 0 M1.toBlocks₂₂).det := by
            rw [← h11, ← h21, ← hM1_eq]
        _ = M1.toBlocks₂₂.det := by
            rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    let D1 : Matrix (Fin (v - 1)) (Fin (v - 1)) ℂ := M1.toBlocks₂₂
    let e2 : Fin p ⊕ Fin (v - 1 - p) ≃ Fin (v - 1) := lfFinAddEquiv (by omega)
    let D2 : Matrix (Fin p ⊕ Fin (v - 1 - p)) (Fin p ⊕ Fin (v - 1 - p)) ℂ :=
      D1.reindex e2.symm e2.symm
    have hdet2 : D1.det = D2.det := (Matrix.det_reindex_self e2.symm D1).symm
    have hD2_eq : D2 = Matrix.fromBlocks D2.toBlocks₁₁ D2.toBlocks₁₂ D2.toBlocks₂₁ D2.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks D2).symm
    have hD2_11 : D2.toBlocks₁₁ = B_conj := by
      ext j m
      have hj_lt : j.val < p := j.isLt
      have hm_lt : m.val < p := m.isLt
      change (M_star w) (e1 (Sum.inr (e2 (Sum.inl j)))) (e1 (Sum.inr (e2 (Sum.inl m)))) = B_conj j m
      have hj0 : 1 + j.val ≠ 0 := by omega
      have hjp : 1 + j.val ≤ p := by omega
      simp only [e1, e2, lfFinAddEquiv_inr, lfFinAddEquiv_inl, M_star, Matrix.of_apply,
        hj0, ↓reduceIte, hjp, B_conj]
      rw [lf_ddbar_coord_ofBar_eq_sum]
      let j' : Fin n := ⟨1 + j.val, by omega⟩
      let m' : Fin n := ⟨1 + m.val, by omega⟩
      have hm'1 : 1 ≤ m'.val := by dsimp [m']; omega
      have hm'p : m'.val ≤ p := by dsimp [m']; omega
      have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
      have hj'p : j'.val ≤ p := by dsimp [j']; omega
      rw [Finset.sum_eq_single m']
      · have hdzbar : dzbar m' (cplx (S_star i₀)) =
            truncFn μ (μ i₀ - μ m') (dzbar m' (cplx (S_sys i₀))) := by
          dsimp only [μ]
          rw [hS_real i₀ (Or.inl rfl)]
          exact ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) m').2.2.2.2.2).symm
        have hdz : dz m' (dzbar m' (cplx (S_star i₀))) =
            truncFn μ (μ i₀ - μ m' - μ m') (dz m' (dzbar m' (cplx (S_sys i₀)))) := by
          rw [hdzbar]
          exact ((hRules.2.1 ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) m').2.1) m').2.2.2.1).symm
        have hwt0 : μ i₀ - μ m' - μ m' = 0 := by
          dsimp only [μ]; rw [hμ0, (hlam_two m' hm'1 hm'p).2]; ring
        have h1 : dz m' (dzbar m' (cplx (S_star i₀))) w = 1 := by
          rw [hdz, hwt0, (hRules.2.2.2.2.2.2 _).2 w, hOrig.2 m' m' hm'1 hm'p hm'1 hm'p]
          simp
        have hL_eq : (L_star j').coeff m' w = (L_sys j').coeff m' 0 :=
          (hTS.2.2.2 w).2.2.2.1 j' m' hj'1 hj'p hm'1 hm'p
        change dz m' (dzbar m' (cplx (S_star i₀))) w * conj ((L_star j').coeff m' w) = _
        rw [h1, one_mul, hL_eq]
        have hj_eq : j' = ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt)
            (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩ := Fin.ext (by dsimp [j']; ring)
        have hm_eq : m' = ⟨m.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ m.isLt)
            (Nat.le_trans hpv (Nat.le_of_lt hvn))⟩ := Fin.ext (by dsimp [m']; ring)
        rw [hj_eq, hm_eq]
      · intro r _ hrm
        by_cases hr0 : r.val = 0
        · have hr_eq : r = i₀ := Fin.ext hr0
          rw [hr_eq]
          have hdzbar : dzbar i₀ (cplx (S_star i₀)) =
              truncFn μ (μ i₀ - μ i₀) (dzbar i₀ (cplx (S_sys i₀))) := by
            dsimp only [μ]
            rw [hS_real i₀ (Or.inl rfl)]
            exact ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) i₀).2.2.2.2.2).symm
          have hdz : dz m' (dzbar i₀ (cplx (S_star i₀))) =
              truncFn μ (μ i₀ - μ i₀ - μ m') (dz m' (dzbar i₀ (cplx (S_sys i₀)))) := by
            rw [hdzbar]
            exact ((hRules.2.1 ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) i₀).2.1) m').2.2.2.1).symm
          have hneg : μ i₀ - μ i₀ - μ m' < 0 := by linarith [hμ_pos m']
          have h0 : dz m' (dzbar i₀ (cplx (S_star i₀))) w = 0 := by
            rw [hdz, lf_truncFn_eq_zero_of_neg hW hneg]; rfl
          rw [h0, zero_mul]
        · by_cases hrp : r.val ≤ p
          · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
            have hdzbar : dzbar r (cplx (S_star i₀)) =
                truncFn μ (μ i₀ - μ r) (dzbar r (cplx (S_sys i₀))) := by
              dsimp only [μ]
              rw [hS_real i₀ (Or.inl rfl)]
              exact ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) r).2.2.2.2.2).symm
            have hdz : dz m' (dzbar r (cplx (S_star i₀))) =
                truncFn μ (μ i₀ - μ r - μ m') (dz m' (dzbar r (cplx (S_sys i₀)))) := by
              rw [hdzbar]
              exact ((hRules.2.1 ((hRules.2.1 (hS8_s i₀ (Or.inl rfl)) r).2.1) m').2.2.2.1).symm
            have hwt0 : μ i₀ - μ r - μ m' = 0 := by
              dsimp only [μ]; rw [hμ0, (hlam_two r hr1 hrp).2, (hlam_two m' hm'1 hm'p).2]; ring
            have h0 : dz m' (dzbar r (cplx (S_star i₀))) w = 0 := by
              rw [hdz, hwt0, (hRules.2.2.2.2.2.2 _).2 w, hOrig.2 m' r hm'1 hm'p hr1 hrp,
                ite_eq_right_iff.mpr (fun h => absurd h.symm hrm)]
            rw [h0, zero_mul]
          · have hr1 : p + 1 ≤ r.val := by omega
            have hμr : μ r ≤ 1 / 3 := (hlam_ge3_tail r hr1).2
            have hneg : μ r - μ j' < 0 := by
              dsimp only [μ]; rw [(hlam_two j' hj'1 hj'p).2]; linarith
            have h0 : (L_star j').coeff r w = 0 := by
              change truncFn μ (μ r - μ j') ((L_sys j').coeff r) w = 0
              rw [lf_truncFn_eq_zero_of_neg hW hneg]; rfl
            rw [h0, map_zero, mul_zero]
      · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ m'))
    have hD2_21 : D2.toBlocks₂₁ = 0 := by
      ext i k
      have hi_lt : i.val < v - 1 - p := i.isLt
      have hk_lt : k.val < p := k.isLt
      change (M_star w) (e1 (Sum.inr (e2 (Sum.inr i)))) (e1 (Sum.inr (e2 (Sum.inl k)))) = 0
      have hi0 : 1 + (p + i.val) ≠ 0 := by omega
      have hip : ¬ 1 + (p + i.val) ≤ p := by omega
      simp only [e1, e2, lfFinAddEquiv_inr, lfFinAddEquiv_inl, M_star, Matrix.of_apply,
        hi0, ↓reduceIte, hip]
      let i' : Fin n := ⟨1 + (p + i.val), by omega⟩
      let k' : Fin n := ⟨1 + k.val, by omega⟩
      have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
      have hi'v : i'.val < v := by dsimp [i']; omega
      have hk'1 : 1 ≤ k'.val := by dsimp [k']; omega
      have hk'p : k'.val ≤ p := by dsimp [k']; omega
      have hdz : dz k' (cplx (S_star i')) =
          truncFn μ (μ i' - μ k') (dz k' (cplx (S_sys i'))) := by
        dsimp only [μ]
        rw [hS_real i' (Or.inr ⟨hi'1, hi'v⟩)]
        exact ((hRules.2.1 (hS8_s i' (Or.inr ⟨hi'1, hi'v⟩)) k').2.2.2.1).symm
      have hneg : μ i' - μ k' < 0 := by
        dsimp only [μ]
        rw [(hlam_two k' hk'1 hk'p).2]
        linarith [(hlam_ge3_tail i' hi'1).2]
      change dz k' (cplx (S_star i')) w = 0
      rw [hdz, lf_truncFn_eq_zero_of_neg hW hneg]
      rfl
    have hD2_22_det : D2.toBlocks₂₂.det = 1 := by
      let m_dim : ℕ := v - 1 - p
      let U : Matrix (Fin m_dim) (Fin m_dim) ℂ := D2.toBlocks₂₂
      let blk : Fin m_dim → ℝ := fun a =>
        tildeLambdaVec n Λ_ext ⟨1 + (p + a.val), by have := a.isLt; omega⟩
      rcases hTS.2.2.1 with ⟨R_star, hRstar⟩
      have hU_entry : ∀ a b : Fin m_dim,
          U a b = dz ⟨1 + (p + b.val), by have := b.isLt; omega⟩
            (cplx (S_star ⟨1 + (p + a.val), by have := a.isLt; omega⟩)) w := by
        intro a b
        have ha_lt : a.val < v - 1 - p := a.isLt
        change (M_star w) (e1 (Sum.inr (e2 (Sum.inr a)))) (e1 (Sum.inr (e2 (Sum.inr b)))) = _
        have ha0 : 1 + (p + a.val) ≠ 0 := by omega
        have hap : ¬ 1 + (p + a.val) ≤ p := by omega
        simp only [e1, e2, lfFinAddEquiv_inr, M_star, Matrix.of_apply, ha0, ↓reduceIte, hap]
      have hU_blk : U.BlockTriangular blk := by
        intro a b hab
        rw [hU_entry a b]
        let i' : Fin n := ⟨1 + (p + a.val), by have := a.isLt; omega⟩
        let k' : Fin n := ⟨1 + (p + b.val), by have := b.isLt; omega⟩
        have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
        have hi'v : i'.val < v := by dsimp [i']; omega
        have hdz : dz k' (cplx (S_star i')) =
            truncFn μ (μ i' - μ k') (dz k' (cplx (S_sys i'))) := by
          dsimp only [μ]
          rw [hS_real i' (Or.inr ⟨hi'1, hi'v⟩)]
          exact ((hRules.2.1 (hS8_s i' (Or.inr ⟨hi'1, hi'v⟩)) k').2.2.2.1).symm
        have hlt_lam : tildeLambdaVec n Λ_ext k' < tildeLambdaVec n Λ_ext i' := hab
        have hpos_k : 0 < tildeLambdaVec n Λ_ext k' := by
          linarith [(hlam_bounds k').1]
        have hpos_i : 0 < tildeLambdaVec n Λ_ext i' := by
          linarith [(hlam_bounds i').1]
        have hneg : μ i' - μ k' < 0 := by
          change listRecip n Λ_ext i' - listRecip n Λ_ext k' < 0
          rw [← inv_tildeLambdaVec_eq_listRecip hne_list i',
            ← inv_tildeLambdaVec_eq_listRecip hne_list k']
          have hinv := (inv_lt_inv₀ hpos_i hpos_k).mpr hlt_lam
          linarith
        rw [hdz, lf_truncFn_eq_zero_of_neg hW hneg]; rfl
      have hU_diag_block : ∀ a b : Fin m_dim, blk a = blk b → a ≤ b →
          U a b = if a = b then 1 else 0 := by
        intro a b hblk hab
        rw [hU_entry a b]
        let i' : Fin n := ⟨1 + (p + a.val), by have := a.isLt; omega⟩
        let k' : Fin n := ⟨1 + (p + b.val), by have := b.isLt; omega⟩
        have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
        have hi'v : i'.val < v := by dsimp [i']; omega
        obtain ⟨_, _, hR_im, hR_rise, _, hSi_formula⟩ := hRstar i' hi'1 hi'v
        let sameWt : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
          (fun j => p + 1 ≤ j.val ∧ j.val < i'.val ∧
            tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i')
        have hlin_cd : ContDiff ℝ ∞ (fun y : Cn n =>
            cplx (fun x => 2 * (x i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * x j).re) y) := by
          have hc_fn : (fun x : Cn n =>
              ((2 * (x i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * x j).re : ℝ) : ℂ)) =
              fun x => (x i' + conj (x i')) +
                ∑ j ∈ sameWt, (dz j (cplx (S_sys i')) 0 * x j +
                  conj (dz j (cplx (S_sys i')) 0) * conj (x j)) := by
            funext x
            rw [Complex.add_re, Complex.re_sum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
              Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
            congr 1
            · apply Complex.ext <;> (simp; try ring)
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              apply Complex.ext <;> simp <;> ring
          have hc_eq : (fun y : Cn n =>
              cplx (fun x => 2 * (x i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * x j).re) y) =
              fun x => (x i' + conj (x i')) +
                ∑ j ∈ sameWt, (dz j (cplx (S_sys i')) 0 * x j +
                  conj (dz j (cplx (S_sys i')) 0) * conj (x j)) := hc_fn
          rw [hc_eq]
          have hcoord : ∀ j : Fin n, ContDiff ℝ ∞ (fun x : Cn n => x j) := fun j =>
            ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          refine ((hcoord i').add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hcoord i'))).add
            (ContDiff.sum fun j _ =>
              (contDiff_const.mul (hcoord j)).add
                (contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hcoord j))))
        have hSi_cplx : cplx (S_star i') =
            (fun x : Cn n =>
              cplx (fun y => 2 * (y i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * y j).re) x) +
              Poly.toFn (R_star i') := by
          funext x
          have hSi_re : S_star i' x =
              2 * (x i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * x j).re +
                (Poly.toFn (R_star i') x).re := hSi_formula x
          rw [Pi.add_apply, cplx_apply, hSi_re, Complex.ofReal_add, cplx_apply]
          congr 1
          apply Complex.ext
          · simp [Complex.ofReal_re]
          · simp [hR_im x]
        have hR_dz : dz k' (Poly.toFn (R_star i')) w = 0 := by
          rw [Poly.dz_toFn]
          have hpz : Poly.pderivZ k' (R_star i') = 0 := by
            apply Poly.ext_coeff
            intro α β
            rw [Poly.zcoeff_pderivZ, Poly.zcoeff_zero]
            by_cases hc0 : Poly.zcoeff (R_star i') (α + Pi.single k' 1) β = 0
            · simp [hc0]
            · have hlt := hR_rise (α + Pi.single k' 1) β hc0 k' (by simp)
              have heq_lam : tildeLambdaVec n Λ_ext i' = tildeLambdaVec n Λ_ext k' := hblk
              linarith
          change Poly.toFn (Poly.pderivZ k' (R_star i')) w = 0
          rw [hpz]
          simp
        rw [hSi_cplx, dz_add k' (hlin_cd.contDiffAt.differentiableAt (by simp))
          ((Poly.contDiff_toFn_real (k := ∞) (R_star i')).contDiffAt.differentiableAt (by simp)),
          hR_dz, add_zero]
        have hc_split :
            (fun x : Cn n =>
              cplx (fun y => 2 * (y i' + ∑ j ∈ sameWt, dz j (cplx (S_sys i')) 0 * y j).re) x) =
              cplx (fun y => 2 * (y i').re) +
                fun y => ∑ j ∈ sameWt, (dz j (cplx (S_sys i')) 0 * y j +
                  conj (dz j (cplx (S_sys i')) 0) * conj (y j)) := by
          funext x
          rw [Pi.add_apply, cplx_apply, Complex.add_re, mul_add, Complex.ofReal_add,
            cplx_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.re_sum,
            Finset.mul_sum, Complex.ofReal_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          apply Complex.ext <;> simp <;> ring
        have hsum_cd : ∀ j ∈ sameWt, ContDiffOn ℝ ∞ (fun y : Cn n =>
            dz j (cplx (S_sys i')) 0 * y j +
              conj (dz j (cplx (S_sys i')) 0) * conj (y j)) Set.univ := fun j _ => by
          have h1 : ContDiff ℝ ∞ (fun y : Cn n => y j) :=
            ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          exact ((contDiff_const.mul h1).add
            (contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1))).contDiffOn
        have hsum_cd_all : ContDiff ℝ ∞ (fun y : Cn n =>
            ∑ j ∈ sameWt, (dz j (cplx (S_sys i')) 0 * y j +
              conj (dz j (cplx (S_sys i')) 0) * conj (y j))) := by
          refine ContDiff.sum fun j _ => ?_
          have h1 : ContDiff ℝ ∞ (fun y : Cn n => y j) :=
            ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          exact (contDiff_const.mul h1).add
            (contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1))
        have hre_cd : ContDiff ℝ ∞ (cplx (fun y : Cn n => 2 * (y i').re)) := by
          rw [lf_cplx_two_re_eq]
          have h1 : ContDiff ℝ ∞ (fun y : Cn n => y i') :=
            ((EuclideanSpace.proj i' : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
          exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
        rw [hc_split, dz_add k' (hre_cd.contDiffAt.differentiableAt (by simp))
          (hsum_cd_all.contDiffAt.differentiableAt (by simp)), lf_dz_two_re k' i' w]
        have hsum_dz : dz k' (fun y : Cn n =>
            ∑ j ∈ sameWt, (dz j (cplx (S_sys i')) 0 * y j +
              conj (dz j (cplx (S_sys i')) 0) * conj (y j))) w = 0 := by
          let F_term : Fin n → Cn n → ℂ := fun j y =>
            dz j (cplx (S_sys i')) 0 * y j +
              conj (dz j (cplx (S_sys i')) 0) * conj (y j)
          rw [← wirt_unitMidx_left k',
            wirt_sum_on (F := F_term) (unitMidx k') 0 sameWt hsum_cd isOpen_univ (by simp) (Set.mem_univ w)]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [wirt_unitMidx_left k']
          have hj_lt : j.val < i'.val := ((Finset.mem_filter.mp hj).2).2.1
          have hjk' : j ≠ k' := fun h => by
            subst h
            have : b.val < a.val := by dsimp [k', i'] at hj_lt; omega
            have : a.val ≤ b.val := hab
            omega
          have h1 : DifferentiableAt ℝ (fun y : Cn n => dz j (cplx (S_sys i')) 0 * y j) w :=
            (differentiableAt_const _).mul
              ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
          have h2 : DifferentiableAt ℝ (fun y : Cn n => conj (dz j (cplx (S_sys i')) 0) * conj (y j)) w :=
            (differentiableAt_const _).mul
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w
                ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
          change dz k' ((fun y : Cn n => dz j (cplx (S_sys i')) 0 * y j) +
            (fun y : Cn n => conj (dz j (cplx (S_sys i')) 0) * conj (y j))) w = 0
          rw [dz_add k' h1 h2, dz_const_mul, dz_coord,
            ite_eq_right_iff.mpr (fun h => absurd h hjk'), mul_zero,
            dz_const_mul, lf_dz_coord_conj, mul_zero, add_zero]
        rw [hsum_dz, add_zero]
        by_cases heq : a = b
        · subst heq; simp [i', k']
        · have hne : i' ≠ k' := fun h => heq (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [i', k'] at hv; omega))
          simp [heq, hne]
      exact lf_det_blockTriangular_lowerUnit U blk hU_blk
        (fun a b hblk hab => by rw [hU_diag_block a b hblk hab.le, ite_eq_right_iff.mpr (fun h => absurd h hab.ne)])
        (fun a => by rw [hU_diag_block a a rfl le_rfl, ite_eq_left_iff.mpr (fun h => absurd rfl h)])
    have hdet_eq : (M_star w).det = B_conj.det := by
      calc (M_star w).det = D1.det := hM_D1
        _ = D2.det := hdet2
        _ = (Matrix.fromBlocks B_conj D2.toBlocks₁₂ 0 D2.toBlocks₂₂).det := by
            rw [← hD2_11, ← hD2_21, ← hD2_eq]
        _ = B_conj.det * D2.toBlocks₂₂.det := Matrix.det_fromBlocks_zero₂₁ _ _ _
        _ = B_conj.det := by rw [hD2_22_det, mul_one]
    have hB_eq : B_conj =
        (leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).map
          (starRingEnd ℂ) := by
      ext j m
      rfl
    have hB_det_ne : B_conj.det ≠ 0 := by
      have hdet_conj : B_conj.det =
          conj ((leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det) := by
        rw [hB_eq]
        exact (RingHom.map_det (starRingEnd ℂ) _).symm
      have hK0_pos : 0 < K 0 := lt_of_lt_of_le zero_lt_one hK.2
      have hnorm_pos : 0 < ‖B_conj.det‖ := by
        rw [hdet_conj, RCLike.norm_conj]
        exact lt_of_lt_of_le (inv_pos.mpr hK0_pos) hS4_det
      exact norm_pos_iff.mp hnorm_pos
    exact ⟨hdet_eq, hdet_eq ▸ hB_det_ne⟩
  -- Smoothness of S_star and L_star everywhere on ℂⁿ
  have hS_star_cd : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ContDiffOn ℝ ∞ (cplx (S_star i)) Set.univ := by
    intro i hi
    rw [hS_real i hi]
    exact (Poly.contDiff_toFn_real _).contDiffOn
  have hL_star_coeff_cd : ∀ j m : Fin n, ContDiffOn ℝ ∞ ((L_star j).coeff m) Set.univ := by
    intro j m
    exact (Poly.contDiff_toFn_real _).contDiffOn
  -- Part (b): filtration, truncation properties, global uniqueness, and origin value
  have part_b :
      ∀ θ : Cn n,
        L_lim θ ∈ vclass10List n Λ_ext w_next ∧
        let L_star_θ : VField n := truncVF10List Λ_ext w_next (L_lim θ)
        L_star_θ ∈ C84.HclassVF10 (listRecip n Λ_ext) w_next ∧
        (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L_star_θ.coeff s w = θ s) ∧
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w : Cn n, L_star_θ.apply (cplx (S_star i)) w = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w : Cn n,
            CVField.ddbar (cplx (S_star i₀))
              (CVField.ofHol L_star_θ) (CVField.ofBar (L_star j)) w = 0) ∧
        (∀ L' : VField n,
          (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L'.coeff s w = θ s) →
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w : Cn n, L'.apply (cplx (S_star i)) w = 0) →
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w : Cn n,
              CVField.ddbar (cplx (S_star i₀))
                (CVField.ofHol L') (CVField.ofBar (L_star j)) w = 0) →
          L' = L_star_θ) ∧
        (∀ k : Fin n, L_star_θ.coeff k 0 = if v ≤ k.val then θ k else 0) := by
    obtain ⟨ρ, hρ_pos, hρ_le1, hρ_sub⟩ := lf_polydiscR_subset_of_open hU_open h0_U
    have hTpos : 0 < T := by omega
    let t_unit : ℝ := (1 / 2 : ℝ) ^ T
    let t_u : ℝ := (ρ / 2 : ℝ) ^ T
    have ht_unit_pos : 0 < t_unit := by positivity
    have ht_u_pos : 0 < t_u := by positivity
    have ht_u_le_unit : t_u ≤ t_unit := by
      dsimp only [t_u, t_unit]
      exact pow_le_pow_left₀ (by linarith) (by linarith) T
    have hMaps_unit : ∀ t ∈ Set.Ioc (0 : ℝ) t_unit,
        Set.MapsTo (dilationWt μ t) (polydiscR n (3 / 2)) (unitPolydisc n) := fun t ht =>
      lf_dilationWt_mapsTo_polydiscR (μ := μ) hTpos (fun r => (hμ_bounds r).1)
        zero_lt_one le_rfl ht.1 (by simpa only [t_unit] using ht.2)
    have hMaps_u : ∀ t ∈ Set.Ioc (0 : ℝ) t_u,
        Set.MapsTo (dilationWt μ t) (polydiscR n (3 / 2)) (polydiscR n ρ) := fun t ht =>
      lf_dilationWt_mapsTo_polydiscR (μ := μ) hTpos (fun r => (hμ_bounds r).1)
        hρ_pos hρ_le1 ht.1 (by simpa only [t_u] using ht.2)
    let Δ : ℝ → Cn n → Cn n := fun t => dilationWt μ t
    let S_t : ℝ → Fin n → Cn n → ℝ := fun t i w => Real.rpow t (- μ i) * S_sys i (Δ t w)
    let L_t : ℝ → Fin n → VField n := fun t j w =>
      (Real.rpow t (μ j) : ℂ) • VField.pullback (Δ t) (L_sys j) w
    -- Uniform convergence of rescaled S_t and L_t derivatives on closedPolydiscR n 1
    have hcplx_St : ∀ t i w, cplx (S_t t i) w =
        (Real.rpow t (- μ i) : ℂ) * cplx (S_sys i) (Δ t w) := fun t i w => by
      simp [S_t, cplx]
    have hSt_cd : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ t ∈ Set.Ioc (0 : ℝ) t_unit,
          ContDiffOn ℝ ∞ (cplx (S_t t i)) (polydiscR n (3 / 2)) := by
      intro i hi t ht
      have hSi_cd : ContDiffOn ℝ ∞ (cplx (S_sys i)) (unitPolydisc n) := by
        rcases hi with hi0 | ⟨hi1, hiv⟩
        · have hieq : i = i₀ := Fin.ext hi0
          rw [hieq]; exact hS1_smooth.cplx
        · exact (hSi_smooth i hi1 hiv).cplx
      have hfn : cplx (S_t t i) = fun w => (Real.rpow t (- μ i) : ℂ) * cplx (S_sys i) (Δ t w) := by
        funext w; exact hcplx_St t i w
      rw [hfn]
      exact contDiffOn_const.mul (hSi_cd.comp (lf_contDiff_dilationWt μ t).contDiffOn (hMaps_unit t ht))
    have hLt_coeff_eq : ∀ {t : ℝ} (ht : 0 < t) (j m : Fin n) (w : Cn n),
        (L_t t j).coeff m w = (Real.rpow t (-(μ m - μ j)) : ℂ) * (L_sys j).coeff m (Δ t w) := by
      intro t ht j m w
      let d : Fin n → ℝ := fun r => Real.rpow t (μ r)
      have hd : ∀ r : Fin n, 0 < d r := fun r => Real.rpow_pos_of_pos ht (μ r)
      change (Real.rpow t (μ j) : ℂ) * (VField.pullback (Δ t) (L_sys j)).coeff m w = _
      rw [Catlin.Cited.pullback_of_eq_diagReal_vf_coeff hd (fun _ _ => rfl)]
      dsimp only [d]
      have hpow : Real.rpow t (μ j) * (Real.rpow t (μ m))⁻¹ = Real.rpow t (-(μ m - μ j)) := by
        have h1 : (Real.rpow t (μ m))⁻¹ = Real.rpow t (-(μ m)) := (Real.rpow_neg ht.le (μ m)).symm
        have h2 : Real.rpow t (μ j) * Real.rpow t (-(μ m)) = Real.rpow t (μ j + -(μ m)) :=
          (Real.rpow_add ht (μ j) (-(μ m))).symm
        rw [h1, h2]
        congr 1; ring
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow]
    have hLt_cd : ∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
        ∀ t ∈ Set.Ioc (0 : ℝ) t_unit,
          ContDiffOn ℝ ∞ ((L_t t j).coeff m) (polydiscR n (3 / 2)) := by
      intro j m hj1 hjv t ht
      have hLj_cd : ContDiffOn ℝ ∞ ((L_sys j).coeff m) (unitPolydisc n) :=
        (VField.contDiffOn_iff_coeff (L_sys j) (unitPolydisc n)).mp (hL_smooth j hj1 hjv) m
      have hfn : (L_t t j).coeff m =
          fun w => (Real.rpow t (-(μ m - μ j)) : ℂ) * (L_sys j).coeff m (Δ t w) := by
        funext w; exact hLt_coeff_eq ht.1 j m w
      rw [hfn]
      exact contDiffOn_const.mul (hLj_cd.comp (lf_contDiff_dilationWt μ t).contDiffOn (hMaps_unit t ht))
    have hSt_dz_conv : ∀ (i k : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖dz k (cplx (S_t t i)) w - dz k (cplx (S_star i)) w‖ ≤ ε := by
      intro i k hi ε hε
      have hSi_cd : ContDiffOn ℝ ∞ (cplx (S_sys i)) (polydiscR n 1) := by
        rcases hi with hi0 | ⟨hi1, hiv⟩
        · have hieq : i = i₀ := Fin.ext hi0
          rw [hieq]; exact hS1_smooth.cplx
        · exact (hSi_smooth i hi1 hiv).cplx
      have hmaps1 : Set.MapsTo (dilationWt μ t_unit) (closedPolydiscR n 1) (polydiscR n 1) :=
        fun z hz => hMaps_unit t_unit ⟨ht_unit_pos, le_rfl⟩ (fun r => lt_of_le_of_lt (hz r) (by norm_num))
      have hres := (rescaling hW zero_lt_one hSi_cd (μ i)).1 (hS8_s i hi) 1
        (R := 1) (t_R := t_unit) zero_lt_one ht_unit_pos hmaps1
      have hres' : Tendsto (fun t : ℝ => fullCTnormScalar 1 (closedPolydiscR n 1)
          (cplx (S_t t i) - cplx (S_star i))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hres.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
        have hteq : (fun u => (Real.rpow t (- μ i) : ℂ) * cplx (S_sys i) (Δ t u)) -
            truncFn μ (μ i) (cplx (S_sys i)) =
            cplx (S_t t i) - cplx (S_star i) := by
          rw [hS_real i hi]
          congr 1; funext u; exact (hcplx_St t i u).symm
        rw [hteq]
      have huc := lf_tendsto_wirt_uniform_closedOne ht_unit_pos (hSt_cd i hi)
        ((hS_star_cd i hi).mono (Set.subset_univ _)) hres' (unitMidx k) 0 (by simp) hε
      simpa only [wirt_unitMidx_left] using huc
    have hSt0_dd_conv : ∀ (k m : Fin n),
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖dz k (dzbar m (cplx (S_t t i₀))) w - dz k (dzbar m (cplx (S_star i₀))) w‖ ≤ ε := by
      intro k m ε hε
      have hmaps1 : Set.MapsTo (dilationWt μ t_unit) (closedPolydiscR n 1) (polydiscR n 1) :=
        fun z hz => hMaps_unit t_unit ⟨ht_unit_pos, le_rfl⟩ (fun r => lt_of_le_of_lt (hz r) (by norm_num))
      have hres := (rescaling hW zero_lt_one hS1_smooth.cplx (μ i₀)).1 (hS8_s i₀ (Or.inl rfl)) 2
        (R := 1) (t_R := t_unit) zero_lt_one ht_unit_pos hmaps1
      have hres' : Tendsto (fun t : ℝ => fullCTnormScalar 2 (closedPolydiscR n 1)
          (cplx (S_t t i₀) - cplx (S_star i₀))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hres.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
        have hteq : (fun u => (Real.rpow t (- μ i₀) : ℂ) * cplx (S_sys i₀) (Δ t u)) -
            truncFn μ (μ i₀) (cplx (S_sys i₀)) =
            cplx (S_t t i₀) - cplx (S_star i₀) := by
          rw [hS_real i₀ (Or.inl rfl)]
          congr 1; funext u; exact (hcplx_St t i₀ u).symm
        rw [hteq]
      have huc := lf_tendsto_wirt_uniform_closedOne ht_unit_pos (hSt_cd i₀ (Or.inl rfl))
        ((hS_star_cd i₀ (Or.inl rfl)).mono (Set.subset_univ _)) hres'
        (unitMidx k) (unitMidx m) (by simp) hε
      simpa only [wirt_single_bar_eq, wirt_unitMidx_left] using huc
    have hLt_coeff_conv : ∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖(L_t t j).coeff m w - (L_star j).coeff m w‖ ≤ ε := by
      intro j m hj1 hjv ε hε
      have hLj_cd : ContDiffOn ℝ ∞ ((L_sys j).coeff m) (polydiscR n 1) :=
        (VField.contDiffOn_iff_coeff (L_sys j) (unitPolydisc n)).mp (hL_smooth j hj1 hjv) m
      have hmaps1 : Set.MapsTo (dilationWt μ t_unit) (closedPolydiscR n 1) (polydiscR n 1) :=
        fun z hz => hMaps_unit t_unit ⟨ht_unit_pos, le_rfl⟩ (fun r => lt_of_le_of_lt (hz r) (by norm_num))
      have hres := (rescaling hW zero_lt_one hLj_cd (μ m - μ j)).1 (hS8_b j hj1 hjv m) 0
        (R := 1) (t_R := t_unit) zero_lt_one ht_unit_pos hmaps1
      have hres' : Tendsto (fun t : ℝ => fullCTnormScalar 0 (closedPolydiscR n 1)
          ((L_t t j).coeff m - (L_star j).coeff m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hres.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
        have hteq : (fun u => (Real.rpow t (-(μ m - μ j)) : ℂ) * (L_sys j).coeff m (Δ t u)) -
            truncFn μ (μ m - μ j) ((L_sys j).coeff m) =
            (L_t t j).coeff m - (L_star j).coeff m := by
          congr 1
          funext u
          exact (hLt_coeff_eq ht j m u).symm
        rw [hteq]
      have huc := lf_tendsto_wirt_uniform_closedOne ht_unit_pos (hLt_cd j m hj1 hjv)
        ((hL_star_coeff_cd j m).mono (Set.subset_univ _)) hres' 0 0 (by simp) hε
      simpa only [wirt_zero] using huc
    have hddbar_coord_conv : ∀ (j k : Fin n), 1 ≤ j.val → j.val ≤ p →
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖CVField.ddbar (cplx (S_t t i₀)) (CVField.ofHol (VField.coord k))
                (CVField.ofBar (L_t t j)) w -
              CVField.ddbar (cplx (S_star i₀)) (CVField.ofHol (VField.coord k))
                (CVField.ofBar (L_star j)) w‖ ≤ ε := by
      intro j k hj1 hjp ε hε
      have hjv : j.val < v := by omega
      have hsum_eq_t : ∀ t w,
          CVField.ddbar (cplx (S_t t i₀)) (CVField.ofHol (VField.coord k))
            (CVField.ofBar (L_t t j)) w =
            ∑ m : Fin n, dz k (dzbar m (cplx (S_t t i₀))) w * conj ((L_t t j).coeff m w) :=
        fun t w => lf_ddbar_coord_ofBar_eq_sum _ k _ w
      have hsum_eq_s : ∀ w,
          CVField.ddbar (cplx (S_star i₀)) (CVField.ofHol (VField.coord k))
            (CVField.ofBar (L_star j)) w =
            ∑ m : Fin n, dz k (dzbar m (cplx (S_star i₀))) w * conj ((L_star j).coeff m w) :=
        fun w => lf_ddbar_coord_ofBar_eq_sum _ k _ w
      simp_rw [hsum_eq_t, hsum_eq_s]
      refine lf_uniform_fin_sum Finset.univ (fun m _ => ?_) hε
      have ha_cd : ContinuousOn (fun w => dz k (dzbar m (cplx (S_star i₀))) w) (closedPolydiscR n 1) :=
        ((((hS_star_cd i₀ (Or.inl rfl)).dzbar isOpen_univ m).dz isOpen_univ k).continuousOn).mono
          (Set.subset_univ _)
      have hb_cd : ContinuousOn (fun w => (L_star j).coeff m w) (closedPolydiscR n 1) :=
        ((hL_star_coeff_cd j m).continuousOn).mono (Set.subset_univ _)
      obtain ⟨Ca, hCa, ha_bd⟩ := lf_continuousOn_bound_closedOne ha_cd
      obtain ⟨Cb, hCb, hb_bd⟩ := lf_continuousOn_bound_closedOne hb_cd
      intro ε' hε'
      exact lf_uniform_conj_mul hCa hCb ha_bd hb_bd
        (fun {ε} hε => hSt0_dd_conv k m hε) (fun {ε} hε => hLt_coeff_conv j m hj1 hjv hε) hε'
    have hM_conv : ∀ (i k : Fin v),
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖lfSysMatrix (S_t t) (L_t t) v p hvn w i k - M_star w i k‖ ≤ ε := by
      intro i k ε hε
      let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
      let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hvn⟩
      by_cases hi0 : i.val = 0
      · simpa [lfSysMatrix, M_star, hi0, i₀] using hSt_dz_conv i₀ k' (Or.inl rfl) hε
      · by_cases hip : i.val ≤ p
        · have hi'1 : 1 ≤ i'.val := Nat.pos_of_ne_zero hi0
          simpa [lfSysMatrix, M_star, hi0, hip, i₀, i', k'] using
            hddbar_coord_conv i' k' hi'1 hip hε
        · have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
          have hi'v : i'.val < v := i.isLt
          simpa [lfSysMatrix, M_star, hi0, hip, i', k'] using
            hSt_dz_conv i' k' (Or.inr ⟨hi'1, hi'v⟩) hε
    have hg_basis_conv : ∀ (i : Fin v) (s : Fin n),
        ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          ∀ w ∈ closedPolydiscR n 1,
            ‖lfSysRHSBasis (S_t t) (L_t t) v p hvn s w i -
              lfSysRHSBasis S_star L_star v p hvn s w i‖ ≤ ε := by
      intro i s ε hε
      let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
      by_cases hi0 : i.val = 0
      · simpa [lfSysRHSBasis, hi0, i₀] using hSt_dz_conv i₀ s (Or.inl rfl) hε
      · by_cases hip : i.val ≤ p
        · have hi'1 : 1 ≤ i'.val := Nat.pos_of_ne_zero hi0
          simpa [lfSysRHSBasis, hi0, hip, i₀, i'] using hddbar_coord_conv i' s hi'1 hip hε
        · have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
          have hi'v : i'.val < v := i.isLt
          simpa [lfSysRHSBasis, hi0, hip, i'] using hSt_dz_conv i' s (Or.inr ⟨hi'1, hi'v⟩) hε
    -- Compact bounds on M_star on closedPolydiscR n 1
    have hMstar_cd : ∀ i k : Fin v, ContinuousOn (fun w => M_star w i k) (closedPolydiscR n 1) := by
      intro i k
      let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
      let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hvn⟩
      change ContinuousOn (fun w => lfSysMatrix S_star L_star v p hvn w i k) (closedPolydiscR n 1)
      dsimp only [lfSysMatrix, Matrix.of_apply]
      split_ifs
      · exact (((hS_star_cd i₀ (Or.inl rfl)).dz isOpen_univ k').continuousOn).mono (Set.subset_univ _)
      · simp_rw [lf_ddbar_coord_ofBar_eq_sum]
        refine continuousOn_finsetSum Finset.univ fun m _ => ?_
        exact (((((hS_star_cd i₀ (Or.inl rfl)).dzbar isOpen_univ m).dz isOpen_univ k').continuousOn).mono
          (Set.subset_univ _)).mul
          ((Complex.continuous_conj.comp_continuousOn
            (((hL_star_coeff_cd i' m).continuousOn).mono (Set.subset_univ _))))
      · rename_i hi0 hip
        have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
        have hi'v : i'.val < v := i.isLt
        exact (((hS_star_cd i' (Or.inr ⟨hi'1, hi'v⟩)).dz isOpen_univ k').continuousOn).mono
          (Set.subset_univ _)
    have hgstar_basis_cd : ∀ (i : Fin v) (s : Fin n),
        ContinuousOn (fun w => lfSysRHSBasis S_star L_star v p hvn s w i) (closedPolydiscR n 1) := by
      intro i s
      let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
      dsimp only [lfSysRHSBasis]
      split_ifs
      · exact (((hS_star_cd i₀ (Or.inl rfl)).dz isOpen_univ s).continuousOn).mono (Set.subset_univ _)
      · simp_rw [lf_ddbar_coord_ofBar_eq_sum]
        refine continuousOn_finsetSum Finset.univ fun m _ => ?_
        exact (((((hS_star_cd i₀ (Or.inl rfl)).dzbar isOpen_univ m).dz isOpen_univ s).continuousOn).mono
          (Set.subset_univ _)).mul
          ((Complex.continuous_conj.comp_continuousOn
            (((hL_star_coeff_cd i' m).continuousOn).mono (Set.subset_univ _))))
      · rename_i hi0 hip
        have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
        have hi'v : i'.val < v := i.isLt
        exact (((hS_star_cd i' (Or.inr ⟨hi'1, hi'v⟩)).dz isOpen_univ s).continuousOn).mono
          (Set.subset_univ _)
    have hKM_ex : ∃ K_M : ℝ, 1 ≤ K_M ∧
        ∀ w ∈ closedPolydiscR n 1, ∀ i k : Fin v, ‖M_star w i k‖ ≤ K_M := by
      choose C hC_nn hC using fun p : Fin v × Fin v =>
        lf_continuousOn_bound_closedOne (hMstar_cd p.1 p.2)
      refine ⟨1 + ∑ p : Fin v × Fin v, C p, ?_, fun w hw i k => ?_⟩
      · have hsum_nn : 0 ≤ ∑ p : Fin v × Fin v, C p :=
          Finset.sum_nonneg fun p _ => hC_nn p
        linarith
      · have hle : C (i, k) ≤ ∑ p : Fin v × Fin v, C p :=
          Finset.single_le_sum (fun p _ => hC_nn p) (Finset.mem_univ (i, k))
        exact (hC (i, k) w hw).trans (by linarith)
    rcases hKM_ex with ⟨K_M, hKM_1, hKM_bd⟩
    have hc_det_pos : 0 < ‖B_conj.det‖ :=
      norm_pos_iff.mpr (by rw [← (part_a 0).1]; exact (part_a 0).2)
    let c_det : ℝ := ‖B_conj.det‖
    let K₁ : ℝ := K_M + 1
    have hK1_nn : 0 ≤ K₁ := by linarith
    let denom : ℝ := (v : ℝ) * (v.factorial : ℝ) * K₁ ^ (v - 1)
    have hdenom_pos : 0 < denom := by
      dsimp only [denom, K₁]
      have hv1 : 0 < v := by omega
      positivity
    let D : ℝ := min 1 ((c_det / 2) / denom)
    have hD_pos : 0 < D := lt_min zero_lt_one (div_pos (half_pos hc_det_pos) hdenom_pos)
    have hD_le1 : D ≤ 1 := min_le_left _ _
    have hD_det : denom * D ≤ c_det / 2 := by
      calc denom * D ≤ denom * ((c_det / 2) / denom) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom_pos.le
        _ = c_det / 2 := mul_div_cancel₀ _ hdenom_pos.ne'
    have hM_all_conv : ∃ δ_M > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ_M,
        ∀ w ∈ closedPolydiscR n 1, ∀ i k : Fin v,
          ‖lfSysMatrix (S_t t) (L_t t) v p hvn w i k - M_star w i k‖ ≤ D := by
      obtain ⟨δ, hδ, h⟩ := lf_forall_fin_Ioc (Finset.univ : Finset (Fin v × Fin v))
        (fun p _ => hM_conv p.1 p.2 hD_pos)
      exact ⟨δ, hδ, fun t ht w hw i k => h t ht (i, k) (Finset.mem_univ _) w hw⟩
    rcases hM_all_conv with ⟨δ_M, hδ_M_pos, hM_close⟩
    -- Prove part (b) for each θ : Cn n
    intro θ
    have hvclass : L_lim θ ∈ vclass10List n Λ_ext w_next := by
      have hg_all_conv : ∃ δ_g > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ_g,
          ∀ w ∈ closedPolydiscR n 1, ∀ i : Fin v,
            ‖lfSysRHS (S_t t) (L_t t) v p hvn θ w i -
              lfSysRHS S_star L_star v p hvn θ w i‖ ≤ 1 := by
        have hrow_conv : ∀ i : Fin v, ∃ δ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) δ,
            ∀ w ∈ closedPolydiscR n 1,
              ‖lfSysRHS (S_t t) (L_t t) v p hvn θ w i -
                lfSysRHS S_star L_star v p hvn θ w i‖ ≤ 1 := by
          intro i
          let tailS : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val)
          have hterm : ∀ s ∈ tailS, ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0,
              ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ w ∈ closedPolydiscR n 1,
                ‖θ s * lfSysRHSBasis (S_t t) (L_t t) v p hvn s w i -
                  θ s * lfSysRHSBasis S_star L_star v p hvn s w i‖ ≤ ε := by
            intro s _ ε hε
            have hdiv : 0 < ε / (‖θ s‖ + 1) := div_pos hε (by positivity)
            obtain ⟨δs, hδs, hs_conv⟩ := hg_basis_conv i s hdiv
            refine ⟨δs, hδs, fun t ht w hw => ?_⟩
            rw [← mul_sub, norm_mul]
            calc ‖θ s‖ * ‖lfSysRHSBasis (S_t t) (L_t t) v p hvn s w i -
                  lfSysRHSBasis S_star L_star v p hvn s w i‖
                ≤ ‖θ s‖ * (ε / (‖θ s‖ + 1)) :=
                  mul_le_mul_of_nonneg_left (hs_conv t ht w hw) (norm_nonneg _)
              _ ≤ (‖θ s‖ + 1) * (ε / (‖θ s‖ + 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hdiv.le
              _ = ε := mul_div_cancel₀ ε (by positivity)
          obtain ⟨δi, hδi, hi_sum⟩ := lf_uniform_fin_sum tailS hterm zero_lt_one
          refine ⟨δi, hδi, fun t ht w hw => ?_⟩
          have hneg : lfSysRHS (S_t t) (L_t t) v p hvn θ w i -
              lfSysRHS S_star L_star v p hvn θ w i =
              -((∑ s ∈ tailS, θ s * lfSysRHSBasis (S_t t) (L_t t) v p hvn s w i) -
                ∑ s ∈ tailS, θ s * lfSysRHSBasis S_star L_star v p hvn s w i) := by
            simp only [lfSysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tailS]
            ring
          rw [hneg, norm_neg]
          exact hi_sum t ht w hw
        obtain ⟨δ, hδ, h⟩ := lf_forall_fin_Ioc (Finset.univ : Finset (Fin v)) (fun i _ => hrow_conv i)
        exact ⟨δ, hδ, fun t ht w hw i => h t ht i (Finset.mem_univ _) w hw⟩
      rcases hg_all_conv with ⟨δ_g, hδ_g_pos, hg_close⟩
      have hKg_ex : ∃ K_g : ℝ, 0 ≤ K_g ∧
          ∀ w ∈ closedPolydiscR n 1, ∀ i : Fin v,
            ‖lfSysRHS S_star L_star v p hvn θ w i‖ ≤ K_g := by
        have hcont : ∀ i : Fin v,
            ContinuousOn (fun w => lfSysRHS S_star L_star v p hvn θ w i) (closedPolydiscR n 1) := by
          intro i
          simp only [lfSysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine (continuousOn_finsetSum _ fun s _ =>
            continuousOn_const.mul (hgstar_basis_cd i s)).neg
        choose C hC_nn hC using fun i : Fin v => lf_continuousOn_bound_closedOne (hcont i)
        refine ⟨∑ i : Fin v, C i, Finset.sum_nonneg fun i _ => hC_nn i, fun w hw i => ?_⟩
        exact (hC i w hw).trans (Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ i))
      rcases hKg_ex with ⟨K_g, hKg_nn, hKg_bd⟩
      let t₀ : ℝ := min t_u (min δ_M δ_g)
      have ht₀_pos : 0 < t₀ := lt_min ht_u_pos (lt_min hδ_M_pos hδ_g_pos)
      let L_θ_t : ℝ → VField n := fun t w =>
        (Real.rpow t w_next : ℂ) • VField.pullback (Δ t) (L_lim θ) w
      let M_bd : ℝ := (((v.factorial : ℝ) * K₁ ^ (v - 1)) / (c_det / 2)) * (K_g + 1)
      have hLt_unif : ∀ (k : Fin n), k.val < v →
          ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ w ∈ closedPolydiscR n 1,
            ‖(Real.rpow t (-(μ k - w_next)) : ℂ) * (L_lim θ).coeff k (Δ t w)‖ ≤ M_bd := by
        intro k hk t ht w hw
        have ht_u : t ∈ Set.Ioc (0 : ℝ) t_u := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
        have ht_M : t ∈ Set.Ioc (0 : ℝ) δ_M :=
          ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
        have ht_g : t ∈ Set.Ioc (0 : ℝ) δ_g :=
          ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
        have ht_unit : t ∈ Set.Ioc (0 : ℝ) t_unit := ⟨ht_u.1, ht_u.2.trans ht_u_le_unit⟩
        have hw_open : w ∈ polydiscR n (3 / 2) := fun r => lt_of_le_of_lt (hw r) (by norm_num)
        have hΔw_ρ : Δ t w ∈ polydiscR n ρ := hMaps_u t ht_u hw_open
        have hΔw_U : Δ t w ∈ U_θ := hρ_sub hΔw_ρ
        have hΔw_unit : Δ t w ∈ unitPolydisc n := hU_sub hΔw_U
        let d : Fin n → ℝ := fun r => Real.rpow t (μ r)
        have hd : ∀ r : Fin n, 0 < d r := fun r => Real.rpow_pos_of_pos ht.1 (μ r)
        have hBi : IsBiholomorphOn (Δ t) ((Δ t) ⁻¹' unitPolydisc n) (unitPolydisc n) :=
          (Catlin.Cited.pullback_of_eq_diagReal_biholomorph_preimage isOpen_unitPolydisc hd
            (fun _ _ => rfl)).2
        have hw_pre : w ∈ (Δ t) ⁻¹' unitPolydisc n := hΔw_unit
        have hcoeff_eq : (L_θ_t t).coeff k w =
            (Real.rpow t (-(μ k - w_next)) : ℂ) * (L_lim θ).coeff k (Δ t w) := by
          change (Real.rpow t w_next : ℂ) * (VField.pullback (Δ t) (L_lim θ)).coeff k w = _
          rw [Catlin.Cited.pullback_of_eq_diagReal_vf_coeff hd (fun _ _ => rfl)]
          dsimp only [d]
          have hpow : Real.rpow t w_next * (Real.rpow t (μ k))⁻¹ = Real.rpow t (-(μ k - w_next)) := by
            have h1 : (Real.rpow t (μ k))⁻¹ = Real.rpow t (-(μ k)) := (Real.rpow_neg ht.1.le (μ k)).symm
            have h2 : Real.rpow t w_next * Real.rpow t (-(μ k)) = Real.rpow t (w_next + -(μ k)) :=
              (Real.rpow_add ht.1 w_next (-(μ k))).symm
            rw [h1, h2]
            congr 1; ring
          rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow]
        rw [← hcoeff_eq]
        have htail_t : ∀ s : Fin n, v ≤ s.val → (L_θ_t t).coeff s w = θ s := by
          intro s hs
          change (Real.rpow t w_next : ℂ) * (VField.pullback (Δ t) (L_lim θ)).coeff s w = θ s
          rw [Catlin.Cited.pullback_of_eq_diagReal_vf_coeff hd (fun _ _ => rfl)]
          dsimp only [d]
          have hμs : μ s = w_next := (htail s hs).2
          have hcancel : Real.rpow t w_next * (Real.rpow t (μ s))⁻¹ = 1 := by
            rw [hμs]
            exact mul_inv_cancel₀ (Real.rpow_pos_of_pos ht.1 w_next).ne'
          rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]
          exact (hL_lim θ).2.1 s hs (Δ t w) hΔw_U
        have happ_t : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            (L_θ_t t).apply (cplx (S_t t i)) w = 0 := by
          intro i hi
          have hSi_cd : ContDiffOn ℝ ∞ (cplx (S_sys i)) (unitPolydisc n) := by
            rcases hi with hi0 | ⟨hi1, hiv⟩
            · have hieq : i = i₀ := Fin.ext hi0
              rw [hieq]; exact hS1_smooth.cplx
            · exact (hSi_smooth i hi1 hiv).cplx
          have hfn : cplx (S_t t i) = fun y => (Real.rpow t (- μ i) : ℂ) * (cplx (S_sys i) ∘ Δ t) y := by
            funext y; exact hcplx_St t i y
          rw [hfn]
          change VField.apply (fun y => (Real.rpow t w_next : ℂ) • VField.pullback (Δ t) (L_lim θ) y)
            (fun y => (Real.rpow t (- μ i) : ℂ) * (cplx (S_sys i) ∘ Δ t) y) w = 0
          rw [lf_pullback_apply_scale,
            Catlin.Cited.pullback_vf_apply hBi (L_lim θ) (hSi_cd.of_le (by simp)) hw_pre,
            (hL_lim θ).2.2.1 i hi (Δ t w) hΔw_U, mul_zero]
        have hdd_t : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            CVField.ddbar (cplx (S_t t i₀))
              (CVField.ofHol (L_θ_t t)) (CVField.ofBar (L_t t j)) w = 0 := by
          intro j hj1 hjp
          have hfn : cplx (S_t t i₀) =
              fun y => (Real.rpow t (- μ i₀) : ℂ) * (cplx (S_sys i₀) ∘ Δ t) y := by
            funext y; exact hcplx_St t i₀ y
          rw [hfn]
          change CVField.ddbar (fun y => (Real.rpow t (- μ i₀) : ℂ) * (cplx (S_sys i₀) ∘ Δ t) y)
            (CVField.ofHol (fun y => (Real.rpow t w_next : ℂ) • VField.pullback (Δ t) (L_lim θ) y))
            (CVField.ofBar (fun y => (Real.rpow t (μ j) : ℂ) • VField.pullback (Δ t) (L_sys j) y)) w = 0
          rw [lf_pullback_ddbar_scale,
            lf_cvfield_ofHol_pullback hd (Δ t) (fun _ _ => rfl),
            lf_cvfield_ofBar_pullback hd (Δ t) (fun _ _ => rfl),
            Catlin.Cited.pullback_ddbar hBi (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j))
              (hS1_smooth.cplx.of_le (by simp)) hw_pre,
            (hL_lim θ).2.2.2 j hj1 hjp (Δ t w) hΔw_U, mul_zero]
        have hmv := ((lf_sysMatrix_mulVec_iff hpv hvn (S_t t) (L_t t) θ (L_θ_t t) w).mp
          ⟨htail_t, happ_t, hdd_t⟩).2
        have hM_star_det : c_det ≤ ‖(M_star w).det‖ := by
          dsimp only [c_det]; rw [(part_a w).1]
        have hMt_bd : ∀ r l : Fin v, ‖lfSysMatrix (S_t t) (L_t t) v p hvn w r l‖ ≤ K₁ := by
          intro r l
          calc ‖lfSysMatrix (S_t t) (L_t t) v p hvn w r l‖
              = ‖M_star w r l + (lfSysMatrix (S_t t) (L_t t) v p hvn w r l - M_star w r l)‖ := by
                  ring_nf
            _ ≤ ‖M_star w r l‖ + ‖lfSysMatrix (S_t t) (L_t t) v p hvn w r l - M_star w r l‖ :=
                norm_add_le _ _
            _ ≤ K_M + D := add_le_add (hKM_bd w hw r l) (hM_close t ht_M w hw r l)
            _ ≤ K₁ := add_le_add le_rfl hD_le1
        have hM_star_le_K1 : ∀ r l : Fin v, ‖M_star w r l‖ ≤ K₁ := fun r l =>
          (hKM_bd w hw r l).trans (by dsimp only [K₁]; linarith)
        have hdet_Mt_ge : c_det / 2 ≤ ‖(lfSysMatrix (S_t t) (L_t t) v p hvn w).det‖ := by
          have hlow := Catlin.Cited.cramer_det_norm_lower_of_entry_sub_le
            (M_star w) (lfSysMatrix (S_t t) (L_t t) v p hvn w) hK1_nn
            hM_star_le_K1 hMt_bd (fun r l => hM_close t ht_M w hw r l) hM_star_det
          rw [Fintype.card_fin] at hlow
          change c_det - denom * D ≤ _ at hlow
          linarith [hD_det]
        have hdet_Mt_ne : (lfSysMatrix (S_t t) (L_t t) v p hvn w).det ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc_det_pos) hdet_Mt_ge)
        have hsol := (Catlin.Cited.cramer_mulVec_eq_iff hdet_Mt_ne _ _).mp hmv
        have hg_bd : ∀ r : Fin v, ‖lfSysRHS (S_t t) (L_t t) v p hvn θ w r‖ ≤ K_g + 1 := by
          intro r
          calc ‖lfSysRHS (S_t t) (L_t t) v p hvn θ w r‖
              = ‖lfSysRHS S_star L_star v p hvn θ w r +
                  (lfSysRHS (S_t t) (L_t t) v p hvn θ w r -
                    lfSysRHS S_star L_star v p hvn θ w r)‖ := by ring_nf
            _ ≤ ‖lfSysRHS S_star L_star v p hvn θ w r‖ +
                  ‖lfSysRHS (S_t t) (L_t t) v p hvn θ w r -
                    lfSysRHS S_star L_star v p hvn θ w r‖ := norm_add_le _ _
            _ ≤ K_g + 1 := add_le_add (hKg_bd w hw r) (hg_close t ht_g w hw r)
        have hcr := (Catlin.Cited.cramer_norm_inv_mulVec_apply_le
          (lfSysMatrix (S_t t) (L_t t) v p hvn w) hK1_nn hMt_bd (half_pos hc_det_pos)
          hdet_Mt_ge (by linarith) hg_bd ⟨k.val, hk⟩).2
        have hcomp := congrFun hsol ⟨k.val, hk⟩
        dsimp only at hcomp
        rw [hcomp]
        simpa only [Fintype.card_fin] using hcr
      intro k
      by_cases hk : k.val < v
      · have hk_cd : ContDiffOn ℝ ∞ ((L_lim θ).coeff k) (polydiscR n ρ) :=
          ((VField.contDiffOn_iff_coeff (L_lim θ) U_θ).mp (hL_lim θ).1 k).mono hρ_sub
        exact (rescaling hW hρ_pos hk_cd (μ k - w_next)).2 ⟨t₀, M_bd, ht₀_pos, hLt_unif k hk⟩
      · have hk_ge : v ≤ k.val := Nat.le_of_not_lt hk
        have hμk : listRecip n Λ_ext k = w_next := (htail k hk_ge).2
        rw [hμk, sub_self]
        refine ⟨⟨U_θ, hU_open, h0_U, (VField.contDiffOn_iff_coeff (L_lim θ) U_θ).mp (hL_lim θ).1 k⟩,
          fun α β hlt => ?_⟩
        have hwt_nn : 0 ≤ wt (listRecip n Λ_ext) α β := by
          unfold wt
          exact Finset.sum_nonneg fun r _ =>
            mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_pos r).le
        linarith
    -- Now deduce all remaining properties of L_star_θ from hvclass
    let L_star_θ : VField n := truncVF10List Λ_ext w_next (L_lim θ)
    have hLstar_mem : L_star_θ ∈ C84.HclassVF10 (listRecip n Λ_ext) w_next :=
      truncVF10_mem_HclassVF10 μ w_next (L_lim θ)
    have hLstar_tail : ∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L_star_θ.coeff s w = θ s := by
      intro s hs w
      have hμs : μ s = w_next := (htail s hs).2
      change truncFn μ (μ s - w_next) ((L_lim θ).coeff s) w = θ s
      rw [hμs, sub_self, (hRules.2.2.2.2.2.2 ((L_lim θ).coeff s)).2 w]
      exact (hL_lim θ).2.1 s hs 0 h0_U
    have hL_hol_mem : CVField.ofHol (L_lim θ) ∈ C84.Vclass μ w_next :=
      C84.ofHol_mem_Vclass_iff.mpr hvclass
    have hL_hol_trunc : truncVF μ w_next (CVField.ofHol (L_lim θ)) = CVField.ofHol L_star_θ := by
      apply CVField.ext
      · rfl
      · funext z; apply Cn.ext; intro k
        have hcb : (CVField.ofHol (L_lim θ)).coeffBar k = 0 := by
          funext y; simp [CVField.coeffBar]
        change conj (truncFn μ (μ k - w_next) ((CVField.ofHol (L_lim θ)).coeffBar k) z) = 0
        rw [hcb, lf_truncFn_eq_zero_of_eventuallyEq_zero hμ_pos _ Filter.EventuallyEq.rfl]
        simp
    have hLstar_apply : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w : Cn n, L_star_θ.apply (cplx (S_star i)) w = 0 := by
      intro i hi w
      have hd := (hRules.2.2.2.1 (hS8_s i hi) hL_hol_mem).2
      have hev : (CVField.ofHol (L_lim θ)).apply (cplx (S_sys i)) =ᶠ[nhds 0] 0 := by
        filter_upwards [hU_open.mem_nhds h0_U] with y hy
        simpa [CVField.apply, CVField.ofHol, VField.applyBar] using (hL_lim θ).2.2.1 i hi y hy
      rw [lf_truncFn_eq_zero_of_eventuallyEq_zero hμ_pos _ hev, hL_hol_trunc,
        ← hS_real i hi] at hd
      have hdw := congrFun hd w
      simpa [CVField.apply, CVField.ofHol, VField.applyBar] using hdw.symm
    have hLstar_ddbar : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w : Cn n,
          CVField.ddbar (cplx (S_star i₀))
            (CVField.ofHol L_star_θ) (CVField.ofBar (L_star j)) w = 0 := by
      intro j hj1 hjp w
      have hjv : j.val < v := by omega
      have hLj_bar_mem : CVField.ofBar (L_sys j) ∈ C84.Vclass μ (μ j) := by
        intro k
        refine ⟨?_, ?_⟩
        · have h0 : (CVField.ofBar (L_sys j)).coeff k = 0 := by
            funext z; simp [CVField.coeff, CVField.ofBar]
          rw [h0]
          exact C84.zero_mem_Aclass μ (μ k - μ j)
        · have hcb : (CVField.ofBar (L_sys j)).coeffBar k = fun z => conj ((L_sys j).coeff k z) := by
            funext z; rfl
          rw [hcb]
          exact (hRules.1 (hS8_b j hj1 hjv k)).2.2.1
      have hLj_bar_trunc : truncVF μ (μ j) (CVField.ofBar (L_sys j)) = CVField.ofBar (L_star j) := by
        apply CVField.ext
        · funext z; apply Cn.ext; intro k
          have hc0 : (CVField.ofBar (L_sys j)).coeff k = 0 := by
            funext y; simp [CVField.coeff, CVField.ofBar]
          change truncFn μ (μ k - μ j) ((CVField.ofBar (L_sys j)).coeff k) z = 0
          rw [hc0, lf_truncFn_eq_zero_of_eventuallyEq_zero hμ_pos _ Filter.EventuallyEq.rfl]
          rfl
        · funext z; apply Cn.ext; intro k
          have hcb : (CVField.ofBar (L_sys j)).coeffBar k = fun y => conj ((L_sys j).coeff k y) := by
            funext y; rfl
          change conj (truncFn μ (μ k - μ j) ((CVField.ofBar (L_sys j)).coeffBar k) z) =
            (L_star j).coeff k z
          rw [hcb, (hRules.1 (hS8_b j hj1 hjv k)).2.2.2.2, Complex.conj_conj]
          rfl
      have he := (hRules.2.2.2.2.1 (hS8_s i₀ (Or.inl rfl)) hL_hol_mem hLj_bar_mem
        (Or.inl rfl) (Or.inr rfl)).2
      have hev : CVField.ddbar (cplx (S_sys i₀))
          (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j)) =ᶠ[nhds 0] 0 := by
        filter_upwards [hU_open.mem_nhds h0_U] with y hy
        exact (hL_lim θ).2.2.2 j hj1 hjp y hy
      rw [lf_truncFn_eq_zero_of_eventuallyEq_zero hμ_pos _ hev, hL_hol_trunc, hLj_bar_trunc,
        ← hS_real i₀ (Or.inl rfl)] at he
      exact (congrFun he w).symm
    have hLstar_unique : ∀ L' : VField n,
        (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L'.coeff s w = θ s) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w : Cn n, L'.apply (cplx (S_star i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w : Cn n,
            CVField.ddbar (cplx (S_star i₀))
              (CVField.ofHol L') (CVField.ofBar (L_star j)) w = 0) →
        L' = L_star_θ := by
      intro L' htail' happ' hdd'
      funext w
      have hmv1 := ((lf_sysMatrix_mulVec_iff hpv hvn S_star L_star θ L' w).mp
        ⟨fun s hs => htail' s hs w, fun i hi => happ' i hi w,
          fun j hj1 hjp => hdd' j hj1 hjp w⟩).2
      have hmv2 := ((lf_sysMatrix_mulVec_iff hpv hvn S_star L_star θ L_star_θ w).mp
        ⟨fun s hs => hLstar_tail s hs w, fun i hi => hLstar_apply i hi w,
          fun j hj1 hjp => hLstar_ddbar j hj1 hjp w⟩).2
      have hdet : (lfSysMatrix S_star L_star v p hvn w).det ≠ 0 := (part_a w).2
      have hsol1 := (Catlin.Cited.cramer_mulVec_eq_iff hdet _ _).mp hmv1
      have hsol2 := (Catlin.Cited.cramer_mulVec_eq_iff hdet _ _).mp hmv2
      apply Cn.ext
      intro k
      change L'.coeff k w = L_star_θ.coeff k w
      by_cases hk : k.val < v
      · have hc1 := congrFun hsol1 ⟨k.val, hk⟩
        have hc2 := congrFun hsol2 ⟨k.val, hk⟩
        exact hc1.trans hc2.symm
      · have hk_ge : v ≤ k.val := Nat.le_of_not_lt hk
        rw [htail' k hk_ge w, hLstar_tail k hk_ge w]
    have hLstar_zero : ∀ k : Fin n, L_star_θ.coeff k 0 = if v ≤ k.val then θ k else 0 := by
      have hlt_zero : ∀ m : ℕ, m < v → ∀ hm : m < n, L_star_θ.coeff ⟨m, hm⟩ 0 = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm_lt hm_n
          let i : Fin n := ⟨m, hm_n⟩
          by_cases hlt_lam : tildeLambdaVec n Λ_ext i <
              Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v)
          · have hpos_i : 0 < tildeLambdaVec n Λ_ext i := by linarith [(hlam_bounds i).1]
            have hpos_v : 0 < tildeLambdaVec n Λ_ext ⟨v, hvn⟩ := by
              linarith [(hlam_bounds ⟨v, hvn⟩).1]
            have hlt_lam_v : tildeLambdaVec n Λ_ext i < tildeLambdaVec n Λ_ext ⟨v, hvn⟩ := by
              simpa [tildeLambdaVec_of_lt (j := ⟨v, hvn⟩) Λ_ext
                (by rw [hΛ_len]; exact Nat.lt_succ_self v)] using hlt_lam
            have hne_wt : μ i - w_next ≠ 0 := by
              change listRecip n Λ_ext i - listRecip n Λ_ext ⟨v, hvn⟩ ≠ 0
              rw [← inv_tildeLambdaVec_eq_listRecip hne_list i,
                ← inv_tildeLambdaVec_eq_listRecip hne_list ⟨v, hvn⟩]
              have hinv := (inv_lt_inv₀ hpos_v hpos_i).mpr hlt_lam_v
              linarith
            obtain ⟨P, hP_H, hP_fn⟩ := hLstar_mem i
            change L_star_θ.coeff i 0 = 0
            rw [hP_fn]
            exact (hRules.2.2.2.2.2.1 hP_H).1 hne_wt
          · have heq_lam : tildeLambdaVec n Λ_ext i =
                Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) :=
              le_antisymm (hlam_bounds i).2.1 (le_of_not_gt hlt_lam)
            have hi_p1 : p + 1 ≤ i.val := by
              by_contra hnot
              have hi_le_p : i.val ≤ p := by omega
              have hlt_p := hle_p i hi_le_p
              have hv_eq : w_next = μ i := by
                change listRecip n Λ_ext ⟨v, hvn⟩ = listRecip n Λ_ext i
                rw [← inv_tildeLambdaVec_eq_listRecip hne_list ⟨v, hvn⟩,
                  ← inv_tildeLambdaVec_eq_listRecip hne_list i, heq_lam,
                  tildeLambdaVec_of_lt (j := ⟨v, hvn⟩) Λ_ext
                    (by rw [hΛ_len]; exact Nat.lt_succ_self v)]
              linarith
            rcases hTS.2.2.1 with ⟨R_star, hRstar⟩
            obtain ⟨_, _, _, _, hR_top, hSi_formula⟩ := hRstar i hi_p1 hm_lt
            have hR0 : R_star i = 0 := hR_top heq_lam
            let sameWt : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
              (fun j => p + 1 ≤ j.val ∧ j.val < i.val ∧
                tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i)
            have hSi_cplx : cplx (S_star i) =
                cplx (fun y => 2 * (y i).re) +
                  fun y => ∑ j ∈ sameWt, (dz j (cplx (S_sys i)) 0 * y j +
                    conj (dz j (cplx (S_sys i)) 0) * conj (y j)) := by
              funext x
              have hSi_re : S_star i x =
                  2 * (x i + ∑ j ∈ sameWt, dz j (cplx (S_sys i)) 0 * x j).re +
                    (Poly.toFn (R_star i) x).re := hSi_formula x
              rw [hR0, Poly.toFn_zero_poly, Complex.zero_re, add_zero] at hSi_re
              rw [cplx_apply, hSi_re, Pi.add_apply, cplx_apply, Complex.add_re, mul_add,
                Complex.ofReal_add]
              simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.re_sum,
                Complex.ofReal_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              apply Complex.ext <;> simp <;> ring
            have hsum_cd : ∀ j ∈ sameWt, ContDiffOn ℝ ∞ (fun y : Cn n =>
                dz j (cplx (S_sys i)) 0 * y j +
                  conj (dz j (cplx (S_sys i)) 0) * conj (y j)) Set.univ := fun j _ => by
              have h1 : ContDiff ℝ ∞ (fun y : Cn n => y j) :=
                ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
              exact ((contDiff_const.mul h1).add
                (contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1))).contDiffOn
            have hsum_cd_all : ContDiff ℝ ∞ (fun y : Cn n =>
                ∑ j ∈ sameWt, (dz j (cplx (S_sys i)) 0 * y j +
                  conj (dz j (cplx (S_sys i)) 0) * conj (y j))) := by
              refine ContDiff.sum fun j _ => ?_
              have h1 : ContDiff ℝ ∞ (fun y : Cn n => y j) :=
                ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
              exact (contDiff_const.mul h1).add
                (contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1))
            have hre_cd : ContDiff ℝ ∞ (cplx (fun y : Cn n => 2 * (y i).re)) := by
              rw [lf_cplx_two_re_eq]
              have h1 : ContDiff ℝ ∞ (fun y : Cn n => y i) :=
                ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
              exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
            have happ0 := hLstar_apply i (Or.inr ⟨hi_p1, hm_lt⟩) 0
            rw [VField.apply_def] at happ0
            have hterm : ∀ k : Fin n, L_star_θ.coeff k 0 * dz k (cplx (S_star i)) 0 =
                if k = i then L_star_θ.coeff i 0 else 0 := by
              intro k
              rw [hSi_cplx, dz_add k (hre_cd.contDiffAt.differentiableAt (by simp))
                (hsum_cd_all.contDiffAt.differentiableAt (by simp)), lf_dz_two_re k i 0]
              by_cases hki : k = i
              · subst hki
                have hsum_dz : dz i (fun y : Cn n =>
                    ∑ j ∈ sameWt, (dz j (cplx (S_sys i)) 0 * y j +
                      conj (dz j (cplx (S_sys i)) 0) * conj (y j))) 0 = 0 := by
                  let F_term : Fin n → Cn n → ℂ := fun j y =>
                    dz j (cplx (S_sys i)) 0 * y j +
                      conj (dz j (cplx (S_sys i)) 0) * conj (y j)
                  rw [← wirt_unitMidx_left i,
                    wirt_sum_on (F := F_term) (unitMidx i) 0 sameWt hsum_cd isOpen_univ (by simp) (Set.mem_univ 0)]
                  refine Finset.sum_eq_zero fun j hj => ?_
                  rw [wirt_unitMidx_left i]
                  have hj_ne : j ≠ i := ne_of_lt (Fin.lt_def.mpr ((Finset.mem_filter.mp hj).2).2.1)
                  have h1 : DifferentiableAt ℝ (fun y : Cn n => dz j (cplx (S_sys i)) 0 * y j) 0 :=
                    (differentiableAt_const _).mul
                      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
                  have h2 : DifferentiableAt ℝ (fun y : Cn n => conj (dz j (cplx (S_sys i)) 0) * conj (y j)) 0 :=
                    (differentiableAt_const _).mul
                      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0
                        ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
                  change dz i ((fun y : Cn n => dz j (cplx (S_sys i)) 0 * y j) +
                    (fun y : Cn n => conj (dz j (cplx (S_sys i)) 0) * conj (y j))) 0 = 0
                  rw [dz_add i h1 h2, dz_const_mul, dz_coord,
                    ite_eq_right_iff.mpr (fun h => absurd h hj_ne), mul_zero,
                    dz_const_mul, lf_dz_coord_conj, mul_zero, add_zero]
                rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hsum_dz, add_zero, mul_one,
                  ite_eq_left_iff.mpr (fun h => absurd rfl h)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hki),
                  ite_eq_right_iff.mpr (fun h => absurd h hki)]
                by_cases hlt_k : k.val < m
                · have hk0 : L_star_θ.coeff k 0 = 0 := ih k.val hlt_k (by omega) k.isLt
                  change L_star_θ.coeff k 0 * _ = 0
                  rw [hk0, zero_mul]
                · have hgt_k : i.val < k.val := by
                    have : k.val ≠ m := fun h => hki (Fin.ext h)
                    have hi_val : i.val = m := rfl
                    omega
                  have hsum_dz : dz k (fun y : Cn n =>
                      ∑ j ∈ sameWt, (dz j (cplx (S_sys i)) 0 * y j +
                        conj (dz j (cplx (S_sys i)) 0) * conj (y j))) 0 = 0 := by
                    let F_term : Fin n → Cn n → ℂ := fun j y =>
                      dz j (cplx (S_sys i)) 0 * y j +
                        conj (dz j (cplx (S_sys i)) 0) * conj (y j)
                    rw [← wirt_unitMidx_left k,
                      wirt_sum_on (F := F_term) (unitMidx k) 0 sameWt hsum_cd isOpen_univ (by simp) (Set.mem_univ 0)]
                    refine Finset.sum_eq_zero fun j hj => ?_
                    rw [wirt_unitMidx_left k]
                    have hj_lt : j.val < i.val := ((Finset.mem_filter.mp hj).2).2.1
                    have hj_ne : j ≠ k := fun h => by subst h; omega
                    have h1 : DifferentiableAt ℝ (fun y : Cn n => dz j (cplx (S_sys i)) 0 * y j) 0 :=
                      (differentiableAt_const _).mul
                        ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
                    have h2 : DifferentiableAt ℝ (fun y : Cn n => conj (dz j (cplx (S_sys i)) 0) * conj (y j)) 0 :=
                      (differentiableAt_const _).mul
                        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0
                          ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
                    change dz k ((fun y : Cn n => dz j (cplx (S_sys i)) 0 * y j) +
                      (fun y : Cn n => conj (dz j (cplx (S_sys i)) 0) * conj (y j))) 0 = 0
                    rw [dz_add k h1 h2, dz_const_mul, dz_coord,
                      ite_eq_right_iff.mpr (fun h => absurd h hj_ne), mul_zero,
                      dz_const_mul, lf_dz_coord_conj, mul_zero, add_zero]
                  rw [zero_add, hsum_dz, mul_zero]
            have hsum_eq : (∑ k : Fin n, L_star_θ 0 k * dz k (cplx (S_star i)) 0) =
                L_star_θ.coeff i 0 := by
              have htr : (∑ k : Fin n, L_star_θ 0 k * dz k (cplx (S_star i)) 0) =
                  ∑ k : Fin n, if k = i then L_star_θ.coeff i 0 else 0 :=
                Finset.sum_congr rfl fun k _ => hterm k
              rw [htr, Finset.sum_ite_eq']
              simp
            exact hsum_eq.symm.trans happ0
      intro k
      by_cases hk : v ≤ k.val
      · simp only [hk, ↓reduceIte]
        exact hLstar_tail k hk 0
      · simp only [hk, ↓reduceIte]
        exact hlt_zero k.val (Nat.lt_of_not_le hk) k.isLt
    exact ⟨hvclass, hLstar_mem, hLstar_tail, hLstar_apply, hLstar_ddbar, hLstar_unique, hLstar_zero⟩
  -- Part (c): every HclassVF10 solution equals L_star_c for c = (a_s)_{s ≥ v}
  have part_c :
      ∀ L : VField n,
        L ∈ C84.HclassVF10 (listRecip n Λ_ext) w_next →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w : Cn n, L.apply (cplx (S_star i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w : Cn n,
            CVField.ddbar (cplx (S_star i₀))
              (CVField.ofHol L) (CVField.ofBar (L_star j)) w = 0) →
        ∃ c : Cn n,
          (∀ j : Fin n, j.val < v → c j = 0) ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L.coeff s w = c s) ∧
          L = truncVF10List Λ_ext w_next (L_lim c) := by
    intro L hL_mem happ_L hdd_L
    let c : Cn n := Cn.mk fun j => if v ≤ j.val then L.coeff j 0 else 0
    have hc_lt : ∀ j : Fin n, j.val < v → c j = 0 := fun j hj => by
      have hnot : ¬ v ≤ j.val := by omega
      simp [c, hnot]
    have hL_tail : ∀ s : Fin n, v ≤ s.val → ∀ w : Cn n, L.coeff s w = c s := by
      intro s hs w
      have hμs : listRecip n Λ_ext s = w_next := (htail s hs).2
      obtain ⟨P, hP_H, hP_fn⟩ := hL_mem s
      change L.coeff s = Poly.toFn P at hP_fn
      have hP_0 : P ∈ C84.Hclass μ 0 := by
        change P ∈ C84.Hclass (listRecip n Λ_ext) 0
        simpa [hμs, sub_self] using hP_H
      have hP_const : ∀ u : Cn n, Poly.toFn P u = Poly.toFn P 0 := by
        have hP_eq : P = MvPolynomial.C (Poly.zcoeff P 0 0) := by
          apply Poly.ext_coeff
          intro α β
          by_cases h0 : α = 0 ∧ β = 0
          · obtain ⟨rfl, rfl⟩ := h0
            change Poly.zcoeff P 0 0 = (MvPolynomial.C (Poly.zcoeff P 0 0)).coeff (Poly.biIdx 0 0)
            simp
          · have hnot0 : Poly.zcoeff P α β = 0 := by
              by_contra hne
              have hwt := (C84.mem_Hclass_iff.mp hP_0) α β hne
              have hα0 : α = 0 := by
                ext r
                have hsum0 : (∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * μ i) = 0 := hwt
                have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
                  mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_pos i).le).mp
                  hsum0 r (Finset.mem_univ r)
                have hadd0 : (α r : ℝ) + (β r : ℝ) = 0 :=
                  (mul_eq_zero.mp hterm0).resolve_right (hμ_pos r).ne'
                have hαr : (α r : ℝ) = 0 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (α r), Nat.cast_nonneg (α := ℝ) (β r)]
                exact Nat.cast_eq_zero.mp hαr
              have hβ0 : β = 0 := by
                ext r
                have hsum0 : (∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * μ i) = 0 := hwt
                have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
                  mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_pos i).le).mp
                  hsum0 r (Finset.mem_univ r)
                have hadd0 : (α r : ℝ) + (β r : ℝ) = 0 :=
                  (mul_eq_zero.mp hterm0).resolve_right (hμ_pos r).ne'
                have hβr : (β r : ℝ) = 0 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (α r), Nat.cast_nonneg (α := ℝ) (β r)]
                exact Nat.cast_eq_zero.mp hβr
              exact h0 ⟨hα0, hβ0⟩
            rw [hnot0]
            symm
            change (MvPolynomial.C (Poly.zcoeff P 0 0)).coeff (Poly.biIdx α β) = 0
            rw [MvPolynomial.coeff_C]
            split_ifs with hbi
            · exfalso; apply h0
              constructor
              · ext r; have := congrArg (fun d => d (Sum.inl r)) hbi; simpa [Poly.biIdx_inl] using this.symm
              · ext r; have := congrArg (fun d => d (Sum.inr r)) hbi; simpa [Poly.biIdx_inr] using this.symm
            · rfl
        intro u
        rw [hP_eq]
        simp only [Poly.toFn_C]
      rw [hP_fn, hP_const w, ← hP_fn]
      simp [c, hs]
    exact ⟨c, hc_lt, hL_tail, (part_b c).2.2.2.2.2.1 L hL_tail happ_L hdd_L⟩
  exact ⟨part_a, part_b, part_c⟩

end Catlin.C87.W7b
