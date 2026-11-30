import Catlin.C87.W7ba.RescaledClass

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-lambda-ge-3] For every system in `𝒮(v, p, Λ_{v+1}, K, ε)`, the auxiliary weights satisfy `λ_i ≥ 3` for `p + 2 ≤ i ≤ v`, and hence `λ_{v+1} = 2` implies `v = p + 1`. -/
theorem lambdaGeThree {n T v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    (∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv)) ∧
    (sys.lamNext = 2 → v = p + 1) := by
  have hge3 : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv) := by
    intro i hi_ge hiv
    let k₀ : Fin n := ⟨p + 1, by have := sys.hvn; omega⟩
    have hp1_lt_v : k₀.val < v := by change p + 1 < v; omega
    have hp1_len : p + 1 < Λ_ext.length := by rw [sys.hΛ_len]; omega
    -- Step 1: 𝓛_{p+2} uses only L'_{p+2}, L̄'_{p+2} and ℓ_{p+2} / λ_{p+2} = 1.
    have hstep1 : (sys.w k₀).countIdx k₀ = (sys.w k₀).length ∧
        ((sys.w k₀).length : ℝ) / Λ_ext[p + 1]'hp1_len = 1 := by
      have hrange := (sys.s6_alpha k₀ le_rfl hp1_lt_v).2
      have hcnt : (sys.w k₀).countIdx k₀ = (sys.w k₀).length := by
        simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
        intro x hx
        have hxb := hrange x hx
        exact Fin.ext (Nat.le_antisymm hxb.2 hxb.1)
      have hgamma := (sys.s6_gamma k₀ le_rfl hp1_lt_v).2
      have hsum_eq :
          (∑ μ : Fin n,
            if p + 1 ≤ μ.val ∧ μ ≤ k₀ then
              ((sys.w k₀).countIdx μ : ℝ) / Λ_ext.getD μ.val 0
            else 0) =
            ((sys.w k₀).countIdx k₀ : ℝ) / Λ_ext.getD k₀.val 0 := by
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
      exact ⟨hcnt, hgamma⟩
    -- Step 2: ℓ_{p+2} ≥ 3 (from (S6) s6_len, since 𝓛'_{p+2} ∂∂̄ s_1 in (xii) needs length ≥ 2).
    have hstep2 : 3 ≤ (sys.w k₀).length :=
      sys.s6_len k₀ le_rfl hp1_lt_v
    -- Step 3: λ_i ≥ λ_{p+2} = ℓ_{p+2} ≥ 3 for i ≥ p + 2.
    have hstep3 : 3 ≤ Λ_ext[i]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv) := by
      have hpos : 0 < Λ_ext[p + 1]'hp1_len :=
        entry_pos_of_mem_GammaPrime sys.hΛ_mem (p + 1) hp1_len
      have heq_len : Λ_ext[p + 1]'hp1_len = ((sys.w k₀).length : ℝ) := by
        have hdiv := (div_eq_iff hpos.ne').mp hstep1.2
        rw [one_mul] at hdiv
        exact hdiv.symm
      have hge3_p1 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := by
        rw [heq_len]
        exact_mod_cast hstep2
      have hi_len : i < Λ_ext.length := by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv
      exact hge3_p1.trans (mono_of_mem_GammaPrime sys.hΛ_mem hp1_len hi_len hi_ge)
    exact hstep3
  -- Step 4: If λ_{v+1} = 2 then λ_v ≤ 2, so v ≤ p + 1, so v = p + 1.
  have hstep4 : sys.lamNext = 2 → v = p + 1 := by
    intro hlam2
    by_contra hne
    have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_ne sys.hpv (Ne.symm hne)
    have hv_ge3 : 3 ≤ sys.lamPrev := hge3 (v - 1) (by omega) (by omega)
    have hnext_ge3 : 3 ≤ sys.lamNext := hv_ge3.trans sys.lamPrev_le_lamNext
    linarith
  exact ⟨hge3, hstep4⟩

end Catlin.C87.W7b
