import Catlin.C87.W7a1.ApproxBoundarySystem
import Catlin.C87.W7a1.GapAboveTwo

set_option autoImplicit false

namespace Catlin.C87

private theorem countIdx_eq_zero_of_forall_ne {n : ℕ} {w : C84.Word n} {k : Fin n}
    (h : ∀ x ∈ w, x.1 ≠ k) : w.countIdx k = 0 := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons a tail ih =>
    have ha : a.1 ≠ k := h a (_root_.List.mem_cons_self)
    have htail : C84.Word.countIdx tail k = 0 := ih fun x hx => h x (_root_.List.mem_cons_of_mem a hx)
    simpa [C84.Word.countIdx, ha] using htail

private theorem sum_countIdx_eq_length {n : ℕ} (w : C84.Word n) :
    (∑ μ : Fin n, w.countIdx μ) = w.length := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons a tail ih =>
    have hstep : (∑ μ : Fin n, C84.Word.countIdx (a :: tail) μ) =
        ∑ μ : Fin n, (C84.Word.countIdx tail μ + if μ = a.1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases hμ : μ = a.1
      · subst hμ
        simp [C84.Word.countIdx]
      · have ha : a.1 ≠ μ := Ne.symm hμ
        simp [C84.Word.countIdx, ha, hμ]
    rw [hstep, Finset.sum_add_distrib, ih]
    simp

private theorem length_cast_eq_sum_countIdx_range {n p : ℕ} {k : Fin n} {w : C84.Word n}
    (hrange : w.IsRangeWord (p + 1) k.val) :
    (w.length : ℝ) =
      ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then (w.countIdx μ : ℝ) else 0 := by
  have hnat : w.length = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then w.countIdx μ else 0 := by
    rw [← sum_countIdx_eq_length w]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : p + 1 ≤ μ.val ∧ μ ≤ k
    · simp [hμ]
    · simp only [hμ, ↓reduceIte]
      refine countIdx_eq_zero_of_forall_ne fun x hx hxeq => hμ ?_
      have hmem := hrange.2 x hx
      rw [← hxeq]
      exact ⟨hmem.1, hmem.2⟩
  have hcast : (w.length : ℝ) =
      ((∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then w.countIdx μ else 0 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> simp

/-- [c87:aux:W7a-nonLevi-weights] For every non-Levi index p + 2 ≤ k ≤ v of an approximate
boundary system, ℓ_k ≤ λ_k ≤ T, λ_k > 2, and 1 - 2 / λ_k ≥ T^(-n), with λ_v > 2 whenever
 ≥ p + 2. -/
theorem nonLeviWeights {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v) :
    (∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
      let lam_k : ℝ := sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv)
      ((sys.w k).length : ℝ) ≤ lam_k ∧
      lam_k ≤ (S.T : ℝ) ∧
      2 < lam_k ∧
      ((S.T : ℝ) ^ n)⁻¹ ≤ 1 - 2 / lam_k) ∧
    (p + 2 ≤ v → 2 < sys.Λ.getLast sys.Λ_ne_nil) := by
  -- Step 1: ℓ_k = ∑_{μ=p+2}^k l^k_μ and λ_μ ≤ λ_k for μ ≤ k, so ℓ_k / λ_k ≤ ∑_μ l^k_μ / λ_μ = 1,
  -- and λ_k ≤ T.
  have step1 : ∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
      let lam_k : ℝ := sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv)
      ((sys.w k).length : ℝ) ≤ lam_k ∧ lam_k ≤ (S.T : ℝ) := by
    intro k hpk hkv
    dsimp only
    have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hkv
    have hk1 : 1 ≤ k.val := by omega
    have hk_bnds := sys.cl_i_mem.2.2.2.1 k.val hk_len hk1
    set lam_k : ℝ := sys.Λ[k.val]'hk_len
    have hlam_pos : 0 < lam_k := by linarith [hk_bnds.1]
    have hlen_sum := length_cast_eq_sum_countIdx_range (sys.cl_xi_alpha k hpk hkv)
    have hgamma := (sys.cl_xi_gamma k hpk hkv).2
    have hdiv_le : ((sys.w k).length : ℝ) / lam_k ≤ 1 := by
      rw [hlen_sum, Finset.sum_div, ← hgamma]
      refine Finset.sum_le_sum fun μ _ => ?_
      by_cases hμ : p + 1 ≤ μ.val ∧ μ ≤ k
      · simp only [hμ, and_self, ↓reduceIte]
        have hμ_len : μ.val < sys.Λ.length := lt_of_le_of_lt hμ.2 hk_len
        have hμ1 : 1 ≤ μ.val := by omega
        have hμ_bnds := sys.cl_i_mem.2.2.2.1 μ.val hμ_len hμ1
        have hμ_pos : 0 < sys.Λ[μ.val]'hμ_len := by linarith [hμ_bnds.1]
        have hμ_mono : sys.Λ[μ.val]'hμ_len ≤ lam_k :=
          mono_of_mem_GammaPrime sys.cl_i_mem hμ_len hk_len hμ.2
        have hget : sys.Λ.getD μ.val 0 = sys.Λ[μ.val]'hμ_len := by simp [hμ_len]
        rw [hget]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hμ_pos hμ_mono
      · simp only [hμ, ↓reduceIte, zero_div, le_refl]
    exact ⟨(div_le_one hlam_pos).mp hdiv_le, hk_bnds.2⟩
  -- Step 2: If λ_k ≤ 2, then λ_μ = 2 for p + 2 ≤ μ ≤ k, so ℓ_k = 2 < 3 ≤ ℓ_k, a contradiction.
  have step2 : ∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
      let lam_k : ℝ := sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv)
      2 < lam_k := by
    intro k hpk hkv
    dsimp only
    have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hkv
    set lam_k : ℝ := sys.Λ[k.val]'hk_len
    by_contra hle
    have hlam_le2 : lam_k ≤ 2 := not_lt.mp hle
    have hlen_sum := length_cast_eq_sum_countIdx_range (sys.cl_xi_alpha k hpk hkv)
    have hgamma := (sys.cl_xi_gamma k hpk hkv).2
    have hlen_eq2 : ((sys.w k).length : ℝ) = 2 := by
      calc ((sys.w k).length : ℝ)
          = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((sys.w k).countIdx μ : ℝ) else 0 :=
            hlen_sum
        _ = ∑ μ : Fin n, 2 *
              (if p + 1 ≤ μ.val ∧ μ ≤ k then
                ((sys.w k).countIdx μ : ℝ) / sys.Λ.getD μ.val 0
              else 0) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            by_cases hμ : p + 1 ≤ μ.val ∧ μ ≤ k
            · simp only [hμ, and_self, ↓reduceIte]
              have hμ_len : μ.val < sys.Λ.length := lt_of_le_of_lt hμ.2 hk_len
              have hμ1 : 1 ≤ μ.val := by omega
              have hμ_bnds := sys.cl_i_mem.2.2.2.1 μ.val hμ_len hμ1
              have hμ_mono : sys.Λ[μ.val]'hμ_len ≤ lam_k :=
                mono_of_mem_GammaPrime sys.cl_i_mem hμ_len hk_len hμ.2
              have hμ_eq2 : sys.Λ.getD μ.val 0 = 2 := by
                have hget : sys.Λ.getD μ.val 0 = sys.Λ[μ.val]'hμ_len := by simp [hμ_len]
                rw [hget]
                linarith [hμ_bnds.1]
              rw [hμ_eq2]
              ring
            · simp only [hμ, ↓reduceIte, mul_zero]
        _ = 2 * ∑ μ : Fin n,
              (if p + 1 ≤ μ.val ∧ μ ≤ k then
                ((sys.w k).countIdx μ : ℝ) / sys.Λ.getD μ.val 0
              else 0) := by
            rw [← Finset.mul_sum]
        _ = 2 := by rw [hgamma, mul_one]
    have h3 : (3 : ℝ) ≤ ((sys.w k).length : ℝ) := by
      exact_mod_cast sys.cl_xi_len k hpk hkv
    linarith
  -- Step 3: 1 - 2 / λ_k ≥ T^(-n) from GapAboveTwo, and λ_v > 2 whenever v ≥ p + 2.
  have step3 : (∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
      let lam_k : ℝ := sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv)
      ((S.T : ℝ) ^ n)⁻¹ ≤ 1 - 2 / lam_k) ∧
      (p + 2 ≤ v → 2 < sys.Λ.getLast sys.Λ_ne_nil) := by
    refine ⟨fun k hpk hkv => ?_, fun hpv2 => ?_⟩
    · dsimp only
      have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hkv
      have hgap := gapAboveTwo sys.cl_i_mem (by omega : 1 ≤ k.val) hk_len (step2 k hpk hkv)
      exact hgap.2.trans hgap.1
    · have hvn : v ≤ n := sys.hvn
      let kLast : Fin n := ⟨v - 1, by omega⟩
      have hpk : p + 1 ≤ kLast.val := by simp [kLast]; omega
      have hkv : kLast.val < v := by simp [kLast]; omega
      have hlast : sys.Λ.getLast sys.Λ_ne_nil =
          sys.Λ[kLast.val]'(by rw [sys.cl_i_len]; exact hkv) := by
        rw [_root_.List.getLast_eq_getElem sys.Λ_ne_nil]
        simp only [kLast, sys.cl_i_len]
      rw [hlast]
      exact step2 kLast hpk hkv
  refine ⟨fun k hpk hkv => ?_, step3.2⟩
  obtain ⟨h1, h2⟩ := step1 k hpk hkv
  exact ⟨h1, h2, step2 k hpk hkv, step3.1 k hpk hkv⟩

end Catlin.C87
