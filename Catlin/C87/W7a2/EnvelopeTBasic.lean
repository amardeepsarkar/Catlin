import Catlin.C87.W7a2.EnvelopeT
import Catlin.C87.W7a2.EsetMembers
import Catlin.C87.W7a1.DerivBounds

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-envelope-basic] Finiteness, agreement with the printed envelope up to `T`, derivative lower bounds, and weight-slice grouping for the truncated envelope `D^{(T)}(ε)` (Catlin 1987, §5). -/
theorem envelopeTBasic {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) :
    (H.Pset.Finite ∧ H.Pset.ncard ≤ (S.T + 1) ^ (2 * n) ∧ H.LambdaSet ⊆ Eset H.Λ) ∧
    ((∀ (lam : ℝ) (ν : Fin n → ℕ),
        lam ≤ (S.T : ℝ) → H.a ν < 1 → 1 ≤ H.b ν →
          (H.b ν : ℝ) / (1 - H.a ν) = lam → midxAbs ν ≤ S.T) ∧
      (∀ lam ∈ Eset H.Λ, lam ≤ (S.T : ℝ) →
        H.Fset lam = {q ∈ FsetPrinted n H.Λ lam | H.c q.1 q.2 ≠ 0} ∧
        ∀ ε : ℝ, 0 < ε → H.tau lam ε = tauPrinted H.Λ H.r1 lam ε)) ∧
    ((∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖H.c α β‖ ≤ H.BstarT ∧
        H.mT * Real.rpow ε (1 / pairWeight H.Λ α β) ≤ thetaPair H.Λ H.r1 ε α β) ∧
      ∀ (lam : ℝ) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 →
        ENNReal.ofReal (H.mT * Real.rpow ε (1 / lam)) ≤ H.tau lam ε) ∧
    (∀ ε : ℝ, 0 < ε → H.D ε = ⨅ lam ∈ H.LambdaSet, H.tau lam ε) := by
  have hv_len : H.Λ.length ≤ n - S.q := by
    rw [H.cl_i_len]
    exact H.v_le_n_sub_q
  -- Step 1: Finiteness, `(T + 1)^(2n)` bound for `P^{(T)}`, and `Λ^{(T)} ⊆ E_{v+1}(Λ_v)`.
  have step1 : H.Pset.Finite ∧ H.Pset.ncard ≤ (S.T + 1) ^ (2 * n) ∧ H.LambdaSet ⊆ Eset H.Λ := by
    refine ⟨PsetT_finite n S.T H.Λ H.r1, ncard_PsetT_le n S.T H.Λ H.r1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hmem := (EsetMembers S.one_le_T H.cl_i_mem hv_len).1 (q.1 + q.2) hq.2.1 hq.2.2.1
    exact hmem.2.1
  -- Step 2: `λ ≤ T` forces `|ν| ≤ T`, giving exact agreement with `F_{v+1}(λ)` and `τ_{v+1}(λ, ε)`.
  have step2 :
      (∀ (lam : ℝ) (ν : Fin n → ℕ),
          lam ≤ (S.T : ℝ) → H.a ν < 1 → 1 ≤ H.b ν →
            (H.b ν : ℝ) / (1 - H.a ν) = lam → midxAbs ν ≤ S.T) ∧
        (∀ lam ∈ Eset H.Λ, lam ≤ (S.T : ℝ) →
          H.Fset lam = {q ∈ FsetPrinted n H.Λ lam | H.c q.1 q.2 ≠ 0} ∧
          ∀ ε : ℝ, 0 < ε → H.tau lam ε = tauPrinted H.Λ H.r1 lam ε) := by
    refine ⟨?_, ?_⟩
    · intro lam ν hlam_le ha hb hlam_eq
      have hb_tail : 1 ≤ tailAbs H.Λ.length ν := by
        rwa [← H.b_eq_tailAbs_len ν]
      have hb_pos : (0 : ℝ) < (H.b ν : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
      have h1a_pos : 0 < 1 - H.a ν := sub_pos.mpr ha
      have hlam_pos : 0 < lam := hlam_eq ▸ div_pos hb_pos h1a_pos
      have hprinted : (ν, (0 : Fin n → ℕ)) ∈ FsetPrinted n H.Λ lam := by
        refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hb_tail), ?_⟩
        have hmul : (tailAbs H.Λ.length (ν + 0) : ℝ) = lam * (1 - headWt H.Λ (ν + 0)) := by
          simp only [add_zero]
          rw [← H.b_eq_tailAbs_len ν]
          exact (div_eq_iff h1a_pos.ne').mp hlam_eq
        rw [hmul, mul_div_cancel_left₀ _ hlam_pos.ne']
        change headWt H.Λ (ν + 0) + (1 - headWt H.Λ (ν + 0)) = 1
        ring
      have hpos : ∀ (i : ℕ) (hi : i < H.Λ.length), 0 < H.Λ[i]'hi :=
        fun i hi => entry_pos_of_mem_GammaPrime H.cl_i_mem i hi
      have hle_T : ∀ (i : ℕ) (hi : i < H.Λ.length), H.Λ[i]'hi ≤ (S.T : ℝ) := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [H.cl_i_mem.2.2.1 hi]
          exact_mod_cast S.one_le_T
        · exact (H.cl_i_mem.2.2.2.1 i hi hipos).2
      have hdeg_real : ((midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) : ℝ) ≤ (S.T : ℝ) :=
        midxAbs_le_of_mem_FsetPrinted hpos hle_T hlam_pos hlam_le hprinted
      have hdeg : midxAbs ν + midxAbs (0 : Fin n → ℕ) ≤ S.T := by exact_mod_cast hdeg_real
      have h0 : midxAbs (0 : Fin n → ℕ) = 0 := by simp [midxAbs]
      omega
    · intro lam hlam hlam_le
      have hlam_pos : 0 < lam := pos_of_mem_Eset hlam
      refine ⟨FsetT_eq_FsetPrinted_of_le_T H.cl_i_mem H.r1 hlam_pos hlam_le, ?_⟩
      intro ε hε
      exact tauT_eq_tauPrinted_of_le_T H.cl_i_mem H.r1 hlam_pos hlam_le hε
  -- Step 3: Derivative bounds `|c_{αβ}| ≤ B_{|ν|} ≤ B^*_T` give `θ_ε(α, β) ≥ m_T ε^{1/λ(α,β)}` and `τ^{(T)} ≥ m_T ε^{1/λ}`.
  have step3 :
      (∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖H.c α β‖ ≤ H.BstarT ∧
          H.mT * Real.rpow ε (1 / pairWeight H.Λ α β) ≤ thetaPair H.Λ H.r1 ε α β) ∧
        ∀ (lam : ℝ) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 →
          ENNReal.ofReal (H.mT * Real.rpow ε (1 / lam)) ≤ H.tau lam ε := by
    have hpair :
        ∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖H.c α β‖ ≤ H.BstarT ∧
          H.mT * Real.rpow ε (1 / pairWeight H.Λ α β) ≤ thetaPair H.Λ H.r1 ε α β := by
      intro α β hp ε hε
      have hc_le_Bk : ‖H.c α β‖ ≤ B.derivBound n (midxAbs α + midxAbs β) :=
        (derivBounds H.toApproxBoundarySystem α β zero_mem_unitPolydisc).1
      have hc_le_Bstar : ‖H.c α β‖ ≤ H.BstarT :=
        hc_le_Bk.trans (B.le_derivBoundMax n hp.1)
      refine ⟨hc_le_Bstar, ?_⟩
      set bReal : ℝ := (tailAbs H.Λ.length (α + β) : ℝ)
      have hb_ge1 : (1 : ℝ) ≤ bReal := by
        have hb_nat : 1 ≤ tailAbs H.Λ.length (α + β) := hp.2.2.1
        dsimp only [bReal]
        exact_mod_cast hb_nat
      have hb_pos : 0 < bReal := lt_of_lt_of_le zero_lt_one hb_ge1
      have hexp_pos : 0 < 1 / bReal := one_div_pos.mpr hb_pos
      have hexp_le1 : 1 / bReal ≤ 1 := div_le_one_of_le₀ hb_ge1 hb_pos.le
      have hc_pos : 0 < ‖H.c α β‖ := norm_pos_iff.mpr hp.2.2.2
      have hBstar_ge1 : 1 ≤ H.BstarT := (B.one_lt_derivBoundMax n S.T).le
      have hpow_le_Bstar : Real.rpow ‖H.c α β‖ (1 / bReal) ≤ Real.rpow H.BstarT (1 / bReal) :=
        Real.rpow_le_rpow (norm_nonneg _) hc_le_Bstar hexp_pos.le
      have hBstar_pow_le : Real.rpow H.BstarT (1 / bReal) ≤ H.BstarT := by
        calc Real.rpow H.BstarT (1 / bReal)
            ≤ Real.rpow H.BstarT (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBstar_ge1 hexp_le1
          _ = H.BstarT := Real.rpow_one H.BstarT
      have hpow_le : Real.rpow ‖H.c α β‖ (1 / bReal) ≤ H.BstarT :=
        hpow_le_Bstar.trans hBstar_pow_le
      have hpow_pos : 0 < Real.rpow ‖H.c α β‖ (1 / bReal) :=
        Real.rpow_pos_of_pos hc_pos (1 / bReal)
      have hmT_eq : H.mT = 1 / H.BstarT := B.mScale_eq_one_div n S.T
      have hmT_le_coeff : H.mT ≤ Real.rpow ‖H.c α β‖ (-(1 / bReal)) := by
        have hrpow_neg :
            Real.rpow ‖H.c α β‖ (-(1 / bReal)) = (Real.rpow ‖H.c α β‖ (1 / bReal))⁻¹ :=
          Real.rpow_neg (norm_nonneg _) (1 / bReal)
        rw [hmT_eq, hrpow_neg, ← one_div (Real.rpow ‖H.c α β‖ (1 / bReal))]
        exact one_div_le_one_div_of_le hpow_pos hpow_le
      rw [thetaPair_eq_pairWeight, mul_comm (Real.rpow ε (1 / pairWeight H.Λ α β))]
      exact mul_le_mul_of_nonneg_right hmT_le_coeff (Real.rpow_nonneg hε.1.le _)
    refine ⟨hpair, ?_⟩
    intro lam ε hε
    rw [Sec5Standing.tau, tauT_eq_iInf_thetaPair S.T H.Λ H.r1 lam hε.1]
    refine le_iInf₂ fun q hq => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← hq.2]
    exact (hpair q.1 q.2 hq.1 ε hε).2
  -- Step 4: Group the finite infimum defining `D^{(T)}(ε)` by `λ(α, β)`.
  have step4 : ∀ ε : ℝ, 0 < ε → H.D ε = ⨅ lam ∈ H.LambdaSet, H.tau lam ε :=
    fun ε hε => envelopeT_eq_iInf_LambdaSetT S.T H.Λ H.r1 hε
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C87
