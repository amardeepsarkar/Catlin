import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.Lem51

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-candidates-facts] Endpoint values, cardinality `N ≥ 2`, strict scale monotonicity, and attaining-set bounds for the candidate weights under `δ₀ ≤ δ_{5.1}` (Catlin 1987, §5, p. 163). -/
theorem candidatesFacts {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne) :
    (∃ hN : 2 ≤ H.candCount,
      H.candLam ⟨0, by omega⟩ = H.tildeLamV ∧
      H.candLam ⟨H.candCount - 1, by omega⟩ = (S.T : ℝ)) ∧
    (StrictMono H.candScale ∧
      ∀ i : Fin H.candCount,
        H.candScale i ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ))) ∧
    ((∀ i : Fin H.candCount,
        (H.candMinSet i).Nonempty ∧
        ∀ j ∈ H.candMinSet i, H.candLam j ≤ ((S.T₀ + v : ℕ) : ℝ)) ∧
      ∀ (hpos : 0 < H.candCount) (j : Fin H.candCount),
        j ∈ H.candMinSet ⟨H.candCount - 1, Nat.sub_lt hpos Nat.one_pos⟩ →
          j.val < H.candCount - 1) := by
  have hn : 1 ≤ n := by
    have := S.two_le_n
    omega
  have hT : 2 ≤ S.T := S.two_le_T
  have hv_len : H.Λ.length ≤ n - S.q := by
    rw [H.cl_i_len]
    exact H.v_le_n_sub_q
  -- Step 2: `(Λ_v, λ^i) ≺ (Λ_v, λ^{i+1})` gives `s_i < s_{i+1}`, and `(Λ_v, λ̃_v) ⪯ (Λ_v, λ^i) ⪯ Λ_v⁺` gives (5.6').
  have step2 :
      StrictMono H.candScale ∧
      ∀ i : Fin H.candCount,
        H.candScale i ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) :=
    ⟨candidateScale_strictMono hn hT S.δ₀_pos S.δ₀_lt_one H.cl_i_mem hv_len,
      fun i => candidateScale_bounds hn hT S.δ₀_pos S.δ₀_lt_one H.cl_i_mem hv_len i⟩
  -- Step 1: `λ̃_v, T ∈ 𝒞` give `λ^1 = λ̃_v` and `λ^N = T`; Lemma 5.1(4) gives `λ̃_v < T`, so `N ≥ 2`.
  have step1 :
      ∃ hN : 2 ≤ H.candCount,
        H.candLam ⟨0, by omega⟩ = H.tildeLamV ∧
        H.candLam ⟨H.candCount - 1, by omega⟩ = (S.T : ℝ) := by
    have h1 : 1 ≤ H.candCount := one_le_candidateCount hT H.cl_i_mem
    have hε₀ : H.candScale ⟨0, h1⟩ ∈
        Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) :=
      step2.2 ⟨0, h1⟩
    have htilde_le : H.tildeLamV ≤ ((S.T₀ + v : ℕ) : ℝ) := (Lem51 H hδ₀ hε₀).2.2.2.1
    have htilde_lt : tildeLam H.Λ < (S.T : ℝ) := by
      have hm_lt : ((S.T₀ + v : ℕ) : ℝ) < (S.T : ℝ) := by exact_mod_cast H.T0_add_v_lt_T
      exact lt_of_le_of_lt htilde_le hm_lt
    refine ⟨two_le_candidateCount_of_lt hT H.cl_i_mem htilde_lt,
      candidateLam_zero_eq_tildeLam hT H.cl_i_mem,
      candidateLam_last_eq_T hT H.cl_i_mem⟩
  -- Step 3: At `ε = s_i`, Lemma 5.1(2),(3) give an attaining pair of weight `λ^j ∈ [λ̃_v, T₀ + v]`, so `S_i` is nonempty;
  -- conversely any `j ∈ S_i` has attaining weight `λ^j ≤ T₀ + v < T = λ^N`.
  have step3 :
      (∀ i : Fin H.candCount,
        (H.candMinSet i).Nonempty ∧
        ∀ j ∈ H.candMinSet i, H.candLam j ≤ ((S.T₀ + v : ℕ) : ℝ)) ∧
      ∀ (hpos : 0 < H.candCount) (j : Fin H.candCount),
        j ∈ H.candMinSet ⟨H.candCount - 1, Nat.sub_lt hpos Nat.one_pos⟩ →
          j.val < H.candCount - 1 := by
    have hmin :
        ∀ i : Fin H.candCount,
          (H.candMinSet i).Nonempty ∧
          ∀ j ∈ H.candMinSet i, H.candLam j ≤ ((S.T₀ + v : ℕ) : ℝ) := by
      intro i
      set ε : ℝ := H.candScale i
      have hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) :=
        step2.2 i
      have hε_pos : 0 < ε := candidateScale_pos S.δ₀_pos H.Λ i
      have h51 := Lem51 H hδ₀ hε
      have hD_eq : H.D ε = ENNReal.ofReal (H.DReal ε) := h51.2.1.2.2.2.1
      constructor
      · obtain ⟨⟨α, β⟩, hp, hval⟩ := h51.2.1.2.2.1.1
        dsimp only at hval
        have hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε := by
          rw [hval, ← hD_eq]
        have hw : H.tildeLamV ≤ pairWeight H.Λ α β ∧
            pairWeight H.Λ α β ≤ ((S.T₀ + v : ℕ) : ℝ) :=
          h51.2.2.1.1 α β hp hAtt
        have hm_le_T : ((S.T₀ + v : ℕ) : ℝ) ≤ (S.T : ℝ) := by
          exact_mod_cast H.T0_add_v_lt_T.le
        have hmem_Eset : pairWeight H.Λ α β ∈ Eset H.Λ :=
          (envelopeTBasic H).1.2.2 ⟨(α, β), hp, rfl⟩
        have hmem_cands : pairWeight H.Λ α β ∈ candidates S.T H.Λ :=
          (mem_candidates_iff_of_mem_GammaPrime H.cl_i_mem).mpr
            ⟨hmem_Eset, hw.1, hw.2.trans hm_le_T⟩
        obtain ⟨k, hk, hk_eq⟩ := _root_.List.mem_iff_getElem.mp hmem_cands
        let j : Fin H.candCount := ⟨k, hk⟩
        have hj_lam : H.candLam j = pairWeight H.Λ α β := hk_eq
        refine ⟨j, (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
          (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := i) (j := j)).mpr ?_⟩
        change envelopeT S.T H.Λ H.r1 ε = tauT S.T H.Λ H.r1 (H.candLam j) ε
        rw [hj_lam]
        apply le_antisymm
        · exact envelopeT_le_tauT S.T H.Λ H.r1 (pairWeight H.Λ α β) hε_pos
        · rw [tauT_eq_iInf_thetaPair S.T H.Λ H.r1 (pairWeight H.Λ α β) hε_pos]
          calc (⨅ q ∈ FsetT n S.T H.Λ H.r1 (pairWeight H.Λ α β),
                  ENNReal.ofReal (thetaPair H.Λ H.r1 ε q.1 q.2))
              ≤ ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) := iInf₂_le (α, β) ⟨hp, rfl⟩
            _ = envelopeT S.T H.Λ H.r1 ε := hAtt
      · intro j hj
        have hj_eq : envelopeT S.T H.Λ H.r1 ε = tauT S.T H.Λ H.r1 (H.candLam j) ε :=
          (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
            (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := i) (j := j)).mp hj
        have hF_ne : (FsetT n S.T H.Λ H.r1 (H.candLam j)).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hamp_top : ampT S.T H.Λ H.r1 (H.candLam j) = ⊤ :=
            (ampT_eq_top_iff S.T H.Λ H.r1 (H.candLam j)).mpr hemp
          have hrpow_ne : ENNReal.ofReal (Real.rpow ε (1 / H.candLam j)) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε_pos _)).ne'
          have htau_top : tauT S.T H.Λ H.r1 (H.candLam j) ε = ⊤ := by
            unfold tauT
            rw [hamp_top, ENNReal.top_mul hrpow_ne]
          have hD_top : H.D ε = ⊤ := by
            change envelopeT S.T H.Λ H.r1 ε = ⊤
            rw [hj_eq, htau_top]
          rw [hD_eq] at hD_top
          exact ENNReal.ofReal_ne_top hD_top
        obtain ⟨⟨α, β⟩, hF_mem, hamp_eq⟩ := exists_mem_FsetT_eq_ampT hF_ne
        have hp : (α, β) ∈ H.Pset := hF_mem.1
        have hpw : pairWeight H.Λ α β = H.candLam j := hF_mem.2
        have hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε := by
          have hnn : 0 ≤ Real.rpow ‖jetCoeff H.r1 α β‖
              (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) :=
            Real.rpow_nonneg (norm_nonneg _) _
          change ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = envelopeT S.T H.Λ H.r1 ε
          rw [hj_eq]
          unfold tauT
          rw [hamp_eq, ← ENNReal.ofReal_mul hnn, mul_comm, ← hpw, ← thetaPair_eq_pairWeight]
        have hw := (h51.2.2.1.1 α β hp hAtt).2
        rwa [← hpw]
    refine ⟨hmin, ?_⟩
    intro hpos j hj
    have hj_le : H.candLam j ≤ ((S.T₀ + v : ℕ) : ℝ) :=
      (hmin ⟨H.candCount - 1, Nat.sub_lt hpos Nat.one_pos⟩).2 j hj
    have hlast : H.candLam ⟨H.candCount - 1, Nat.sub_lt hpos Nat.one_pos⟩ = (S.T : ℝ) :=
      candidateLam_last_eq_T hT H.cl_i_mem
    have hm_lt : ((S.T₀ + v : ℕ) : ℝ) < (S.T : ℝ) := by exact_mod_cast H.T0_add_v_lt_T
    have hlam_lt : H.candLam j < H.candLam ⟨H.candCount - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      rw [hlast]
      exact lt_of_le_of_lt hj_le hm_lt
    exact (candidateLam_strictMono S.T H.Λ).lt_iff_lt.mp hlam_lt
  exact ⟨step1, step2, step3⟩

end Catlin.C87
