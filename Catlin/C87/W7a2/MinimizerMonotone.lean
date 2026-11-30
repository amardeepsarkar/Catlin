import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.CandidatesFacts
import Catlin.C87.W7a2.Lem51

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-minimizer-monotone] Monotonicity of candidate minimizers across scales `s_I < s_J` under `δ₀ ≤ δ_{5.1}` (Catlin 1987, §5, p. 163). -/
theorem minimizerMonotone {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {I J i j : Fin H.candCount} (hIJ : I < J)
    (hi : i ∈ H.candMinSet I) (hj : j ∈ H.candMinSet J) :
    i ≤ j := by
  have hcf := candidatesFacts H hδ₀
  by_contra hnot
  have hji : j < i := lt_of_not_ge hnot
  have hamp_lt_top :
      ∀ {K k : Fin H.candCount}, k ∈ H.candMinSet K → H.amp (H.candLam k) < ⊤ := by
    intro K k hk
    have hDK_eq : H.D (H.candScale K) = H.tau (H.candLam k) (H.candScale K) :=
      (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
        (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := K) (j := k)).mp hk
    have hDK_lt : H.D (H.candScale K) < ⊤ := by
      rw [(Lem51 H hδ₀ (hcf.2.1.2 K)).2.1.2.2.2.1]
      exact ENNReal.ofReal_lt_top
    have hsK_pos : 0 < H.candScale K := candidateScale_pos S.δ₀_pos H.Λ K
    have hrpow_ne : ENNReal.ofReal (Real.rpow (H.candScale K) (1 / H.candLam k)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hsK_pos _)).ne'
    by_contra htop
    have hamp_top : H.amp (H.candLam k) = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
    have htau_top : H.tau (H.candLam k) (H.candScale K) = ⊤ := by
      change ampT S.T H.Λ H.r1 (H.candLam k) *
          ENNReal.ofReal (Real.rpow (H.candScale K) (1 / H.candLam k)) = ⊤
      change ampT S.T H.Λ H.r1 (H.candLam k) = ⊤ at hamp_top
      rw [hamp_top, ENNReal.top_mul hrpow_ne]
    rw [hDK_eq, htau_top] at hDK_lt
    exact lt_irrefl ⊤ hDK_lt
  -- Step 1: `λ^j < λ^i`, `e := 1/λ^j - 1/λ^i > 0`, and `0 < A(λ^i) < ⊤`, `0 < A(λ^j) < ⊤`.
  have step1 :
      H.candLam j < H.candLam i ∧
      0 < 1 / H.candLam j - 1 / H.candLam i ∧
      0 < H.amp (H.candLam i) ∧ H.amp (H.candLam i) < ⊤ ∧
      0 < H.amp (H.candLam j) ∧ H.amp (H.candLam j) < ⊤ := by
    have hlam_lt : H.candLam j < H.candLam i := candidateLam_strictMono S.T H.Λ hji
    have hlamj_pos : 0 < H.candLam j :=
      lt_of_lt_of_le (by norm_num) ((two_le_tildeLam H.Λ).trans (tildeLam_le_candidateLam S.T H.Λ j))
    exact ⟨hlam_lt, sub_pos.mpr (one_div_lt_one_div_of_lt hlamj_pos hlam_lt),
      ampT_pos S.T H.Λ H.r1 (H.candLam i), hamp_lt_top hi,
      ampT_pos S.T H.Λ H.r1 (H.candLam j), hamp_lt_top hj⟩
  let Ai : ℝ := (H.amp (H.candLam i)).toReal
  let Aj : ℝ := (H.amp (H.candLam j)).toReal
  let e : ℝ := 1 / H.candLam j - 1 / H.candLam i
  let rho : ℝ → ℝ := fun s => (Aj / Ai) * Real.rpow s e
  have hAi_pos : 0 < Ai := ENNReal.toReal_pos step1.2.2.1.ne' step1.2.2.2.1.ne
  have hAj_pos : 0 < Aj := ENNReal.toReal_pos step1.2.2.2.2.1.ne' step1.2.2.2.2.2.ne
  have htau_ofReal :
      ∀ (k : Fin H.candCount), H.amp (H.candLam k) < ⊤ → ∀ s : ℝ, 0 < s →
        H.tau (H.candLam k) s =
          ENNReal.ofReal ((H.amp (H.candLam k)).toReal * Real.rpow s (1 / H.candLam k)) := by
    intro k hk_lt s _
    have hk_ne : H.amp (H.candLam k) ≠ ⊤ := hk_lt.ne
    have hnn : 0 ≤ (H.amp (H.candLam k)).toReal := ENNReal.toReal_nonneg
    change H.amp (H.candLam k) * ENNReal.ofReal (Real.rpow s (1 / H.candLam k)) = _
    rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_toReal hk_ne]
  have htau_toReal :
      ∀ (k : Fin H.candCount), H.amp (H.candLam k) < ⊤ → ∀ s : ℝ, 0 < s →
        (H.tau (H.candLam k) s).toReal =
          (H.amp (H.candLam k)).toReal * Real.rpow s (1 / H.candLam k) := by
    intro k hk_lt s hs
    rw [htau_ofReal k hk_lt s hs]
    exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hs.le _))
  -- Step 2: `ρ(s) = (A(λ^j) / A(λ^i)) s^e` equals the real ratio of `τ^{(T)}(λ^j, s)` to `τ^{(T)}(λ^i, s)` and is strictly increasing on `(0, ∞)`.
  have step2 :
      (∀ s : ℝ, 0 < s →
        rho s = (H.tau (H.candLam j) s).toReal / (H.tau (H.candLam i) s).toReal) ∧
      StrictMonoOn rho (Set.Ioi 0) := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [htau_toReal j step1.2.2.2.2.2 s hs, htau_toReal i step1.2.2.2.1 s hs]
      dsimp only [rho, Ai, Aj, e]
      have hsub : Real.rpow s (1 / H.candLam j - 1 / H.candLam i) =
          Real.rpow s (1 / H.candLam j) / Real.rpow s (1 / H.candLam i) :=
        Real.rpow_sub hs _ _
      rw [hsub, div_mul_div_comm]
    · intro s₁ hs₁ s₂ hs₂ hs₁₂
      dsimp only [rho]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (Set.mem_Ioi.mp hs₁).le hs₁₂ step1.2.1)
        (div_pos hAj_pos hAi_pos)
  -- Step 3: `j ∈ S_J` gives `ρ(s_J) ≤ 1`, so `s_I < s_J` gives `ρ(s_I) < 1`, hence `τ^{(T)}(λ^j, s_I) < τ^{(T)}(λ^i, s_I) = D^{(T)}(s_I)`.
  have step3 :
      rho (H.candScale J) ≤ 1 ∧
      rho (H.candScale I) < 1 ∧
      H.tau (H.candLam j) (H.candScale I) < H.tau (H.candLam i) (H.candScale I) := by
    have hsI_pos : 0 < H.candScale I := candidateScale_pos S.δ₀_pos H.Λ I
    have hsJ_pos : 0 < H.candScale J := candidateScale_pos S.δ₀_pos H.Λ J
    have hsI_lt_sJ : H.candScale I < H.candScale J := hcf.2.1.1 hIJ
    have htau_lt_top :
        ∀ (k : Fin H.candCount), H.amp (H.candLam k) < ⊤ → ∀ s : ℝ, 0 < s →
          H.tau (H.candLam k) s < ⊤ := by
      intro k hk_lt s hs
      rw [htau_ofReal k hk_lt s hs]
      exact ENNReal.ofReal_lt_top
    have htau_pos_real :
        0 < (H.tau (H.candLam i) (H.candScale J)).toReal ∧
        0 < (H.tau (H.candLam i) (H.candScale I)).toReal := by
      rw [htau_toReal i step1.2.2.2.1 (H.candScale J) hsJ_pos,
        htau_toReal i step1.2.2.2.1 (H.candScale I) hsI_pos]
      exact ⟨mul_pos hAi_pos (Real.rpow_pos_of_pos hsJ_pos _),
        mul_pos hAi_pos (Real.rpow_pos_of_pos hsI_pos _)⟩
    have hDJ_eq : H.D (H.candScale J) = H.tau (H.candLam j) (H.candScale J) :=
      (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
        (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := J) (j := j)).mp hj
    have hDJ_le : H.D (H.candScale J) ≤ H.tau (H.candLam i) (H.candScale J) :=
      envelopeT_le_tauT S.T H.Λ H.r1 (H.candLam i) hsJ_pos
    have htauJ_le :
        (H.tau (H.candLam j) (H.candScale J)).toReal ≤
          (H.tau (H.candLam i) (H.candScale J)).toReal :=
      (ENNReal.toReal_le_toReal
        (htau_lt_top j step1.2.2.2.2.2 (H.candScale J) hsJ_pos).ne
        (htau_lt_top i step1.2.2.2.1 (H.candScale J) hsJ_pos).ne).mpr
        (hDJ_eq ▸ hDJ_le)
    have hrhoJ : rho (H.candScale J) ≤ 1 := by
      rw [step2.1 (H.candScale J) hsJ_pos]
      exact (div_le_one htau_pos_real.1).mpr htauJ_le
    have hrhoI : rho (H.candScale I) < 1 :=
      lt_of_lt_of_le (step2.2 hsI_pos hsJ_pos hsI_lt_sJ) hrhoJ
    have htauI_lt : H.tau (H.candLam j) (H.candScale I) < H.tau (H.candLam i) (H.candScale I) := by
      have hdiv_lt : (H.tau (H.candLam j) (H.candScale I)).toReal /
          (H.tau (H.candLam i) (H.candScale I)).toReal < 1 := by
        rw [← step2.1 (H.candScale I) hsI_pos]
        exact hrhoI
      have hreal_lt : (H.tau (H.candLam j) (H.candScale I)).toReal <
          (H.tau (H.candLam i) (H.candScale I)).toReal :=
        (div_lt_one htau_pos_real.2).mp hdiv_lt
      exact (ENNReal.toReal_lt_toReal
        (htau_lt_top j step1.2.2.2.2.2 (H.candScale I) hsI_pos).ne
        (htau_lt_top i step1.2.2.2.1 (H.candScale I) hsI_pos).ne).mp hreal_lt
    exact ⟨hrhoJ, hrhoI, htauI_lt⟩
  have hDI_eq : H.D (H.candScale I) = H.tau (H.candLam i) (H.candScale I) :=
    (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
      (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := I) (j := i)).mp hi
  have hDI_le : H.D (H.candScale I) ≤ H.tau (H.candLam j) (H.candScale I) :=
    envelopeT_le_tauT S.T H.Λ H.r1 (H.candLam j) (candidateScale_pos S.δ₀_pos H.Λ I)
  exact absurd (lt_of_le_of_lt hDI_le (hDI_eq ▸ step3.2.2)) (lt_irrefl _)

end Catlin.C87
