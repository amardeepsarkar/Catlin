import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.CandidatesFacts
import Catlin.C87.W7a2.CrossingIndex
import Catlin.C87.W7a2.EnvelopeTBasic
import Catlin.C87.W7a2.Lem51
import Catlin.C87.W7a1.DeltaScaleProps
import Catlin.C87.W7a1.ImmediateSuccessor

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

private theorem append_singleton_lt_append_singleton :
    ∀ (Λ : _root_.List ℝ) {a b : ℝ}, a < b → Λ ++ [a] < Λ ++ [b]
  | [], _, _, hab => _root_.List.Lex.rel hab
  | _ :: t, _, _, hab => _root_.List.Lex.cons (append_singleton_lt_append_singleton t hab)

private theorem append_singleton_le_append_singleton (Λ : _root_.List ℝ) {a b : ℝ}
    (hab : a ≤ b) : Λ ++ [a] ≤ Λ ++ [b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (append_singleton_lt_append_singleton Λ hlt)

private theorem sec5_a_nonneg {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (ν : Fin n → ℕ) : 0 ≤ H.a ν := by
  unfold Sec5Standing.a headWt
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i.val < H.Λ.length
  · simp only [hi, ↓reduceDIte]
    exact div_nonneg (Nat.cast_nonneg _) (entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi).le
  · simp [hi]

private theorem sec5_tau_eq_ofReal_toReal {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {lam : ℝ} (hamp : H.amp lam < ⊤) (s : ℝ) :
    H.tau lam s = ENNReal.ofReal ((H.amp lam).toReal * Real.rpow s (1 / lam)) := by
  change H.amp lam * ENNReal.ofReal (Real.rpow s (1 / lam)) = _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hamp.ne]

/-- [c87:prop:5.3] Selection of a single next weight `λ_{v+1} = λ^{i₀}` and common active pair `(ᾱ, β̄) ∈ F^{(T)}(λ_{v+1})` across the scale interval `[δ'', δ']` (Catlin 1987, Proposition 5.3, pp. 163–164, repaired). -/
theorem Prop53 {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne) :
    let crossSet : Set (Fin H.candCount) :=
      {i : Fin H.candCount |
        ∃ hi : i.val + 1 < H.candCount,
          ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
    ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      IsLeast crossSet i₀ ∧
      let lam_next : ℝ := H.candLam i₀
      let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
      let Λ_next : _root_.List ℝ := H.Λ ++ [lam_next]
      let Λ_succ : _root_.List ℝ := H.Λ ++ [lam_succ]
      let δ'' : ℝ := S.delta Λ_next
      let δ' : ℝ := S.delta Λ_succ
      let ϖ : ℕ := deltaExpBase S.T n
      (H.tildeLamV ≤ lam_next ∧
        lam_next ≤ ((S.T₀ + v : ℕ) : ℝ) ∧
        Λ_next ∈ GammaPrime n S.q S.T ∧
        Λ_succ ∈ GammaPrime n S.q S.T ∧
        Λ_next < Λ_succ ∧
        Λ_succ ≤ seqPlus S.T H.Λ) ∧
      (0 < δ'' ∧
        δ'' ≤ δ' ^ ϖ ∧
        δ' ^ ϖ < δ' ∧
        δ' ≤ S.delta (seqPlus S.T H.Λ) ∧
        S.delta H.Λ ≤ δ'' ^ ϖ) ∧
      (H.D δ' = H.tau lam_next δ' ∧ H.D δ'' = H.tau lam_next δ'') ∧
      ∃ αBar βBar : Fin n → ℕ,
        let bBar : ℕ := H.b (αBar + βBar)
        let aBar : ℝ := H.a (αBar + βBar)
        ((αBar, βBar) ∈ H.Fset lam_next ∧
          1 ≤ bBar ∧
          aBar = 1 - (bBar : ℝ) / lam_next ∧
          ∀ σ ∈ Set.Icc δ'' δ',
            H.D σ = H.tau lam_next σ ∧
            H.D σ = ENNReal.ofReal
              (Real.rpow σ (1 / lam_next) *
                Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ)))) ∧
            H.DReal σ =
              Real.rpow σ (1 / lam_next) *
                Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ)))) ∧
        ((∀ σ ∈ Set.Icc δ'' δ',
            H.mT * Real.rpow σ (1 / lam_next) ≤ H.DReal σ ∧
            H.DReal σ ≤ Real.rpow σ (1 / (S.T : ℝ)) ∧
            Real.rpow σ (1 / (S.T : ℝ)) ≤ 1 ∧
            σ ≤ ‖H.c αBar βBar‖) ∧
          δ' ≤ ‖H.c αBar βBar‖ ∧
          ∀ γ ∈ Set.Icc δ'' δ',
            H.DReal γ / H.DReal δ'' = Real.rpow (γ / δ'') (1 / lam_next)) := by
  have hcf := candidatesFacts H hδ₀
  have hetb := envelopeTBasic H
  have hT : 2 ≤ S.T := S.two_le_T
  have hn : 1 ≤ n := by
    have := S.two_le_n
    omega
  have hv_len : H.Λ.length ≤ n - S.q := by
    rw [H.cl_i_len]
    exact H.v_le_n_sub_q
  obtain ⟨_, i₀, hi_succ, hi₀_least, hi₀_mem_i₀, hi₀_mem_succ⟩ := crossingIndex H hδ₀
  let i_succ : Fin H.candCount := ⟨i₀.val + 1, hi_succ⟩
  let lam_next : ℝ := H.candLam i₀
  let lam_succ : ℝ := H.candLam i_succ
  let Λ_next : _root_.List ℝ := H.Λ ++ [lam_next]
  let Λ_succ : _root_.List ℝ := H.Λ ++ [lam_succ]
  let δ'' : ℝ := S.delta Λ_next
  let δ' : ℝ := S.delta Λ_succ
  let ϖ : ℕ := deltaExpBase S.T n
  -- Step 1: bounds, GammaPrime membership, and lexicographic order for `Λ_{v+1}` and `Λ'_{v+1}`.
  have step1 :
      H.tildeLamV ≤ lam_next ∧
      lam_next ≤ ((S.T₀ + v : ℕ) : ℝ) ∧
      Λ_next ∈ GammaPrime n S.q S.T ∧
      Λ_succ ∈ GammaPrime n S.q S.T ∧
      Λ_next < Λ_succ ∧
      Λ_succ ≤ seqPlus S.T H.Λ := by
    refine ⟨tildeLam_le_candidateLam S.T H.Λ i₀,
      (hcf.2.2.1 i₀).2 i₀ hi₀_mem_i₀,
      candidateSeq_mem_GammaPrime H.cl_i_mem hv_len i₀,
      candidateSeq_mem_GammaPrime H.cl_i_mem hv_len i_succ,
      candidateSeq_strictMono S.T H.Λ (Fin.lt_def.mpr (Nat.lt_succ_self i₀.val)),
      append_singleton_le_append_singleton H.Λ (candidateLam_le_T S.T H.Λ i_succ)⟩
  -- Step 2: double-exponential scale inequalities for `δ''` and `δ'`.
  have step2 :
      0 < δ'' ∧
      δ'' ≤ δ' ^ ϖ ∧
      δ' ^ ϖ < δ' ∧
      δ' ≤ S.delta (seqPlus S.T H.Λ) ∧
      S.delta H.Λ ≤ δ'' ^ ϖ := by
    have hdp := deltaScaleProps (q := S.q) hn hT ⟨S.δ₀_pos, S.δ₀_lt_one⟩
    have hpow := hdp.2.1 Λ_next (subset_GammaT n S.q S.T step1.2.2.1)
      Λ_succ (subset_GammaT n S.q S.T step1.2.2.2.1) step1.2.2.2.2.1
    have hsucc := (immediateSuccessor hT H.cl_i_mem hv_len).2.2.2 S.δ₀
    have hδ_le_δ'' : S.delta (H.Λ ++ [H.tildeLamV]) ≤ δ'' := (hcf.2.1.2 i₀).1
    have hδ_pow : S.delta H.Λ ≤ δ'' ^ ϖ := by
      calc S.delta H.Λ
          = S.delta (H.Λ ++ [H.tildeLamV]) ^ ϖ := hsucc
        _ ≤ δ'' ^ ϖ := pow_le_pow_left₀ (S.delta_pos _).le hδ_le_δ'' ϖ
    exact ⟨S.delta_pos Λ_next, hpow.1, hpow.2, (hcf.2.1.2 i_succ).2, hδ_pow⟩
  -- Step 3: attainment of `D^{(T)}` at `δ'` and `δ''` by `λ_{v+1}`.
  have step3 : H.D δ' = H.tau lam_next δ' ∧ H.D δ'' = H.tau lam_next δ'' := by
    refine ⟨?_, ?_⟩
    · exact (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
        (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := i_succ) (j := i₀)).mp hi₀_mem_succ
    · exact (mem_candidateMinSet_iff (n := n) (q := S.q) (T := S.T)
        (δ₀ := S.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := i₀) (j := i₀)).mp hi₀_mem_i₀
  -- Step 4: nonemptiness of `F^{(T)}(λ_{v+1})`, choice of `(ᾱ, β̄)`, and bar identities.
  have hδ''_pos : 0 < δ'' := step2.1
  have hδ'_pos : 0 < δ' := S.delta_pos Λ_succ
  have hδ''_le_δ' : δ'' ≤ δ' := (lt_of_le_of_lt step2.2.1 step2.2.2.1).le
  have hδ''_Icc : δ'' ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) :=
    hcf.2.1.2 i₀
  have hD_δ''_lt : H.D δ'' < ⊤ := by
    rw [(Lem51 H hδ₀ hδ''_Icc).2.1.2.2.2.1]
    exact ENNReal.ofReal_lt_top
  have hF_ne : (H.Fset lam_next).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hamp_top : H.amp lam_next = ⊤ :=
      (ampT_eq_top_iff S.T H.Λ H.r1 lam_next).mpr hemp
    have hrpow_ne : ENNReal.ofReal (Real.rpow δ'' (1 / lam_next)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ''_pos _)).ne'
    have htau_top : H.tau lam_next δ'' = ⊤ := by
      change ampT S.T H.Λ H.r1 lam_next *
          ENNReal.ofReal (Real.rpow δ'' (1 / lam_next)) = ⊤
      change ampT S.T H.Λ H.r1 lam_next = ⊤ at hamp_top
      rw [hamp_top, ENNReal.top_mul hrpow_ne]
    rw [step3.2, htau_top] at hD_δ''_lt
    exact lt_irrefl ⊤ hD_δ''_lt
  obtain ⟨⟨αBar, βBar⟩, hF_mem, hamp_eq⟩ := exists_mem_FsetT_eq_ampT hF_ne
  let bBar : ℕ := H.b (αBar + βBar)
  let aBar : ℝ := H.a (αBar + βBar)
  have hamp_next_lt : H.amp lam_next < ⊤ := by
    change ampT S.T H.Λ H.r1 lam_next < ⊤
    rw [hamp_eq]
    exact ENNReal.ofReal_lt_top
  have hb_ge1 : 1 ≤ bBar := by
    dsimp only [bBar]
    rw [H.b_eq_tailAbs_len]
    exact hF_mem.1.2.2.1
  have ha_eq : aBar = 1 - (bBar : ℝ) / lam_next := by
    have h1a_ne : 1 - aBar ≠ 0 := (sub_pos.mpr hF_mem.1.2.1).ne'
    have hlam_pos : 0 < lam_next :=
      lt_of_lt_of_le (by norm_num) ((two_le_tildeLam H.Λ).trans step1.1)
    have hpw : (bBar : ℝ) / (1 - aBar) = lam_next := by
      have hp := hF_mem.2
      unfold pairWeight at hp
      dsimp only [bBar, aBar, Sec5Standing.a]
      rw [H.b_eq_tailAbs_len]
      exact hp
    have hmul : (bBar : ℝ) = lam_next * (1 - aBar) := (div_eq_iff h1a_ne).mp hpw
    have hdiv : 1 - aBar = (bBar : ℝ) / lam_next :=
      (eq_div_iff hlam_pos.ne').mpr (by linarith)
    linarith
  -- Steps 5 & 6: `D^{(T)}(σ) = τ^{(T)}(λ_{v+1}, σ)` and active-pair formula across `[δ'', δ']`.
  have step56 :
      ∀ σ ∈ Set.Icc δ'' δ',
        H.D σ = H.tau lam_next σ ∧
        H.D σ = ENNReal.ofReal
          (Real.rpow σ (1 / lam_next) *
            Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ)))) ∧
        H.DReal σ =
          Real.rpow σ (1 / lam_next) *
            Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ))) := by
    intro σ hσ
    have hσ_pos : 0 < σ := lt_of_lt_of_le hδ''_pos hσ.1
    have hD_eq_tau : H.D σ = H.tau lam_next σ := by
      have hD_le_tau : H.D σ ≤ H.tau lam_next σ :=
        envelopeT_le_tauT S.T H.Λ H.r1 lam_next hσ_pos
      refine le_antisymm hD_le_tau ?_
      rw [hetb.2.2.2 σ hσ_pos]
      refine le_iInf₂ fun μ hμ => ?_
      obtain ⟨q, hq_P, hq_pw⟩ := hμ
      have hFμ_ne : (H.Fset μ).Nonempty := ⟨q, hq_P, hq_pw⟩
      have hamp_μ_lt : H.amp μ < ⊤ := by
        obtain ⟨p', _, hp'_eq⟩ := exists_mem_FsetT_eq_ampT hFμ_ne
        change ampT S.T H.Λ H.r1 μ < ⊤
        rw [hp'_eq]
        exact ENNReal.ofReal_lt_top
      let An : ℝ := (H.amp lam_next).toReal
      let Am : ℝ := (H.amp μ).toReal
      let e : ℝ := 1 / μ - 1 / lam_next
      have hrpow_split : ∀ s : ℝ, 0 < s →
          Real.rpow s (1 / μ) = Real.rpow s (1 / lam_next) * Real.rpow s e := by
        intro s hs
        have hexp : 1 / μ = 1 / lam_next + e := by dsimp [e]; ring
        rw [hexp]
        exact Real.rpow_add hs (1 / lam_next) e
      have h_at_s : ∀ s : ℝ, 0 < s → H.D s = H.tau lam_next s → An ≤ Am * Real.rpow s e := by
        intro s hs hDs
        have hle_tau : H.tau lam_next s ≤ H.tau μ s :=
          hDs ▸ envelopeT_le_tauT S.T H.Λ H.r1 μ hs
        rw [sec5_tau_eq_ofReal_toReal H hamp_next_lt s,
          sec5_tau_eq_ofReal_toReal H hamp_μ_lt s] at hle_tau
        have hnn_rhs : 0 ≤ Am * Real.rpow s (1 / μ) :=
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hs.le _)
        have hreal := (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hle_tau
        rw [hrpow_split s hs, mul_comm (Real.rpow s (1 / lam_next)), ← mul_assoc] at hreal
        exact le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos hs _)
      have hAn_le_σ : An ≤ Am * Real.rpow σ e := by
        rcases le_or_gt 0 e with he | he
        · calc An ≤ Am * Real.rpow δ'' e := h_at_s δ'' hδ''_pos step3.2
            _ ≤ Am * Real.rpow σ e :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ''_pos.le hσ.1 he) ENNReal.toReal_nonneg
        · calc An ≤ Am * Real.rpow δ' e := h_at_s δ' hδ'_pos step3.1
            _ ≤ Am * Real.rpow σ e :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hσ_pos hσ.2 he.le) ENNReal.toReal_nonneg
      have hreal_σ : An * Real.rpow σ (1 / lam_next) ≤ Am * Real.rpow σ (1 / μ) := by
        rw [hrpow_split σ hσ_pos, mul_comm (Real.rpow σ (1 / lam_next)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hAn_le_σ (Real.rpow_nonneg hσ_pos.le _)
      rw [sec5_tau_eq_ofReal_toReal H hamp_next_lt σ,
        sec5_tau_eq_ofReal_toReal H hamp_μ_lt σ]
      exact ENNReal.ofReal_le_ofReal hreal_σ
    have hD_eq_ofReal :
        H.D σ = ENNReal.ofReal
          (Real.rpow σ (1 / lam_next) *
            Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ)))) := by
      rw [hD_eq_tau]
      change ampT S.T H.Λ H.r1 lam_next * ENNReal.ofReal (Real.rpow σ (1 / lam_next)) = _
      rw [hamp_eq]
      have hnn : 0 ≤ Real.rpow ‖jetCoeff H.r1 αBar βBar‖
          (-(1 / (tailAbs H.Λ.length (αBar + βBar) : ℝ))) :=
        Real.rpow_nonneg (norm_nonneg _) _
      rw [← ENNReal.ofReal_mul hnn, mul_comm]
      simp only [Sec5Standing.c, bBar, H.b_eq_tailAbs_len]
    have hDReal_eq :
        H.DReal σ =
          Real.rpow σ (1 / lam_next) *
            Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ))) := by
      change (H.D σ).toReal = _
      rw [hD_eq_ofReal]
      exact ENNReal.toReal_ofReal
        (mul_nonneg (Real.rpow_nonneg hσ_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
    exact ⟨hD_eq_tau, hD_eq_ofReal, hDReal_eq⟩
  -- Step 7: bounds on `D^{(T)}(σ)`, `|c_{ᾱβ̄}| ≥ σ`, `|c_{ᾱβ̄}| ≥ δ'`, and ratio identity.
  have hIcc_sub : ∀ σ ∈ Set.Icc δ'' δ',
      σ ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) := by
    intro σ hσ
    exact ⟨(hcf.2.1.2 i₀).1.trans hσ.1, hσ.2.trans step2.2.2.2.1⟩
  have hσ_bounds :
      ∀ σ ∈ Set.Icc δ'' δ',
        H.mT * Real.rpow σ (1 / lam_next) ≤ H.DReal σ ∧
        H.DReal σ ≤ Real.rpow σ (1 / (S.T : ℝ)) ∧
        Real.rpow σ (1 / (S.T : ℝ)) ≤ 1 ∧
        σ ≤ ‖H.c αBar βBar‖ := by
    intro σ hσ
    have hσ_pos : 0 < σ := lt_of_lt_of_le hδ''_pos hσ.1
    have hσ_lt_one : σ < 1 := lt_of_le_of_lt (hσ.2.trans step2.2.2.2.1) (S.delta_lt_one _)
    obtain ⟨_, _, _, h51_eq, _, h51_le_Cct, h51_le_T, h51_le_one⟩ :=
      (Lem51 H hδ₀ (hIcc_sub σ hσ)).2.1
    have hstep4 := step56 σ hσ
    have hmT_le : H.mT * Real.rpow σ (1 / lam_next) ≤ H.DReal σ := by
      have htau_ge := hetb.2.2.1.2 lam_next σ ⟨hσ_pos, hσ_lt_one.le⟩
      rw [← hstep4.1, h51_eq] at htau_ge
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp htau_ge
    have hD_le_T : H.DReal σ ≤ Real.rpow σ (1 / (S.T : ℝ)) := h51_le_Cct.trans h51_le_T
    have hT_le_1 : Real.rpow σ (1 / (S.T : ℝ)) ≤ 1 := h51_le_one
    have hc_pos : 0 < ‖H.c αBar βBar‖ := norm_pos_iff.mpr hF_mem.1.2.2.2
    have hb_pos : (0 : ℝ) < (bBar : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb_ge1)
    have hcb_pos : 0 < Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ)) :=
      Real.rpow_pos_of_pos hc_pos _
    have hσ_le_c : σ ≤ ‖H.c αBar βBar‖ := by
      have hD_le_1 : H.DReal σ ≤ 1 := hD_le_T.trans hT_le_1
      have hneg : Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ))) =
          (Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ)))⁻¹ :=
        Real.rpow_neg hc_pos.le _
      rw [hstep4.2.2, hneg, ← div_eq_mul_inv] at hD_le_1
      have hpow_le : Real.rpow σ (1 / lam_next) ≤ Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ)) :=
        (div_le_one hcb_pos).mp hD_le_1
      have hpow_b : Real.rpow (Real.rpow σ (1 / lam_next)) (bBar : ℝ) ≤
          Real.rpow (Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ))) (bBar : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hσ_pos.le _) hpow_le hb_pos.le
      have hlhs : Real.rpow (Real.rpow σ (1 / lam_next)) (bBar : ℝ) =
          Real.rpow σ ((bBar : ℝ) / lam_next) := by
        calc Real.rpow (Real.rpow σ (1 / lam_next)) (bBar : ℝ)
            = Real.rpow σ ((1 / lam_next) * (bBar : ℝ)) :=
              (Real.rpow_mul hσ_pos.le (1 / lam_next) (bBar : ℝ)).symm
          _ = Real.rpow σ ((bBar : ℝ) / lam_next) := by congr 1; ring
      have hrhs : Real.rpow (Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ))) (bBar : ℝ) =
          ‖H.c αBar βBar‖ := by
        calc Real.rpow (Real.rpow ‖H.c αBar βBar‖ (1 / (bBar : ℝ))) (bBar : ℝ)
            = Real.rpow ‖H.c αBar βBar‖ ((1 / (bBar : ℝ)) * (bBar : ℝ)) :=
              (Real.rpow_mul hc_pos.le (1 / (bBar : ℝ)) (bBar : ℝ)).symm
          _ = Real.rpow ‖H.c αBar βBar‖ 1 := by rw [one_div_mul_cancel hb_pos.ne']
          _ = ‖H.c αBar βBar‖ := Real.rpow_one _
      rw [hlhs, hrhs] at hpow_b
      have hexp_le1 : (bBar : ℝ) / lam_next ≤ 1 := by
        have ha_nn : 0 ≤ aBar := sec5_a_nonneg H (αBar + βBar)
        linarith
      have hσ_le_pow : σ ≤ Real.rpow σ ((bBar : ℝ) / lam_next) := by
        calc σ = Real.rpow σ 1 := (Real.rpow_one σ).symm
          _ ≤ Real.rpow σ ((bBar : ℝ) / lam_next) :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_lt_one.le hexp_le1
      exact hσ_le_pow.trans hpow_b
    exact ⟨hmT_le, hD_le_T, hT_le_1, hσ_le_c⟩
  have hδ'_le_c : δ' ≤ ‖H.c αBar βBar‖ := (hσ_bounds δ' ⟨hδ''_le_δ', le_rfl⟩).2.2.2
  have hratio : ∀ γ ∈ Set.Icc δ'' δ',
      H.DReal γ / H.DReal δ'' = Real.rpow (γ / δ'') (1 / lam_next) := by
    intro γ hγ
    have hγ_pos : 0 < γ := lt_of_lt_of_le hδ''_pos hγ.1
    have hc_pos : 0 < ‖H.c αBar βBar‖ := norm_pos_iff.mpr hF_mem.1.2.2.2
    have hC_ne : Real.rpow ‖H.c αBar βBar‖ (-(1 / (bBar : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hc_pos _).ne'
    rw [(step56 γ hγ).2.2, (step56 δ'' ⟨le_rfl, hδ''_le_δ'⟩).2.2,
      mul_div_mul_right _ _ hC_ne]
    exact (Real.div_rpow hγ_pos.le hδ''_pos.le (1 / lam_next)).symm
  exact ⟨i₀, hi_succ, hi₀_least, step1, step2, step3, αBar, βBar,
    ⟨hF_mem, hb_ge1, ha_eq, step56⟩, ⟨hσ_bounds, hδ'_le_c, hratio⟩⟩

end Catlin.C87
