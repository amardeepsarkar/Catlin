import Catlin.Sanity.W7a1
import Catlin.C87.W7a2.Candidates

/-!
# Catlin.Sanity.W7a2

End-to-end non-vacuity and concrete evaluation sanity checks for all 6 definition files of chapter
`W7a2` (Catlin 1987, §5):

1. **`Sec5Standing` (`Sec5Standing.lean`)**: instantiates `siegelSec5` on the Siegel model domain
   `{2 Re z_1 + ‖z_2‖² < 0} ⊂ ℂ²` at `(p, v) = (0, 1)` (`1 ≤ v ≤ n - q = 1`), verifying derived
   dimension bounds, `B_k = 6`, `B^*_T = 6`, `m_T = 1 / 6`, `C_ct(1, 5) = 50`, and
   `c_{(0,1),(0,1)} = 1`.
2. **`Eset` (`Eset.lean`)**: verifies `Eset [1] = ℤ_{≥ 1}`, non-integer rational membership
   `4 / 3 ∈ Eset [1, 4]`, boundary membership `4 ∈ Eset [1, 4]` with `aLast = 1`, and the
   one-step `Γ'(T)` extension characterization on `[1, 4]`.
3. **`envelopePrinted` & `envelopeT` (`EnvelopePrinted.lean`, `EnvelopeT.lean`)**: computes the
   exact jet support `PsetT 2 5 [1] siegelR = {(![0, 1], ![0, 1])}`, `LambdaSetT = {2}`,
   `ampT ... 2 = 1`, `ampT ... 3 = ⊤`, and proves
   `envelopePrinted [1] siegelR ε = envelopeT 5 [1] siegelR ε = ENNReal.ofReal (ε^{1/2})` for all
   `0 < ε`.
4. **`deltaFiveOne` (`DeltaFiveOne.lean`)**: verifies `0 < δ_{5.1} ≤ 1 / 2 < 1` and checks all four
   consequences `(T1)`–`(T4)` at `δ₀ = δ_{5.1} / 2`.
5. **`candidates` (`Candidates.lean`)**: proves `candidates 5 [1] = [2, 3, 4, 5]`, verifies strict
   scale monotonicity `s_0 < s_1 < s_2 < s_3`, and proves that every attaining index set `S_i` on
   `siegelR` is the singleton `{0}` (realizing crossing index `i₀ = 0`, `λ_2 = 2`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C87

namespace Catlin.Sanity.W7a2

/-! ## 1. `Sec5Standing` non-vacuity and jet/constant evaluations -/

/-- Non-vacuous `Sec5Standing` instance on the Siegel domain (`n = 2, q = 1, p = 0, v = 1`). -/
noncomputable def siegelSec5 :
    Sec5Standing W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 0 1 :=
  Sec5Standing.ofSystem W7a1.siegelSysRank0 le_rfl

theorem siegelSec5_bounds_and_consts :
    1 ≤ (1 : ℕ) ∧
    W7a1.siegelStanding.q ≤ 2 - 1 ∧
    siegelSec5.Bk 0 = 6 ∧
    siegelSec5.BstarT = 6 ∧
    siegelSec5.mT = 1 / 6 ∧
    contactConst 1 5 = 50 := by
  have hBstar : (BoundDatum.constUnit 2 (by norm_num)).derivBoundMax 2 W7a1.siegelStanding.T = 6 := by
    apply le_antisymm
    · rw [BoundDatum.derivBoundMax_le_iff]
      intro k _
      simp [BoundDatum.derivBound]
      norm_num
    · have h0 := (BoundDatum.constUnit 2 (by norm_num)).le_derivBoundMax 2
        (Nat.zero_le W7a1.siegelStanding.T)
      simpa [BoundDatum.derivBound] using
        (by norm_num : (6 : ℝ) ≤ (2 : ℝ) + (2 : ℝ) + 2).trans h0
  refine ⟨siegelSec5.one_le_v, siegelSec5.q_le_n_sub_one, ?_, hBstar, ?_, ?_⟩
  · simp [Sec5Standing.Bk, BoundDatum.derivBound]
    norm_num
  · rw [Sec5Standing.mT, BoundDatum.mScale_eq_one_div, hBstar]
  · simp [contactConst]
    norm_num

private theorem vec01_eq_unitMidx : (![0, 1] : Fin 2 → ℕ) = unitMidx (1 : Fin 2) := by
  funext j
  revert j
  exact Fin.forall_fin_two.mpr (by simp [unitMidx])

/-- Raw origin jet coefficient `c_{(0,1),(0,1)} = ∂_{z_2} ∂_{z̄_2} r_1(0) = 1` on `siegelR`. -/
theorem jetCoeff_siegelR_01_01 :
    jetCoeff W7a1.siegelR ![0, 1] ![0, 1] = 1 := by
  rw [jetCoeff, vec01_eq_unitMidx, wirt_single_bar_eq, wirt_unitMidx_left,
    W7a1.dz_dzbar_siegelR]
  simp

private theorem wirt_two_re_z0_at_zero {α β : Fin 2 → ℕ}
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) :
    wirt α β (cplx W7a1.siegelR) 0 = wirt α β (W7a1.cm1 1 1 1) 0 := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hcplx : cplx W7a1.siegelR = fun z : Cn 2 => (z 0 + conj (z 0)) + W7a1.cm1 1 1 1 z :=
    funext W7a1.cplx_siegelR
  have hdz1 : dzDir (Cn.e (1 : Fin 2)) (cplx W7a1.siegelR) =
      dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 1 1 1) := by
    funext z
    have h1 : dz 1 (cplx W7a1.siegelR) z = conj (z 1) := by simp [W7a1.dz_siegelR]
    have h2 : dz 1 (W7a1.cm1 1 1 1) z = conj (z 1) := by
      rw [W7a1.dz_cm1_one]; simp [W7a1.cm1]
    exact h1.trans h2.symm
  have hdzb1 : dzbarDir (Cn.e (1 : Fin 2)) (cplx W7a1.siegelR) =
      dzbarDir (Cn.e (1 : Fin 2)) (W7a1.cm1 1 1 1) := by
    funext z
    have h1 : dzbar 1 (cplx W7a1.siegelR) z = z 1 := by simp [W7a1.dzbar_siegelR]
    have h2 : dzbar 1 (W7a1.cm1 1 1 1) z = z 1 := by
      rw [W7a1.dzbar_cm1_one]; simp [W7a1.cm1]
    exact h1.trans h2.symm
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
    hα0, hβ0, Function.iterate_zero, id_eq]
  cases β 1 with
  | succ m =>
    rw [Function.iterate_succ_apply,
      Function.iterate_succ_apply (f := dzbarDir (Cn.e (1 : Fin 2))) m (W7a1.cm1 1 1 1),
      hdzb1]
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases α 1 with
    | succ m =>
      rw [Function.iterate_succ_apply,
        Function.iterate_succ_apply (f := dzDir (Cn.e (1 : Fin 2))) m (W7a1.cm1 1 1 1),
        hdz1]
    | zero =>
      rw [hcplx]
      simp [W7a1.cm1]

private theorem jetCoeff_siegelR_eq_zero_of_ne {α β : Fin 2 → ℕ}
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (hne : ¬ (α = ![0, 1] ∧ β = ![0, 1])) :
    jetCoeff W7a1.siegelR α β = 0 := by
  rw [jetCoeff, wirt_two_re_z0_at_zero hα0 hβ0]
  apply (W7a1.wirt_cm1_props α β 1 1 1).2
  by_cases ha1 : α 1 = 1
  · by_cases hb1 : β 1 = 1
    · exfalso
      apply hne
      refine ⟨?_, ?_⟩
      · ext j; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hα0, ha1]
      · ext j; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hβ0, hb1]
    · exact Or.inr (Or.inr (Or.inr hb1))
  · exact Or.inr (Or.inr (Or.inl ha1))

/-! ## 2. `Eset` concrete checks (integer and fractional weights) -/

theorem eset_concrete_checks :
    (2 : ℝ) ∈ Eset [1] ∧
    (3 / 2 : ℝ) ∉ Eset [1] ∧
    (4 / 3 : ℝ) ∈ Eset [1, 4] ∧
    ([1, 4] ++ [(4 / 3 : ℝ)] ∉ GammaPrime 3 1 5) ∧
    ([1, 4] ++ [(4 : ℝ)] ∈ GammaPrime 3 1 5) := by
  have h14_mem : ([1, 4] : _root_.List ℝ) ∈ GammaPrime 3 1 5 := by
    simpa using W7a1.pair_one_nat_mem_GammaPrime (n := 3) (q := 1) (T := 5) (m := 4)
      (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using natCast_mem_Eset [1] (by decide : 1 ≤ 2)
  · rw [Eset_singleton_one]
    rintro ⟨k, _, heq⟩
    have h2k : 3 = 2 * k := by
      have hmul : (3 : ℝ) = (2 * k : ℝ) := by linarith
      exact_mod_cast hmul
    omega
  · have hIco : Finset.Ico 1 ([1, 4] : _root_.List ℝ).length = {1} := by decide
    refine ⟨fun _ => 1, 1, by norm_num, le_rfl, ?_⟩
    rw [hIco, Finset.sum_singleton]
    simp
    norm_num
  · rw [append_mem_GammaPrime_iff h14_mem (by decide)]
    rintro ⟨_, hge, _⟩
    have htilde : tildeLam [1, 4] = 4 := by
      simp [tildeLam]
      norm_num
    linarith
  · rw [append_mem_GammaPrime_iff h14_mem (by decide)]
    have htilde : tildeLam [1, 4] = 4 := by
      simp [tildeLam]
      norm_num
    refine ⟨?_, by rw [htilde], by norm_num⟩
    simpa [htilde] using tildeLam_mem_Eset_of_mem_GammaPrime h14_mem

/-! ## 3. Exact `PsetT`, `envelopeT`, and `envelopePrinted` evaluation on `siegelR` -/

theorem PsetT_siegel_eq_singleton {T : ℕ} (hT : 2 ≤ T) :
    PsetT 2 T [1] W7a1.siegelR = {((![0, 1] : Fin 2 → ℕ), (![0, 1] : Fin 2 → ℕ))} := by
  ext ⟨α, β⟩
  simp only [mem_PsetT_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ha_lt, _, hc_ne⟩
    have hhead : headWt [1] (α + β) = ((α 0 + β 0 : ℕ) : ℝ) := by
      simp [headWt]
    rw [hhead] at ha_lt
    have h0_sum : α 0 + β 0 < 1 := by exact_mod_cast ha_lt
    have hα0 : α 0 = 0 := by omega
    have hβ0 : β 0 = 0 := by omega
    by_contra hne
    exact hc_ne (jetCoeff_siegelR_eq_zero_of_ne hα0 hβ0 hne)
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have habs : midxAbs (![0, 1] : Fin 2 → ℕ) = 1 := by simp [midxAbs, Fin.sum_univ_two]
      omega
    · simp [headWt]
    · simp [tailAbs, Fin.sum_univ_two]
    · rw [jetCoeff_siegelR_01_01]
      exact one_ne_zero

@[simp] private theorem rpow_one_base (y : ℝ) : Real.rpow 1 y = 1 :=
  Real.one_rpow y

theorem pairWeight_siegel_01_01 :
    pairWeight [1] (![0, 1] : Fin 2 → ℕ) (![0, 1] : Fin 2 → ℕ) = 2 := by
  unfold pairWeight
  norm_num [headWt, tailAbs, Fin.sum_univ_two]

theorem thetaPair_siegel_01_01 {ε : ℝ} :
    thetaPair [1] W7a1.siegelR ε ![0, 1] ![0, 1] = Real.rpow ε (1 / 2) := by
  unfold thetaPair
  rw [jetCoeff_siegelR_01_01, norm_one, rpow_one_base, mul_one]
  congr 1
  norm_num [headWt, tailAbs, Fin.sum_univ_two]

theorem LambdaSetT_siegel {T : ℕ} (hT : 2 ≤ T) :
    LambdaSetT 2 T [1] W7a1.siegelR = {2} := by
  unfold LambdaSetT
  rw [PsetT_siegel_eq_singleton hT, Set.image_singleton, pairWeight_siegel_01_01]

private theorem biInf_singleton_eq {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    (⨅ x ∈ ({a} : Set α), f x) = f a :=
  le_antisymm (iInf₂_le a (Set.mem_singleton a))
    (le_iInf₂ fun _ hx => by rw [Set.mem_singleton_iff.mp hx])

theorem ampT_and_tauT_siegel {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ampT T [1] W7a1.siegelR 2 = 1 ∧
    ampT T [1] W7a1.siegelR 3 = ⊤ ∧
    tauT T [1] W7a1.siegelR 2 ε = ENNReal.ofReal (Real.rpow ε (1 / 2)) ∧
    tauT T [1] W7a1.siegelR 3 ε = ⊤ := by
  have hF2 : FsetT 2 T [1] W7a1.siegelR 2 = {((![0, 1] : Fin 2 → ℕ), (![0, 1] : Fin 2 → ℕ))} := by
    ext p
    rw [mem_FsetT_iff, PsetT_siegel_eq_singleton hT, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun hp => ⟨hp, by rw [hp, pairWeight_siegel_01_01]⟩⟩
  have hF3 : FsetT 2 T [1] W7a1.siegelR 3 = ∅ := by
    ext p
    rw [mem_FsetT_iff, PsetT_siegel_eq_singleton hT, Set.mem_singleton_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    rw [pairWeight_siegel_01_01]
    norm_num
  have hamp2 : ampT T [1] W7a1.siegelR 2 = 1 := by
    unfold ampT
    rw [hF2, biInf_singleton_eq, jetCoeff_siegelR_01_01, norm_one, rpow_one_base]
    simp
  have hamp3 : ampT T [1] W7a1.siegelR 3 = ⊤ :=
    (ampT_eq_top_iff T [1] W7a1.siegelR 3).mpr hF3
  refine ⟨hamp2, hamp3, ?_, ?_⟩
  · unfold tauT
    rw [hamp2, one_mul]
  · unfold tauT
    have hpos : 0 < ENNReal.ofReal (Real.rpow ε (1 / 3)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)
    rw [hamp3, ENNReal.top_mul hpos.ne']

theorem envelopeT_and_printed_siegel {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    envelopeT T [1] W7a1.siegelR ε = ENNReal.ofReal (Real.rpow ε (1 / 2)) ∧
    envelopeTReal T [1] W7a1.siegelR ε = Real.rpow ε (1 / 2) ∧
    envelopePrinted [1] W7a1.siegelR ε = ENNReal.ofReal (Real.rpow ε (1 / 2)) := by
  have henvT : envelopeT T [1] W7a1.siegelR ε = ENNReal.ofReal (Real.rpow ε (1 / 2)) := by
    unfold envelopeT
    rw [PsetT_siegel_eq_singleton hT, biInf_singleton_eq, thetaPair_siegel_01_01]
  have henvReal : envelopeTReal T [1] W7a1.siegelR ε = Real.rpow ε (1 / 2) := by
    unfold envelopeTReal
    rw [henvT]
    exact ENNReal.toReal_ofReal (show 0 ≤ Real.rpow ε (1 / 2) from Real.rpow_nonneg hε.le (1 / 2))
  refine ⟨henvT, henvReal, ?_⟩
  apply le_antisymm
  · have h2E : (2 : ℝ) ∈ Eset [1] := by simpa using natCast_mem_Eset [1] (by decide : 1 ≤ 2)
    have htau2 : tauPrinted [1] W7a1.siegelR 2 ε = ENNReal.ofReal (Real.rpow ε (1 / 2)) := by
      rw [← tauT_eq_tauPrinted_of_le_T (singleton_one_mem_GammaPrime 2 1 T) W7a1.siegelR
        (by norm_num) (by exact_mod_cast hT) hε]
      exact (ampT_and_tauT_siegel hT hε).2.2.1
    rw [← htau2]
    exact envelopePrinted_le_tauPrinted W7a1.siegelR h2E ε
  · refine le_iInf₂ fun lam hlam => ?_
    refine le_iInf₂ fun p hp => ?_
    rcases p with ⟨α, β⟩
    obtain ⟨⟨hb_pos, hwt⟩, hc_ne⟩ := hp
    have hlam_pos : 0 < lam := pos_of_mem_Eset hlam
    have hhead : headWt [1] (α + β) = ((α 0 + β 0 : ℕ) : ℝ) := by
      simp [headWt]
    have h0_zero : α 0 = 0 ∧ β 0 = 0 := by
      by_contra hnot
      have hge1 : 1 ≤ α 0 + β 0 := by omega
      have hge1r : (1 : ℝ) ≤ headWt [1] (α + β) := by rw [hhead]; exact_mod_cast hge1
      have hpos_div : 0 < (tailAbs ([1] : _root_.List ℝ).length (α + β) : ℝ) / lam :=
        div_pos (by exact_mod_cast hb_pos) hlam_pos
      linarith
    have hpair : α = ![0, 1] ∧ β = ![0, 1] := by
      by_contra hne
      exact hc_ne (jetCoeff_siegelR_eq_zero_of_ne h0_zero.1 h0_zero.2 hne)
    rcases hpair with ⟨rfl, rfl⟩
    have hlam2 : lam = 2 := by
      simp [headWt, tailAbs, Fin.sum_univ_two] at hwt
      exact (div_eq_one_iff_eq hlam_pos.ne').mp hwt |>.symm
    subst hlam2
    dsimp only
    have hpt : printedTerm [1] W7a1.siegelR 2 ε ![0, 1] ![0, 1] = Real.rpow ε (1 / 2) := by
      calc printedTerm [1] W7a1.siegelR 2 ε ![0, 1] ![0, 1]
          = printedTerm [1] W7a1.siegelR (pairWeight [1] ![0, 1] ![0, 1]) ε ![0, 1] ![0, 1] := by
              rw [pairWeight_siegel_01_01]
        _ = thetaPair [1] W7a1.siegelR ε ![0, 1] ![0, 1] :=
              (thetaPair_eq_printedTerm [1] W7a1.siegelR ε ![0, 1] ![0, 1]).symm
        _ = Real.rpow ε (1 / 2) := thetaPair_siegel_01_01
    rw [hpt]

/-! ## 4. `deltaFiveOne` positivity and `(T1)`–`(T4)` verification -/

theorem deltaFiveOne_siegel_sanity :
    0 < siegelSec5.deltaFiveOne ∧
    siegelSec5.deltaFiveOne ≤ 1 / 2 ∧
    (let δ₀ := siegelSec5.deltaFiveOne / 2
     (2 * (1 : ℝ)) ^ W7a1.siegelStanding.T * siegelSec5.BstarT *
       Real.rpow δ₀ (1 / (W7a1.siegelStanding.T : ℝ)) ≤ 1 / 4 ∧
     Real.rpow δ₀ (1 / ((W7a1.siegelStanding.T ^ 3 : ℕ) : ℝ)) <
       siegelSec5.mT / siegelSec5.Cct ∧
     δ₀ < (siegelSec5.Cct ^ W7a1.siegelStanding.T)⁻¹ / 1 ∧
     siegelSec5.Cct * Real.rpow δ₀ (1 / ((W7a1.siegelStanding.T : ℝ) ^ 2)) ≤ 1) := by
  have hpos : 0 < siegelSec5.deltaFiveOne := siegelSec5.deltaFiveOne_pos
  have hhalf : siegelSec5.deltaFiveOne ≤ 1 / 2 :=
    deltaFiveOne_le_half 2 1 W7a1.siegelStanding.one_le_T _ _
  refine ⟨hpos, hhalf, ?_⟩
  dsimp only
  have hnn : 0 ≤ siegelSec5.deltaFiveOne / 2 := by linarith
  have hle : siegelSec5.deltaFiveOne / 2 ≤ siegelSec5.deltaFiveOne := by linarith
  have hB : 0 < siegelSec5.BstarT :=
    (BoundDatum.constUnit 2 (by norm_num)).derivBoundMax_pos 2 W7a1.siegelStanding.T
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using deltaFiveOne_T1 (n := 2) (q := 1) le_rfl W7a1.siegelStanding.one_le_T hB hnn hle
  · exact deltaFiveOne_T2 (n := 2) (q := 1) W7a1.siegelStanding.one_le_T hB hnn hle
  · exact deltaFiveOne_T3 (n := 2) (q := 1) W7a1.siegelStanding.one_le_T zero_lt_one hle
  · exact deltaFiveOne_T4 (n := 2) (q := 1) W7a1.siegelStanding.one_le_T hnn hle

/-! ## 5. `candidates` list, strict scale monotonicity, and crossing index on `siegelR` -/

theorem candidates_five_singleton_one :
    candidates 5 [1] = [2, 3, 4, 5] ∧ candidateCount 5 [1] = 4 := by
  have heq : candidates 5 [1] = [2, 3, 4, 5] := by
    apply candidates_eq_of_pairwise_lt
      (candidateSet_finite_of_mem_GammaPrime (singleton_one_mem_GammaPrime 2 1 5) 5)
    · simp only [_root_.List.pairwise_cons, _root_.List.mem_cons, _root_.List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, _root_.List.Pairwise.nil, and_true]
      norm_num
    · intro x
      rw [mem_candidateSet_iff, Eset_singleton_one, tildeLam_singleton_one]
      constructor
      · intro hx
        simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨⟨2, by decide, by norm_num⟩, by norm_num, by norm_num⟩
        · exact ⟨⟨3, by decide, by norm_num⟩, by norm_num, by norm_num⟩
        · exact ⟨⟨4, by decide, by norm_num⟩, by norm_num, by norm_num⟩
        · exact ⟨⟨5, by decide, by norm_num⟩, by norm_num, by norm_num⟩
      · rintro ⟨⟨k, _, rfl⟩, hk2, hk5⟩
        have h2 : 2 ≤ k := by exact_mod_cast hk2
        have h5 : k ≤ 5 := by exact_mod_cast hk5
        have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> simp
  exact ⟨heq, by simp [candidateCount, heq]⟩

/-- Every candidate minimizer set `S_i` for `siegelR` at `T = 5, Λ = [1]` is `{0}` (`λ^1 = 2`),
realizing the crossing index `i₀ = 0` (`0 ∈ S_0` and `0 ∈ S_1`). -/
theorem candidateMinSet_siegel_eq_zero (i : Fin (candidateCount 5 [1])) :
    candidateMinSet 1 5 (1 / 2) [1] W7a1.siegelR i =
      {⟨0, by rw [candidates_five_singleton_one.2]; decide⟩} := by
  have hcnt : candidateCount 5 [1] = 4 := candidates_five_singleton_one.2
  have hs_pos : 0 < candidateScale 2 1 5 (1 / 2) [1] i :=
    candidateScale_pos (by norm_num) [1] i
  ext j
  rw [mem_candidateMinSet_iff, Finset.mem_singleton]
  rw [(envelopeT_and_printed_siegel (by decide : 2 ≤ 5) hs_pos).1]
  constructor
  · intro heq
    by_contra hne0
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hne0 (Fin.ext h0)
    have hlam_gt2 : 2 < candidateLam 5 [1] j := by
      have h0 : candidateLam 5 [1] ⟨0, by rw [hcnt]; decide⟩ = 2 := by
        simpa using candidateLam_zero_eq_tildeLam (n := 2) (q := 1) (by decide)
          (singleton_one_mem_GammaPrime 2 1 5)
      rw [← h0]
      exact candidateLam_strictMono 5 [1] hj_pos
    have hF_emp : FsetT 2 5 [1] W7a1.siegelR (candidateLam 5 [1] j) = ∅ := by
      ext p
      rw [mem_FsetT_iff, PsetT_siegel_eq_singleton (T := 5) (by decide), Set.mem_singleton_iff]
      simp only [Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      rw [pairWeight_siegel_01_01]
      linarith
    have hamp_top : ampT 5 [1] W7a1.siegelR (candidateLam 5 [1] j) = ⊤ :=
      (ampT_eq_top_iff 5 [1] W7a1.siegelR _).mpr hF_emp
    have htau_top : tauT 5 [1] W7a1.siegelR (candidateLam 5 [1] j)
        (candidateScale 2 1 5 (1 / 2) [1] i) = ⊤ := by
      unfold tauT
      have hrp : 0 < ENNReal.ofReal
          (Real.rpow (candidateScale 2 1 5 (1 / 2) [1] i) (1 / candidateLam 5 [1] j)) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs_pos _)
      rw [hamp_top, ENNReal.top_mul hrp.ne']
    rw [htau_top] at heq
    exact ENNReal.ofReal_ne_top heq
  · rintro rfl
    have h0 : candidateLam 5 [1] ⟨0, by rw [hcnt]; decide⟩ = 2 := by
      simpa using candidateLam_zero_eq_tildeLam (n := 2) (q := 1) (T := 5) (by decide)
        (singleton_one_mem_GammaPrime 2 1 5)
    rw [h0, (ampT_and_tauT_siegel (T := 5) (by decide) hs_pos).2.2.1]

end Catlin.Sanity.W7a2
