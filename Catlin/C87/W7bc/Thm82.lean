import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.Thm81
import Catlin.C87.W7ba.DeltaMonotone

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:thm:8.2] Theorem 8.2: in the setting of Theorem 8.1, if `|r_i(ψ_d⁻¹(z'))| ≥ δ(Λ_d⁺(z₀'))⁴` for some active auxiliary index `p_d + 2 ≤ i ≤ d` of the top system `ℬ_d(z₀')`, then the generation-`(g + 1)` tower `𝓣(z')` at `z'` strictly lowers the multitype `Λ_d(z') < Λ_d(z₀')`. -/
theorem thm82 {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (_ : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω) :
    ‖z' - z₀'‖ <
      Real.rpow ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2) →
    (∃ i : Fin n, T₀.topRank + 1 ≤ i.val ∧ i.val < S.d ∧
      ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) ^ 4 ≤
        |T₀.topSys.rSys i (T₀.topSys.ψInv z')|) →
    (∃ (Λ_d' : _root_.List ℝ) (_ : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
      Λ_d' < Λ_d) ∧
    (∀ {Λ_d' : _root_.List ℝ} (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
      Λ_d' ≤ Λ_d →
      (Λ_d' = Λ_d →
        T'.topRank = T₀.topRank ∧
        ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
          T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')) →
      Λ_d' < Λ_d) := by
  intro hdist haux
  have hg : g < S.NGammaVal := ‹_›
  let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
  let S'_pt := ord.standingAt hδ₀ z' hz'V hz'f
  have h_strict :
      ∀ {Λ_d' : _root_.List ℝ} (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
        Λ_d' ≤ Λ_d →
        (Λ_d' = Λ_d →
          T'.topRank = T₀.topRank ∧
          ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
            T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')) →
        Λ_d' < Λ_d := by
    intro Λ_d' T' hle heq_case
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · obtain ⟨i, hi1, hid, hlarge⟩ := haux
      -- Step 1 (Theorem 8.1; (TW1)): under `Λ_d' = Λ_d`, top system has rank `T₀.topRank`,
      -- multitype `Λ_d`, and package `≤ K*(g + 1)` as an `ApproxBoundarySystem`.
      have step1 :
          T'.topApproxBoundarySystem.Λ = Λ_d ∧
          T'.topRank = T₀.topRank ∧
          T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z') := by
        obtain ⟨hrank_eq, hrSys_eq⟩ := heq_case heq
        exact ⟨T'.topSys_Λ.trans heq, hrank_eq, hrSys_eq i hi1 hid⟩
      -- Step 2 (Prop 6.3 at `α = β = 0`): `|r̃_i(0)| ≤ C_{6.3} δ(Λ_d)^{1 / (2 λ_i)}`.
      have step2 :
          |T'.topApproxBoundarySystem.rSys i 0| ≤
            ord.thr.C_63 * Real.rpow (S_pt.delta Λ_d) (listRecip n Λ_d i / 2) := by
        have hg1_le : g + 1 ≤ S.NGammaVal := Nat.succ_le_of_lt hg
        have hi1' : T'.topRank + 1 ≤ i.val := by rw [step1.2.1]; exact hi1
        have hid' : i.val < n - S.q + 1 := hid
        have hc63 := ord.h7.c63_sound hg1_le hδ₀.1 (ord.lt_one_of_mem hδ₀)
          (ord.V_subset_U₀ hz'V) hz'f (ord.δ₀_le_deltaSix_KStar hδ₀ hg1_le)
          T'.topApproxBoundarySystem i hi1' hid'
        have hdel_eq : S'_pt.delta Λ_d = S_pt.delta Λ_d := rfl
        rwa [step1.1, hdel_eq] at hc63
      -- Step 3 (Renormalization without function rescaling): `r̃_i(0) = r_i(z''_d)`, so
      -- `|r_i(z''_d)| ≤ C_{6.3} δ(Λ_d)^{1 / (2 λ_i)}`.
      have step3 :
          |T₀.topSys.rSys i (T₀.topSys.ψInv z')| ≤
            ord.thr.C_63 * Real.rpow (S_pt.delta Λ_d) (listRecip n Λ_d i / 2) := by
        have hr : T'.topApproxBoundarySystem.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z') :=
          step1.2.2
        rwa [hr] at step2
      -- Step 4 (`deltaMonotone`): `δ(Λ_d) ≤ δ(Λ_d^+)^{T^{2n}}` and `λ_i ≤ T` with
      -- `T^{2n-1}/2 ≥ 27/2 > 5`, so `|r_i(z''_d)| ≤ C_{6.3} δ(Λ_d^+)^5`.
      have step4 :
          S_pt.delta Λ_d ≤ (S_pt.delta (seqPlus S.T Λ_d)) ^ (S.T ^ (2 * n)) ∧
          (27 : ℝ) / 2 ≤ ((S.T ^ (2 * n - 1) : ℕ) : ℝ) / 2 ∧
          |T₀.topSys.rSys i (T₀.topSys.ψInv z')| ≤
            ord.thr.C_63 * (S_pt.delta (seqPlus S.T Λ_d)) ^ 5 := by
        let δ_plus := S_pt.delta (seqPlus S.T Λ_d)
        have hΛ_mem_GT : Λ_d ∈ GammaT n S_pt.q S_pt.T := subset_GammaT n S.q S.T T₀.hΛ_d_mem
        have hΛp_mem_GT : seqPlus S.T Λ_d ∈ GammaT n S_pt.q S_pt.T := seqPlus_mem_GammaT T₀.hΛ_d_mem
        have hdel_pow_base : S_pt.delta Λ_d ≤ δ_plus ^ (S.T ^ (2 * n)) :=
          ((W7b.deltaMonotone S_pt).1 hΛ_mem_GT hΛp_mem_GT (lt_seqPlus S.T Λ_d)).1
        have h3_le_exp : 3 ≤ 2 * n - 1 := by have := S.two_le_n; omega
        have h27 : 27 ≤ S.T ^ (2 * n - 1) := by
          calc 27 = 3 ^ 3 := by decide
            _ ≤ S.T ^ 3 := Nat.pow_le_pow_left S.three_le_T 3
            _ ≤ S.T ^ (2 * n - 1) := Nat.pow_le_pow_right S.one_le_T h3_le_exp
        have hhalf27 : (27 : ℝ) / 2 ≤ ((S.T ^ (2 * n - 1) : ℕ) : ℝ) / 2 := by
          have h27r : (27 : ℝ) ≤ ((S.T ^ (2 * n - 1) : ℕ) : ℝ) := by exact_mod_cast h27
          linarith
        have h10T : 10 * S.T ≤ S.T ^ (2 * n) := by
          have h2n_eq : 2 * n = (2 * n - 1) + 1 := by have := S.two_le_n; omega
          calc 10 * S.T ≤ 27 * S.T := Nat.mul_le_mul_right S.T (by decide)
            _ ≤ S.T ^ (2 * n - 1) * S.T := Nat.mul_le_mul_right S.T h27
            _ = S.T ^ ((2 * n - 1) + 1) := (Nat.pow_succ _ _).symm
            _ = S.T ^ (2 * n) := by rw [← h2n_eq]
        have hi_len : i.val < Λ_d.length := by rw [T₀.hΛ_d_len]; exact hid
        have hi_pos : 1 ≤ i.val := by omega
        have hlam_pos : 0 < Λ_d[i.val]'hi_len := entry_pos_of_mem_GammaPrime T₀.hΛ_d_mem i.val hi_len
        have hlam_le_T : Λ_d[i.val]'hi_len ≤ (S.T : ℝ) :=
          ((mem_GammaT_bounds S.two_le_T hΛ_mem_GT).2.2.1 i.val hi_len hi_pos).2
        have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
        have hrecip_ge : 1 / (2 * (S.T : ℝ)) ≤ listRecip n Λ_d i / 2 := by
          rw [listRecip_of_lt Λ_d hi_len, show (1 : ℝ) / (2 * (S.T : ℝ)) = (S.T : ℝ)⁻¹ / 2 by ring]
          exact div_le_div_of_nonneg_right (inv_anti₀ hlam_pos hlam_le_T) (by norm_num)
        have hdel_pos : 0 < S_pt.delta Λ_d := S_pt.delta_pos Λ_d
        have hdel_lt1 : S_pt.delta Λ_d < 1 := S_pt.delta_lt_one Λ_d
        have hδp_pos : 0 < δ_plus := S_pt.delta_pos _
        have hδp_lt1 : δ_plus < 1 := S_pt.delta_lt_one _
        have hrp1 : Real.rpow (S_pt.delta Λ_d) (listRecip n Λ_d i / 2) ≤
            Real.rpow (S_pt.delta Λ_d) (1 / (2 * (S.T : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_ge hdel_pos hdel_lt1.le hrecip_ge
        have hdel_pow10T : S_pt.delta Λ_d ≤ δ_plus ^ (10 * S.T) :=
          hdel_pow_base.trans (pow_le_pow_of_le_one hδp_pos.le hδp_lt1.le h10T)
        have hrp2 : Real.rpow (S_pt.delta Λ_d) (1 / (2 * (S.T : ℝ))) ≤ δ_plus ^ 5 := by
          have hroot : Real.rpow (δ_plus ^ (10 * S.T)) (1 / (2 * (S.T : ℝ))) = δ_plus ^ 5 := by
            change (δ_plus ^ (10 * S.T)) ^ (1 / (2 * (S.T : ℝ))) = δ_plus ^ 5
            rw [← Real.rpow_natCast δ_plus (10 * S.T), ← Real.rpow_mul hδp_pos.le]
            have hexp : ((10 * S.T : ℕ) : ℝ) * (1 / (2 * (S.T : ℝ))) = (5 : ℕ) := by
              push_cast
              field_simp [hT_pos.ne']
              ring
            rw [hexp, Real.rpow_natCast]
          exact (Real.rpow_le_rpow hdel_pos.le hdel_pow10T (by positivity)).trans_eq hroot
        refine ⟨hdel_pow_base, hhalf27,
          step3.trans (mul_le_mul_of_nonneg_left (hrp1.trans hrp2) ord.thr.hC_63_pos.le)⟩
      -- Step 5 (Threshold `C_{6.3} δ₀ ≤ 1/2`): `C_{6.3} δ(Λ_d^+)^5 < δ(Λ_d^+)^4`, contradiction.
      have step5 :
          ord.thr.C_63 * (S_pt.delta (seqPlus S.T Λ_d)) ^ 5 <
            (S_pt.delta (seqPlus S.T Λ_d)) ^ 4 := by
        let δ_plus := S_pt.delta (seqPlus S.T Λ_d)
        have hδp_pos : 0 < δ_plus := S_pt.delta_pos _
        have hδp_le_δ₀ : δ_plus ≤ δ₀ :=
          deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
        have h5_le : δ_plus ^ 5 ≤ δ₀ * δ_plus ^ 4 := by
          calc δ_plus ^ 5 = δ_plus * δ_plus ^ 4 := by ring
            _ ≤ δ₀ * δ_plus ^ 4 := mul_le_mul_of_nonneg_right hδp_le_δ₀ (pow_nonneg hδp_pos.le 4)
        have hhalf : ord.thr.C_63 * δ_plus ^ 5 ≤ (1 / 2 : ℝ) * δ_plus ^ 4 := by
          calc ord.thr.C_63 * δ_plus ^ 5
              ≤ ord.thr.C_63 * (δ₀ * δ_plus ^ 4) :=
                mul_le_mul_of_nonneg_left h5_le ord.thr.hC_63_pos.le
            _ = (ord.thr.C_63 * δ₀) * δ_plus ^ 4 := by ring
            _ ≤ (1 / 2 : ℝ) * δ_plus ^ 4 :=
                mul_le_mul_of_nonneg_right (ord.c63_mul_le_half hδ₀) (pow_nonneg hδp_pos.le 4)
        have hδp4_pos : 0 < δ_plus ^ 4 := pow_pos hδp_pos 4
        linarith
      exfalso
      linarith [step4.2.2, step5, hlarge]
  refine ⟨?_, h_strict⟩
  -- Existence of a dropping generation-`(g + 1)` tower via Theorem 8.1 + `h_strict`.
  have hex :
      ∃ (Λ_d' : _root_.List ℝ) (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
        Λ_d' < Λ_d := by
    obtain ⟨Λ_d', T', hle, heq⟩ := thm81 ord hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f hdist
    exact ⟨Λ_d', T', h_strict T' hle (fun h => (heq h).2)⟩
  exact hex

end Catlin.C87
