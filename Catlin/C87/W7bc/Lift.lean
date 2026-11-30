import Catlin.C87.W7bc.Tower
import Catlin.Cited.Cramer

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem delta_seqPlus_top_le_level {n : ℕ} {S : StandingData n} {g : ℕ} {P : ConstPackage}
    {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
    (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) (μ : Fin (n - S.q + 1)) :
    S.delta (seqPlus S.T Λ_d) ≤ S.delta (seqPlus S.T (T₀.sys μ).Λ) := by
  by_cases htop : μ.val = n - S.q
  · have htake : (T₀.sys μ).Λ = Λ_d := by
      rw [T₀.tw1_multitype μ]
      exact _root_.List.take_of_length_le (by rw [T₀.hΛ_d_len, htop])
    rw [htake]
  · have hlt_idx : μ.val < n - S.q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp μ.isLt) htop
    let idx : Fin (n - S.q) := ⟨μ.val, hlt_idx⟩
    have hidx : idx.castSucc = μ := Fin.ext rfl
    have hle_lex : T₀.Λ_next idx ≤ seqPlus S.T (T₀.sys μ).Λ := by
      have h := T₀.Λ_next_le_seqPlus idx
      rwa [hidx] at h
    have hlt_lex : seqPlus S.T Λ_d < seqPlus S.T (T₀.sys μ).Λ :=
      lt_of_lt_of_le (T₀.seqPlus_Λ_d_lt_Λ_next idx) hle_lex
    exact (deltaScale_lt_of_lt S.two_le_T S.one_le_n S.δ₀_pos S.δ₀_lt_one
      (seqPlus_mem_GammaT (T₀.sys μ).cl_i_mem) hlt_lex).le

/-- [c87:aux:W7b-lift] Preimage shift bounds `|ψ_μ⁻¹(z')|_∞ ≤ C δ(Λ_μ⁺)^{-1/4} δ(Λ_d⁺)^{1/2} ≤ C δ(Λ_d⁺)^{1/4}` and transition compatibility `ψ_μ⁻¹(z') = H_μ(ψ_{μ+1}⁻¹(z'))` for nearby points `|z' - z₀'| < δ(Λ_d⁺)^{1/2}` along a boundary-system tower. -/
theorem lift (n : ℕ) (P : ConstPackage) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : StandingData n} {g : ℕ} {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
        (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) {z' : Cn n},
        ‖z' - S.z₀'‖ < Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 2) →
        (C * Real.rpow S.δ₀ (1 / 4) ≤ 1 →
          ∀ μ : Fin (n - S.q + 1),
            supNorm ((T₀.sys μ).ψInv z') ≤
              C * Real.rpow (S.delta (seqPlus S.T (T₀.sys μ).Λ)) (-(1 / 4 : ℝ)) *
                Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 2) ∧
            C * Real.rpow (S.delta (seqPlus S.T (T₀.sys μ).Λ)) (-(1 / 4 : ℝ)) *
                Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 2) ≤
              C * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4)) ∧
        (∀ μ : Fin (n - S.q),
          (T₀.sys μ.castSucc).ψInv z' = T₀.H μ ((T₀.sys μ.succ).ψInv z')) := by
  let C : ℝ := (((n.factorial : ℝ) * P.B.C_iii ^ (n - 1)) / P.B.c_iii) * P.B.C_ord
  have hC_pos : 0 < C := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hCiii : 0 < P.B.C_iii := P.B.C_iii_pos
    have hciii : 0 < P.B.c_iii := P.B.c_iii_pos
    have hCord : 0 < P.B.C_ord := P.B.C_ord_pos
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro S g Ctow C_E_star κ_star Λ_d T₀ z' hz'
  refine ⟨?_, ?_⟩
  · intro hCδ μ
    let R_g : ℝ := towerRg (NGamma n S.q S.T) g
    let sys := T₀.sys μ
    let dμ : ℝ := S.delta (seqPlus S.T sys.Λ)
    let dd : ℝ := S.delta (seqPlus S.T Λ_d)
    have hdμ_pos : 0 < dμ := S.delta_pos _
    have hdd_pos : 0 < dd := S.delta_pos _
    have hdelta_le : dd ≤ dμ := delta_seqPlus_top_le_level T₀ μ
    have step1 :
        ∀ w ∈ polydiscR n R_g,
          ‖fderiv ℂ sys.ψInv (sys.ψ w)‖ ≤ C * (sys.M ⟨0, S.n_pos⟩)⁻¹ := by
      intro w hw
      let D := Catlin.holJacMatrix sys.ψ w
      have hJacInv : Catlin.holJacMatrix sys.ψInv (sys.ψ w) = D⁻¹ :=
        Catlin.holJacMatrix_inv_of_holomorphic_inv isOpen_univ isOpen_univ
          sys.cl_ii_hol_ψ.differentiableOn sys.cl_ii_hol_ψInv.differentiableOn
          (Set.mapsTo_univ _ _) (fun u _ => sys.cl_ii_leftInv u)
          (fun z _ => sys.cl_ii_rightInv z) (Set.mem_univ w)
      have hL_inv : ∀ (v : Cn n) (j : Fin n),
          fderiv ℂ sys.ψInv (sys.ψ w) v j = ∑ i : Fin n, D⁻¹ j i * v i := by
        intro v j
        rw [Catlin.fderiv_complex_apply_eq_mulVec_holJacMatrix (sys.cl_ii_hol_ψInv (sys.ψ w)),
          hJacInv]
        simp [Matrix.mulVec, dotProduct]
      have hM_pos : ∀ j : Fin n, 0 < sys.M j := sys.toApproxBoundarySystem.M_pos
      have hM0_pos : 0 < sys.M ⟨0, S.n_pos⟩ := hM_pos ⟨0, S.n_pos⟩
      have hBM_nonneg : 0 ≤ P.B.C_ord * (sys.M ⟨0, S.n_pos⟩)⁻¹ :=
        mul_nonneg P.B.C_ord_pos.le (inv_nonneg.mpr hM0_pos.le)
      have hBM : ∀ j : Fin n, (sys.M j)⁻¹ ≤ P.B.C_ord * (sys.M ⟨0, S.n_pos⟩)⁻¹ := by
        intro j
        have h0j : (⟨0, S.n_pos⟩ : Fin n) ≤ j := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
        have hord := sys.cl_iii_c ⟨0, S.n_pos⟩ j h0j
        rw [← one_div, le_mul_inv_iff₀ hM0_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ (hM_pos j)]
        exact hord
      have hOp := (Catlin.Cited.cramer_opNorm_clm_inv_colScale_le D (fderiv ℂ sys.ψInv (sys.ψ w))
        hL_inv hM_pos P.B.C_iii_pos.le (fun i j => sys.cl_iii_d i j w hw)
        P.B.c_iii_pos (sys.cl_iii_e w hw).1 hBM_nonneg hBM).2
      refine hOp.trans_eq ?_
      dsimp [C]
      ring
    have step3 :
        C * Real.rpow dμ (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2) ≤
          C * Real.rpow dd (1 / 4) := by
      have hrpow_neg : Real.rpow dμ (-(1 / 4 : ℝ)) ≤ Real.rpow dd (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hdd_pos hdelta_le (by norm_num)
      have hC_nn : 0 ≤ C := hC_pos.le
      have hdd_half_nn : 0 ≤ Real.rpow dd (1 / 2) := Real.rpow_nonneg hdd_pos.le _
      have hrpow_mul :
          Real.rpow dd (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2) =
            Real.rpow dd (-(1 / 4 : ℝ) + 1 / 2) :=
        (Real.rpow_add hdd_pos _ _).symm
      have hexp : -(1 / 4 : ℝ) + 1 / 2 = 1 / 4 := by norm_num
      calc C * Real.rpow dμ (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2)
          ≤ C * Real.rpow dd (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2) := by
            gcongr
        _ = C * (Real.rpow dd (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2)) := by ring
        _ = C * Real.rpow dd (-(1 / 4 : ℝ) + 1 / 2) := by rw [hrpow_mul]
        _ = C * Real.rpow dd (1 / 4) := by rw [hexp]
    have step2 :
        supNorm (sys.ψInv z') ≤
          C * Real.rpow dμ (-(1 / 4 : ℝ)) * Real.rpow dd (1 / 2) := by
      have hM0_inv : (sys.M ⟨0, S.n_pos⟩)⁻¹ ≤ Real.rpow dμ (-(1 / 4 : ℝ)) := by
        have hpos4 : 0 < Real.rpow dμ (1 / 4) := Real.rpow_pos_of_pos hdμ_pos _
        have hinv := inv_anti₀ hpos4 sys.cl_iii_a.1
        have hneg : Real.rpow dμ (-(1 / 4 : ℝ)) = (Real.rpow dμ (1 / 4))⁻¹ :=
          Real.rpow_neg hdμ_pos.le (1 / 4)
        exact hinv.trans_eq hneg.symm
      let K_grad : ℝ := C * Real.rpow dμ (-(1 / 4 : ℝ))
      have hK_grad_pos : 0 < K_grad :=
        mul_pos hC_pos (Real.rpow_pos_of_pos hdμ_pos _)
      let r : ℝ := K_grad * ‖z' - S.z₀'‖
      have hr_nonneg : 0 ≤ r := mul_nonneg hK_grad_pos.le (norm_nonneg _)
      have hdd_le_δ₀ : dd ≤ S.δ₀ := S.delta_le_δ₀ _
      have hr_lt_one : r < 1 := by
        have h1 : r < K_grad * Real.rpow dd (1 / 2) :=
          mul_lt_mul_of_pos_left hz' hK_grad_pos
        have h2 : K_grad * Real.rpow dd (1 / 2) ≤ C * Real.rpow dd (1 / 4) := step3
        have h3 : C * Real.rpow dd (1 / 4) ≤ C * Real.rpow S.δ₀ (1 / 4) := by
          have hrp : Real.rpow dd (1 / 4) ≤ Real.rpow S.δ₀ (1 / 4) :=
            Real.rpow_le_rpow hdd_pos.le hdd_le_δ₀ (by norm_num)
          exact mul_le_mul_of_nonneg_left hrp hC_pos.le
        exact lt_of_lt_of_le h1 (h2.trans (h3.trans hCδ))
      have h1_lt_Rg : 1 < R_g := one_lt_towerRg T₀.hg
      have hr_lt_Rg : r < R_g := lt_trans hr_lt_one h1_lt_Rg
      let γ : ℝ → Cn n := fun t => S.z₀' + t • (z' - S.z₀')
      let σ : ℝ → Cn n := fun t => sys.ψInv (γ t)
      have hγ_cont : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hσ_cont : Continuous σ := sys.cl_ii_hol_ψInv.continuous.comp hγ_cont
      have hσ0 : σ 0 = 0 := by
        change sys.ψInv (S.z₀' + (0 : ℝ) • (z' - S.z₀')) = 0
        rw [zero_smul, add_zero, ← sys.cl_ii_origin, sys.cl_ii_leftInv]
      have hσ1 : σ 1 = sys.ψInv z' := by
        change sys.ψInv (S.z₀' + (1 : ℝ) • (z' - S.z₀')) = sys.ψInv z'
        rw [one_smul, add_sub_cancel]
      have hmvt : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
          (∀ s ∈ Set.Icc (0 : ℝ) t₁, σ s ∈ polydiscR n R_g) →
          ∀ u ∈ Set.Icc (0 : ℝ) t₁, ‖σ u‖ ≤ r := by
        intro t₁ ht₁ hpoly u hu
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) u,
            HasDerivAt σ (fderiv ℂ sys.ψInv (γ s) (z' - S.z₀')) s := by
          intro s _
          have hγs : HasDerivAt γ (z' - S.z₀') s := by
            simpa [γ] using ((hasDerivAt_id s).smul_const (z' - S.z₀')).const_add S.z₀'
          have hψInvR : HasFDerivAt sys.ψInv ((fderiv ℂ sys.ψInv (γ s)).restrictScalars ℝ) (γ s) :=
            (sys.cl_ii_hol_ψInv (γ s)).hasFDerivAt.restrictScalars ℝ
          exact hψInvR.comp_hasDerivAt s hγs
        have hbound : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖fderiv ℂ sys.ψInv (γ s) (z' - S.z₀')‖ ≤ r := by
          intro s hs
          have hs_t1 : s ∈ Set.Icc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans hu.2⟩
          have hpoly_s : σ s ∈ polydiscR n R_g := hpoly s hs_t1
          have hψσ : sys.ψ (σ s) = γ s := sys.cl_ii_rightInv (γ s)
          have hgrad_le : ‖fderiv ℂ sys.ψInv (γ s)‖ ≤ K_grad := by
            rw [← hψσ]
            refine (step1 (σ s) hpoly_s).trans ?_
            exact mul_le_mul_of_nonneg_left hM0_inv hC_pos.le
          calc ‖fderiv ℂ sys.ψInv (γ s) (z' - S.z₀')‖
              ≤ ‖fderiv ℂ sys.ψInv (γ s)‖ * ‖z' - S.z₀'‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ K_grad * ‖z' - S.z₀'‖ :=
                mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := σ) (f' := fun s => fderiv ℂ sys.ψInv (γ s) (z' - S.z₀'))
          (C := r) (s := Set.Icc (0 : ℝ) u)
          (fun s hs => (hderiv s hs).hasDerivWithinAt)
          hbound
          (convex_Icc 0 u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
        simp only [hσ0, sub_zero, Real.norm_of_nonneg hu.1] at hmv
        have hu1 : u ≤ 1 := hu.2.trans ht₁.2
        exact hmv.trans (by nlinarith)
      let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖σ s‖ ≤ r}
      have h0_mem : (0 : ℝ) ∈ E := by
        refine ⟨⟨le_rfl, zero_le_one⟩, fun s hs => ?_⟩
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0, hσ0, norm_zero]
        exact hr_nonneg
      have hBdd : BddAbove E := ⟨1, fun _ ht => ht.1.2⟩
      let t₀ : ℝ := sSup E
      have ht₀_nn : 0 ≤ t₀ := le_csSup hBdd h0_mem
      have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0_mem⟩ fun _ ht => ht.1.2
      have ht₀_mem : t₀ ∈ E := by
        refine ⟨⟨ht₀_nn, ht₀_le⟩, fun s hs => ?_⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · by_cases ht₀_zero : t₀ = 0
          · rw [ht₀_zero, hσ0, norm_zero]; exact hr_nonneg
          · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nn (Ne.symm ht₀_zero)
            let seq : ℕ → ℝ := fun k => t₀ - t₀ / ((k : ℝ) + 2)
            have hseq_bound : ∀ k : ℕ, ‖σ (seq k)‖ ≤ r := by
              intro k
              have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
              have hk_lt : seq k < t₀ := by
                dsimp [seq]
                have : 0 < t₀ / ((k : ℝ) + 2) := div_pos ht₀_pos hk_pos
                linarith
              have hk_nn : 0 ≤ seq k := by
                dsimp [seq]
                have hle1 : t₀ / ((k : ℝ) + 2) ≤ t₀ / 1 :=
                  div_le_div_of_nonneg_left ht₀_pos.le zero_lt_one (by linarith)
                linarith
              obtain ⟨t, htE, hkt⟩ := (lt_csSup_iff hBdd ⟨0, h0_mem⟩).mp hk_lt
              exact htE.2 (seq k) ⟨hk_nn, hkt.le⟩
            have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
              have hdiv : Filter.Tendsto (fun k : ℕ => t₀ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
              simpa [seq] using tendsto_const_nhds.sub hdiv
            have hnorm_tend : Filter.Tendsto (fun k : ℕ => ‖σ (seq k)‖) Filter.atTop (nhds ‖σ t₀‖) :=
              (hσ_cont.norm.tendsto t₀).comp hseq_tend
            exact le_of_tendsto hnorm_tend (Filter.Eventually.of_forall hseq_bound)
        · obtain ⟨t, htE, hst⟩ := (lt_csSup_iff hBdd ⟨0, h0_mem⟩).mp hs_lt
          exact htE.2 s ⟨hs.1, hst.le⟩
      have ht₀_eq_one : t₀ = 1 := by
        by_contra hne
        have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le hne
        have hσt₀_poly : σ t₀ ∈ polydiscR n R_g := by
          intro j
          have h1 := (Catlin.Cited.cramer_cn_coord_norm_le (σ t₀) j).trans
            (ht₀_mem.2 t₀ ⟨ht₀_nn, le_rfl⟩)
          exact lt_of_le_of_lt h1 hr_lt_Rg
        have hnhds : σ ⁻¹' polydiscR n R_g ∈ nhds t₀ :=
          ((isOpen_polydiscR R_g).preimage hσ_cont).mem_nhds hσt₀_poly
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
        let t₁ : ℝ := min 1 (t₀ + δ / 2)
        have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
        have ht₁_mem_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_nn.trans ht₀_lt_t₁.le, min_le_left _ _⟩
        have ht₁_poly : ∀ s ∈ Set.Icc (0 : ℝ) t₁, σ s ∈ polydiscR n R_g := by
          intro s hs
          by_cases hst₀ : s ≤ t₀
          · intro j
            have h1 := (Catlin.Cited.cramer_cn_coord_norm_le (σ s) j).trans
              (ht₀_mem.2 s ⟨hs.1, hst₀⟩)
            exact lt_of_le_of_lt h1 hr_lt_Rg
          · have hs_gt : t₀ < s := lt_of_not_ge hst₀
            have hdist : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
              have hs_le : s ≤ t₀ + δ / 2 := hs.2.trans (min_le_right _ _)
              linarith
            exact hδ_ball hdist
        have ht₁_mem : t₁ ∈ E := ⟨ht₁_mem_Icc, hmvt t₁ ht₁_mem_Icc ht₁_poly⟩
        exact absurd (le_csSup hBdd ht₁_mem) (not_le_of_gt ht₀_lt_t₁)
      have h1_mem : (1 : ℝ) ∈ E := ht₀_eq_one ▸ ht₀_mem
      have hnorm1 : ‖sys.ψInv z'‖ ≤ r := by
        rw [← hσ1]
        exact h1_mem.2 1 ⟨zero_le_one, le_rfl⟩
      have hsup_le_norm : supNorm (sys.ψInv z') ≤ ‖sys.ψInv z'‖ :=
        Catlin.Cited.cnSupNorm_le_norm _
      exact (hsup_le_norm.trans hnorm1).trans (mul_le_mul_of_nonneg_left hz'.le hK_grad_pos.le)
    exact ⟨step2, step3⟩
  · intro μ
    have step4 : (T₀.sys μ.castSucc).ψInv z' = T₀.H μ ((T₀.sys μ.succ).ψInv z') :=
      T₀.lift_step_eq μ z'
    exact step4

end Catlin.C87.W7b
