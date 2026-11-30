import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C87.W5d.Thm22
import Catlin.C87.W6a.Dq
import Catlin.C87.W6b.Thm33
import Catlin.C87.W8b.AssemblyConstants
import Catlin.C87.W8b.CountLists
import Catlin.C87.W8b.Supply
import Catlin.C87.W8b.Thm92
import Catlin.C87.W8c.ExplicitEpsilon
import Catlin.C87.W8c.NormalizeGain
import Catlin.C87.W8c.PermuteCoordinates
import Catlin.Standard.Calculus.MeanValue

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin

namespace Catlin.C87

/-- [c87:thm:1.1] Catlin's Main Theorem (Catlin 1987, Theorem 1.1): on a smoothly bounded Levi-pseudoconvex domain `Ω ⊂ ℂⁿ`, a local subelliptic estimate of some order `ε > 0` for `(p, q)`-forms holds near `z₀ ∈ bΩ` if and only if `D_q(z₀) < ∞`, in which case it holds with `ε = ε_{W8}`. -/
theorem thm11 {n : ℕ} (S : Setting n) (hpsc : IsLeviPseudoconvex S.Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω)
    {p q : ℕ} (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n) :
    let T : ℕ := W8.listT S.r z₀ q
    let eps_W8 : ℝ := W8.assemblyEpsW n q T / 2
    ((∃ ε > 0, SubellipticEstimate S z₀ p q ε) ↔ Dq S.r z₀ q < ⊤) ∧
      (Dq S.r z₀ q < ⊤ → SubellipticEstimate S z₀ p q eps_W8) := by
  intro T eps_W8
  -- Step 10 (parameter-free): explicit value and positivity of `ε_{W8}`.
  have step10 :
      let d : ℕ := W8.topDim n q
      eps_W8 = 1 / (6 * (T : ℝ) ^ (2 * n * ((W8.gammaT n q T).ncard - d - 1))) ∧
        1 / (6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2))) ≤ eps_W8 ∧
        0 < 1 / (6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2))) :=
    W8.explicitEpsilon S.r z₀ hq_pos hq_le
  have heps_pos : 0 < eps_W8 := lt_of_lt_of_le step10.2.2 step10.2.1
  -- Sufficiency `(2) ⇒ (1)` with `ε = ε_{W8}` (Steps 1–9).
  have suff : Dq S.r z₀ q < ⊤ → SubellipticEstimate S z₀ p q eps_W8 := by
    intro hDq
    -- Step 1: Truncation integers `T₀`, `T` (`T ≥ n + 1 ≥ 2`) and finiteness of `Γ(T)`.
    have step1 :
        1 ≤ W8.listT0 S.r z₀ q ∧
          n + 1 ≤ T ∧ 2 ≤ T ∧ (W8.gammaT n q T).Finite := by
      have hT0 : 1 ≤ W8.listT0 S.r z₀ q := W8.one_le_listT0 S.r z₀ q
      have hT_eq : T = W8.listT0 S.r z₀ q + n := W8.listT_eq_add S.r z₀ q
      have hn1 : 1 ≤ n := S.hn
      have hTn : n + 1 ≤ T := by omega
      have hT2 : 2 ≤ T := W8.two_le_listT_of_one_le_n S.hn S.r z₀ q
      exact ⟨hT0, hTn, hT2, Catlin.C87.GammaT_finite n q T⟩
    -- Step 2: Coordinate normalization so that `∂_{z₁} r'(z₀') ≠ 0`.
    let i₀ : Fin n := ⟨0, S.hn⟩
    have step2 :
        ∃ (m : Fin n) (S' : Setting n) (z₀' : Cn n),
          dz m (cplx S.r) z₀ ≠ 0 ∧
          z₀' ∈ frontier S'.Ω ∧
          IsLeviPseudoconvex S'.Ω ∧
          dz i₀ (cplx S'.r) z₀' ≠ 0 ∧
          Dq S'.r z₀' q = Dq S.r z₀ q ∧
          W8.listT S'.r z₀' q = T ∧
          (SubellipticEstimate S' z₀' p q eps_W8 → SubellipticEstimate S z₀ p q eps_W8) := by
      have hm_ex : ∃ m : Fin n, dz m (cplx S.r) z₀ ≠ 0 := by
        by_contra h
        have hall : ∀ m : Fin n, dz m (cplx S.r) z₀ = 0 :=
          fun m => by_contra fun hm => h ⟨m, hm⟩
        apply S.isDef.fderiv_ne z₀ hz₀
        ext v
        have hsm : DifferentiableAt ℝ S.r z₀ := S.isDef.smooth.differentiable (by simp) z₀
        rw [zero_apply,
          Catlin.Standard.Calculus.MeanValue.fderiv_real_apply_eq_two_re_dAt hsm v]
        simp [dAt_def, hall]
      obtain ⟨m, hm⟩ := hm_ex
      let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ m
      let z₀' : Cn n := Cn.mk fun b => z₀ (σ.symm b)
      obtain ⟨S', -, -, -, -, ⟨hz₀', hpsc_imp, hdz_perm⟩, hDq_all, hsub_all⟩ :=
        W8.permuteCoordinates S hz₀ σ
      have hσ : σ.symm i₀ = m := by simp [σ]
      have hdz₀' : dz i₀ (cplx S'.r) z₀' ≠ 0 := by
        rw [hdz_perm i₀, hσ]
        exact hm
      have hDq_eq : Dq S'.r z₀' q = Dq S.r z₀ q := hDq_all q
      have hT_eq : W8.listT S'.r z₀' q = T := by
        change W8.listT S'.r z₀' q = W8.listT S.r z₀ q
        unfold W8.listT Catlin.C87.W7a.T
        simp [W6.TNotation.ofDq, hDq_eq]
      exact ⟨m, S', z₀', hm, hz₀', hpsc_imp hpsc, hdz₀', hDq_eq, hT_eq,
        (hsub_all (p := p) (q := q) (ε := eps_W8)).2⟩
    rcases step2 with ⟨m, S', z₀', _, hz₀', hpsc', hdz₀', hDq_eq, hT_eq, hsub_back⟩
    have hDq' : Dq S'.r z₀' q < ⊤ := hDq_eq.symm ▸ hDq
    -- Step 3: Common data `U₀`, local defining function `r|_{U₀}`, metric `g|_{U₀}`, pseudoconvexity.
    have step3 :
        ∃ (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀),
          let U₀ : Set (Cn n) := Metric.ball z₀' ρ₀
          closure U₀ ⊆ S'.Nhd ∧
          (∀ z ∈ closure U₀, fderiv ℝ S'.r z ≠ 0) ∧
          (∀ z ∈ closure U₀, ‖dz i₀ (cplx S'.r) z₀'‖ / 2 ≤ ‖dz i₀ (cplx S'.r) z‖) ∧
          ∃ (S₈ : W8.Setting n) (M₈ : W8.MetricData S₈),
            S₈.q = q ∧ S₈.Ω = S'.Ω ∧ S₈.z₀ = z₀' ∧ S₈.U₀ = U₀ ∧
              S₈.r = S'.r ∧ S₈.T = T ∧ M₈.G = S'.G ∧
              LeviPseudoconvexOn S' U₀ := by
      have h1 : S'.Nhd ∈ 𝓝 z₀' := S'.isOpen_Nhd.mem_nhds (S'.frontier_sub_Nhd hz₀')
      have hcont_fderiv : Continuous (fderiv ℝ S'.r) := S'.isDef.smooth.continuous_fderiv (by simp)
      have h2 : {z | fderiv ℝ S'.r z ≠ 0} ∈ 𝓝 z₀' :=
        (isOpen_ne_fun hcont_fderiv continuous_const).mem_nhds (S'.isDef.fderiv_ne z₀' hz₀')
      have hsm_c : ContDiffOn ℝ ∞ (cplx S'.r) Set.univ :=
        (Complex.ofRealCLM.contDiff.comp S'.isDef.smooth).contDiffOn
      have hcont_dz : Continuous (dz i₀ (cplx S'.r)) :=
        continuousOn_univ.mp (hsm_c.dz isOpen_univ i₀).continuousOn
      have hnorm_pos : 0 < ‖dz i₀ (cplx S'.r) z₀'‖ := norm_pos_iff.mpr hdz₀'
      have h3 : {z | ‖dz i₀ (cplx S'.r) z₀'‖ / 2 < ‖dz i₀ (cplx S'.r) z‖} ∈ 𝓝 z₀' :=
        (isOpen_lt continuous_const hcont_dz.norm).mem_nhds (half_lt_self hnorm_pos)
      obtain ⟨ρ₀, hρ₀, hball⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      let U₀ : Set (Cn n) := Metric.ball z₀' ρ₀
      have hcl_ball : closure U₀ ⊆ Metric.closedBall z₀' ρ₀ :=
        Metric.closure_ball_subset_closedBall
      have hcl_Nhd : closure U₀ ⊆ S'.Nhd := fun z hz => (hball (hcl_ball hz)).1
      have h_dr : ∀ z ∈ closure U₀, fderiv ℝ S'.r z ≠ 0 :=
        fun z hz => (hball (hcl_ball hz)).2.1
      have h_dz : ∀ z ∈ closure U₀, ‖dz i₀ (cplx S'.r) z₀'‖ / 2 ≤ ‖dz i₀ (cplx S'.r) z‖ :=
        fun z hz => (hball (hcl_ball hz)).2.2.le
      have hdef : IsDefiningOn S'.Ω U₀ S'.r :=
        { isOpen := Metric.isOpen_ball
          smooth := S'.isDef.smooth.contDiffOn
          dr_ne := fun z hz => h_dr z (subset_closure hz)
          mem_iff := fun z _ => S'.isDef.mem_iff z }
      have hlevi_U₀ : LeviPseudoconvexOn S' U₀ :=
        LeviPseudoconvexOn.of_isLeviPseudoconvex hpsc' U₀
      let S₈ : W8.Setting n :=
        { q := q
          hq_pos := hq_pos
          hq_le := hq_le
          Ω := S'.Ω
          z₀ := z₀'
          U₀ := U₀
          isBounded_U₀ := Metric.isBounded_ball
          z₀_mem_U₀ := Metric.mem_ball_self hρ₀
          z₀_mem_frontier := hz₀'
          r := S'.r
          isDefiningOn := hdef
          leviPscOn := hlevi_U₀ }
      let M₈ : W8.MetricData S₈ :=
        W8.MetricData.ofSmoothPosDef S₈ S'.isOpen_Nhd hcl_Nhd S'.smooth_G S'.posDef_G
      exact ⟨ρ₀, hρ₀, hcl_Nhd, h_dr, h_dz, S₈, M₈,
        rfl, rfl, rfl, rfl, rfl, hT_eq, rfl, hlevi_U₀⟩
    rcases step3 with ⟨ρ₀, hρ₀, hcl_Nhd, _, _, S₈, M₈, hS₈q, hS₈Ω, hS₈z₀, hS₈U₀, hS₈r, hS₈T, hM₈G, _⟩
    have hDq₈ : Dq S₈.r S₈.z₀ S₈.q < ⊤ := by
      rw [hS₈r, hS₈z₀, hS₈q]
      exact hDq'
    -- Step 4: Interaction with W7b's Stage 3 (`U₁ := B_{ρ₁}(z₀') ⋐ U₀`).
    have step4 :
        ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ Metric.closedBall z₀' ρ₁ ⊆ S₈.U₀ := by
      refine ⟨ρ₀ / 2, half_pos hρ₀, ?_⟩
      rw [hS₈U₀]
      exact Metric.closedBall_subset_ball (half_lt_self hρ₀)
    -- Step 5: Contact bound (4.1) and system supply via `W8.supply`.
    have step5 :
        ∃ (K : W8.LWClass) (V_s : Set (Cn n)) (s₀ : ℝ),
          IsOpen V_s ∧ S₈.z₀ ∈ V_s ∧ V_s ⊆ S₈.U₀ ∧
          s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ K.c_D = 1 ∧
          Nonempty (W8.SystemSupply S₈ S₈.T K V_s s₀) :=
      (W8.supply S₈ hDq₈).1
    -- Step 6: Theorem 9.2 produces `U = B_η(z₀') ⊆ U₀`, `c_fin`, `δ_*`, and smooth weights `λ_δ`.
    have step6 :
        ∃ (η c_fin δ_star : ℝ),
          0 < η ∧ 0 < c_fin ∧ 0 < δ_star ∧
          let U : Set (Cn n) := Metric.ball S₈.z₀ η
          U ⊆ S₈.U₀ ∧
          ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
            ∃ (O_δ : Set (Cn n)) (lam_δ : Cn n → ℝ),
              IsOpen O_δ ∧
              U ∩ closure S₈.Ω ⊆ O_δ ∧
              ContDiffOn ℝ ∞ lam_δ O_δ ∧
              (∀ z ∈ U ∩ closure S₈.Ω, 0 ≤ lam_δ z ∧ lam_δ z ≤ 7 / 8) ∧
              (∀ z ∈ U ∩ closure S₈.Ω, M₈.HqGe lam_δ z 0) ∧
              (∀ z ∈ U ∩ S₈.strip δ,
                M₈.HqGe lam_δ z (c_fin * δ ^ (-(2 * W8.assemblyEpsW n q T)))) := by
      obtain ⟨_, hε_w_eq, η, c_fin, δ_star, hη, hc_fin, hδ_star, hU_sub, hweights⟩ :=
        thm92 S₈ M₈ hDq₈
      refine ⟨η, c_fin, δ_star, hη, hc_fin, hδ_star, hU_sub, fun δ hδ => ?_⟩
      obtain ⟨O_δ, lam_δ, hO_open, hU_O, hlam_sm, hlam_bd, hlam_pos, hlam_strip⟩ := hweights δ hδ
      refine ⟨O_δ, lam_δ, hO_open, hU_O, hlam_sm, hlam_bd, hlam_pos, ?_⟩
      rw [← hS₈q, ← hS₈T, ← hε_w_eq]
      exact hlam_strip
    rcases step6 with ⟨η, c_fin, δ_star, hη, hc_fin, hδ_star, hU_sub, hweights⟩
    -- Step 7: Gain normalization (`c87:aux:W8-normalize`) with `c = 1`, `ε = ε_{W8}`, `δ₁`.
    have step7 :
        let U : Set (Cn n) := Metric.ball z₀' η
        ∃ (δ₁ : ℝ) (lam : ℝ → Cn n → ℝ),
          0 < δ₁ ∧
          ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
            lam δ ∈ oneSidedC2 S'.Ω U ∧
            (∀ z ∈ U ∩ closure S'.Ω, |lam δ z| ≤ 1) ∧
            (∀ z ∈ U ∩ S'.strip δ, ∀ f : FormFiber n p q,
              1 * δ ^ (-(2 * eps_W8)) * S'.fiberNormSq z f ≤ S'.oneSidedHq (lam δ) z f) ∧
            (∀ z ∈ U ∩ closure S'.Ω, ∀ f : FormFiber n p q,
              0 ≤ S'.oneSidedHq (lam δ) z f) := by
      classical
      let U : Set (Cn n) := Metric.ball z₀' η
      let eps_w : ℝ := W8.assemblyEpsW n q T
      have heps_w_pos : 0 < eps_w := by
        have h2 : eps_w = 2 * eps_W8 := by
          dsimp [eps_w, eps_W8]
          ring
        linarith
      let lam : ℝ → Cn n → ℝ := fun δ =>
        if h : δ ∈ Set.Ioc (0 : ℝ) δ_star then
          (hweights δ h).choose_spec.choose
        else 0
      have hlam : ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
          (∃ O : Set (Cn n), IsOpen O ∧ U ∩ closure S'.Ω ⊆ O ∧ ContDiffOn ℝ ∞ (lam δ) O) ∧
          (∀ z ∈ U ∩ closure S'.Ω, 0 ≤ lam δ z ∧ lam δ z ≤ 7 / 8) ∧
          (∀ z ∈ U ∩ closure S'.Ω, W8.HqGe (S'.G z) q (lam δ) z 0) ∧
          (∀ z ∈ U ∩ closure S'.Ω, -δ ≤ S'.r z → S'.r z ≤ 0 →
            W8.HqGe (S'.G z) q (lam δ) z (c_fin * δ ^ (-(2 * eps_w)))) := by
        intro δ hδ
        have hspec := (hweights δ hδ).choose_spec.choose_spec
        have hlam_eq : lam δ = (hweights δ hδ).choose_spec.choose := by dsimp [lam]; split_ifs; rfl
        rw [hlam_eq]
        refine ⟨⟨(hweights δ hδ).choose, hspec.1, ?_, hspec.2.2.1⟩, ?_, ?_, ?_⟩
        · simpa only [U, hS₈z₀, hS₈Ω] using hspec.2.1
        · intro z hz
          have hz' : z ∈ Metric.ball S₈.z₀ η ∩ closure S₈.Ω := by
            simpa only [U, hS₈z₀, hS₈Ω] using hz
          exact hspec.2.2.2.1 z hz'
        · intro z hz
          have hz' : z ∈ Metric.ball S₈.z₀ η ∩ closure S₈.Ω := by
            simpa only [U, hS₈z₀, hS₈Ω] using hz
          simpa only [W8.MetricData.HqGe, hM₈G, hS₈q] using hspec.2.2.2.2.1 z hz'
        · intro z hz hlow hhigh
          have hz_U : z ∈ Metric.ball S₈.z₀ η := by simpa only [U, hS₈z₀] using hz.1
          have hz_strip : z ∈ Metric.ball S₈.z₀ η ∩ S₈.strip δ := by
            refine ⟨hz_U, ?_, ?_⟩
            · refine ⟨?_, hU_sub hz_U⟩
              simpa only [hS₈Ω] using hz.2
            · simpa only [hS₈r] using And.intro hlow hhigh
          simpa only [W8.MetricData.HqGe, hM₈G, hS₈q] using hspec.2.2.2.2.2 z hz_strip
      obtain ⟨hδ₁_pos, -, hnorm⟩ :=
        W8.normalizeGain S' Metric.isOpen_ball hδ_star hc_fin heps_w_pos lam hlam
      refine ⟨_, lam, hδ₁_pos, fun δ hδ => ?_⟩
      obtain ⟨h_os, h_bd, h_strip, h_nonneg⟩ := hnorm δ hδ
      refine ⟨h_os, h_bd, fun z hz f => ?_, fun z hz f => h_nonneg z hz p f⟩
      simpa only [one_mul] using h_strip z hz p f
    rcases step7 with ⟨δ₁, lam, hδ₁, hnorm⟩
    -- Step 8: Verify hypotheses of Theorem 2.2 on `V := U` with `c = 1`, `ε = ε_{W8}`, `δ₁`.
    have step8 :
        let U : Set (Cn n) := Metric.ball z₀' η
        IsOpen U ∧ z₀' ∈ U ∧ U ⊆ S'.Nhd ∧ LeviPseudoconvexOn S' U ∧
          ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∃ lam_δ ∈ oneSidedC2 S'.Ω U,
            (∀ z ∈ U ∩ closure S'.Ω, |lam_δ z| ≤ 1) ∧
            (∀ z ∈ U ∩ S'.strip δ, ∀ f : FormFiber n p q,
              1 * δ ^ (-(2 * eps_W8)) * S'.fiberNormSq z f ≤ S'.oneSidedHq lam_δ z f) ∧
            (∀ z ∈ U ∩ closure S'.Ω, ∀ f : FormFiber n p q,
              0 ≤ S'.oneSidedHq lam_δ z f) := by
      refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hη, ?_,
        LeviPseudoconvexOn.of_isLeviPseudoconvex hpsc' _, fun δ hδ => ?_⟩
      · intro z hz
        have hz_S₈ : z ∈ Metric.ball S₈.z₀ η := by simpa only [hS₈z₀] using hz
        have hz_U₀ : z ∈ Metric.ball z₀' ρ₀ := hS₈U₀ ▸ hU_sub hz_S₈
        exact hcl_Nhd (subset_closure hz_U₀)
      · exact ⟨lam δ, hnorm δ (Set.Ioo_subset_Ioc_self hδ)⟩
    -- Step 9: Apply Theorem 2.2 (`thm22`) to get `(1)` for `S'`, hence for `S` by Step 2.
    have step9 : SubellipticEstimate S' z₀' p q eps_W8 := by
      rcases step8 with ⟨hU_open, hz₀'_U, hU_Nhd, hpsc_U, hlam_thm22⟩
      exact (thm22 S' hz₀' hU_open hz₀'_U hU_Nhd hpsc_U hp hq_pos hq_le
        zero_lt_one heps_pos hδ₁ hlam_thm22).2.2
    exact hsub_back step9
  -- Necessity `(1) ⇒ (2)` (Steps 11–12).
  have nec : (∃ ε > 0, SubellipticEstimate S z₀ p q ε) → Dq S.r z₀ q < ⊤ := by
    rintro ⟨ε, -, hsub⟩
    -- Step 11: Theorem 3.3 gives `D_q(z₀) ≤ ε⁻¹`.
    have step11 : Dq S.r z₀ q ≤ ENNReal.ofReal ε⁻¹ := (thm33 S hpsc hsub).1
    -- Step 12: Hence `D_q(z₀) < ∞`.
    have step12 : Dq S.r z₀ q < ⊤ := lt_of_le_of_lt step11 ENNReal.ofReal_lt_top
    exact step12
  exact ⟨⟨nec, fun hDq => ⟨eps_W8, heps_pos, suff hDq⟩⟩, suff⟩

end Catlin.C87
