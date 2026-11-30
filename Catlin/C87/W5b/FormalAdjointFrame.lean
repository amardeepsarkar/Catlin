import Catlin.C87.W5a.FormalAdjoint
import Catlin.C87.W5a.FormalAdjointUnique
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.GreenFrame
import Catlin.Standard.Calculus.SmoothUrysohn

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private lemma smoothUpToBoundary_ofFormFrameCoeff_clm {n p q₁ q₂ : ℕ} (S : Setting n)
    {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂)}
    (hM : ContDiffOn ℝ ∞ M chart.W)
    {u : PQForm n p q₁} (hu : SmoothUpToBoundary S.Ω chart.W u) :
    SmoothUpToBoundary S.Ω chart.W
      (ofFormFrameCoeff chart.L (fun z => M z (formFrameCoeff chart.L u z))) := by
  have hcu : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
    smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L hu
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hcu
  let U'' := chart.W ∩ U'
  have hU'' : IsOpen U'' := chart.isOpen_W.inter hU'
  have hsub'' : chart.W ∩ closure S.Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  let Mr : Cn n → (FormFiber n p q₁ →L[ℝ] FormFiber n p q₂) :=
    fun z => (M z).restrictScalars ℝ
  have hMr : ContDiffOn ℝ ∞ Mr U'' :=
    (ContinuousLinearMap.restrictScalarsL ℂ (FormFiber n p q₁) (FormFiber n p q₂) ℝ ℝ).contDiff.comp_contDiffOn
      (hM.mono Set.inter_subset_left)
  have hMg : ContDiffOn ℝ ∞ (fun z => M z (g z)) U'' :=
    hMr.clm_apply (hg.mono Set.inter_subset_right)
  refine ⟨U'', ofFormFrameCoeff chart.L (fun z => M z (g z)), hU'', hsub'',
    contDiffOn_ofFormFrameCoeff le_rfl chart.adapted Set.inter_subset_left hMg, ?_⟩
  intro z hz
  simp only [ofFormFrameCoeff, heq hz]

private lemma supportInClosure_ofFormFrameCoeff_clm_subset {n p q₁ q₂ : ℕ} (S : Setting n)
    (L : Fin n → VField n) (M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂))
    (u : PQForm n p q₁) :
    supportInClosure S.Ω (ofFormFrameCoeff L (fun z => M z (formFrameCoeff L u z))) ⊆
      supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  have hu0 : u z = 0 := eq_zero_of_notMem_supportInClosure hzcl hnot
  have hfc0 : formFrameCoeff L u z = 0 := by
    simp [formFrameCoeff, hu0]
  exact hne (by simp [ofFormFrameCoeff, hfc0, ofFrameCoeff_zero])

private lemma smoothOnClosure_of_smoothUpToBoundary_W_of_supportedInClosure_V {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {w : Cn n → E}
    (hw_sm : SmoothUpToBoundary S.Ω chart.W w)
    (hw_supp : SupportedInClosure S.Ω chart.V w) :
    SmoothOnClosure S.Ω w := by
  classical
  obtain ⟨U₁, g₁, hU₁, hsub₁, hg₁, heq₁⟩ := hw_sm
  let U₀ := U₁ ∩ chart.W
  have hU₀ : IsOpen U₀ := hU₁.inter chart.isOpen_W
  have hK_sub : standingCompactSet S chart ⊆ U₀ := fun z hz =>
    ⟨hsub₁ (standingCompactSet_subset_W_inter_closure S chart hz),
      standingCompactSet_subset_W S chart hz⟩
  obtain ⟨χ, hχ_sm, _, hχ_tsupp, _, hχ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact
      (isCompact_standingCompactSet S chart) hU₀ hK_sub
  let g : Cn n → E := fun z => if z ∈ U₀ then χ z • g₁ z else 0
  have hg_sm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U₀
    · have hev : g =ᶠ[nhds z] fun y => χ y • g₁ y := by
        filter_upwards [hU₀.mem_nhds hz] with y hy
        dsimp only [g]
        split_ifs
        rfl
      exact (hχ_sm.contDiffAt.smul (hg₁.contDiffAt (hU₁.mem_nhds hz.1))).congr_of_eventuallyEq hev
    · have hz_ts : z ∉ tsupport χ := fun hm => hz (hχ_tsupp hm)
      have hev : g =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz_ts] with y hy
        have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [g]
        split_ifs
        · simp [hχ0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨Set.univ, g, isOpen_univ, Set.subset_univ _, hg_sm.contDiffOn, fun z hz => ?_⟩
  have hz_cl : z ∈ closure S.Ω := hz.2
  by_cases hzV : z ∈ closure chart.V
  · have hzK : z ∈ standingCompactSet S chart := ⟨hzV, hz_cl⟩
    have hzU₀ : z ∈ U₀ := hK_sub hzK
    have hzW : z ∈ chart.W ∩ closure S.Ω := standingCompactSet_subset_W_inter_closure S chart hzK
    dsimp only [g]
    split_ifs
    rw [hχ_one z hzK, one_smul, heq₁ hzW]
  · have hw0 : w z = 0 := hw_supp.eq_zero_outside hz_cl fun hm => hzV (subset_closure hm)
    dsimp only [g]
    split_ifs with hzU₀
    · have hzW : z ∈ chart.W ∩ closure S.Ω := ⟨hzU₀.2, hz_cl⟩
      rw [heq₁ hzW, hw0, smul_zero]
    · exact hw0.symm

private lemma formalAdjointFrame_of_ibp {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {p q : ℕ} (hst : standingChart S chart p q)
    (S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)))
    (hS₀_sm : ContDiffOn ℝ ∞ S₀ chart.W)
    (hS₀_ibp : ∀ (u' : PQForm n p q) (v : PQForm n p (q - 1)),
      SmoothOnClosure S.Ω u' → SupportedInClosure S.Ω chart.V u' →
      SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
        S.l2Inner u' (dbarPred S v) =
          S.l2Inner
            ((frameOps S chart p q).B 0 u' +
              ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u' z))) v) :
    ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
      HasFormalAdjoint S u ∧
      SmoothOnClosure S.Ω (formalAdjoint S u) ∧
      supportInClosure S.Ω (formalAdjoint S u) ⊆ supportInClosure S.Ω u ∧
      Set.EqOn (formalAdjoint S u)
        ((frameOps S chart p q).B 0 u +
          ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)))
        (chart.W ∩ closure S.Ω) := by
  intro u hu_sm hu_supp
  let ops := frameOps S chart p q
  let w : PQForm n p (q - 1) :=
    ops.B 0 u + ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))
  -- Step 1: `w := B_0 u + S_0 u` on `W ∩ Ω̄`, extended by `0`, lies in `C^∞(Ω̄, Λ^{p,q-1})` and
  -- is supported in `supp u`.
  have step1 : SmoothOnClosure S.Ω w ∧ supportInClosure S.Ω w ⊆ supportInClosure S.Ω u := by
    have hu_W : SmoothUpToBoundary S.Ω chart.W u := hu_sm.mono_set (Set.subset_univ chart.W)
    have hB_W : SmoothUpToBoundary S.Ω chart.W (ops.B 0 u) :=
      smoothUpToBoundary_frameOpB chart.adapted (SmoothUpToBoundary.of_contDiff _ _ contDiff_const)
        hu_W
    have hS_W : SmoothUpToBoundary S.Ω chart.W
        (ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))) :=
      smoothUpToBoundary_ofFormFrameCoeff_clm S chart hS₀_sm hu_W
    have hw_W : SmoothUpToBoundary S.Ω chart.W w := hB_W.add hS_W
    have hsupp_w : supportInClosure S.Ω w ⊆ supportInClosure S.Ω u :=
      (supportInClosure_add_subset S.Ω _ _).trans
        (Set.union_subset (supportInClosure_frameOpB_subset S chart.L 0 u)
          (supportInClosure_ofFormFrameCoeff_clm_subset S chart.L S₀ u))
    have hw_sm : SmoothOnClosure S.Ω w :=
      smoothOnClosure_of_smoothUpToBoundary_W_of_supportedInClosure_V S chart hw_W
        (hsupp_w.trans hu_supp)
    exact ⟨hw_sm, hsupp_w⟩
  have hw_adj : IsFormalAdjoint S u w :=
    ⟨hst.hq_pos, hst.hq_le, hu_sm.ckOnClosure 1, step1.1.ckOnClosure 0,
      fun v hv_sm hv_supp => hS₀_ibp u v hu_sm hu_supp hv_sm hv_supp⟩
  have hadj : HasFormalAdjoint S u := ⟨w, hw_adj⟩
  have heq_cl : Set.EqOn (formalAdjoint S u) w (closure S.Ω) :=
    formalAdjointUnique S (formalAdjoint_spec hadj) hw_adj
  have hfa_sm : SmoothOnClosure S.Ω (formalAdjoint S u) :=
    step1.1.congr fun z hz => (heq_cl hz.2).symm
  have hfa_supp : supportInClosure S.Ω (formalAdjoint S u) ⊆ supportInClosure S.Ω u := by
    rw [supportInClosure_congr heq_cl]
    exact step1.2
  exact ⟨hadj, hfa_sm, hfa_supp, heq_cl.mono Set.inter_subset_right⟩

/-- [pde:cor:W5-theta-frame] For every `u ∈ C^∞(Ω̄, Λ^{p,q})` supported in `V`, `ϑ u` exists, is smooth on `Ω̄` and supported in `supp u`, and equals `B_0 u + S_0 u` on `W ∩ Ω̄`. -/
theorem formalAdjointFrame {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q) :
    let ops := frameOps S chart p q
    (∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
      HasFormalAdjoint S u ∧
      SmoothOnClosure S.Ω (formalAdjoint S u) ∧
      supportInClosure S.Ω (formalAdjoint S u) ⊆ supportInClosure S.Ω u) ∧
    (∀ S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)),
      ContDiffOn ℝ ∞ S₀ chart.W →
      (∀ (u' : PQForm n p q) (v : PQForm n p (q - 1)),
        SmoothOnClosure S.Ω u' → SupportedInClosure S.Ω chart.V u' →
        SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
          S.l2Inner u' (dbarPred S v) =
            S.l2Inner
              (ops.B 0 u' +
                ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u' z))) v) →
      ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (formalAdjoint S u)
          (ops.B 0 u +
            ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) ∧
    (∃ S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)),
      ContDiffOn ℝ ∞ S₀ chart.W ∧
      ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (formalAdjoint S u)
          (ops.B 0 u +
            ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) := by
  intro ops
  -- Step 2: Green's formula (`greenFrame`) at `φ = 0` for `v` supported in `Ω` (vanishing on `bΩ`)
  -- gives `(u, ∂̄v) = (B_0 u + S_0 u, v)`.
  have step2 : ∃ S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)),
      ContDiffOn ℝ ∞ S₀ chart.W ∧
      ∀ (u' : PQForm n p q) (v : PQForm n p (q - 1)),
        SmoothOnClosure S.Ω u' → SupportedInClosure S.Ω chart.V u' →
        SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
          S.l2Inner u' (dbarPred S v) =
            S.l2Inner
              (ops.B 0 u' +
                ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u' z))) v := by
    obtain ⟨⟨S₀, hS₀_sm, hgreen⟩, _⟩ := greenFrame S chart hst
    refine ⟨S₀, hS₀_sm, fun u' v hu' hu'_supp hv hv_supp => ?_⟩
    have hu'_ck : FormCkUpToBoundary 1 S.Ω chart.W u' :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W u').mpr
        ((hu'.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
    have hv_ck : FormCkUpToBoundary 1 S.Ω chart.W v :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W v).mpr
        ((hv.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
    have hgr := hgreen 0 u' v (CkUpToBoundary.zero 1 S.Ω chart.W) hu'_ck hv_ck (Or.inl hu'_supp)
    rw [Setting.weightedInner_zero_weight, Setting.weightedInner_zero_weight] at hgr
    have hbdry : ops.bdryIntegral (fun z =>
        (nu_r S chart.L z : ℂ) *
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            formFrameCoeffPrependBar chart.L u' I S.normalIdx K z *
              conj (formFrameCoeffIJ chart.L v I K z)) *
          (Real.exp (-(0 : Cn n → ℝ) z) : ℂ)) = 0 := by
      dsimp only [ops]
      rw [frameOps_bdryIntegral]
      refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
      have hz_cl : z ∈ closure S.Ω := frontier_subset_closure hz.2
      have hz_not_Ω : z ∉ S.Ω := by
        have hnot_int : z ∉ interior S.Ω := hz.2.2
        rwa [S.isOpen_Ω.interior_eq] at hnot_int
      have hv0 : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
          formFrameCoeffIJ chart.L v I K z = 0 := fun I K =>
        SupportedInClosure.eq_zero_outside
          ((supportInClosure_formFrameCoeffIJ_subset chart.L v I K S.Ω).trans hv_supp)
          hz_cl hz_not_Ω
      simp [hv0]
    rw [hbdry, mul_zero, add_zero] at hgr
    exact hgr
  obtain ⟨S₀_g, hS₀_g_sm, hS₀_g_ibp⟩ := step2
  refine ⟨?_, ?_, ?_⟩
  · intro u hu_sm hu_supp
    obtain ⟨hadj, hfa_sm, hfa_supp, _⟩ :=
      formalAdjointFrame_of_ibp S chart hst S₀_g hS₀_g_sm hS₀_g_ibp u hu_sm hu_supp
    exact ⟨hadj, hfa_sm, hfa_supp⟩
  · intro S₀ hS₀_sm hS₀_ibp u hu_sm hu_supp
    exact (formalAdjointFrame_of_ibp S chart hst S₀ hS₀_sm hS₀_ibp u hu_sm hu_supp).2.2.2
  · refine ⟨S₀_g, hS₀_g_sm, fun u hu_sm hu_supp => ?_⟩
    exact (formalAdjointFrame_of_ibp S chart hst S₀_g hS₀_g_sm hS₀_g_ibp u hu_sm hu_supp).2.2.2

end Catlin.C87
