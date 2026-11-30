import Catlin.C87.W6b.NormalizedFamily
import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6c.BadSequence
import Catlin.C87.W6c.Decomp
import Catlin.C87.W6c.Reduction
import Catlin.C87.W6c.Colength331
import Catlin.C87.W6d.Thm37
import Catlin.C87.W6d.Comparison
import Catlin.C87.W6d.Monotone
import Catlin.C87.W6d.DnIdeal

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin

namespace Catlin.C87

/-- [c87:thm:3.4] Quantitative contact lower bound `sup_{B^q(0, σ)} |r ∘ g| ≥ c_* σ^{2T' + ε}` near a Levi-pseudoconvex boundary point of finite `q`-type. -/
theorem thm34 {n q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : W6.setting n q Ω U₀ z₀ r)
    (hlevi : W6.IsLeviPseudoconvexNear r z₀)
    (hDq : Dq r z₀ q < ⊤)
    {ε C₀ c₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    let D : ℝ := (Dq r z₀ q).toReal
    let T' : ℝ := (D / 2) ^ (n - q)
    ∃ (c_star σ_star : ℝ) (U_star : Set (Cn n)),
      0 < c_star ∧ 0 < σ_star ∧ IsOpen U_star ∧ z₀ ∈ U_star ∧ U_star ⊆ U₀ ∧
      (∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
        DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
        Set.MapsTo g (Metric.ball (0 : Cn q) σ) U_star →
        (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C₀) →
        (∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g 0 i‖) →
        c_star * σ ^ (2 * T' + ε) ≤
          sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ)) ∧
      (∀ (S_idx : Set ℝ) (g_fam : ℝ → Cn q → Cn n),
        normalizedFamily S_idx g_fam C₀ c₀ →
        (∀ σ ∈ S_idx, σ ≤ σ_star → manifoldImage g_fam σ ⊆ U_star) →
        ∀ σ ∈ S_idx, σ ≤ σ_star →
          c_star * σ ^ (2 * T' + ε) ≤
            sSup ((fun z => |r z|) '' manifoldImage g_fam σ)) := by
  intro D T'
  let S : W6.thm34Setting n q := W6.thm34Setting.translate hset hDq hε hC₀ hc₀
  have hSD : S.D = D := W6.thm34Setting.D_translate hset hDq hε hC₀ hc₀
  have hST' : S.T' = T' := W6.thm34Setting.T'_translate hset hDq hε hC₀ hc₀
  have hlevi_comp :
      ∀ {Ω₁ U₁ : Set (Cn n)} {r₁ : Cn n → ℝ} {w₀ : Cn n},
        IsDefiningOn Ω₁ U₁ r₁ → w₀ ∈ U₁ → W6.IsLeviPseudoconvexNear r₁ w₀ →
        ∀ (L : Cn n ≃L[ℂ] Cn n),
          W6.IsLeviPseudoconvexNear (fun z : Cn n => r₁ (w₀ + L z)) 0 := by
    intro Ω₁ U₁ r₁ w₀ hr₁ hw₀ ⟨Vp, hVp_open, hw₀_Vp, hVp_psc⟩ L
    let Φ : Cn n → Cn n := fun z => w₀ + L z
    have hΦ_cont : Continuous Φ := continuous_const.add L.continuous
    have hΦ_diff : Differentiable ℂ Φ := (differentiable_const w₀).add L.differentiable
    have hΦ_fderiv : ∀ z : Cn n, fderiv ℂ Φ z = L.toContinuousLinearMap := fun z =>
      ((L.toContinuousLinearMap.hasFDerivAt (x := z)).const_add w₀).fderiv
    refine ⟨Φ ⁻¹' (Vp ∩ U₁), (hVp_open.inter hr₁.isOpen).preimage hΦ_cont,
      ⟨by simpa [Φ] using hw₀_Vp, by simpa [Φ] using hw₀⟩, ?_⟩
    intro z hz hrz ξ hξ
    have hz_Vp : Φ z ∈ Vp := hz.1
    have hz_U₁ : Φ z ∈ U₁ := hz.2
    have hr₁_cd : ContDiffAt ℝ ∞ (cplx r₁) (Φ z) :=
      (hr₁.smooth.cplx).contDiffAt (hr₁.isOpen.mem_nhds hz_U₁)
    have hr₁_diff : DifferentiableAt ℝ (cplx r₁) (Φ z) := hr₁_cd.differentiableAt (by simp)
    have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) (Φ z) := hr₁_cd.of_le (by simp)
    have hcplx_eq : cplx (fun w : Cn n => r₁ (w₀ + L w)) = cplx r₁ ∘ Φ := rfl
    have hξ_tan : L ξ ∈ holTangent r₁ (Φ z) := by
      rw [mem_holTangent] at hξ ⊢
      rw [hcplx_eq, dAt_comp_holomorphic hr₁_diff (hΦ_diff z), hΦ_fderiv z] at hξ
      exact hξ
    have hlevi_eq :
        leviAt (cplx (fun w : Cn n => r₁ (w₀ + L w))) z ξ ξ =
          leviAt (cplx r₁) (Φ z) (L ξ) (L ξ) := by
      rw [hcplx_eq, leviAt_comp_holomorphic isOpen_univ hΦ_diff.differentiableOn
        (Set.mem_univ z) hr₁_c2 ξ ξ, hΦ_fderiv z]
      rfl
    rw [hlevi_eq]
    exact hVp_psc (Φ z) hz_Vp hrz (L ξ) hξ_tan
  have hlevi_S : W6.IsLeviPseudoconvexNear S.r 0 := by
    have h := hlevi_comp hset.isDefiningOn hset.mem_nhd hlevi (ContinuousLinearEquiv.refl ℂ (Cn n))
    have heq : (fun z : Cn n => r (z₀ + (ContinuousLinearEquiv.refl ℂ (Cn n)) z)) = S.r := rfl
    rwa [heq] at h
  -- Step 1: Negation and contradiction sequence at z₀ = 0
  have step1_bound :
      ∃ (c_star σ_star : ℝ) (U_star₀ : Set (Cn n)),
        0 < c_star ∧ 0 < σ_star ∧ IsOpen U_star₀ ∧ (0 : Cn n) ∈ U_star₀ ∧ U_star₀ ⊆ S.U₀ ∧
          ∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
            DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
            Set.MapsTo g (Metric.ball (0 : Cn q) σ) U_star₀ →
            (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ S.C₀) →
            W6.hasJacMinorGe g 0 S.c₀ →
            c_star * σ ^ (2 * S.T' + S.ε) ≤
              sSup ((fun x => |S.r (g x)|) '' Metric.ball (0 : Cn q) σ) := by
    by_contra hnot
    obtain ⟨σ, g, hbad⟩ := W6.exists_badSequence_of_not_bound S hnot
    obtain ⟨φ₁, A, _, _, hA_rank, hA_tan, hredB⟩ := W6.reduction S hbad
    by_cases hqn : q = n
    · -- Step 2: Case q = n leads to ∂r(0) = 0, contradicting dr(0) ≠ 0
      subst hqn
      let e_n : (Fin q → ℂ) ≃ₗ[ℂ] Cn q := (WithLp.linearEquiv 2 ℂ (Fin q → ℂ)).symm
      let e_q : Cn q ≃ₗ[ℂ] (Fin q → ℂ) := WithLp.linearEquiv 2 ℂ (Fin q → ℂ)
      have hmap : (matrixToCLM A).toLinearMap =
          e_n.toLinearMap.comp (A.mulVecLin.comp e_q.toLinearMap) := rfl
      have hrange1 : LinearMap.range (A.mulVecLin.comp e_q.toLinearMap) = LinearMap.range A.mulVecLin :=
        LinearMap.range_comp_of_range_eq_top A.mulVecLin e_q.range
      have hrange2 : LinearMap.range (matrixToCLM A).toLinearMap =
          Submodule.map e_n.toLinearMap (LinearMap.range A.mulVecLin) := by
        rw [hmap, LinearMap.range_comp, hrange1]
      have hfin_range : Module.finrank ℂ ↥(LinearMap.range (matrixToCLM A).toLinearMap) = A.rank := by
        rw [hrange2]
        exact e_n.finrank_map_eq (LinearMap.range A.mulVecLin)
      have htop : LinearMap.range (matrixToCLM A).toLinearMap = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hfin_range, hA_rank]; simp [Cn])
      have hd_zero : ∀ ξ : Cn q, dAt (cplx S.r) 0 ξ = 0 := by
        intro ξ
        have hmem : ξ ∈ LinearMap.range (matrixToCLM A).toLinearMap := htop ▸ Submodule.mem_top
        obtain ⟨v, rfl⟩ := hmem
        exact hA_tan v
      obtain ⟨v₀, hv₀⟩ : ∃ v : Cn q, fderiv ℝ S.r 0 v ≠ 0 := by
        by_contra hall
        apply S.dr_zero_ne
        ext v
        exact Classical.not_not.mp fun hv => hall ⟨v, hv⟩
      have hr_diff : DifferentiableAt ℝ S.r 0 :=
        (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds S.zero_mem_U₀)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (cplx S.r) (Complex.ofRealCLM.comp (fderiv ℝ S.r 0)) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp 0 hr_diff.hasFDerivAt
      have hfd : ∀ w : Cn q, fderiv ℝ (cplx S.r) 0 w = ((fderiv ℝ S.r 0 w : ℝ) : ℂ) := fun w => by
        rw [hcomp.fderiv]
        rfl
      have hre : (dAt (cplx S.r) 0 v₀).re = (1 / 2 : ℝ) * fderiv ℝ S.r 0 v₀ := by
        rw [dAt_eq_dzDir]
        simp [dzDir, hfd, Complex.mul_re]
      rw [hd_zero v₀, Complex.zero_re] at hre
      exact hv₀ (by linarith)
    · -- Steps 3–7: Case q ≤ n - 1
      have hq_lt : q ≤ n - 1 := Nat.le_sub_one_of_lt (lt_of_le_of_ne S.hq_le hqn)
      -- Step 3: Reduction(B), decomposition, and Proposition 3.31
      obtain ⟨U, hDq', c, B_inf, hc_ne, hdS', hB_inf_unit, hA_inf_eq, hred_decomp⟩ := hredB hq_lt
      let S' : W6.thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
      obtain ⟨ρ_D, C_D, _, h, F, G, hρ_D, hC_D, _, hdec_pt, hcont_h, hcont_F, hcont_G⟩ :=
        W6.decomp S'
      have hDecomp := And.intro hρ_D (And.intro hC_D
        (And.intro hdec_pt (And.intro hcont_h (And.intro hcont_F hcont_G))))
      obtain ⟨ρ, M₂, g_hat, w, C, hρ_pos, hρ_lim, hC_pos, hg_poly, hR1, hw_lim,
          hR2, hR3, hR4, hR5⟩ := hred_decomp hDecomp
      have hR2' :
          let A_inf : Matrix (Fin n) (Fin q) ℂ :=
            Matrix.of fun i j => if hi : i.val < q then B_inf ⟨i.val, hi⟩ j else 0
          Filter.Tendsto
            (fun k =>
              sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
                Metric.ball (0 : Cn q) (ρ k)))
            Filter.atTop (𝓝 (0 : ℝ)) := by
        dsimp only
        rw [← hA_inf_eq]
        exact hR2
      obtain ⟨h𝒪_open, h𝒪_dense, ⟨U₀_unit, h𝒪_mult⟩, _⟩ :=
        W6.colength331 S' hq_lt hDecomp hB_inf_unit hρ_pos hρ_lim hC_pos hg_poly hR1 hw_lim
          hR2' hR3 hR4 hR5
      let d_K : ℕ :=
        ((Standard.Calculus.midxLe (Fin n) (2 * S'.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let Gw : Cn n → Cn n → Cn d_K := fun w₀ z => Cn.mk fun j => Poly.toFn (G w₀ j) z
      let 𝒪 : Set (W6.Gr (n + 1 - q) n) :=
        {S_plane | Module.finrank ℂ ↥(S_plane.subspace ⊓ (W6.Gr.stdPlane S'.hq_le).subspace) = 1}
      let I_ideal : Ideal (W6.HoloGerm n) :=
        Ideal.span {g : W6.HoloGerm n |
          (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (h 0)) ∨
          ∃ j : Fin d_K,
            (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
              ↑(fun z : Cn n => Poly.toFn (F 0 j) z - (U₀_unit (Gw 0 z)) j)}
      -- Step 4: I ⊆ m and Theorem 3.7 give N + 1 ≤ ∏_{i=q}^n D_i(I)
      have hdec_0 := hdec_pt 0 (Metric.mem_closedBall_self hρ_D.le)
      have hh0_holo : Poly.IsHolomorphic (h 0) := hdec_0.1
      have hF0_holo : ∀ j : Fin d_K, Poly.IsHolomorphic (F 0 j) := fun j => (hdec_0.2.2.1 j).1
      have hG0_holo : ∀ j : Fin d_K, Poly.IsHolomorphic (G 0 j) := fun j => (hdec_0.2.2.2.1 j).1
      have hh0_zero : Poly.toFn (h 0) 0 = 0 := hdec_0.2.2.2.2.2.2.1
      have hF0_zero : (Cn.mk fun j => Poly.toFn (F 0 j) 0) = 0 := hdec_0.2.2.2.2.2.2.2.1
      have hG0_zero : (Cn.mk fun j => Poly.toFn (G 0 j) 0) = 0 := hdec_0.2.2.2.2.2.2.2.2.1
      have hdh0 : ∀ ξ : Cn n, dAt (Poly.toFn (h 0)) 0 ξ = dAt (cplx S'.r) 0 ξ :=
        hdec_0.2.2.2.2.2.2.2.2.2.1
      have hI_sub : I_ideal ≤ W6.maxIdeal n := by
        rw [Ideal.span_le]
        rintro f (hf_h | ⟨j, hf_FG⟩)
        · rw [SetLike.mem_coe, W6.mem_maxIdeal_iff]
          change f.1.value = 0
          rw [hf_h]
          exact hh0_zero
        · rw [SetLike.mem_coe, W6.mem_maxIdeal_iff]
          change f.1.value = 0
          rw [hf_FG]
          change Poly.toFn (F 0 j) 0 - (U₀_unit (Gw 0 0)) j = 0
          have hFj0 : Poly.toFn (F 0 j) 0 = 0 := congrArg (fun v : Cn d_K => v j) hF0_zero
          have hG00 : Gw 0 0 = 0 := hG0_zero
          rw [hFj0, hG00, map_zero]
          simp
      obtain ⟨𝒯, h𝒯_open, h𝒯_dense, h𝒯_bound⟩ := Catlin.C87.thm37 S'.hq_pos S'.hq_le hI_sub
      have hq_pos' : 1 ≤ q := S'.hq_pos
      have : Nonempty (W6.Gr (n + 1 - q) n) := W6.Gr.nonempty_of_le (by omega)
      obtain ⟨S_plane, hS_𝒪, hS_𝒯⟩ := (h𝒪_dense.inter_of_isOpen_left h𝒯_dense h𝒪_open).nonempty
      have hstep4 : ((S'.N + 1 : ℕ) : ℝ≥0∞) ≤ ∏ i ∈ Finset.Icc q n, W6.idealType I_ideal i := by
        have h1 : ((S'.N + 1 : ℕ) : ℕ∞) ≤ W6.idealMult (W6.sliceIdealGr I_ideal S_plane) :=
          h𝒪_mult S_plane hS_𝒪
        have h1' : ((S'.N + 1 : ℕ) : ℝ≥0∞) ≤
            ((W6.idealMult (W6.sliceIdealGr I_ideal S_plane) : ℕ∞) : ℝ≥0∞) := by
          exact_mod_cast h1
        exact h1'.trans (h𝒯_bound S_plane hS_𝒯)
      -- Step 5: Comparison Theorem gives D_q(I) ≤ D / 2
      have hlevi_S' : W6.IsLeviPseudoconvexNear S'.r 0 := by
        have h := hlevi_comp S.isDefiningOn S.zero_mem_U₀ hlevi_S U.symm.toContinuousLinearEquiv
        have heq : (fun z : Cn n => S.r (0 + U.symm.toContinuousLinearEquiv z)) = S'.r := by
          funext z
          simp [S', W6.thm34Setting.mapLinearIsometryEquiv]
        rwa [heq] at h
      have hR_comp :
          let h₀_fn : Cn n → ℂ := Poly.toFn (h 0)
          let F₀_fn : Cn n → Cn d_K := fun z => Cn.mk fun j => Poly.toFn (F 0 j) z
          let G₀_fn : Cn n → Cn d_K := fun z => Cn.mk fun j => Poly.toFn (G 0 j) z
          let R : Cn n → ℝ := fun z => S'.r z - 2 * (h₀_fn z).re - ‖F₀_fn z‖ ^ 2 + ‖G₀_fn z‖ ^ 2
          ∀ᶠ z in 𝓝 (0 : Cn n), |R z| ≤ C_D * ‖z‖ ^ (2 * S'.K + 1) := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : Cn n) hρ_D] with z hz
        have hz_norm : ‖z - 0‖ ≤ ρ_D := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hJ_eq := hdec_0.2.2.2.2.1 z
        have hJ_rem := hdec_0.2.2.2.2.2.1 z hz_norm
        dsimp only at hJ_eq hJ_rem
        rw [S'.r_zero, zero_add, sub_zero] at hJ_eq
        rw [sub_zero] at hJ_rem
        have hsub :
            cplx S'.r z -
                Poly.toFn (Standard.Calculus.wirtTaylorPoly (2 * S'.K) (cplx S'.r) 0) z =
              ((S'.r z - 2 * (Poly.toFn (h 0) z).re -
                ‖Cn.mk fun j => Poly.toFn (F 0 j) z‖ ^ 2 +
                ‖Cn.mk fun j => Poly.toFn (G 0 j) z‖ ^ 2 : ℝ) : ℂ) := by
          rw [hJ_eq]
          push_cast
          ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hJ_rem
        exact hJ_rem
      have hK_gt : (Catlin.C87.Dq S'.r 0 q).toReal < ((2 * S'.K + 1 : ℕ) : ℝ) := by
        have hlt := S'.D_lt_two_mul_K_add_one
        change (Catlin.C87.Dq S'.r 0 q).toReal < (2 * S'.K : ℝ) + 1 at hlt
        push_cast
        exact hlt
      have hDq_I_le : W6.idealType I_ideal q ≤ ENNReal.ofReal (D / 2) := by
        have hc := W6.comparison S'.hq_pos hq_lt S'.zero_mem_U₀ S'.zero_mem_frontier
          S'.isDefiningOn hlevi_S' S'.Dq_lt_top hK_gt hh0_holo hF0_holo hG0_holo
          hh0_zero hF0_zero hG0_zero hdh0 hR_comp U₀_unit
        have hDq_eq_D : (Catlin.C87.Dq S'.r 0 q).toReal = D := by
          have h1 : S'.r = S.r ∘ U.symm := rfl
          rw [h1, hDq', ← hSD]
          rfl
        simpa [hDq_eq_D] using hc
      -- Step 6: Monotonicity and D_n(I) = 1 give ∏_{i=q}^n D_i(I) ≤ (D / 2)^(n - q) = T'
      have hDn_I : W6.idealType I_ideal n = 1 := by
        let h0_germ : W6.HoloGerm n :=
          W6.HoloGerm.ofHoloOn (Poly.toFn (h 0)) isOpen_univ (Set.mem_univ 0)
            hh0_holo.differentiable_toFn.differentiableOn
        have hh0_mem : h0_germ ∈ I_ideal := Ideal.subset_span (Or.inl rfl)
        let e_last : Cn n := Cn.e ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩
        have hev_rep : h0_germ.repFn =ᶠ[𝓝 (0 : Cn n)] Poly.toFn (h 0) :=
          W6.HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
        have hdAt_eq : dAt h0_germ.repFn 0 e_last = dAt (Poly.toFn (h 0)) 0 e_last := by
          rw [dAt_eq_dzDir, dAt_eq_dzDir]
          simp only [dzDir, hev_rep.fderiv_eq]
        have hd_ne : dAt h0_germ.repFn 0 e_last ≠ 0 := by
          rw [hdAt_eq, hdh0 e_last, hdS' e_last]
          simp [e_last, Cn.e, hc_ne]
        exact (W6.DnIdeal hI_sub).2 h0_germ hh0_mem ⟨e_last, hd_ne⟩
      have hstep6 : ∏ i ∈ Finset.Icc q n, W6.idealType I_ideal i ≤ ENNReal.ofReal T' := by
        have hn_mem : n ∈ Finset.Icc q n := Finset.mem_Icc.mpr ⟨S'.hq_le, le_rfl⟩
        rw [← Finset.mul_prod_erase (Finset.Icc q n) (fun i => W6.idealType I_ideal i) hn_mem,
          hDn_I, one_mul]
        have herase : (Finset.Icc q n).erase n = Finset.Icc q (n - 1) := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        rw [herase]
        calc ∏ i ∈ Finset.Icc q (n - 1), W6.idealType I_ideal i
            ≤ ∏ _i ∈ Finset.Icc q (n - 1), ENNReal.ofReal (D / 2) := by
              refine Finset.prod_le_prod fun i hi => ?_
              rw [Finset.mem_Icc] at hi
              exact (W6.monotone S'.hq_pos hi.1 (by omega) I_ideal).trans hDq_I_le
          _ = ENNReal.ofReal (D / 2) ^ (Finset.Icc q (n - 1)).card := Finset.prod_const _
          _ = ENNReal.ofReal (D / 2) ^ (n - q) := by
              congr 1
              rw [Nat.card_Icc]
              omega
          _ = ENNReal.ofReal T' := by
              have hD2_nn : 0 ≤ D / 2 := div_nonneg (by rw [← hSD]; exact S.D_nonneg) (by norm_num)
              exact (ENNReal.ofReal_pow hD2_nn (n - q)).symm
      -- Step 7: N + 1 ≤ T' contradicts N = ⌊T'⌋₊
      have hcontr : ((S'.N + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal T' := hstep4.trans hstep6
      have hT'_nn : 0 ≤ T' := by rw [← hST']; exact S.T'_nonneg
      have hSN_eq : S'.N = S.N := by
        have hD' : S'.D = S.D := by
          have h1 : S'.r = S.r ∘ U.symm := rfl
          simp [W6.thm34Setting.D, S', h1, hDq']
        simp [W6.thm34Setting.N, hD']
      have hle_real : (S.N : ℝ) + 1 ≤ T' := by
        have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcontr
        rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hT'_nn, hSN_eq] at hle'
        push_cast at hle'
        exact hle'
      have hlt_real : T' < (S.N : ℝ) + 1 := by
        rw [← hST']
        exact S.T'_lt_N_add_one
      linarith
  -- Translate the bound back from 0 to z₀ and deduce the normalizedFamily form
  obtain ⟨c_star, σ_star, U_star₀, hc_star, hσ_star, hU_star₀_open, h0_U_star₀, hU_star₀_sub,
      hbound₀⟩ := step1_bound
  let U_star : Set (Cn n) := (fun z : Cn n => z - z₀) ⁻¹' U_star₀
  have hfirst :
      ∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
        DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
        Set.MapsTo g (Metric.ball (0 : Cn q) σ) U_star →
        (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C₀) →
        (∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g 0 i‖) →
        c_star * σ ^ (2 * T' + ε) ≤
          sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ) := by
    intro σ hσ g hg_holo hg_maps hg_fd ⟨i, hi_mono, hi_ge⟩
    let g₀ : Cn q → Cn n := fun x => g x - z₀
    have hg₀_holo : DifferentiableOn ℂ g₀ (Metric.ball (0 : Cn q) σ) :=
      hg_holo.sub (differentiableOn_const z₀)
    have hg₀_maps : Set.MapsTo g₀ (Metric.ball (0 : Cn q) σ) U_star₀ :=
      fun x hx => hg_maps hx
    have hg₀_fd : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g₀ x‖ ≤ S.C₀ := by
      intro x hx
      have hdx : DifferentiableAt ℂ g x := hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
      have hfd_eq : fderiv ℂ g₀ x = fderiv ℂ g x := (hdx.hasFDerivAt.sub_const z₀).fderiv
      rw [hfd_eq]
      exact hg_fd x hx
    have hg₀_minor : W6.hasJacMinorGe g₀ 0 S.c₀ := by
      refine ⟨i, hi_mono, ?_⟩
      have hjac : holJacMatrix g₀ 0 = holJacMatrix g 0 := by
        ext r_idx c_idx
        have hd0 : DifferentiableAt ℂ g 0 :=
          hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ.1))
        have hdc : DifferentiableAt ℂ (fun y => g y r_idx) 0 :=
          (EuclideanSpace.proj (𝕜 := ℂ) r_idx).differentiableAt.comp 0 hd0
        have hsub_fd : HasFDerivAt (fun y => g y r_idx - z₀ r_idx)
            (fderiv ℝ (fun y => g y r_idx) 0) 0 :=
          (hdc.restrictScalars ℝ).hasFDerivAt.sub_const (z₀ r_idx)
        change dz c_idx (fun y => g y r_idx - z₀ r_idx) 0 = dz c_idx (fun y => g y r_idx) 0
        simp only [dz, dzDir, hsub_fd.fderiv]
      change S.c₀ ≤ ‖((holJacMatrix g₀ 0).submatrix i id).det‖
      rw [hjac]
      exact hi_ge
    have hres := hbound₀ σ hσ g₀ hg₀_holo hg₀_maps hg₀_fd hg₀_minor
    have himg : (fun x => |S.r (g₀ x)|) '' Metric.ball (0 : Cn q) σ =
        (fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ := by
      ext y
      simp [S, W6.thm34Setting.translate, W6.shiftedDefining, g₀]
    rw [hST', himg] at hres
    exact hres
  refine ⟨c_star, σ_star, U_star, hc_star, hσ_star,
    hU_star₀_open.preimage (continuous_id.sub continuous_const),
    by simpa [U_star] using h0_U_star₀, ?_, hfirst, ?_⟩
  · intro z hz
    have hz' : z - z₀ ∈ S.U₀ := hU_star₀_sub hz
    simpa [S, W6.thm34Setting.translate] using hz'
  · intro S_idx g_fam hfam hsub σ hσ hσ_le
    have hres := hfirst σ ⟨hfam.index_subset hσ, hσ_le⟩ (g_fam σ) (hfam.holo σ hσ)
      (fun x hx => hsub σ hσ hσ_le ⟨x, hx, rfl⟩) (hfam.fderiv_le σ hσ) (hfam.exists_minor σ hσ)
    rw [manifoldImage, Set.image_image]
    exact hres

end Catlin.C87
