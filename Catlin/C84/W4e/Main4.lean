import Mathlib
import Catlin.C84.W1a.MainTheorem
import Catlin.C84.W4e.Main3
import Catlin.C84.W4e.OrderBound
import Catlin.Cited.W4AnalyticIntersection
import Catlin.Cited.W4JetComposition
import Catlin.Cited.HolomorphicInverseFunction
import Catlin.Cited.Taylor
import Catlin.Cited.TaylorWirtinger
import Catlin.C87.W6a.OrdProps

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C84 Catlin.Standard.Calculus Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection Catlin.Cited Catlin.C87.W6

namespace Catlin.C84.W4

private def tailEmbed {n q : ℕ} (hqn : q ≤ n) : Fin q ↪ Fin n where
  toFun j := ⟨(n - q) + j.val, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega)

@[simp] private theorem tailEmbed_val {n q : ℕ} (hqn : q ≤ n) (j : Fin q) :
    (tailEmbed hqn j).val = (n - q) + j.val := rfl

private theorem coordEmbedCLM_tailEmbed_eq_tailEquiv {n q : ℕ} (hqn : q ≤ n) (ζ : Cn q) :
    coordEmbedCLM (tailEmbed hqn) ζ = (tailEquiv hqn ζ : Cn n) := by
  apply Cn.ext
  intro i
  by_cases hi : n - q ≤ i.val
  · let j : Fin q := ⟨i.val - (n - q), by omega⟩
    have hj : tailEmbed hqn j = i := Fin.ext (by rw [tailEmbed_val]; dsimp [j]; omega)
    rw [← hj, coordEmbedCLM_apply_embed]
    exact (tailEquiv_apply_ge hqn ζ j).symm
  · have hlt : i.val < n - q := Nat.lt_of_not_le hi
    have hne : ∀ j : Fin q, i ≠ tailEmbed hqn j := by
      intro j hj
      have hv := congrArg Fin.val hj
      rw [tailEmbed_val] at hv
      omega
    rw [coordEmbedCLM_apply_of_forall_ne (tailEmbed hqn) ζ hne, tailEquiv_apply_lt hqn ζ hlt]

private theorem monomWt_midxExtend_tailEmbed_lt_one {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (Λ : Weight n) {s : ℝ} (hs1 : 1 ≤ s)
    (hsm : (s : WithTop ℝ) ≤ Λ ⟨n - q, by omega⟩)
    {α' β' : Fin q → ℕ} (hdeg : (midxAbs α' + midxAbs β' : ℝ) < s) :
    Λ.monomWt (midxExtend (tailEmbed hqn) α') (midxExtend (tailEmbed hqn) β') < 1 := by
  have hs_pos : 0 < s := by linarith
  let idx : Fin n := ⟨n - q, by omega⟩
  have hrecip_le : Λ.recip idx ≤ s⁻¹ := by
    rw [Weight.recip_apply]
    have h1s : (1 : WithTop ℝ) ≤ (s : WithTop ℝ) := WithTop.coe_le_coe.mpr hs1
    simpa [wtRecip] using (wtRecip_le_wtRecip_iff h1s (Λ.one_le idx)).mpr hsm
  unfold Weight.monomWt Catlin.wt
  have hterm : ∀ i : Fin n,
      ((midxExtend (tailEmbed hqn) α' i : ℝ) + (midxExtend (tailEmbed hqn) β' i : ℝ)) *
          Λ.recip i ≤
        ((midxExtend (tailEmbed hqn) α' i : ℝ) + (midxExtend (tailEmbed hqn) β' i : ℝ)) *
          s⁻¹ := by
    intro i
    by_cases hi : n - q ≤ i.val
    · have hid : idx ≤ i := Fin.mk_le_mk.mpr hi
      have hri : Λ.recip i ≤ s⁻¹ := le_trans (Λ.antitone_recip hid) hrecip_le
      exact mul_le_mul_of_nonneg_left hri (by positivity)
    · have hlt : i.val < n - q := Nat.lt_of_not_le hi
      have hne : ∀ j : Fin q, i ≠ tailEmbed hqn j := by
        intro j hj
        have hv := congrArg Fin.val hj
        rw [tailEmbed_val] at hv
        omega
      rw [midxExtend_apply_of_forall_ne (tailEmbed hqn) α' hne,
        midxExtend_apply_of_forall_ne (tailEmbed hqn) β' hne]
      simp
  calc ∑ i : Fin n,
        ((midxExtend (tailEmbed hqn) α' i : ℝ) + (midxExtend (tailEmbed hqn) β' i : ℝ)) *
          Λ.recip i
      ≤ ∑ i : Fin n,
          ((midxExtend (tailEmbed hqn) α' i : ℝ) + (midxExtend (tailEmbed hqn) β' i : ℝ)) *
            s⁻¹ := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin n,
          ((midxExtend (tailEmbed hqn) α' i : ℝ) + (midxExtend (tailEmbed hqn) β' i : ℝ))) *
          s⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (midxAbs α' + midxAbs β' : ℝ) * s⁻¹ := by
        congr 1
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : Fin n, (midxExtend (tailEmbed hqn) α' i : ℝ)) = (midxAbs α' : ℝ) := by
          norm_cast
          exact midxAbs_midxExtend (tailEmbed hqn) α'
        have h2 : (∑ i : Fin n, (midxExtend (tailEmbed hqn) β' i : ℝ)) = (midxAbs β' : ℝ) := by
          norm_cast
          exact midxAbs_midxExtend (tailEmbed hqn) β'
        rw [h1, h2]
    _ < s * s⁻¹ := mul_lt_mul_of_pos_right hdeg (inv_pos.mpr hs_pos)
    _ = 1 := mul_inv_cancel₀ hs_pos.ne'

private theorem tail_norm_bound_of_wirt_zero {n q : ℕ} (hqn : q ≤ n)
    {r : Cn n → ℝ} {G : Cn n → Cn n} {s : ℝ} (hs1 : 1 ≤ s)
    (hsm : SmoothNear (fun w => cplx r (G w)) 0)
    (hvan : ∀ α' β' : Fin q → ℕ, midxAbs α' + midxAbs β' ≤ Nat.ceil s - 1 →
      wirt (midxExtend (tailEmbed hqn) α') (midxExtend (tailEmbed hqn) β')
        (fun w => cplx r (G w)) 0 = 0) :
    ∃ C > 0, ∀ᶠ ζ in 𝓝 (0 : Cn q),
      ‖cplx r (G (tailEquiv hqn ζ : Cn n))‖ ≤ C * ‖ζ‖ ^ s := by
  let N : ℕ := Nat.ceil s - 1
  have hceil_ge1 : 1 ≤ Nat.ceil s := Nat.one_le_ceil_iff.mpr (by linarith)
  have hN_succ : N + 1 = Nat.ceil s := Nat.sub_add_cancel hceil_ge1
  have hs_le_N1 : s ≤ (N + 1 : ℝ) := by
    have : (N + 1 : ℝ) = (Nat.ceil s : ℝ) := by exact_mod_cast hN_succ
    rw [this]
    exact Nat.le_ceil s
  let F : Cn n → ℂ := fun w => cplx r (G w)
  let g : Cn q → ℂ := fun ζ => F (coordEmbedCLM (tailEmbed hqn) ζ)
  obtain ⟨U, hU, h0U, hFU⟩ := hsm
  let L : Cn q →L[ℝ] Cn n := (coordEmbedCLM (tailEmbed hqn)).restrictScalars ℝ
  let Vq : Set (Cn q) := L ⁻¹' U
  have hVq : IsOpen Vq := hU.preimage L.continuous
  have h0Vq : (0 : Cn q) ∈ Vq := by simpa [Vq, L] using h0U
  have hg_cd : ContDiffOn ℝ (N + 1 : ℕ) g Vq :=
    (hFU.of_le (by simp)).comp L.contDiff.contDiffOn fun _ hw => hw
  have hpoly0 : wirtTaylorPoly N g 0 = 0 := by
    ext d
    rw [← Poly.biIdx_surj d]
    change Poly.zcoeff (wirtTaylorPoly N g 0) _ _ = 0
    rw [zcoeff_wirtTaylorPoly]
    split_ifs with hle
    · have hw_eq := wirt_comp_coordEmbedCLM (tailEmbed hqn)
        (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))
        hU (hFU.of_le (by simp)) (ζ := (0 : Cn q)) (by simpa using h0U)
      rw [map_zero] at hw_eq
      change wirt (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) g 0 = _ at hw_eq
      rw [hw_eq, hvan _ _ hle, zero_div]
    · simp
  have hbigO := wirtTaylorPoly_isBigO hVq h0Vq hg_cd
  rw [hpoly0] at hbigO
  simp only [Poly.toFn, Poly.zeval, map_zero, sub_zero] at hbigO
  obtain ⟨c, hc⟩ := hbigO.bound
  let C : ℝ := max c 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hc, Metric.ball_mem_nhds (0 : Cn q) one_pos] with ζ hζc hζ1
  rw [Metric.mem_ball, dist_zero_right] at hζ1
  have hg_eq : g ζ = cplx r (G (tailEquiv hqn ζ : Cn n)) := by
    dsimp [g, F]
    rw [coordEmbedCLM_tailEmbed_eq_tailEquiv]
  rw [← hg_eq]
  have hnorm_rhs : ‖‖ζ‖ ^ (N + 1)‖ = ‖ζ‖ ^ (N + 1) :=
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) (N + 1))
  rw [hnorm_rhs] at hζc
  have hrpow_le : ‖ζ‖ ^ (N + 1) ≤ ‖ζ‖ ^ s := by
    by_cases hζ0 : ‖ζ‖ = 0
    · rw [hζ0, zero_pow (Nat.succ_ne_zero N), Real.zero_rpow (by linarith)]
    · have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_ne (norm_nonneg ζ) (Ne.symm hζ0)
      rw [← Real.rpow_natCast ‖ζ‖ (N + 1)]
      exact Real.rpow_le_rpow_of_exponent_ge hζ_pos hζ1.le (by exact_mod_cast hs_le_N1)
  calc ‖g ζ‖ ≤ c * ‖ζ‖ ^ (N + 1) := hζc
    _ ≤ C * ‖ζ‖ ^ (N + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg (norm_nonneg ζ) (N + 1))
    _ ≤ C * ‖ζ‖ ^ s := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le

private theorem ord_le_ord_comp_smooth {d₁ d₂ : ℕ} {α : ℂ → Cn d₁}
    (hα_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ α U)
    (hα0 : α 0 = 0) {F : Cn d₁ → Cn d₂}
    (hF_sm : SmoothNear F 0) (hF0 : F 0 = 0) :
    ord α ≤ ord (F ∘ α) := by
  rw [ord_cn_eq]
  refine le_iInf fun k => ?_
  exact (ordProps.2.2.2.2.2 hα_diff hα0).1 (SmoothNear.coord hF_sm k) (by simp [hF0])

private theorem ord_tailEquiv_comp {n q : ℕ} (hqn : q ≤ n) (ηq : ℂ → Cn q) :
    ord (fun t => (tailEquiv hqn (ηq t) : Cn n)) = ord ηq := by
  rw [ord_cn_eq, ord_cn_eq]
  apply le_antisymm
  · refine le_iInf fun j => ?_
    refine iInf_le_of_le ⟨(n - q) + j.val, by omega⟩ ?_
    have hfun : (fun t => (tailEquiv hqn (ηq t) : Cn n) ⟨(n - q) + j.val, by omega⟩) =
        fun t => ηq t j := by
      funext t
      exact tailEquiv_apply_ge hqn (ηq t) j
    rw [hfun]
  · refine le_iInf fun i => ?_
    by_cases hi : n - q ≤ i.val
    · let j : Fin q := ⟨i.val - (n - q), by omega⟩
      have hfun : (fun t => (tailEquiv hqn (ηq t) : Cn n) i) = fun t => ηq t j := by
        funext t
        have hij : (⟨(n - q) + j.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
        rw [← hij, tailEquiv_apply_ge hqn (ηq t) j]
      rw [hfun]
      exact iInf_le _ j
    · have hlt : i.val < n - q := Nat.lt_of_not_le hi
      have hfun : (fun t => (tailEquiv hqn (ηq t) : Cn n) i) = 0 := by
        funext t
        exact tailEquiv_apply_lt hqn (ηq t) hlt
      rw [hfun, ordScalar_zero]
      exact le_top

private theorem smoothNear_of_differentiableOn_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (h0U : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) :
    SmoothNear f 0 := by
  have h1 : ContDiffOn ℂ ∞ f U :=
    ((hf.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).of_le le_top
  exact ⟨U, hU, h0U, h1.restrict_scalars ℝ⟩

/-- [c84:aux:W4-main-4] Clause (4) of Catlin 1984's Main Theorem: `m_{n + 1 - q}(z₀) ≤ Δ_q(bΩ, z₀)` for every `1 ≤ q ≤ n` along a Levi pseudoconvex boundary (Catlin 1984, p. 556). -/
theorem main4 ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsLocalDefining U₀ r)
    (hpsc : ∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z)
    (z₀ : Cn n) (hz₀ : z₀ ∈ U₀) (hr₀ : r z₀ = 0) :
    MainTheoremClause4 r z₀ := by
  intro q hq1 hqn
  have hn : 0 < n := isLocalDefining_pos_of_mem hdef hz₀
  let idx : Fin n := ⟨n - q, Nat.sub_lt hn (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)⟩
  set m : WithTop ℝ := multitype r z₀ idx
  suffices hmain_s : ∀ s : ℝ, 1 ≤ s → (s : WithTop ℝ) ≤ m →
      (s : WithTop ℝ) ≤ DAngeloType r z₀ q by
    cases hm : m with
    | top =>
      by_contra hlt
      have hlt' : DAngeloType r z₀ q < ⊤ := lt_top_iff_ne_top.mpr fun htop => hlt (by simp [htop])
      rcases WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt') with ⟨d, hd⟩
      have hs := hmain_s (max 1 (d + 1)) (le_max_left 1 (d + 1)) (by simp [hm])
      rw [← hd, WithTop.coe_le_coe] at hs
      linarith [le_max_right 1 (d + 1)]
    | coe m₀ =>
      have hm1 : (1 : ℝ) ≤ m₀ := by
        have h1 : (1 : WithTop ℝ) ≤ m := (multitype r z₀).one_le idx
        rw [hm] at h1
        exact WithTop.coe_le_coe.mp h1
      exact hmain_s m₀ hm1 (by simp [hm])
  intro s hs1 hsm
  -- Step 1: Construct a local holomorphic map G with G 0 = z₀, invertible DG(0), and
  -- |r(G(0, ζ))| ≤ C |ζ|^s near 0 ∈ ℂ^q.
  have step1 : ∃ (G : Cn n → Cn n) (U_G : Set (Cn n)) (C_r : ℝ),
      IsOpen U_G ∧ (0 : Cn n) ∈ U_G ∧ DifferentiableOn ℂ G U_G ∧ G 0 = z₀ ∧
      Function.Bijective (fderiv ℂ G 0) ∧ 0 < C_r ∧
      ∀ᶠ ζ in 𝓝 (0 : Cn q),
        ‖cplx r (G (tailEquiv hqn ζ : Cn n))‖ ≤ C_r * ‖ζ‖ ^ s := by
    let N_taylor : ℕ := Nat.ceil s - 1
    have hceil_ge1 : 1 ≤ Nat.ceil s := Nat.one_le_ceil_iff.mpr (by linarith)
    have hNtaylor_lt : (N_taylor : ℝ) < s := by
      have hlt : N_taylor < Nat.ceil s := Nat.sub_lt hceil_ge1 Nat.zero_lt_one
      exact Nat.lt_ceil.mp hlt
    by_cases hmn_fin : multitype r z₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < ⊤
    · obtain ⟨hdist, -⟩ := main3 hdef hpsc z₀ hz₀ hr₀
      obtain ⟨V₀, V₀', Φ₀, Ψ₀, hbi₀, hz₀V₀, hΦ₀, hA₀⟩ := hdist hn hmn_fin
      have h0V₀' : (0 : Cn n) ∈ V₀' := hbi₀.zero_mem_target hz₀V₀ hΦ₀
      have hΨ₀0 : Ψ₀ 0 = z₀ := hbi₀.inv_zero_eq hz₀V₀ hΦ₀
      have hΨ₀_bij : Function.Bijective (fderiv ℂ Ψ₀ 0) :=
        (fderiv_inv_of_holomorphic_inv hbi₀.isOpen_target hbi₀.isOpen_source
          hbi₀.holo_inv hbi₀.holo_to hbi₀.mapsTo_inv hbi₀.right_inv hbi₀.left_inv h0V₀').1
      have hvan : ∀ α' β' : Fin q → ℕ, midxAbs α' + midxAbs β' ≤ Nat.ceil s - 1 →
          wirt (midxExtend (tailEmbed hqn) α') (midxExtend (tailEmbed hqn) β')
            (fun w => cplx r (Ψ₀ w)) 0 = 0 := by
        intro α' β' hle
        have hdeg : (midxAbs α' + midxAbs β' : ℝ) < s := by
          have : (midxAbs α' + midxAbs β' : ℝ) ≤ (N_taylor : ℝ) := by exact_mod_cast hle
          linarith
        have hwt := monomWt_midxExtend_tailEmbed_lt_one hq1 hqn (multitype r z₀) hs1 hsm hdeg
        exact hA₀.2 _ _ hwt
      obtain ⟨C_r, hCr_pos, hCr_bnd⟩ :=
        tail_norm_bound_of_wirt_zero hqn hs1 hA₀.1 hvan
      exact ⟨Ψ₀, V₀', C_r, hbi₀.isOpen_target, h0V₀', hbi₀.holo_inv, hΨ₀0, hΨ₀_bij,
        hCr_pos, hCr_bnd⟩
    · obtain ⟨-, Φhat, Ψhat, hbi_hat, hvan_hat⟩ := main3 hdef hpsc z₀ hz₀ hr₀
      let N_map : ℕ := max 1 N_taylor
      have hNmap_ge1 : 1 ≤ N_map := le_max_left 1 N_taylor
      let G : Cn n → Cn n := fun w => z₀ + formalTruncMap N_map Ψhat w
      have hr_sm : SmoothNear r z₀ := ⟨U₀, hdef.isOpen, hz₀, hdef.smooth⟩
      obtain ⟨hG_diff, hG0, hG_bij, -, -⟩ :=
        w4JetComposition_formalTruncMap_comp hNmap_ge1 hr_sm hbi_hat.const_inv
          hbi_hat.symm.linear_isUnit
      have hG_sm : SmoothNear G 0 :=
        ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
          hG_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl⟩
      have hr_cplx_sm : SmoothNear (cplx r) (G 0) := by
        have hG0' : G 0 = z₀ := hG0
        rw [hG0']
        exact ⟨U₀, hdef.isOpen, hz₀, hdef.smooth.cplx⟩
      have hFG_sm : SmoothNear (fun w => cplx r (G w)) 0 :=
        SmoothNear.comp (f := cplx r) (G := G) hr_cplx_sm hG_sm
      have hvan : ∀ α' β' : Fin q → ℕ, midxAbs α' + midxAbs β' ≤ Nat.ceil s - 1 →
          wirt (midxExtend (tailEmbed hqn) α') (midxExtend (tailEmbed hqn) β')
            (fun w => cplx r (G w)) 0 = 0 := by
        intro α' β' hle
        have hdeg : (midxAbs α' + midxAbs β' : ℝ) < s := by
          have : (midxAbs α' + midxAbs β' : ℝ) ≤ (N_taylor : ℝ) := by exact_mod_cast hle
          linarith
        have hwt := monomWt_midxExtend_tailEmbed_lt_one hq1 hqn (multitype r z₀) hs1 hsm hdeg
        have hle_map : midxAbs (midxExtend (tailEmbed hqn) α') +
            midxAbs (midxExtend (tailEmbed hqn) β') ≤ N_map := by
          rw [midxAbs_midxExtend, midxAbs_midxExtend]
          exact le_trans hle (le_max_right 1 N_taylor)
        exact w4JetComposition_formalTruncMap_wirt_eq_zero hNmap_ge1 hr_sm hbi_hat.const_inv
          hbi_hat.symm.linear_isUnit hvan_hat hle_map hwt
      obtain ⟨C_r, hCr_pos, hCr_bnd⟩ :=
        tail_norm_bound_of_wirt_zero hqn hs1 hFG_sm hvan
      exact ⟨G, Set.univ, C_r, isOpen_univ, Set.mem_univ 0, hG_diff.differentiableOn,
        hG0, hG_bij, hCr_pos, hCr_bnd⟩
  obtain ⟨G, U_G, C_r, hUG_open, h0UG, hG_diff, hG0, hG_bij, hCr_pos, hG_bnd⟩ := step1
  -- Step 2: G is a biholomorphism near 0, so X := G(P ∩ V) is a q-dimensional complex submanifold.
  have step2 : ∃ (V V' : Set (Cn n)),
      Catlin.IsBiholomorphOn G V V' ∧ (0 : Cn n) ∈ V ∧
      IsComplexManifoldAt q
        (G '' ((Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection.tailSubspace n q : Set (Cn n)) ∩ V))
        z₀ := by
    obtain ⟨V, V', _, _, h0V, _, _, _, _, _, hBi, -⟩ :=
      holomorphicInverseFunction_local_bijective hUG_open h0UG hG_diff hG_bij
    exact ⟨V, V', hBi, h0V,
      isComplexManifoldAt_tailSubspace_biholomorph_image hqn hBi h0V hG0⟩
  obtain ⟨V, V', hBi, h0V, -⟩ := step2
  have hs_nn : 0 ≤ s := by linarith
  have hd_nonneg : ∀ (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n) (hι : Function.Injective ι),
      (s : WithTop ℝ) ≤ dangeloOne (fun w => r (z₀ + ι w)) := by
    intro ι hι
    -- Step 3: Nonconstant holomorphic curve γ in X ∩ (z₀ + ι(ℂ^{n-q+1})), lifted to γhat and ηq.
    have step3 : ∃ (γ : ℂ → Cn n) (γhat : ℂ → Cn (n + 1 - q)) (ηq : ℂ → Cn q),
        DifferentiableOn ℂ γ (disc 1) ∧ γ 0 = z₀ ∧ ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
        DifferentiableOn ℂ γhat (disc 1) ∧ γhat 0 = 0 ∧ ¬ (γhat =ᶠ[𝓝 (0 : ℂ)] 0) ∧
        DifferentiableOn ℂ ηq (disc 1) ∧ ηq 0 = 0 ∧ ¬ (ηq =ᶠ[𝓝 (0 : ℂ)] 0) ∧
        (∀ t ∈ disc 1, γ t = z₀ + ι (γhat t)) ∧
        (∀ t ∈ disc 1,
          (tailEquiv hqn (ηq t) : Cn n) ∈ V ∧ G (tailEquiv hqn (ηq t) : Cn n) = γ t) :=
      w4AnalyticIntersection_biholomorph_tailSubspace hqn hBi h0V hG0 ι hι
    obtain ⟨γ, γhat, ηq, hγ_diff, hγ0, hγ_nc, hγhat_diff, hγhat0, hγhat_nc,
      hηq_diff, hηq0, hηq_nc, hγ_eq, hηq_mem⟩ := step3
    -- Step 4: ν(γhat) = ν(γ - z₀) = ν(ηq), and 1 ≤ ν(ηq) < ⊤.
    have step4 : vanishOrderCurve γhat = vanishOrderCurve ηq ∧
        1 ≤ vanishOrderCurve ηq ∧ vanishOrderCurve ηq < ⊤ := by
      have hdisc_nhd : disc 1 ∈ 𝓝 (0 : ℂ) :=
        (isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)
      have hγsub_eq : (fun t => γ t - z₀) =ᶠ[𝓝 (0 : ℂ)] ι ∘ γhat :=
        Filter.eventually_of_mem hdisc_nhd fun t ht => by
          simp only [Function.comp_apply, hγ_eq t ht, add_sub_cancel_left]
      have hord_γ_γhat : ord γhat = ord (fun t => γ t - z₀) := by
        rw [ord_congr_cn hγsub_eq]
        apply le_antisymm
        · have hι_sm : SmoothNear (ι : Cn (n + 1 - q) → Cn n) 0 :=
            SmoothNear.of_contDiff (ι.toContinuousLinearMap.restrictScalars ℝ).contDiff 0
          exact ord_le_ord_comp_smooth
            ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos, hγhat_diff⟩ hγhat0
            hι_sm (map_zero ι)
        · obtain ⟨retrLin, hretr⟩ :=
            LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι)
          let retr : Cn n →L[ℂ] Cn (n + 1 - q) := retrLin.toContinuousLinearMap
          have hcomp_id : retr ∘ (ι ∘ γhat) = γhat := by
            funext t
            exact LinearMap.congr_fun hretr (γhat t)
          have hιγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
              DifferentiableOn ℂ (ι ∘ γhat) U :=
            ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos,
              ι.toContinuousLinearMap.differentiable.comp_differentiableOn hγhat_diff⟩
          have hretr_sm : SmoothNear (retr : Cn n → Cn (n + 1 - q)) 0 :=
            SmoothNear.of_contDiff (retr.restrictScalars ℝ).contDiff 0
          have hle := ord_le_ord_comp_smooth hιγ_diff (by simp [hγhat0])
            hretr_sm (map_zero retr)
          rwa [hcomp_id] at hle
      let tailCLM : Cn q →L[ℂ] Cn n :=
        (Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection.tailSubspace n q).subtypeL.comp
          (tailEquiv hqn).toContinuousLinearEquiv.toContinuousLinearMap
      let η : ℂ → Cn n := fun t => (tailEquiv hqn (ηq t) : Cn n)
      have hη_eq : η = tailCLM ∘ ηq := rfl
      have hη_diff : DifferentiableOn ℂ η (disc 1) :=
        hη_eq ▸ tailCLM.differentiable.comp_differentiableOn hηq_diff
      have hη0 : η 0 = 0 := by simp [η, hηq0]
      have hord_η : ord η = ord ηq := ord_tailEquiv_comp hqn ηq
      have hord_γ_η : ord (fun t => γ t - z₀) = ord η := by
        apply le_antisymm
        · rcases hBi with ⟨hV_open, hV'_open, _, hMapsG, Ψ, hΨ_diff, _, hLeft, _⟩
          have hz₀V' : z₀ ∈ V' := hG0 ▸ hMapsG h0V
          let V'' : Set (Cn n) := (fun u : Cn n => z₀ + u) ⁻¹' V'
          have hV''_open : IsOpen V'' := hV'_open.preimage (continuous_const.add continuous_id)
          have h0V'' : (0 : Cn n) ∈ V'' := by simpa [V''] using hz₀V'
          let F₂ : Cn n → Cn n := fun u => Ψ (z₀ + u)
          have hF₂_hol : DifferentiableOn ℂ F₂ V'' :=
            hΨ_diff.comp ((differentiable_const z₀).add differentiable_id).differentiableOn
              fun _ hu => hu
          have hF₂_sm : SmoothNear F₂ 0 :=
            ⟨V'', hV''_open, h0V'', hF₂_hol.contDiffOn_real hV''_open le_rfl⟩
          have hF₂0 : F₂ 0 = 0 := by
            change Ψ (z₀ + 0) = 0
            rw [add_zero, ← hG0, hLeft 0 h0V]
          have hγsub_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
              DifferentiableOn ℂ (fun t => γ t - z₀) U :=
            ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos,
              hγ_diff.sub (differentiableOn_const z₀)⟩
          have hcomp_eq : F₂ ∘ (fun t => γ t - z₀) =ᶠ[𝓝 (0 : ℂ)] η :=
            Filter.eventually_of_mem hdisc_nhd fun t ht => by
              change Ψ (z₀ + (γ t - z₀)) = η t
              rw [add_sub_cancel, ← (hηq_mem t ht).2, hLeft (η t) (hηq_mem t ht).1]
          have hle := ord_le_ord_comp_smooth hγsub_diff (by simp [hγ0]) hF₂_sm hF₂0
          rwa [ord_congr_cn hcomp_eq] at hle
        · let F₁ : Cn n → Cn n := fun w => G w - z₀
          have hF₁_hol : DifferentiableOn ℂ F₁ V :=
            (IsBiholomorphOn.differentiableOn hBi).sub (differentiableOn_const z₀)
          have hF₁_sm : SmoothNear F₁ 0 :=
            ⟨V, IsBiholomorphOn.isOpen_source hBi, h0V,
              hF₁_hol.contDiffOn_real (IsBiholomorphOn.isOpen_source hBi) le_rfl⟩
          have hF₁0 : F₁ 0 = 0 := by simp [F₁, hG0]
          have hcomp_eq : F₁ ∘ η =ᶠ[𝓝 (0 : ℂ)] (fun t => γ t - z₀) :=
            Filter.eventually_of_mem hdisc_nhd fun t ht => by
              change G (η t) - z₀ = γ t - z₀
              rw [(hηq_mem t ht).2]
          have hle := ord_le_ord_comp_smooth
            ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos, hη_diff⟩ hη0 hF₁_sm hF₁0
          rwa [ord_congr_cn hcomp_eq] at hle
      have hord_eq : vanishOrderCurve γhat = vanishOrderCurve ηq := by
        change ord γhat = ord ηq
        rw [hord_γ_γhat, hord_γ_η, hord_η]
      have hge1 : 1 ≤ vanishOrderCurve ηq := one_le_vanishOrderCurve_of_eq_zero hηq0
      have hlt_top : vanishOrderCurve ηq < ⊤ := by
        have hex_coord : ∃ j : Fin q, ¬ ((fun t => ηq t j) =ᶠ[𝓝 (0 : ℂ)] 0) := by
          by_contra hall
          push Not at hall
          apply hηq_nc
          refine (Filter.eventually_all.mpr hall).mono fun t ht => ?_
          exact Cn.ext fun j => ht j
        obtain ⟨j, hj_nc⟩ := hex_coord
        have hj_diff : DifferentiableOn ℂ (fun t => ηq t j) (disc 1) :=
          (EuclideanSpace.proj j : Cn q →L[ℂ] ℂ).differentiable.comp_differentiableOn hηq_diff
        have hj_lt : ord (fun t => ηq t j) < ⊤ :=
          ord_lt_top_of_holomorphic_nonconst one_pos hj_diff
            (fun h0 => hj_nc (by filter_upwards [h0] with t ht; simpa [hηq0] using ht))
        have hle_j : vanishOrderCurve ηq ≤ vanishOrder1 (fun t => ηq t j) := iInf_le _ j
        exact lt_of_le_of_lt hle_j hj_lt
      exact ⟨hord_eq, hge1, hlt_top⟩
    -- Step 5: Order bound gives Δ_1(r ∘ (z₀ + ι), 0) ≥ s.
    have step5 : (s : WithTop ℝ) ≤ dangeloOne (fun w => r (z₀ + ι w)) := by
      obtain ⟨hord_eq, hge1, hlt_top⟩ := step4
      obtain ⟨k, hk_eq⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
      have hk1 : 1 ≤ k := by
        have : (1 : ℕ∞) ≤ (k : ℕ∞) := le_trans hge1 (le_of_eq hk_eq.symm)
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hs_pos : 0 < s := by linarith
      obtain ⟨C_η, δ_η, hCη_pos, hδη_pos, hη_bnd⟩ :=
        (ordProps.2.2.2.2.2 ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos, hηq_diff⟩
          hηq0).2 k (le_of_eq hk_eq)
      let h : ℂ → ℂ := fun t => (r (z₀ + ι (γhat t)) : ℂ)
      have hcurve_diff : DifferentiableOn ℂ (fun t => z₀ + ι (γhat t)) (disc 1) :=
        (differentiableOn_const z₀).add
          (ι.toContinuousLinearMap.differentiable.comp_differentiableOn hγhat_diff)
      have hcurve_sm : SmoothNear (fun t => z₀ + ι (γhat t)) 0 :=
        smoothNear_of_differentiableOn_complex (isOpen_disc 1) (zero_mem_disc.mpr one_pos)
          hcurve_diff
      have hr_cplx_sm : SmoothNear (cplx r) (z₀ + ι (γhat 0)) := by
        rw [hγhat0, map_zero, add_zero]
        exact ⟨U₀, hdef.isOpen, hz₀, hdef.smooth.cplx⟩
      have hh_sm : SmoothNear h 0 :=
        SmoothNear.comp (f := cplx r) (G := fun t => z₀ + ι (γhat t)) hr_cplx_sm hcurve_sm
      have hηq_cont0 : ContinuousAt ηq 0 :=
        (hηq_diff.differentiableAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))).continuousAt
      have hηq_tend : Filter.Tendsto ηq (𝓝 (0 : ℂ)) (𝓝 (0 : Cn q)) := by
        simpa [hηq0] using hηq_cont0.tendsto
      have hbnd_h : ∀ᶠ t in 𝓝 (0 : ℂ), ‖h t‖ ≤ (C_r * C_η ^ s) * ‖t‖ ^ (s * (k : ℝ)) := by
        have hdisc1 : disc 1 ∈ 𝓝 (0 : ℂ) := (isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)
        have hdiscδη : disc δ_η ∈ 𝓝 (0 : ℂ) := (isOpen_disc δ_η).mem_nhds (zero_mem_disc.mpr hδη_pos)
        filter_upwards [hdisc1, hdiscδη, hηq_tend.eventually hG_bnd] with t ht1 htδη hGt
        have ht_eq : h t = cplx r (G (tailEquiv hqn (ηq t) : Cn n)) := by
          dsimp only [h, cplx]
          rw [← hγ_eq t ht1, (hηq_mem t ht1).2]
        rw [ht_eq]
        have hη_t : ‖ηq t‖ ≤ C_η * ‖t‖ ^ k := hη_bnd t htδη
        have hrpow_η : ‖ηq t‖ ^ s ≤ C_η ^ s * ‖t‖ ^ (s * (k : ℝ)) := by
          calc ‖ηq t‖ ^ s
              ≤ (C_η * ‖t‖ ^ k) ^ s :=
                Real.rpow_le_rpow (norm_nonneg _) hη_t hs_pos.le
            _ = C_η ^ s * (‖t‖ ^ k) ^ s :=
                Real.mul_rpow hCη_pos.le (pow_nonneg (norm_nonneg _) k)
            _ = C_η ^ s * (‖t‖ ^ (k : ℝ)) ^ s := by rw [Real.rpow_natCast]
            _ = C_η ^ s * ‖t‖ ^ ((k : ℝ) * s) := by
                rw [← Real.rpow_mul (norm_nonneg _)]
            _ = C_η ^ s * ‖t‖ ^ (s * (k : ℝ)) := by rw [mul_comm (k : ℝ) s]
        calc ‖cplx r (G (tailEquiv hqn (ηq t) : Cn n))‖
            ≤ C_r * ‖ηq t‖ ^ s := hGt
          _ ≤ C_r * (C_η ^ s * ‖t‖ ^ (s * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow_η hCr_pos.le
          _ = (C_r * C_η ^ s) * ‖t‖ ^ (s * (k : ℝ)) := by ring
      have hord_bnd := orderBound hh_sm (mul_pos hs_pos hk_pos) hbnd_h
      have hγhat_nonconst : IsNonconstHolCurve0 γhat :=
        ⟨⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos, hγhat_diff⟩, hγhat0, hγhat_nc⟩
      have hle_do := le_dangeloOne (fun w => r (z₀ + ι w)) hγhat_nonconst
      have hratio_ge : (s : WithTop ℝ) ≤
          ennrealToWithTopReal
            (((vanishOrder1 h : ℕ∞) : ℝ≥0∞) / ((vanishOrderCurve γhat : ℕ∞) : ℝ≥0∞)) := by
        rw [hord_eq, ← hk_eq]
        cases hv : vanishOrder1 h with
        | top =>
          change (s : WithTop ℝ) ≤ ennrealToWithTopReal (⊤ / (k : ℝ≥0∞))
          rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k), ennrealToWithTopReal_top]
          exact le_top
        | coe d =>
          rw [hv] at hord_bnd
          change ((s * (k : ℝ) : ℝ) : WithTop ℝ) ≤ ennrealToWithTopReal (d : ℝ≥0∞) at hord_bnd
          rw [ennrealToWithTopReal_natCast] at hord_bnd
          have hsk_mul : s * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hord_bnd
          have hsk_le : s ≤ (d : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hsk_mul
          change (s : WithTop ℝ) ≤ ennrealToWithTopReal ((d : ℝ≥0∞) / (k : ℝ≥0∞))
          have hdiv_eq : (d : ℝ≥0∞) / (k : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) / (k : ℝ)) := by
            rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_natCast k,
              ENNReal.ofReal_div_of_pos hk_pos]
          rw [hdiv_eq, ennrealToWithTopReal_ofReal (div_nonneg (Nat.cast_nonneg d) hk_pos.le)]
          exact WithTop.coe_le_coe.mpr hsk_le
      exact le_trans hratio_ge hle_do
    exact step5
  have hq_cond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  rw [DAngeloType, ← ennrealToWithTopReal_ofReal hs_nn, ennrealToWithTopReal_le_iff]
  simp only [dangeloENNReal, hq_cond, and_self, ↓reduceIte]
  rw [← ennrealToWithTopReal_ofReal hs_nn] at hd_nonneg
  have h_ofReal : ∀ (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n) (hι : Function.Injective ι),
      ENNReal.ofReal s ≤ dangeloOneENNReal (fun w => r (z₀ + ι w)) := by
    intro ι hι
    exact ennrealToWithTopReal_le_iff.mp (hd_nonneg ι hι)
  exact le_iInf₂ h_ofReal

end Catlin.C84.W4
