import Catlin.C87.W8a.Strip
import Catlin.C87.W8a.HqElementary
import Catlin.C87.W8b.AssemblyConstants
import Catlin.C87.W8b.SeparatedNet
import Catlin.C87.W8b.ScaleFacts

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87.W8

private theorem leviAt_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℝ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) (u v : Cn n) :
    leviAt (cplx f) z u v = leviAt (cplx g) z u v := by
  obtain ⟨U, hfg, hU, hzU⟩ := eventually_nhds_iff.mp h
  simp only [leviAt_def]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hdzbar : dzbar k (cplx f) =ᶠ[nhds z] dzbar k (cplx g) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun y hy => ?_⟩
    have hfc : cplx f =ᶠ[nhds y] cplx g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU.mem_nhds hy, fun w hw => by simp [cplx, hfg w hw]⟩
    exact dzbar_congr_of_eventuallyEq hfc k
  rw [dz_congr_of_eventuallyEq hdzbar j]

private theorem Hq_eq_zero_of_eventuallyEq_zero {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    {f : Cn n → ℝ} {z : Cn n} (h : f =ᶠ[nhds z] (0 : Cn n → ℝ)) (φ : FormFiber n p q) :
    Hq G f z φ = 0 := by
  have hmat : leviMatrixAt f (canonicalFrame G) z = 0 := by
    ext j k
    simp only [leviMatrixAt, Matrix.of_apply, Matrix.zero_apply]
    rw [leviAt_congr_of_eventuallyEq h]
    have hdzbar : ∀ b : Fin n, dzbar b (cplx (0 : Cn n → ℝ)) = 0 := by
      intro b
      funext y
      exact dzbar_const b 0 y
    have hdz : ∀ a : Fin n, dz a (0 : Cn n → ℂ) z = 0 := fun a => dz_const a 0 z
    simp [leviAt_def, hdzbar, hdz]
  change HqOfMatrix (leviMatrixAt f (canonicalFrame G) z) (frameCoeff (canonicalFrame G) φ) = 0
  rw [hmat]
  simp [HqOfMatrix]

private theorem HqGe_zero_of_eventuallyEq_zero {n : ℕ} {S : Setting n} (M : MetricData S)
    {f : Cn n → ℝ} {z : Cn n} (h : f =ᶠ[nhds z] (0 : Cn n → ℝ)) :
    M.HqGe f z 0 := by
  intro p φ
  rw [zero_mul, Hq_eq_zero_of_eventuallyEq_zero (M.G z) h φ]

private theorem Hq_add_of_contDiffOn {n p : ℕ} {S : Setting n} (M : MetricData S)
    {z : Cn n} (hz : z ∈ S.U₀) {O₁ O₂ : Set (Cn n)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hz₁ : z ∈ O₁) (hz₂ : z ∈ O₂) {lam mu : Cn n → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam O₁) (hmu : ContDiffOn ℝ ∞ mu O₂)
    (φ : FormFiber n p S.q) :
    Hq (M.G z) (lam + mu) z φ = Hq (M.G z) lam z φ + Hq (M.G z) mu z φ := by
  exact (HqElementary S.hq_pos S.hq_le (M.posDef_on_U₀ hz)
    ⟨O₁, hO₁, hz₁, hlam.of_le (by simp)⟩ ⟨O₂, hO₂, hz₂, hmu.of_le (by simp)⟩
    (le_refl (0 : ℝ))).1.1 p φ

private theorem Hq_finset_sum {n p : ℕ} {ι : Type*} {S : Setting n} (M : MetricData S)
    {z : Cn n} (hz : z ∈ S.U₀) {O : Set (Cn n)} (hO : IsOpen O) (hzO : z ∈ O)
    (s : Finset ι) (lam : ι → Cn n → ℝ) (hlam : ∀ i ∈ s, ContDiffOn ℝ ∞ (lam i) O)
    (φ : FormFiber n p S.q) :
    Hq (M.G z) (∑ i ∈ s, lam i) z φ = ∑ i ∈ s, Hq (M.G z) (lam i) z φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Hq_eq_zero_of_eventuallyEq_zero (M.G z) Filter.EventuallyEq.rfl φ
  | insert a s ha ih =>
    have hlam_a : ContDiffOn ℝ ∞ (lam a) O := hlam a (Finset.mem_insert_self a s)
    have hlam_s : ∀ i ∈ s, ContDiffOn ℝ ∞ (lam i) O :=
      fun i hi => hlam i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiffOn ℝ ∞ (∑ i ∈ s, lam i) O := by
      have heq : (∑ i ∈ s, lam i) = (fun x => ∑ i ∈ s, lam i x) := by
        funext x; simp
      rw [heq]
      exact ContDiffOn.sum fun i hi => hlam_s i hi
    have hfun : (∑ i ∈ insert a s, lam i) = lam a + ∑ i ∈ s, lam i := by
      funext w
      simp [Finset.sum_insert ha]
    rw [hfun, Hq_add_of_contDiffOn M hz hO hO hzO hzO hlam_a hsum_cd φ, ih hlam_s,
      Finset.sum_insert ha]

private theorem HqGe_cl_v {n : ℕ} {S : Setting n} {M : MetricData S}
    {ρ_π C_b C_v C_star c_star : ℝ} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    {O : Set (Cn n)} {lam : Cn n → ℝ}
    (hC_v : 0 ≤ C_v) (hδ : 0 < δ)
    (hw : IsThm91LocalWeight S M ρ_π C_b C_v C_star c_star a δ P O lam)
    {z : Cn n} (hz : z ∈ closure S.Ω ∩ S.U₀) :
    M.HqGe lam z (-(S.q : ℝ) * C_v * (δ ^ 5)⁻¹) := by
  have hC : 0 ≤ C_v * (δ ^ 5)⁻¹ := mul_nonneg hC_v (inv_nonneg.mpr (pow_nonneg hδ.le 5))
  have hel := (HqElementary S.hq_pos S.hq_le (M.posDef_on_U₀ hz.2)
    ⟨O, hw.isOpen_O, hw.closure_inter_sub_O hz, hw.smooth_lam.of_le (by simp)⟩
    ⟨O, hw.isOpen_O, hw.closure_inter_sub_O hz, hw.smooth_lam.of_le (by simp)⟩
    (le_refl (0 : ℝ))).2.1 hC (fun v => by
      simpa [MetricData.normSq, mul_assoc] using hw.cl_v z hz v)
  simpa [mul_assoc] using hel

private theorem step11_coeff_bound {n : ℕ} {S : Setting n} {M : MetricData S} {T : ℕ}
    {K : LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}
    (ac : assemblyConstants S M T K V_s s₀)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) ac.s₁)
    {l : ℕ} (hl2 : 2 ≤ l) (hlL : l ≤ ac.L) :
    ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ ≤
      (ac.c_star / 2) * (ac.rho l s ^ 4)⁻¹ := by
  have hlists : lists n S.q T := lists.ofSetting S ac.sysSupply.two_le_T
  have hsf := scaleFacts hlists
  have hA_step : scaleBeta T n * expA n S.q T (l - 1) ≤ expA n S.q T l :=
    hsf.2.2.1.2.1 l hl2 hlL
  have hA_pos : 1 ≤ expA n S.q T (l - 1) :=
    one_le_expA ac.sysSupply.one_le_T (l - 1)
  have hbeta4 : 4 ≤ scaleBeta T n :=
    four_le_scaleBeta ac.sysSupply.two_le_T S.one_le_n
  have hexp : 5 * expA n S.q T (l - 1) + 3 ≤ 4 * expA n S.q T l := by
    have h1 : 4 * (scaleBeta T n * expA n S.q T (l - 1)) ≤ 4 * expA n S.q T l :=
      Nat.mul_le_mul_left 4 hA_step
    have h2 : 16 * expA n S.q T (l - 1) ≤ 4 * (scaleBeta T n * expA n S.q T (l - 1)) := by
      nlinarith
    omega
  have hpow_le : ac.rho l s ^ 4 * (ac.rho (l - 1) s ^ 5)⁻¹ ≤ s ^ 3 := by
    change rhoScale n S.q T s l ^ 4 * (rhoScale n S.q T s (l - 1) ^ 5)⁻¹ ≤ s ^ 3
    rw [rhoScale_eq_pow, rhoScale_eq_pow, ← pow_mul, ← pow_mul,
      mul_comm (expA n S.q T l) 4, mul_comm (expA n S.q T (l - 1)) 5,
      ← pow_sub₀ s hs.1.ne' (by omega : 5 * expA n S.q T (l - 1) ≤ 4 * expA n S.q T l)]
    exact pow_le_pow_of_le_one hs.1.le (hs.2.trans ac.s₁_lt_one.le) (by omega)
  have hs3 : s ^ 3 ≤ ac.c_star / (2 * ac.C_L) :=
    (pow_le_pow_left₀ hs.1.le hs.2 3).trans ac.s₁_pow_three_le
  have hCL_pos : 0 < ac.C_L := ac.C_L_pos
  have hmul : ac.C_l (l - 1) * (ac.rho l s ^ 4 * (ac.rho (l - 1) s ^ 5)⁻¹) ≤ ac.c_star / 2 := by
    calc ac.C_l (l - 1) * (ac.rho l s ^ 4 * (ac.rho (l - 1) s ^ 5)⁻¹)
        ≤ ac.C_L * (ac.c_star / (2 * ac.C_L)) := by
          exact mul_le_mul (ac.C_l_mono (by omega : l - 1 ≤ ac.L))
            (hpow_le.trans hs3)
            (mul_nonneg (pow_nonneg (rhoScale_nonneg hs.1.le l) 4)
              (inv_nonneg.mpr (pow_nonneg (rhoScale_nonneg hs.1.le (l - 1)) 5)))
            hCL_pos.le
      _ = ac.c_star / 2 := by
          field_simp [hCL_pos.ne']
  have hrho4_pos : 0 < ac.rho l s ^ 4 := pow_pos (rhoScale_pos hs.1 l) 4
  have hmul' := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr hrho4_pos).le
  have hlhs : ac.C_l (l - 1) * (ac.rho l s ^ 4 * (ac.rho (l - 1) s ^ 5)⁻¹) * (ac.rho l s ^ 4)⁻¹ =
      ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ := by
    calc ac.C_l (l - 1) * (ac.rho l s ^ 4 * (ac.rho (l - 1) s ^ 5)⁻¹) * (ac.rho l s ^ 4)⁻¹
        = ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ * (ac.rho l s ^ 4 * (ac.rho l s ^ 4)⁻¹) := by
          ring
      _ = ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ := by
          rw [mul_inv_cancel₀ hrho4_pos.ne', mul_one]
  rwa [hlhs] at hmul'

/-- [c87:aux:W8-assembly] Finite inductive assembly of local weights into a smooth bounded function `g_s` with `H_q(g_s) ≥ P(s)` along the collar strip over `W`. -/
theorem assembly {n : ℕ} {S : Setting n} {M : MetricData S} {T : ℕ}
    {K : LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}
    (ac : assemblyConstants S M T K V_s s₀)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) ac.s₁) :
    ∃ (O_s : Set (Cn n)) (g_s : Cn n → ℝ),
      IsOpen O_s ∧
      closure S.Ω ∩ S.U₀ ⊆ O_s ∧
      ContDiffOn ℝ ∞ g_s O_s ∧
      (∀ z ∈ closure S.Ω ∩ S.U₀, |g_s z| ≤ ac.M_L) ∧
      (∀ z ∈ closure S.Ω ∩ S.U₀, M.HqGe g_s z (-ac.C_L * (ac.rho_L s ^ 5)⁻¹)) ∧
      (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W → -(ac.rho_L s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        M.HqGe g_s z (ac.P s)) := by
  classical
  have hs_s0 : s ∈ Set.Ioc 0 s₀ := ac.mem_Ioc_s₀_of_le_s₁ hs
  have hs_Ioo : s ∈ Set.Ioo 0 1 := ⟨hs.1, hs.2.trans_lt ac.s₁_lt_one⟩
  have hlists : lists n S.q T := lists.ofSetting S ac.sysSupply.two_le_T
  have hsf := scaleFacts hlists
  let Inv : ℕ → Prop := fun l =>
    ∃ (O : Set (Cn n)) (g : Cn n → ℝ) (E : Set (Cn n))
      (γ : Cn n → ℕ) (Θ : Cn n → _root_.List ℝ),
      IsOpen O ∧
      closure S.Ω ∩ S.U₀ ⊆ O ∧
      ContDiffOn ℝ ∞ g O ∧
      (∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ g z ∧ g z ≤ ((l - 1 : ℕ) : ℝ) * ac.D * ac.C_b) ∧
      (l = 1 → ∀ z ∈ closure S.Ω ∩ S.U₀, M.HqGe g z 0) ∧
      (2 ≤ l → ∀ z ∈ closure S.Ω ∩ S.U₀,
        M.HqGe g z (-ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹)) ∧
      (2 ≤ l → ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W \ E → -(ac.rho (l - 1) s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        M.HqGe g z (ac.P s)) ∧
      E ⊆ ac.W ∧
      (l = 1 → E = ac.W) ∧
      (∀ p ∈ E,
        ac.sysSupply.Sys s (γ p) p (Θ p) ∧
        γ p ≤ l - 1 ∧
        (l ≤ ac.L → Θ p ≤ thetaAt n S.q T l)) ∧
      (l = ac.L + 1 → E = ∅)
  have step1 : Inv 1 := by
    let Θ₀ : Cn n → _root_.List ℝ := fun p =>
      if hp : p ∈ ac.W then ac.sysSupply.chooseSys0 hs_s0 (ac.W_sub_frontier_inter_V_s hp) else []
    refine ⟨S.U₀, (0 : Cn n → ℝ), ac.W, fun _ => 0, Θ₀,
      S.isOpen_U₀, Set.inter_subset_right, contDiffOn_const, ?_, ?_, ?_, ?_,
      Set.Subset.rfl, fun _ => rfl, ?_, ?_⟩
    · intro z _
      simp
    · intro _ z _
      exact HqGe_zero_of_eventuallyEq_zero M Filter.EventuallyEq.rfl
    · intro h2
      omega
    · intro h2
      omega
    · intro p hpW
      have hpV : p ∈ frontier S.Ω ∩ V_s := ac.W_sub_frontier_inter_V_s hpW
      have hΘeq : Θ₀ p = ac.sysSupply.chooseSys0 hs_s0 hpV := by simp [Θ₀, hpW]
      refine ⟨?_, Nat.zero_le _, ?_⟩
      · rw [hΘeq]
        exact ac.sysSupply.chooseSys0_spec hs_s0 hpV
      · intro _
        rw [hΘeq]
        exact ac.sysSupply.chooseSys0_le_thetaFirst hs_s0 hpV
    · intro h1
      have hL := ac.one_le_L
      omega
  have step_ind : ∀ l : ℕ, 1 ≤ l → l ≤ ac.L → Inv l → Inv (l + 1) := by
    intro l hl1 hlL hInv
    obtain ⟨O, g, E, γ, Θ, hO_open, hO_sub, hg_cd, hI1_bd, hI1_hq1, hI1_hq, hI2,
      hE_W, hE_1, hI3, _⟩ := hInv
    let S_l : Set (Cn n) := {p ∈ E | Θ p = thetaAt n S.q T l}
    let K_l : Set (Cn n) := closure S_l
    let σ : ℝ := ac.c_star * ac.rho l s / 8
    have hρ_pos : 0 < ac.rho l s := rhoScale_pos hs.1 l
    have hρ_le_s : ac.rho l s ≤ s := (hsf.2.2.1.2.2.2 s hs_Ioo).2.1 l hl1 hlL
    have hρ_le_s1 : ac.rho l s ≤ ac.s₁ := hρ_le_s.trans hs.2
    have hρ_le_dK : ac.rho l s ≤ ac.δ_K := hρ_le_s1.trans ac.s₁_le_δ_K
    have hσ_pos : 0 < σ := by
      dsimp [σ]
      exact div_pos (mul_pos ac.thm91Consts.c_star_pos hρ_pos) (by norm_num)
    have step2 : ∃ (N : ℕ) (a : Fin N → Cn n),
        (S_l = ∅ → N = 0) ∧
        (∀ i : Fin N, a i ∈ S_l) ∧
        (∀ i j : Fin N, i ≠ j → σ ≤ ‖a i - a j‖) ∧
        (∀ b ∈ K_l, ∃ i : Fin N, ‖b - a i‖ ≤ σ) ∧
        (∀ {ρ_out : ℝ}, 0 < ρ_out → ∀ z : Cn n,
          (((Finset.univ : Finset (Fin N)).filter (fun i => ‖z - a i‖ < ρ_out)).card : ℝ) ≤
            ((2 * ρ_out + σ) / σ) ^ (2 * n)) := by
      have hSl_sub : S_l ⊆ Metric.ball S.z₀ (4 * ac.η) :=
        fun p hp => ac.W_sub_ball_four_η (hE_W hp.1)
      exact separatedNet (by linarith [ac.η_pos] : 0 < 4 * ac.η) hσ_pos hSl_sub
    obtain ⟨N, a, hN_empty, ha_mem, ha_sep, ha_cov, ha_ovl⟩ := step2
    have step3 : ∀ i : Fin N, ∃ (O_i : Set (Cn n)) (lam_i : Cn n → ℝ),
        IsThm91LocalWeight S M ac.ρ_π ac.C_b ac.C_v ac.C_star ac.c_star
          (a i) (ac.rho l s) (ac.sysSupply.dropSet s (γ (a i)) (thetaAt n S.q T l))
          O_i lam_i := by
      intro i
      have hai_E : a i ∈ E := (ha_mem i).1
      have hai_Θ : Θ (a i) = thetaAt n S.q T l := (ha_mem i).2
      have hI3_i := hI3 (a i) hai_E
      have hsys_i : ac.sysSupply.Sys s (γ (a i)) (a i) (thetaAt n S.q T l) := by
        simpa [hai_Θ] using hI3_i.1
      have hγ_lt : γ (a i) < ac.sysSupply.G := by
        change γ (a i) < ac.L
        exact lt_of_le_of_lt hI3_i.2.1 (Nat.sub_lt hl1 zero_lt_one |>.trans_le hlL)
      have ha_half : a i ∈ frontier S.Ω ∩ Metric.ball S.z₀ (ac.ρ_π / 2) :=
        ac.W_sub_frontier_inter_half_collar (hE_W hai_E)
      have hδ_Ioc : ac.rho l s ∈ Set.Ioc 0 ac.δ_K := ⟨hρ_pos, hρ_le_dK⟩
      have hP_sub : ac.sysSupply.dropSet s (γ (a i)) (thetaAt n S.q T l) ⊆ frontier S.Ω :=
        ac.sysSupply.dropSet_sub_frontier s (γ (a i)) (thetaAt n S.q T l)
      have hdatum : LWData S K (a i) (ac.rho l s)
          (ac.sysSupply.dropSet s (γ (a i)) (thetaAt n S.q T l)) :=
        ac.sysSupply.datum hs_s0 hγ_lt hsys_i
      exact ac.thm91Consts.exists_weight ha_half hδ_Ioc hP_sub hdatum
    choose O_i lam_i hloc using step3
    -- Step 4: define T_i, R_i, F_l, E_{l+1}, O^{(l)}, g_l
    let T_i : Fin N → Set (Cn n) := fun i =>
      {p ∈ ac.W | ∃ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z = p ∧ -(ac.rho l s ^ 5) ≤ S.r z ∧ S.r z ≤ 0 ∧ ¬ M.HqGe (lam_i i) z 0}
    let R_i : Fin N → Set (Cn n) := fun i =>
      {p ∈ ac.W | ∃ z ∈ closure S.Ω ∩ Metric.ball (a i) (ac.c_star * ac.rho l s),
        S.pi z = p ∧ -(ac.rho l s ^ 5) ≤ S.r z ∧ S.r z ≤ 0 ∧
          ¬ M.HqGe (lam_i i) z (ac.c_star * (ac.rho l s ^ 4)⁻¹)}
    let F_l : Set (Cn n) :=
      {p ∈ E | ∀ b ∈ K_l, ac.c_star * ac.rho l s / 4 ≤ ‖p - b‖}
    let E_next : Set (Cn n) := F_l ∪ (⋃ i : Fin N, R_i i) ∪ (⋃ i : Fin N, T_i i)
    let O_next : Set (Cn n) := O ∩ ⋂ i : Fin N, O_i i
    let g_next : Cn n → ℝ := g + ∑ i : Fin N, lam_i i
    have step5 : ∃ (γ_next : Cn n → ℕ) (Θ_next : Cn n → _root_.List ℝ),
        E_next ⊆ ac.W ∧
        (∀ p ∈ E_next,
          ac.sysSupply.Sys s (γ_next p) p (Θ_next p) ∧
          γ_next p ≤ l ∧
          (l + 1 ≤ ac.L → Θ_next p ≤ thetaAt n S.q T (l + 1))) ∧
        (l + 1 = ac.L + 1 → E_next = ∅) := by
      have hE_next_W : E_next ⊆ ac.W := by
        rintro p ((hpF | hpR) | hpT)
        · exact hE_W hpF.1
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpR
          exact hi.1
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpT
          exact hi.1
      have hdrop_all : ∀ p ∈ E_next, ∃ (γ' : ℕ) (Θ' : _root_.List ℝ),
          ac.sysSupply.Sys s γ' p Θ' ∧
          γ' ≤ l ∧
          Θ' ∈ gammaPrimeTop n S.q T ∧
          Θ' < thetaAt n S.q T l := by
        intro p hp
        rcases hp with (hpF | hpR) | hpT
        · have hpE : p ∈ E := hpF.1
          have hI3_p := hI3 p hpE
          have hγ_le_L : γ p ≤ ac.L := hI3_p.2.1.trans (by omega)
          have hΘ_mem : Θ p ∈ gammaPrimeTop n S.q T :=
            (ac.sysSupply.sys_mem hs_s0 hγ_le_L hI3_p.1).2
          have hp_not_Sl : p ∉ S_l := by
            intro hpS
            have hle := hpF.2 p (subset_closure hpS)
            rw [sub_self, norm_zero] at hle
            have hpos : 0 < ac.c_star * ac.rho l s / 4 :=
              div_pos (mul_pos ac.thm91Consts.c_star_pos hρ_pos) (by norm_num)
            linarith
          have hne : Θ p ≠ thetaAt n S.q T l := fun heq => hp_not_Sl ⟨hpE, heq⟩
          have hlt : Θ p < thetaAt n S.q T l := lt_of_le_of_ne (hI3_p.2.2 hlL) hne
          exact ⟨γ p, Θ p, hI3_p.1, by omega, hΘ_mem, hlt⟩
        · obtain ⟨i, hpW, z, hz, rfl, hr1, hr2, hnhq⟩ := Set.mem_iUnion.mp hpR
          have hp_drop : S.pi z ∈ ac.sysSupply.dropSet s (γ (a i)) (thetaAt n S.q T l) :=
            (hloc i).cl_iv z hz hr1 hr2 hnhq
          obtain ⟨_, Θ', hΘ'_mem, hΘ'_lt, hsys'⟩ :=
            ac.sysSupply.drop_in_V_s hp_drop (ac.W_sub_V_s hpW)
          have hγ_i := (hI3 (a i) (ha_mem i).1).2.1
          exact ⟨γ (a i) + 1, Θ', hsys', by omega, hΘ'_mem, hΘ'_lt⟩
        · obtain ⟨i, hpW, z, hz, rfl, hr1, hr2, hnhq⟩ := Set.mem_iUnion.mp hpT
          have hp_drop : S.pi z ∈ ac.sysSupply.dropSet s (γ (a i)) (thetaAt n S.q T l) :=
            (hloc i).cl_iii z hz hr1 hr2 hnhq
          obtain ⟨_, Θ', hΘ'_mem, hΘ'_lt, hsys'⟩ :=
            ac.sysSupply.drop_in_V_s hp_drop (ac.W_sub_V_s hpW)
          have hγ_i := (hI3 (a i) (ha_mem i).1).2.1
          exact ⟨γ (a i) + 1, Θ', hsys', by omega, hΘ'_mem, hΘ'_lt⟩
      let γ_next : Cn n → ℕ := fun p =>
        if hp : p ∈ E_next then (hdrop_all p hp).choose else 0
      let Θ_next : Cn n → _root_.List ℝ := fun p =>
        if hp : p ∈ E_next then (hdrop_all p hp).choose_spec.choose else []
      refine ⟨γ_next, Θ_next, hE_next_W, ?_, ?_⟩
      · intro p hp
        have hspec := (hdrop_all p hp).choose_spec.choose_spec
        have hγeq : γ_next p = (hdrop_all p hp).choose := by simp [γ_next, hp]
        have hΘeq : Θ_next p = (hdrop_all p hp).choose_spec.choose := by simp [Θ_next, hp]
        rw [hγeq, hΘeq]
        refine ⟨hspec.1, hspec.2.1, fun hl1L => ?_⟩
        exact le_thetaAt_succ_of_lt hl1
          (by simpa [assemblyConstants.L] using (show l < ac.L by omega))
          hspec.2.2.1 hspec.2.2.2
      · intro hl_eq
        have hl_L : l = ac.L := by omega
        ext p
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hp
        obtain ⟨_, Θ', _, _, hΘ'_mem, hΘ'_lt⟩ := hdrop_all p hp
        have hlast : thetaAt n S.q T l = thetaLast n S.q T := by
          simp [hl_L, thetaLast, assemblyConstants.L]
        rw [hlast] at hΘ'_lt
        exact not_lt_thetaLast_of_mem_gammaPrimeTop hΘ'_mem hΘ'_lt
    obtain ⟨γ_next, Θ_next, hE_next_W, hI3_next, hE_next_empty⟩ := step5
    have step6 : ∀ z ∈ closure S.Ω ∩ S.U₀,
        let I_z := (Finset.univ : Finset (Fin N)).filter
          (fun i => z ∈ Metric.ball (a i) (ac.C_star * ac.rho l s))
        (I_z.card : ℝ) ≤ ac.D ∧
        (∀ i : Fin N, i ∉ I_z →
          lam_i i z = 0 ∧ (∀ (p' : ℕ) (f : FormFiber n p' S.q), M.Hq (lam_i i) z f = 0)) := by
      intro z hz I_z
      refine ⟨?_, ?_⟩
      · have hCρ_pos : 0 < ac.C_star * ac.rho l s :=
          mul_pos ac.thm91Consts.C_star_pos hρ_pos
        have hcov := ha_ovl hCρ_pos z
        have hI_eq : I_z = (Finset.univ : Finset (Fin N)).filter
            (fun i => ‖z - a i‖ < ac.C_star * ac.rho l s) := by
          ext i
          simp [I_z, Metric.mem_ball, dist_eq_norm]
        have hD_eq : ((2 * (ac.C_star * ac.rho l s) + σ) / σ) ^ (2 * n) = ac.D := by
          dsimp [σ]
          rw [← mul_assoc (2 : ℝ) ac.C_star (ac.rho l s)]
          exact assemblyOverlapD_eq_cover_ratio n ac.thm91Consts.c_star_pos.ne' hρ_pos.ne'
        rw [hI_eq, ← hD_eq]
        exact hcov
      · intro i hi
        have hz_not_ball : z ∉ Metric.ball (a i) (ac.C_star * ac.rho l s) :=
          fun hmem => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        obtain ⟨Z_i, O₀_i, _, hZ_sub, hO₀_open, _, hdiff_sub, hO₀_zero⟩ := (hloc i).cl_i
        have hz_not_Z : z ∉ Z_i := fun hzZ => hz_not_ball (hZ_sub hzZ)
        have hz_O₀ : z ∈ O₀_i := hdiff_sub ⟨hz, hz_not_Z⟩
        have hev : lam_i i =ᶠ[nhds z] (0 : Cn n → ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O₀_i, hO₀_open.mem_nhds hz_O₀, fun w hw => hO₀_zero w hw⟩
        exact ⟨hO₀_zero z hz_O₀, fun p' f => Hq_eq_zero_of_eventuallyEq_zero (M.G z) hev f⟩
    have hO_next_open : IsOpen O_next :=
      hO_open.inter (isOpen_iInter_of_finite fun i => (hloc i).isOpen_O)
    have hO_next_sub : closure S.Ω ∩ S.U₀ ⊆ O_next :=
      Set.subset_inter hO_sub (Set.subset_iInter fun i => (hloc i).closure_inter_sub_O)
    have hsum_cd : ContDiffOn ℝ ∞ (∑ i : Fin N, lam_i i) O_next := by
      have heq : (∑ i : Fin N, lam_i i) = (fun x => ∑ i : Fin N, lam_i i x) := by
        funext x; simp
      rw [heq]
      exact ContDiffOn.sum fun i _ =>
        (hloc i).smooth_lam.mono (Set.inter_subset_right.trans (Set.iInter_subset _ i))
    have step7 :
        IsOpen O_next ∧
        closure S.Ω ∩ S.U₀ ⊆ O_next ∧
        ContDiffOn ℝ ∞ g_next O_next ∧
        (∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ g_next z ∧ g_next z ≤ (l : ℝ) * ac.D * ac.C_b) ∧
        (∀ z ∈ closure S.Ω ∩ S.U₀, M.HqGe g_next z (-ac.C_l l * (ac.rho l s ^ 5)⁻¹)) := by
      refine ⟨hO_next_open, hO_next_sub, (hg_cd.mono Set.inter_subset_left).add hsum_cd, ?_, ?_⟩
      · intro z hz
        obtain ⟨hgz0, hgz_le⟩ := hI1_bd z hz
        let I_z := (Finset.univ : Finset (Fin N)).filter
          (fun i => z ∈ Metric.ball (a i) (ac.C_star * ac.rho l s))
        obtain ⟨hI_card, hI_zero⟩ := step6 z hz
        have hsum_nonneg : 0 ≤ ∑ i : Fin N, lam_i i z :=
          Finset.sum_nonneg fun i _ => ((hloc i).cl_ii z hz).1
        have hsum_eq : ∑ i : Fin N, lam_i i z = ∑ i ∈ I_z, lam_i i z := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _)
            fun i _ hi => (hI_zero i hi).1
        have hsum_le : ∑ i : Fin N, lam_i i z ≤ ac.D * ac.C_b := by
          rw [hsum_eq]
          calc ∑ i ∈ I_z, lam_i i z
              ≤ ∑ _i ∈ I_z, ac.C_b :=
                Finset.sum_le_sum fun i _ => ((hloc i).cl_ii z hz).2
            _ = (I_z.card : ℝ) * ac.C_b := by simp
            _ ≤ ac.D * ac.C_b :=
                mul_le_mul_of_nonneg_right hI_card ac.thm91Consts.C_b_pos.le
        have hgnext_val : g_next z = g z + ∑ i : Fin N, lam_i i z := by
          simp [g_next]
        rw [hgnext_val]
        refine ⟨add_nonneg hgz0 hsum_nonneg, ?_⟩
        have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub hl1, Nat.cast_one]
        calc g z + ∑ i : Fin N, lam_i i z
            ≤ ((l - 1 : ℕ) : ℝ) * ac.D * ac.C_b + ac.D * ac.C_b :=
              add_le_add hgz_le hsum_le
          _ = (l : ℝ) * ac.D * ac.C_b := by
              rw [hcast]; ring
      · intro z hz p' φ
        let I_z := (Finset.univ : Finset (Fin N)).filter
          (fun i => z ∈ Metric.ball (a i) (ac.C_star * ac.rho l s))
        obtain ⟨hI_card, hI_zero⟩ := step6 z hz
        have hsplit : Hq (M.G z) g_next z φ =
            Hq (M.G z) g z φ + ∑ i : Fin N, Hq (M.G z) (lam_i i) z φ := by
          change Hq (M.G z) (g + ∑ i : Fin N, lam_i i) z φ = _
          rw [Hq_add_of_contDiffOn M hz.2 hO_open hO_next_open
            (hO_sub hz) (hO_next_sub hz) hg_cd hsum_cd φ]
          congr 1
          exact Hq_finset_sum M hz.2 hO_next_open (hO_next_sub hz) Finset.univ lam_i
            (fun i _ => (hloc i).smooth_lam.mono
              (Set.inter_subset_right.trans (Set.iInter_subset _ i))) φ
        have hg_ge : (-ac.C_l (l - 1) * (ac.rho l s ^ 5)⁻¹) * fiberMetricNormSq (M.G z) φ ≤
            Hq (M.G z) g z φ := by
          rcases eq_or_lt_of_le hl1 with rfl | h2l
          · simpa [assemblyConstants.C_l] using hI1_hq1 rfl z hz p' φ
          · have hρ_mono : ac.rho l s ≤ ac.rho (l - 1) s :=
              (hsf.2.2.1.2.2.2 s hs_Ioo).2.2 (l - 1) l (by omega) (by omega) hlL
            have hρm_pos : 0 < ac.rho (l - 1) s := rhoScale_pos hs.1 (l - 1)
            have hinv : (ac.rho (l - 1) s ^ 5)⁻¹ ≤ (ac.rho l s ^ 5)⁻¹ :=
              inv_anti₀ (pow_pos hρ_pos 5) (pow_le_pow_left₀ hρ_pos.le hρ_mono 5)
            have hcoeff : -ac.C_l (l - 1) * (ac.rho l s ^ 5)⁻¹ ≤
                -ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ := by
              have hCnn := ac.C_l_nonneg (l - 1)
              nlinarith
            exact (mul_le_mul_of_nonneg_right hcoeff
              (fiberMetricNormSq_nonneg (M.posDef_on_U₀ hz.2) φ)).trans
              (hI1_hq h2l z hz p' φ)
        have hlam_sum_eq : ∑ i : Fin N, Hq (M.G z) (lam_i i) z φ =
            ∑ i ∈ I_z, Hq (M.G z) (lam_i i) z φ := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _)
            fun i _ hi => (hI_zero i hi).2 p' φ
        have hlam_ge : (-(ac.D * (S.q : ℝ) * ac.C_v) * (ac.rho l s ^ 5)⁻¹) *
            fiberMetricNormSq (M.G z) φ ≤ ∑ i : Fin N, Hq (M.G z) (lam_i i) z φ := by
          rw [hlam_sum_eq]
          have hterm : ∀ i ∈ I_z,
              (-(S.q : ℝ) * ac.C_v * (ac.rho l s ^ 5)⁻¹) * fiberMetricNormSq (M.G z) φ ≤
                Hq (M.G z) (lam_i i) z φ :=
            fun i _ => HqGe_cl_v ac.thm91Consts.C_v_pos.le hρ_pos (hloc i) hz p' φ
          calc (-(ac.D * (S.q : ℝ) * ac.C_v) * (ac.rho l s ^ 5)⁻¹) *
                fiberMetricNormSq (M.G z) φ
              ≤ (I_z.card : ℝ) * (-(S.q : ℝ) * ac.C_v * (ac.rho l s ^ 5)⁻¹ *
                  fiberMetricNormSq (M.G z) φ) := by
                have hnonneg : 0 ≤ (S.q : ℝ) * ac.C_v * (ac.rho l s ^ 5)⁻¹ *
                    fiberMetricNormSq (M.G z) φ :=
                  mul_nonneg
                    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ac.thm91Consts.C_v_pos.le)
                      (inv_nonneg.mpr (pow_nonneg hρ_pos.le 5)))
                    (fiberMetricNormSq_nonneg (M.posDef_on_U₀ hz.2) φ)
                have hmul := mul_le_mul_of_nonneg_right hI_card hnonneg
                linarith
            _ = ∑ _i ∈ I_z, (-(S.q : ℝ) * ac.C_v * (ac.rho l s ^ 5)⁻¹) *
                  fiberMetricNormSq (M.G z) φ := by
                simp [mul_assoc]
            _ ≤ ∑ i ∈ I_z, Hq (M.G z) (lam_i i) z φ := Finset.sum_le_sum hterm
        have hC_succ : ac.C_l l = ac.C_l (l - 1) + ac.D * (S.q : ℝ) * ac.C_v := by
          have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl1).symm
          conv_lhs => rw [hl_eq]
          exact assemblyConstC_succ (l - 1) ac.D S.q ac.C_v
        change (-ac.C_l l * (ac.rho l s ^ 5)⁻¹) * fiberMetricNormSq (M.G z) φ ≤
          Hq (M.G z) g_next z φ
        rw [hsplit]
        calc (-ac.C_l l * (ac.rho l s ^ 5)⁻¹) * fiberMetricNormSq (M.G z) φ
            = (-ac.C_l (l - 1) * (ac.rho l s ^ 5)⁻¹) * fiberMetricNormSq (M.G z) φ +
                (-(ac.D * (S.q : ℝ) * ac.C_v) * (ac.rho l s ^ 5)⁻¹) *
                  fiberMetricNormSq (M.G z) φ := by
              rw [hC_succ]; ring
          _ ≤ Hq (M.G z) g z φ + ∑ i : Fin N, Hq (M.G z) (lam_i i) z φ :=
              add_le_add hg_ge hlam_ge
    have step8 : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W \ E_next → -(ac.rho l s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        ∀ i : Fin N, M.HqGe (lam_i i) z 0 := by
      intro z hz hpi hr1 hr2 i
      by_contra hnhq
      have hmem : S.pi z ∈ T_i i := ⟨hpi.1, z, hz, rfl, hr1, hr2, hnhq⟩
      exact hpi.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, hmem⟩))
    have step9 : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W \ E_next → S.pi z ∉ E →
        -(ac.rho l s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        M.HqGe g_next z (ac.P s) := by
      intro z hz hpi hp_notE hr1 hr2
      have h2l : 2 ≤ l := by
        by_contra hnot
        have hl_eq : l = 1 := by omega
        exact hp_notE ((hE_1 hl_eq).symm ▸ hpi.1)
      have hρ_mono : ac.rho l s ≤ ac.rho (l - 1) s :=
        (hsf.2.2.1.2.2.2 s hs_Ioo).2.2 (l - 1) l (by omega) (by omega) hlL
      have hr1' : -(ac.rho (l - 1) s ^ 5) ≤ S.r z := by
        have hpow : ac.rho l s ^ 5 ≤ ac.rho (l - 1) s ^ 5 :=
          pow_le_pow_left₀ hρ_pos.le hρ_mono 5
        linarith
      have hg_ge : M.HqGe g z (ac.P s) := hI2 h2l z hz ⟨hpi.1, hp_notE⟩ hr1' hr2
      have hzU : z ∈ closure S.Ω ∩ S.U₀ := ⟨hz.1, ac.collar.ball_sub_U₀ hz.2⟩
      have h8 := step8 z hz hpi hr1 hr2
      intro p' φ
      change ac.P s * fiberMetricNormSq (M.G z) φ ≤ Hq (M.G z) (g + ∑ i : Fin N, lam_i i) z φ
      rw [Hq_add_of_contDiffOn M hzU.2 hO_open hO_next_open
        (hO_sub hzU) (hO_next_sub hzU) hg_cd hsum_cd φ,
        Hq_finset_sum M hzU.2 hO_next_open (hO_next_sub hzU) Finset.univ lam_i
          (fun i _ => (hloc i).smooth_lam.mono
            (Set.inter_subset_right.trans (Set.iInter_subset _ i))) φ]
      have hsum0 : 0 ≤ ∑ i : Fin N, Hq (M.G z) (lam_i i) z φ :=
        Finset.sum_nonneg fun i _ => by simpa using h8 i p' φ
      linarith [hg_ge p' φ]
    have step10 : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W \ E_next → S.pi z ∈ E →
        -(ac.rho l s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        ∃ i : Fin N, M.HqGe (lam_i i) z (ac.c_star * (ac.rho l s ^ 4)⁻¹) := by
      intro z hz hpi hpE hr1 hr2
      have hp_notF : S.pi z ∉ F_l :=
        fun hpF => hpi.2 (Or.inl (Or.inl hpF))
      have hex_b : ∃ b ∈ K_l, ‖S.pi z - b‖ < ac.c_star * ac.rho l s / 4 := by
        by_contra hno
        push Not at hno
        exact hp_notF ⟨hpE, hno⟩
      obtain ⟨b, hbK, hpb⟩ := hex_b
      obtain ⟨i, hba⟩ := ha_cov b hbK
      have hdist_pi : ‖z - S.pi z‖ ≤ ac.C_π * |S.r z| :=
        ac.collar.norm_sub_pi_le z hz
      have habs_r : |S.r z| ≤ ac.rho l s ^ 5 := by
        rw [abs_of_nonpos hr2]
        linarith
      have hzp : ‖z - S.pi z‖ ≤ ac.C_π * ac.rho l s ^ 5 :=
        hdist_pi.trans (mul_le_mul_of_nonneg_left habs_r ac.collar.C_π_pos.le)
      have hza : dist z (a i) < ac.c_star * ac.rho l s := by
        rw [dist_eq_norm]
        have htri : ‖z - a i‖ ≤ ‖z - S.pi z‖ + ‖S.pi z - b‖ + ‖b - a i‖ := by
          calc ‖z - a i‖
              = ‖(z - S.pi z) + ((S.pi z - b) + (b - a i))‖ := by
                congr 1; abel
            _ ≤ ‖z - S.pi z‖ + ‖(S.pi z - b) + (b - a i)‖ := norm_add_le _ _
            _ ≤ ‖z - S.pi z‖ + (‖S.pi z - b‖ + ‖b - a i‖) :=
                add_le_add le_rfl (norm_add_le _ _)
            _ = ‖z - S.pi z‖ + ‖S.pi z - b‖ + ‖b - a i‖ := by ring
        have hstep_lt := ac.collar_step_lt hρ_pos hρ_le_s1
        dsimp [σ] at hba
        linarith
      have hmem_ball : z ∈ closure S.Ω ∩ Metric.ball (a i) (ac.c_star * ac.rho l s) :=
        ⟨hz.1, hza⟩
      refine ⟨i, ?_⟩
      by_contra hnhq
      have hmemR : S.pi z ∈ R_i i := ⟨hpi.1, z, hmem_ball, rfl, hr1, hr2, hnhq⟩
      exact hpi.2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hmemR⟩)))
    have step11 : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π,
        S.pi z ∈ ac.W \ E_next → S.pi z ∈ E →
        -(ac.rho l s ^ 5) ≤ S.r z → S.r z ≤ 0 →
        M.HqGe g_next z (ac.P s) := by
      intro z hz hpi hpE hr1 hr2
      obtain ⟨i, hi_hq⟩ := step10 z hz hpi hpE hr1 hr2
      have h8 := step8 z hz hpi hr1 hr2
      have hzU : z ∈ closure S.Ω ∩ S.U₀ := ⟨hz.1, ac.collar.ball_sub_U₀ hz.2⟩
      intro p' φ
      change ac.P s * fiberMetricNormSq (M.G z) φ ≤ Hq (M.G z) (g + ∑ j : Fin N, lam_i j) z φ
      rw [Hq_add_of_contDiffOn M hzU.2 hO_open hO_next_open
        (hO_sub hzU) (hO_next_sub hzU) hg_cd hsum_cd φ,
        Hq_finset_sum M hzU.2 hO_next_open (hO_next_sub hzU) Finset.univ lam_i
          (fun j _ => (hloc j).smooth_lam.mono
            (Set.inter_subset_right.trans (Set.iInter_subset _ j))) φ]
      have hsum_lam :
          ac.c_star * (ac.rho l s ^ 4)⁻¹ * fiberMetricNormSq (M.G z) φ ≤
            ∑ j : Fin N, Hq (M.G z) (lam_i j) z φ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, Hq (M.G z) (lam_i j) z φ :=
          Finset.sum_nonneg fun j _ => by simpa using h8 j p' φ
        linarith [hi_hq p' φ]
      have hfn_nn : 0 ≤ fiberMetricNormSq (M.G z) φ :=
        fiberMetricNormSq_nonneg (M.posDef_on_U₀ hzU.2) φ
      rcases eq_or_lt_of_le hl1 with rfl | h2l
      · have hg0 : 0 ≤ Hq (M.G z) g z φ := by simpa using hI1_hq1 rfl z hzU p' φ
        have hρ1 : ac.rho 1 s = s := (hsf.2.2.1.2.2.2 s hs_Ioo).1
        have hP_le : ac.P s ≤ ac.c_star * (ac.rho 1 s ^ 4)⁻¹ := by
          change assemblyGainP ac.c_star s ≤ ac.c_star * (ac.rho 1 s ^ 4)⁻¹
          rw [hρ1]
          unfold assemblyGainP
          have hpos : 0 ≤ ac.c_star * (s ^ 4)⁻¹ :=
            mul_nonneg ac.thm91Consts.c_star_pos.le (inv_nonneg.mpr (pow_nonneg hs.1.le 4))
          linarith
        have hmul := mul_le_mul_of_nonneg_right hP_le hfn_nn
        linarith
      · have hgain_anti : ac.P s ≤ (ac.c_star / 2) * (ac.rho l s ^ 4)⁻¹ := by
          change assemblyGainP ac.c_star s ≤ assemblyGainP ac.c_star (ac.rho l s)
          exact assemblyGainP_anti ac.thm91Consts.c_star_pos.le hρ_pos hρ_le_s
        have hloss := step11_coeff_bound ac hs h2l hlL
        have hg_ge := hI1_hq h2l z hzU p' φ
        have hcoeff : ac.P s ≤
            ac.c_star * (ac.rho l s ^ 4)⁻¹ - ac.C_l (l - 1) * (ac.rho (l - 1) s ^ 5)⁻¹ := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff hfn_nn
        linarith
    refine ⟨O_next, g_next, E_next, γ_next, Θ_next,
      step7.1, step7.2.1, step7.2.2.1, step7.2.2.2.1,
      fun hl_eq => False.elim (by omega),
      fun _ => step7.2.2.2.2, ?_, hE_next_W,
      fun hl_eq => False.elim (by omega),
      hI3_next, hE_next_empty⟩
    intro _ z hz hpi hr1 hr2
    by_cases hpE : S.pi z ∈ E
    · exact step11 z hz hpi hpE hr1 hr2
    · exact step9 z hz hpi hpE hr1 hr2
  have step12 : Inv (ac.L + 1) := by
    have hind : ∀ k : ℕ, k ≤ ac.L → Inv (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact step1
      | succ k ih =>
        intro hkL
        exact step_ind (k + 1) (by omega) hkL (ih (by omega))
    exact hind ac.L le_rfl
  obtain ⟨O_s, g_s, E_L, _, _, hO_open, hO_sub, hg_cd, hA1, _, hA2, hA3, _, _, _, hE_empty⟩ :=
    step12
  refine ⟨O_s, g_s, hO_open, hO_sub, hg_cd, ?_, ?_, ?_⟩
  · intro z hz
    have h0 := hA1 z hz
    rw [abs_of_nonneg h0.1]
    simpa [assemblyConstants.M_L, assemblyBoundML] using h0.2
  · intro z hz
    have h2 : 2 ≤ ac.L + 1 := Nat.succ_le_succ ac.one_le_L
    simpa [assemblyConstants.C_L, assemblyConstants.rho_L, assemblyConstants.rho,
      rhoLast, assemblyConstants.L] using hA2 h2 z hz
  · intro z hz hpiW hr1 hr2
    have h2 : 2 ≤ ac.L + 1 := Nat.succ_le_succ ac.one_le_L
    have hnot : S.pi z ∉ E_L := by simp [hE_empty (rfl)]
    simpa [assemblyConstants.rho_L, assemblyConstants.rho,
      rhoLast, assemblyConstants.L] using hA3 h2 z hz ⟨hpiW, hnot⟩ hr1 hr2

end Catlin.C87.W8
