import Catlin.C87.W8a.Strip
import Catlin.C87.W8a.Cutoffs
import Catlin.C87.W8a.RealChain
import Catlin.C87.W8a.HqElementary
import Catlin.C87.W8a.CollarDist
import Catlin.C87.W8b.AssemblyConstants
import Catlin.C87.W8b.Assembly
import Catlin.C87.W8b.Lem93
import Catlin.C87.W8b.ScaleFacts

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87.W8

private theorem deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmono : Monotone f) (t : ℝ) : 0 ≤ deriv f t := by
  have hne : (nhdsWithin t (Set.Ioi t)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have htend : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds (deriv f t)) :=
    ((hf t).hasDerivAt.tendsto_slope).mono_left
      (nhdsWithin_mono t fun _ hy => ne_of_gt hy)
  have hnonneg : ∀ᶠ y in nhdsWithin t (Set.Ioi t), 0 ≤ slope f t y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hy.le)) (sub_pos.mpr hy).le
  exact ge_of_tendsto htend hnonneg

private theorem deriv_eq_zero_of_const_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {c : ℝ} (hzero : ∀ x ≤ c, f x = 0) {x : ℝ} (hx : x ≤ c) :
    deriv f x = 0 := by
  have hlt : ∀ y < c, deriv f y = 0 := fun y hy => by
    have hev : f =ᶠ[nhds y] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
      exact hzero t ht.le
    rw [hev.deriv_eq]
    simp
  rcases lt_or_eq_of_le hx with hxy | hxc
  · exact hlt x hxy
  · rw [hxc]
    have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
    have ht1 : Filter.Tendsto (deriv f) (nhdsWithin c (Set.Iio c)) (nhds (deriv f c)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (deriv f) (nhdsWithin c (Set.Iio c)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hlt y hy).symm)
    exact tendsto_nhds_unique ht1 ht2

private theorem Hq_comp_real {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    {χ : ℝ → ℝ} {F : Cn n → ℝ} {z : Cn n}
    (hχ : ContDiff ℝ ∞ χ) (hF : ContDiffAt ℝ 2 F z) (f : FormFiber n p q) :
    let L := canonicalFrame G
    let v : Cn n := Cn.mk (fun j => dReal F z (L j))
    Hq G (χ ∘ F) z f =
      deriv χ (F z) * Hq G F z f +
        deriv (deriv χ) (F z) *
          ∑ I : MultiIdx n p,
            QA (Matrix.of fun j k => v j * conj (v k))
              (FormFiber.coeff (frameCoeff L f) I) := by
  dsimp only
  set L := canonicalFrame G
  set v : Cn n := Cn.mk (fun j => dReal F z (L j))
  have hmat : leviMatrixAt (χ ∘ F) L z =
      ((deriv χ (F z) : ℝ) : ℂ) • leviMatrixAt F L z +
        ((deriv (deriv χ) (F z) : ℝ) : ℂ) •
          (Matrix.of fun j k => v j * conj (v k)) := by
    ext j k
    simp only [leviMatrixAt, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact leviAt_cplx_comp_real (hχ.contDiffAt.of_le (by simp)) hF (L j) (L k)
  change HqOfMatrix (leviMatrixAt (χ ∘ F) L z) (frameCoeff L f) =
    deriv χ (F z) * HqOfMatrix (leviMatrixAt F L z) (frameCoeff L f) +
      deriv (deriv χ) (F z) *
        ∑ I : MultiIdx n p,
          QA (Matrix.of fun j k => v j * conj (v k))
            (FormFiber.coeff (frameCoeff L f) I)
  rw [hmat, HqOfMatrix_eq_sum_QA, HqOfMatrix_eq_sum_QA]
  simp only [QA_add_matrix, QA_real_smul_matrix, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem Hq_const_fn {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (z : Cn n)
    (f : FormFiber n p q) :
    Hq G (fun _ => c) z f = 0 := by
  have hmat : leviMatrixAt (fun _ : Cn n => c) (canonicalFrame G) z = 0 := by
    ext j k
    simp only [leviMatrixAt, Matrix.of_apply, Matrix.zero_apply, leviAt_def]
    have hdzbar : ∀ b : Fin n, dzbar b (cplx (fun _ : Cn n => c)) = 0 := by
      intro b
      funext y
      exact dzbar_const b (c : ℂ) y
    have hdz : ∀ a : Fin n, dz a (0 : Cn n → ℂ) z = 0 := fun a => dz_const a 0 z
    simp [hdzbar, hdz]
  change HqOfMatrix (leviMatrixAt (fun _ : Cn n => c) (canonicalFrame G) z)
    (frameCoeff (canonicalFrame G) f) = 0
  rw [hmat]
  simp [HqOfMatrix]

/-- [c87:aux:W8-thm9.2-abstract] Abstract construction from a system supply of smooth weights `λ_δ ∈ [0, 7/8]` on `U ∩ closure Ω` with `H_q(λ_δ) ≥ 0` and strip gain `H_q(λ_δ) ≥ c_fin δ^{-2 ε_w}`. -/
theorem thm92Abstract {n : ℕ} {S : Setting n} {M : MetricData S} {T : ℕ}
    {K : LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}
    (ac : assemblyConstants S M T K V_s s₀) :
    ac.eps_w = (3 * ((T : ℝ) ^ (2 * n * ((gammaT n S.q T).ncard - S.d - 1))))⁻¹ ∧
    ∃ δ_star : ℝ, 0 < δ_star ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
        ∃ (O_δ : Set (Cn n)) (lam_δ : Cn n → ℝ),
          IsOpen O_δ ∧
          ac.U ∩ closure S.Ω ⊆ O_δ ∧
          ContDiffOn ℝ ∞ lam_δ O_δ ∧
          (∀ z ∈ ac.U ∩ closure S.Ω, 0 ≤ lam_δ z ∧ lam_δ z ≤ 7 / 8) ∧
          (∀ z ∈ ac.U ∩ closure S.Ω, M.HqGe lam_δ z 0) ∧
          (∀ z ∈ ac.U ∩ S.strip δ,
            M.HqGe lam_δ z (ac.c_fin * δ ^ (-(2 * ac.eps_w)))) := by
  have hlists : lists n S.q T := ac.sysSupply.toLists
  have heps : ac.eps_w = (3 * ((T : ℝ) ^ (2 * n * ((gammaT n S.q T).ncard - S.d - 1))))⁻¹ := by
    have hexp : expALast n S.q T = T ^ (2 * n * ((gammaT n S.q T).ncard - S.d - 1)) :=
      (scaleFacts hlists).2.2.2.2
    change assemblyEpsW n S.q T = _
    rw [assemblyEpsW_eq_inv_three_expALast, hexp]
    push_cast
    rfl
  refine ⟨heps, ?_⟩
  have hlem93 := Catlin.C87.lem93 S M ac.collar
  obtain ⟨C₀, hC₀, hcollar⟩ := hlem93.2
  let C_93 : ℝ := (M.c_g ^ 2)⁻¹ * (C₀ + C₀ ^ 2 / 4)
  have hC93_pos : 0 < C_93 := by
    have hcg : 0 < M.c_g := M.c_g_pos
    dsimp [C_93]
    positivity
  have hM_pos : 0 < ac.normM := assemblyM_pos ac.M_L
  have hML_le_M : ac.M_L ≤ ac.normM := le_assemblyM ac.M_L
  let K₃ : ℝ := 8 * ac.normM * (S.q : ℝ) * C_93
  have hK₃_pos : 0 < K₃ := by
    have hq : (0 : ℝ) < (S.q : ℝ) := Nat.cast_pos.mpr S.hq_pos
    dsimp [K₃]
    positivity
  let s₂ : ℝ :=
    min ac.s₁ (min (Real.exp (-3))
      (min (ac.η / (ac.C_π * Real.exp 3)) (ac.c_star / (2 * K₃))))
  have hs₂_pos : 0 < s₂ := by
    have hs₁ : 0 < ac.s₁ := ac.s₁_pos
    have hη : 0 < ac.η := ac.η_pos
    have hCπ : 0 < ac.C_π := ac.collar.C_π_pos
    have hcs : 0 < ac.c_star := ac.thm91Consts.c_star_pos
    dsimp [s₂]
    positivity
  have hs₂_le_s₁ : s₂ ≤ ac.s₁ := min_le_left _ _
  have hs₂_le_one : s₂ ≤ 1 := hs₂_le_s₁.trans ac.s₁_lt_one.le
  have hb1 : Real.exp 3 * s₂ ^ expALast n S.q T ≤ 1 := by
    have hpow : s₂ ^ expALast n S.q T ≤ s₂ := by
      simpa using pow_le_pow_of_le_one hs₂_pos.le hs₂_le_one
        (one_le_expALast hlists.one_le_T)
    have hexp : s₂ ≤ Real.exp (-3) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc Real.exp 3 * s₂ ^ expALast n S.q T
        ≤ Real.exp 3 * Real.exp (-3) :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp) (Real.exp_pos 3).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hb2 : ac.C_π * Real.exp 3 * s₂ ^ (6 * expALast n S.q T) ≤ ac.η := by
    have h1_le : 1 ≤ 6 * expALast n S.q T := by
      have := one_le_expALast (n := n) (q := S.q) hlists.one_le_T
      omega
    have hpow : s₂ ^ (6 * expALast n S.q T) ≤ s₂ := by
      simpa using pow_le_pow_of_le_one hs₂_pos.le hs₂_le_one h1_le
    have hη_le : s₂ ≤ ac.η / (ac.C_π * Real.exp 3) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hCπ_exp : 0 < ac.C_π * Real.exp 3 :=
      mul_pos ac.collar.C_π_pos (Real.exp_pos 3)
    calc ac.C_π * Real.exp 3 * s₂ ^ (6 * expALast n S.q T)
        ≤ ac.C_π * Real.exp 3 * (ac.η / (ac.C_π * Real.exp 3)) :=
          mul_le_mul_of_nonneg_left (hpow.trans hη_le) hCπ_exp.le
      _ = ac.η := mul_div_cancel₀ ac.η hCπ_exp.ne'
  have hb3 : K₃ ≤ (ac.c_star / 2) * (s₂ ^ 4)⁻¹ := by
    have hpow : s₂ ^ 4 ≤ s₂ := by
      simpa using pow_le_pow_of_le_one hs₂_pos.le hs₂_le_one (by decide : 1 ≤ 4)
    have hcs_le : s₂ ≤ ac.c_star / (2 * K₃) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : K₃ * s₂ ^ 4 ≤ ac.c_star / 2 := by
      calc K₃ * s₂ ^ 4
          ≤ K₃ * (ac.c_star / (2 * K₃)) :=
            mul_le_mul_of_nonneg_left (hpow.trans hcs_le) hK₃_pos.le
        _ = ac.c_star / 2 := by field_simp [hK₃_pos.ne']
    exact (le_mul_inv_iff₀ (pow_pos hs₂_pos 4)).mpr hmul
  let δ_star : ℝ := s₂ ^ ac.A_star
  have hδ_star_pos : 0 < δ_star := pow_pos hs₂_pos _
  refine ⟨δ_star, hδ_star_pos, fun δ hδ => ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hA_pos : 0 < ac.A_star :=
    lt_of_lt_of_le (by decide : 0 < 6) (six_le_assemblyAStar hlists.one_le_T)
  have hA_ne : (ac.A_star : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  let s : ℝ := δ ^ ((1 : ℝ) / (ac.A_star : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ_pos _
  have hs_le_s₂ : s ≤ s₂ := by
    calc s = δ ^ ((1 : ℝ) / (ac.A_star : ℝ)) := rfl
      _ ≤ (s₂ ^ ac.A_star) ^ ((1 : ℝ) / (ac.A_star : ℝ)) :=
          Real.rpow_le_rpow hδ_pos.le hδ.2 (by positivity)
      _ = s₂ ^ ((ac.A_star : ℝ) * ((1 : ℝ) / (ac.A_star : ℝ))) := by
          rw [← Real.rpow_natCast s₂ ac.A_star, ← Real.rpow_mul hs₂_pos.le]
      _ = s₂ := by rw [mul_one_div_cancel hA_ne, Real.rpow_one]
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) ac.s₁ := ⟨hs_pos, hs_le_s₂.trans hs₂_le_s₁⟩
  have hδ_eq : δ = s ^ (6 * expALast n S.q T) := by
    change δ = s ^ ac.A_star
    dsimp [s]
    rw [← Real.rpow_natCast _ ac.A_star, ← Real.rpow_mul hδ_pos.le,
      one_div_mul_cancel hA_ne, Real.rpow_one]
  obtain ⟨O_s, g_s, hO_s_open, hO_s_sub, hg_s_cd, hg_s_bound, _, hg_s_gain⟩ :=
    assembly ac hs_mem
  let O_δ : Set (Cn n) := O_s ∩ ac.U ∩ {z ∈ S.U₀ | S.r z < δ}
  let F : Cn n → ℝ := fun z =>
    3 / 2 + g_s z / (4 * ac.normM) + Real.log δ - Real.log (δ - S.r z)
  let lam_δ : Cn n → ℝ := cutoffChi2 ∘ F
  have hO_δ_open : IsOpen O_δ :=
    (hO_s_open.inter ac.isOpen_U).inter
      (S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_U₀ isOpen_Iio)
  have hO_δ_sub : ac.U ∩ closure S.Ω ⊆ O_δ := by
    intro z ⟨hzU, hzcl⟩
    have hzU₀ : z ∈ S.U₀ := ac.U_sub_U₀ hzU
    have hzO_s : z ∈ O_s := hO_s_sub ⟨hzcl, hzU₀⟩
    have hrz : S.r z ≤ 0 := (S.mem_closure_iff hzU₀).mp hzcl
    exact ⟨⟨hzO_s, hzU⟩, hzU₀, hrz.trans_lt hδ_pos⟩
  have hF_cd : ContDiffOn ℝ ∞ F O_δ := by
    have hg_div : ContDiffOn ℝ ∞ (fun z => g_s z / (4 * ac.normM)) O_δ :=
      (hg_s_cd.mono fun _ hw => hw.1.1).div_const (4 * ac.normM)
    have hlog_r : ContDiffOn ℝ ∞ (fun z => Real.log (δ - S.r z)) O_δ :=
      (contDiffOn_const.sub (S.smooth_r.mono fun _ hw => hw.2.1)).log
        fun _ hw => sub_ne_zero.mpr (ne_of_gt hw.2.2)
    exact ((contDiffOn_const.add hg_div).add contDiffOn_const).sub hlog_r
  have hcut := cutoffs n
  have hχ₂_cd : ContDiff ℝ ∞ cutoffChi2 := hcut.2.2.2.1
  have hχ₂_nonneg : ∀ t : ℝ, 0 ≤ cutoffChi2 t := hcut.2.2.2.2.1
  have hχ₂_convex : ConvexOn ℝ Set.univ cutoffChi2 := hcut.2.2.2.2.2.1
  have hχ₂_mono : Monotone cutoffChi2 := hcut.2.2.2.2.2.2.1
  have hχ₂_zero : ∀ t : ℝ, t ≤ -1 → cutoffChi2 t = 0 := hcut.2.2.2.2.2.2.2.1
  have hχ₂_half : ∀ t : ℝ, 1 / 4 ≤ t → cutoffChi2 t = t / 2 := hcut.2.2.2.2.2.2.2.2
  have step1 :
      IsOpen O_δ ∧ ac.U ∩ closure S.Ω ⊆ O_δ ∧ ContDiffOn ℝ ∞ lam_δ O_δ :=
    ⟨hO_δ_open, hO_δ_sub, hχ₂_cd.comp_contDiffOn hF_cd⟩
  have hg_div_bound : ∀ z ∈ ac.U ∩ closure S.Ω, |g_s z / (4 * ac.normM)| ≤ 1 / 4 := by
    intro z ⟨hzU, hzcl⟩
    have hz_in : z ∈ closure S.Ω ∩ S.U₀ := ⟨hzcl, ac.U_sub_U₀ hzU⟩
    have hgz : |g_s z| ≤ ac.normM := (hg_s_bound z hz_in).trans hML_le_M
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ac.normM)]
    calc |g_s z| / (4 * ac.normM)
        ≤ ac.normM / (4 * ac.normM) := div_le_div_of_nonneg_right hgz (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have step2 :
      ∀ z ∈ ac.U ∩ closure S.Ω, 0 ≤ lam_δ z ∧ lam_δ z ≤ 7 / 8 := by
    intro z hz
    refine ⟨hχ₂_nonneg (F z), ?_⟩
    have hzU₀ : z ∈ S.U₀ := ac.U_sub_U₀ hz.1
    have hrz : S.r z ≤ 0 := (S.mem_closure_iff hzU₀).mp hz.2
    have hlog_le : Real.log δ - Real.log (δ - S.r z) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log hδ_pos (by linarith))
    have hg_le : g_s z / (4 * ac.normM) ≤ 1 / 4 := (abs_le.mp (hg_div_bound z hz)).2
    have hFz : F z ≤ 7 / 4 := by
      dsimp [F]
      linarith
    calc lam_δ z = cutoffChi2 (F z) := rfl
      _ ≤ cutoffChi2 (7 / 4) := hχ₂_mono hFz
      _ = (7 / 4 : ℝ) / 2 := hχ₂_half (7 / 4) (by norm_num)
      _ = 7 / 8 := by norm_num
  have hχ₂_deriv_cd : ContDiff ℝ ∞ (deriv cutoffChi2) :=
    ContDiff.deriv' (n := ∞) hχ₂_cd
  have hχ₂_deriv_nonneg : ∀ t : ℝ, 0 ≤ deriv cutoffChi2 t :=
    deriv_nonneg_of_monotone (hχ₂_cd.differentiable (by simp)) hχ₂_mono
  have hχ₂_deriv_mono : Monotone (deriv cutoffChi2) := by
    have hmonoOn := hχ₂_convex.monotoneOn_deriv fun x _ =>
      hχ₂_cd.differentiable (by simp) x
    intro x y hxy
    exact hmonoOn trivial trivial hxy
  have hχ₂_deriv2_nonneg : ∀ t : ℝ, 0 ≤ deriv (deriv cutoffChi2) t :=
    deriv_nonneg_of_monotone (hχ₂_deriv_cd.differentiable (by simp)) hχ₂_deriv_mono
  have hχ₂_deriv_zero : ∀ t : ℝ, t ≤ -1 → deriv cutoffChi2 t = 0 :=
    fun _ ht => deriv_eq_zero_of_const_le hχ₂_cd hχ₂_zero ht
  have hχ₂_deriv2_zero : ∀ t : ℝ, t ≤ -1 → deriv (deriv cutoffChi2) t = 0 :=
    fun _ ht => deriv_eq_zero_of_const_le hχ₂_deriv_cd hχ₂_deriv_zero ht
  have step3 :
      ∀ z ∈ ac.U ∩ closure S.Ω,
        (let L := canonicalFrame (M.G z)
         let v : Cn n := Cn.mk (fun j => dReal F z (L j))
         ∀ (p : ℕ) (f : FormFiber n p S.q),
           M.Hq lam_δ z f =
             deriv cutoffChi2 (F z) * M.Hq F z f +
               deriv (deriv cutoffChi2) (F z) *
                 ∑ I : MultiIdx n p,
                   QA (Matrix.of fun j k => v j * conj (v k))
                     (FormFiber.coeff (frameCoeff L f) I)) ∧
        (∀ t : ℝ, 0 ≤ deriv cutoffChi2 t ∧ 0 ≤ deriv (deriv cutoffChi2) t) ∧
        (F z ≤ -1 → deriv cutoffChi2 (F z) = 0 ∧ deriv (deriv cutoffChi2) (F z) = 0) := by
    intro z hz
    have hF_at : ContDiffAt ℝ 2 F z :=
      (hF_cd.contDiffAt (hO_δ_open.mem_nhds (hO_δ_sub hz))).of_le (by simp)
    refine ⟨?_, fun t => ⟨hχ₂_deriv_nonneg t, hχ₂_deriv2_nonneg t⟩,
      fun hle => ⟨hχ₂_deriv_zero (F z) hle, hχ₂_deriv2_zero (F z) hle⟩⟩
    dsimp only
    intro p f
    exact Hq_comp_real (M.G z) hχ₂_cd hF_at f
  have step4 :
      ∀ z ∈ ac.U ∩ closure S.Ω, -1 < F z →
        -(ac.rho_L s ^ 5) ≤ S.r z ∧ S.r z ≤ 0 ∧
          S.pi z ∈ ac.W ∧ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π := by
    intro z hz hFz
    have hz_ball : z ∈ Metric.ball S.z₀ ac.ρ_π := ac.U_sub_ball_ρ_π hz.1
    have hz_col : z ∈ closure S.Ω ∩ Metric.ball S.z₀ ac.ρ_π := ⟨hz.2, hz_ball⟩
    have hzU₀ : z ∈ S.U₀ := ac.U_sub_U₀ hz.1
    have hrz : S.r z ≤ 0 := (S.mem_closure_iff hzU₀).mp hz.2
    have hg_le : g_s z / (4 * ac.normM) ≤ 1 / 4 := (abs_le.mp (hg_div_bound z hz)).2
    have hlog_lt : Real.log ((δ - S.r z) / δ) < 11 / 4 := by
      have hsub : Real.log (δ - S.r z) - Real.log δ < 11 / 4 := by
        dsimp [F] at hFz
        linarith
      rwa [Real.log_div (by linarith : δ - S.r z ≠ 0) hδ_pos.ne']
    have hdiv_lt : (δ - S.r z) / δ < Real.exp (11 / 4) :=
      (Real.log_lt_iff_lt_exp (div_pos (by linarith) hδ_pos)).mp hlog_lt
    have hneg_r_lt : -S.r z < (Real.exp (11 / 4) - 1) * δ := by
      have hmul := (div_lt_iff₀ hδ_pos).mp hdiv_lt
      linarith
    have hexp_lt : Real.exp (11 / 4) - 1 < Real.exp 3 := by
      have hexp_mono : Real.exp (11 / 4) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hneg_r_exp3 : -S.r z < Real.exp 3 * δ :=
      hneg_r_lt.trans (mul_lt_mul_of_pos_right hexp_lt hδ_pos)
    have hneg_r_rho : -S.r z ≤ ac.rho_L s ^ 5 := by
      change -S.r z ≤ rhoLast n S.q T s ^ 5
      rw [rhoLast_eq_pow, ← pow_mul, mul_comm (expALast n S.q T) 5]
      have hsAL_le : s ^ expALast n S.q T ≤ s₂ ^ expALast n S.q T :=
        pow_le_pow_left₀ hs_pos.le hs_le_s₂ _
      have h1 : Real.exp 3 * s ^ expALast n S.q T ≤ 1 := by
        calc Real.exp 3 * s ^ expALast n S.q T
            ≤ Real.exp 3 * s₂ ^ expALast n S.q T :=
              mul_le_mul_of_nonneg_left hsAL_le (Real.exp_pos 3).le
          _ ≤ 1 := hb1
      have hpow5 : 0 ≤ s ^ (5 * expALast n S.q T) := pow_nonneg hs_pos.le _
      have hsplit : Real.exp 3 * δ =
          (Real.exp 3 * s ^ expALast n S.q T) * s ^ (5 * expALast n S.q T) := by
        rw [hδ_eq, show 6 * expALast n S.q T = expALast n S.q T + 5 * expALast n S.q T by omega,
          pow_add, mul_assoc]
      calc -S.r z
          ≤ Real.exp 3 * δ := hneg_r_exp3.le
        _ = (Real.exp 3 * s ^ expALast n S.q T) * s ^ (5 * expALast n S.q T) := hsplit
        _ ≤ 1 * s ^ (5 * expALast n S.q T) := mul_le_mul_of_nonneg_right h1 hpow5
        _ = s ^ (5 * expALast n S.q T) := one_mul _
    have hCpi_le : ac.C_π * |S.r z| ≤ ac.η := by
      rw [abs_of_nonpos hrz]
      have hpow6 : s ^ (6 * expALast n S.q T) ≤ s₂ ^ (6 * expALast n S.q T) :=
        pow_le_pow_left₀ hs_pos.le hs_le_s₂ _
      have hCπ_exp : 0 ≤ ac.C_π * Real.exp 3 :=
        mul_nonneg ac.collar.C_π_pos.le (Real.exp_pos 3).le
      calc ac.C_π * -S.r z
          ≤ ac.C_π * (Real.exp 3 * δ) :=
            mul_le_mul_of_nonneg_left hneg_r_exp3.le ac.collar.C_π_pos.le
        _ = ac.C_π * Real.exp 3 * s ^ (6 * expALast n S.q T) := by rw [hδ_eq]; ring
        _ ≤ ac.C_π * Real.exp 3 * s₂ ^ (6 * expALast n S.q T) :=
            mul_le_mul_of_nonneg_left hpow6 hCπ_exp
        _ ≤ ac.η := hb2
    have hpi_W : S.pi z ∈ ac.W := by
      refine ⟨(ac.collar.pi_mem_frontier_inter_ball z hz_col).1, ?_⟩
      rw [Metric.mem_closedBall]
      have hnorm : ‖z - S.pi z‖ ≤ ac.C_π * |S.r z| := ac.collar.norm_sub_pi_le z hz_col
      have hdist_z : dist z S.z₀ < ac.η := by simpa [assemblyConstants.U, Metric.mem_ball] using hz.1
      calc dist (S.pi z) S.z₀
          ≤ dist (S.pi z) z + dist z S.z₀ := dist_triangle _ _ _
        _ = ‖z - S.pi z‖ + dist z S.z₀ := by rw [dist_comm (S.pi z) z, dist_eq_norm]
        _ ≤ ac.η + ac.η := add_le_add (hnorm.trans hCpi_le) hdist_z.le
        _ ≤ 3 * ac.η := by linarith [ac.η_pos]
    exact ⟨by linarith, hrz, hpi_W, hz_col⟩
  have step5 :
      ∀ z ∈ ac.U ∩ closure S.Ω, -1 < F z →
        M.HqGe (fun w => 3 / 2 + g_s w / (4 * ac.normM) + Real.log δ) z
            (ac.P s / (4 * ac.normM)) ∧
          M.HqGe F z (ac.P s / (8 * ac.normM)) ∧
          0 < ac.P s / (8 * ac.normM) := by
    intro z hz hFz
    obtain ⟨h1, h2, hpiW, hz_col⟩ := step4 z hz hFz
    have hg_gain : M.HqGe g_s z (ac.P s) := hg_s_gain z hz_col hpiW h1 h2
    have hzU₀ : z ∈ S.U₀ := ac.U_sub_U₀ hz.1
    have hzO_s : z ∈ O_s := hO_s_sub ⟨hz.2, hzU₀⟩
    let c₀ : ℝ := 3 / 2 + Real.log δ
    let α : ℝ := (4 * ac.normM)⁻¹
    have hα_nonneg : 0 ≤ α := by positivity
    have hp_cd_const : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ 2 (fun _ : Cn n => c₀) U :=
      ⟨Set.univ, isOpen_univ, trivial, contDiffOn_const⟩
    have hp_cd_smul : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ 2 (α • g_s) U :=
      ⟨O_s, hO_s_open, hzO_s, (contDiffOn_const.smul (hg_s_cd.of_le (by simp)))⟩
    have hel := HqElementary S.hq_pos S.hq_le (M.posDef_on_U₀ hzU₀)
      hp_cd_const hp_cd_smul hα_nonneg
    have hgs_cd : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 g_s U :=
      ⟨O_s, hO_s_open, hzO_s, hg_s_cd.of_le (by simp)⟩
    have hel_smul := HqElementary S.hq_pos S.hq_le (M.posDef_on_U₀ hzU₀)
      hgs_cd hgs_cd hα_nonneg
    let pFn : Cn n → ℝ := fun w => 3 / 2 + g_s w / (4 * ac.normM) + Real.log δ
    have hpFn_eq : pFn = (fun _ : Cn n => c₀) + α • g_s := by
      funext w
      dsimp [pFn, c₀, α]
      ring
    have hp_Hq : M.HqGe pFn z (ac.P s / (4 * ac.normM)) := by
      intro p' f
      rw [hpFn_eq, hel.1.1 p' f, Hq_const_fn, zero_add, hel_smul.1.2 p' f]
      have hmul := mul_le_mul_of_nonneg_left (hg_gain p' f) hα_nonneg
      have heq1 : ac.P s / (4 * ac.normM) * fiberMetricNormSq (M.G z) f =
          α * (ac.P s * fiberMetricNormSq (M.G z) f) := by
        dsimp [α]
        ring
      rwa [heq1]
    have hp_cd : ContDiffAt ℝ 2 pFn z := by
      have hg_at : ContDiffAt ℝ 2 g_s z :=
        (hg_s_cd.contDiffAt (hO_s_open.mem_nhds hzO_s)).of_le (by simp)
      exact ((contDiffAt_const.add (hg_at.div_const (4 * ac.normM))).add contDiffAt_const)
    have hPs_lb : 2 * (S.q : ℝ) * C_93 ≤ ac.P s / (4 * ac.normM) := by
      have hs4 : s ^ 4 ≤ s₂ ^ 4 := pow_le_pow_left₀ hs_pos.le hs_le_s₂ 4
      have hs4_inv : (s₂ ^ 4)⁻¹ ≤ (s ^ 4)⁻¹ :=
        inv_anti₀ (pow_pos hs_pos 4) hs4
      have hPs_ge : K₃ ≤ ac.P s := by
        change K₃ ≤ (ac.c_star / 2) * (s ^ 4)⁻¹
        calc K₃ ≤ (ac.c_star / 2) * (s₂ ^ 4)⁻¹ := hb3
          _ ≤ (ac.c_star / 2) * (s ^ 4)⁻¹ :=
              mul_le_mul_of_nonneg_left hs4_inv (by linarith [ac.thm91Consts.c_star_pos])
      have hdiv := div_le_div_of_nonneg_right hPs_ge (by positivity : 0 ≤ 4 * ac.normM)
      have hK3_div : K₃ / (4 * ac.normM) = 2 * (S.q : ℝ) * C_93 := by
        dsimp [K₃]
        field_simp [hM_pos.ne']
        ring
      rwa [hK3_div] at hdiv
    have hlem := (hlem93.1 hC₀ hcollar hδ_pos z hz_col).2 hp_cd hp_Hq hPs_lb
    have hF_eq : (fun w => pFn w - Real.log (δ - S.r w)) = F := rfl
    have hPs8_pos : 0 < ac.P s / (8 * ac.normM) := by
      change 0 < ((ac.c_star / 2) * (s ^ 4)⁻¹) / (8 * ac.normM)
      have hcs : 0 < ac.c_star := ac.thm91Consts.c_star_pos
      positivity
    refine ⟨hp_Hq, ?_, hPs8_pos⟩
    have hdiv2 : ac.P s / (4 * ac.normM) / 2 = ac.P s / (8 * ac.normM) := by ring
    rwa [hF_eq, hdiv2] at hlem
  have step6 :
      ∀ z ∈ ac.U ∩ closure S.Ω, M.HqGe lam_δ z 0 := by
    intro z hz
    obtain ⟨hchain, hderiv_nonneg, hderiv_zero⟩ := step3 z hz
    dsimp only at hchain
    have hzU₀ : z ∈ S.U₀ := ac.U_sub_U₀ hz.1
    by_cases hle : F z ≤ -1
    · obtain ⟨hd1, hd2⟩ := hderiv_zero hle
      intro p f
      change 0 * fiberMetricNormSq (M.G z) f ≤ M.Hq lam_δ z f
      rw [zero_mul, hchain p f, hd1, hd2, zero_mul, zero_mul, add_zero]
    · have hgt : -1 < F z := lt_of_not_ge hle
      have hF_ge := (step5 z hz hgt).2.1
      have hPs_pos := (step5 z hz hgt).2.2
      obtain ⟨hd1_nn, hd2_nn⟩ := hderiv_nonneg (F z)
      intro p f
      change 0 * fiberMetricNormSq (M.G z) f ≤ M.Hq lam_δ z f
      rw [zero_mul, hchain p f]
      have hterm1 : 0 ≤ deriv cutoffChi2 (F z) * M.Hq F z f := by
        have hfn_nn : 0 ≤ fiberMetricNormSq (M.G z) f :=
          fiberMetricNormSq_nonneg (M.posDef_on_U₀ hzU₀) f
        have hHq_nn : 0 ≤ M.Hq F z f :=
          le_trans (mul_nonneg hPs_pos.le hfn_nn) (hF_ge p f)
        exact mul_nonneg hd1_nn hHq_nn
      have hterm2 : 0 ≤ deriv (deriv cutoffChi2) (F z) *
          ∑ I : MultiIdx n p,
            QA (Matrix.of fun j k =>
              Cn.mk (fun j => dReal F z (canonicalFrame (M.G z) j)) j *
                conj (Cn.mk (fun j => dReal F z (canonicalFrame (M.G z) j)) k))
              (FormFiber.coeff (frameCoeff (canonicalFrame (M.G z)) f) I) := by
        refine mul_nonneg hd2_nn (Finset.sum_nonneg fun I _ => ?_)
        exact QA_rankOne_nonneg _ _
      exact add_nonneg hterm1 hterm2
  have step7 :
      ∀ z ∈ ac.U ∩ S.strip δ,
        M.HqGe lam_δ z (ac.c_fin * δ ^ (-(2 * ac.eps_w))) := by
    intro z ⟨hzU, hzstrip⟩
    have hz_col_cl : z ∈ ac.U ∩ closure S.Ω := ⟨hzU, hzstrip.1.1⟩
    have hlog2_lt : Real.log 2 < 1 := by
      have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have hsq : (2 : ℝ) < Real.exp 1 := by
        have hexp1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]
          norm_num
        nlinarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hsq
    have hr_ge : -δ ≤ S.r z := hzstrip.2.1
    have hr_le : S.r z ≤ 0 := hzstrip.2.2
    have hlog_ge : -Real.log 2 ≤ Real.log δ - Real.log (δ - S.r z) := by
      have hle : δ - S.r z ≤ 2 * δ := by linarith
      have hlog : Real.log (δ - S.r z) ≤ Real.log (2 * δ) :=
        Real.log_le_log (by linarith) hle
      rw [Real.log_mul (by norm_num) hδ_pos.ne'] at hlog
      linarith
    have hg_ge : -(1 / 4 : ℝ) ≤ g_s z / (4 * ac.normM) :=
      (abs_le.mp (hg_div_bound z hz_col_cl)).1
    have hFz_gt : 1 / 4 < F z := by
      dsimp [F]
      linarith
    have hFz_act : -1 < F z := by linarith
    have hev_chi : cutoffChi2 =ᶠ[nhds (F z)] (fun t : ℝ => t / 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hFz_gt] with t ht
      exact hχ₂_half t ht.le
    have hd1 : deriv cutoffChi2 (F z) = 1 / 2 := by
      rw [hev_chi.deriv_eq]
      have h : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) (F z) := by
        simpa using (hasDerivAt_id (F z)).div_const 2
      exact h.deriv
    have hd2 : deriv (deriv cutoffChi2) (F z) = 0 := by
      have hev_d : deriv cutoffChi2 =ᶠ[nhds (F z)] (fun _ : ℝ => (1 / 2 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hFz_gt] with t ht
        have hev_t : cutoffChi2 =ᶠ[nhds t] (fun u : ℝ => u / 2) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
          exact hχ₂_half u hu.le
        rw [hev_t.deriv_eq]
        exact ((hasDerivAt_id t).div_const 2).deriv
      rw [hev_d.deriv_eq]
      simp
    have hchain := (step3 z hz_col_cl).1
    dsimp only at hchain
    have hF_ge := (step5 z hz_col_cl hFz_act).2.1
    have hconst : ac.c_fin * δ ^ (-(2 * ac.eps_w)) = ac.P s / (16 * ac.normM) := by
      have hrpow : δ ^ (-(2 * ac.eps_w)) = (s ^ 4)⁻¹ := by
        change δ ^ (-(2 * assemblyEpsW n S.q T)) = (s ^ 4)⁻¹
        have heps_eq : -(2 * assemblyEpsW n S.q T) =
            ((1 : ℝ) / (ac.A_star : ℝ)) * (-4 : ℝ) := by
          unfold assemblyEpsW
          change -(2 * (2 / (ac.A_star : ℝ))) = ((1 : ℝ) / (ac.A_star : ℝ)) * (-4 : ℝ)
          ring
        rw [heps_eq, Real.rpow_mul hδ_pos.le]
        change s ^ (-4 : ℝ) = (s ^ 4)⁻¹
        rw [Real.rpow_neg hs_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrpow]
      change assemblyCFin ac.c_star ac.M_L * (s ^ 4)⁻¹ =
        ((ac.c_star / 2) * (s ^ 4)⁻¹) / (16 * ac.normM)
      unfold assemblyCFin
      change ac.c_star / (32 * ac.normM) * (s ^ 4)⁻¹ =
        ((ac.c_star / 2) * (s ^ 4)⁻¹) / (16 * ac.normM)
      ring
    intro p f
    change ac.c_fin * δ ^ (-(2 * ac.eps_w)) * fiberMetricNormSq (M.G z) f ≤ M.Hq lam_δ z f
    rw [hconst, hchain p f, hd1, hd2, zero_mul, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (hF_ge p f) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlin : (ac.P s / (16 * ac.normM)) * fiberMetricNormSq (M.G z) f =
        (1 / 2 : ℝ) * ((ac.P s / (8 * ac.normM)) * fiberMetricNormSq (M.G z) f) := by
      ring
    rwa [hlin]
  exact ⟨O_δ, lam_δ, step1.1, step1.2.1, step1.2.2, step2, step6, step7⟩

end Catlin.C87.W8
