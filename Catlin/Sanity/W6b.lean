import Catlin.C87.W6b.NormalizedFamily

/-!
# Catlin.Sanity.W6b

Non-vacuity, sharpness, and junk-value sanity suite for Chapter `W6b`
(blueprint definition `c87:def:3.11`: `Catlin.C87.normalizedFamily` and companions).

## Verified examples (all proved unconditionally from Core and Mathlib)

1. **General-dimension flat `q`-ball embeddings (`1 ≤ q ≤ n`)**: for every `1 ≤ q ≤ n` and
   `z₀ ∈ ℂⁿ`, `g_σ(x) = z₀ + stdEmbed(x)` over `S = (0, 1]` satisfies
   `Catlin.C87.normalizedFamily (Set.Ioc 0 1) g 1 1` and `familyApproaches (Set.Ioc 0 1) g z₀`.
2. **Siegel model hypersurface in `ℂ^{q+1}` (`1 ≤ q`)**: for
   `r_Siegel(z₀, z') = 2 Re(z₀) + ∑_{ν=1}^q ‖z_ν‖²` and `Ω_Siegel = {r_Siegel < 0}`,
   * `Catlin.C87.W6.setting (q + 1) q (siegelDom q) Set.univ 0 (rSiegel q)` holds;
   * the tangential `q`-ball family `g_σ(x) = (0, x)` satisfies `normalizedFamily` with `(1, 1)`
     (witnessed on the non-initial minor `Fin.succ : Fin q → Fin (q + 1)`), approaches `0`, and has
     `familyOrderOfContactGe (Set.Ioc 0 1) _ Set.univ (rSiegel q) 2`;
   * **sharpness / non-triviality**: for every `η > 2`,
     `¬ familyOrderOfContactGe (Set.Ioc 0 1) _ Set.univ (rSiegel q) η`.
3. **Discrete-sequence interior family**: over `seqScales = {1 / (k + 1) : k ∈ ℕ}`, the
   `σ`-dependent family `g_σ(x) = (-σ², x)` satisfies `normalizedFamily seqScales _ 1 1`, has
   `g_σ(0) ≠ 0` yet approaches `0 ∈ bΩ_Siegel`, maps every `B^q(0, σ)` strictly inside `Ω_Siegel`,
   and has order of contact `≥ 2`.
4. **Degenerate / junk-value checks**: verifies `False` at `q = 0`, `q > n`, `n = 0`, and `S = ∅`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87

namespace Catlin.Sanity.W6b

/-! ## 1. Standard isometric `q`-plane embedding `ℂ^q →L[ℂ] ℂ^n` (`1 ≤ q ≤ n`) -/

/-- Standard coordinate embedding `ℂ^q →L[ℂ] ℂ^n` into the first `q` coordinates (`q ≤ n`). -/
noncomputable def stdEmbed {n q : ℕ} (hq : q ≤ n) : Cn q →L[ℂ] Cn n :=
  matrixToCLM (Matrix.of fun (i : Fin n) (ν : Fin q) => if i = Fin.castLE hq ν then 1 else 0)

@[simp] theorem stdEmbed_apply_castLE {n q : ℕ} (hq : q ≤ n) (x : Cn q) (ν : Fin q) :
    stdEmbed hq x (Fin.castLE hq ν) = x ν := by
  simp [stdEmbed, (Fin.strictMono_castLE hq).injective.eq_iff]

theorem stdEmbed_apply_of_ge {n q : ℕ} (hq : q ≤ n) (x : Cn q) {k : Fin n} (hk : q ≤ k.val) :
    stdEmbed hq x k = 0 := by
  simp only [stdEmbed, matrixToCLM_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_
  have hne : k ≠ Fin.castLE hq μ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  simp [hne]

theorem norm_stdEmbed_apply {n q : ℕ} (hq : q ≤ n) (x : Cn q) :
    ‖stdEmbed hq x‖ = ‖x‖ := by
  have hsq : ‖stdEmbed hq x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin q ↪ Fin n := ⟨Fin.castLE hq, (Fin.strictMono_castLE hq).injective⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change ‖stdEmbed hq x (Fin.castLE hq ν)‖ ^ 2 = ‖x ν‖ ^ 2
      rw [stdEmbed_apply_castLE]
    · intro k _ hk
      have hge : q ≤ k.val := by
        by_contra hlt
        push Not at hlt
        apply hk
        rw [Finset.mem_map]
        exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [stdEmbed_apply_of_ge hq x hge]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem opNorm_stdEmbed_le_one {n q : ℕ} (hq : q ≤ n) :
    ‖stdEmbed hq‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, norm_stdEmbed_apply]

theorem holJacSubmatrix_stdEmbed {n q : ℕ} (hq : q ≤ n) (x : Cn q) :
    holJacSubmatrix (stdEmbed hq) x (Fin.castLE hq) = (1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [holJacSubmatrix, ← clmMatrix_fderiv_eq_holJacMatrix (stdEmbed hq).differentiableAt,
    (stdEmbed hq).fderiv, stdEmbed, clmMatrix_matrixToCLM]
  ext μ ν
  simp [Matrix.one_apply, (Fin.strictMono_castLE hq).injective.eq_iff]

theorem zero_mem_closure_Ioc_one : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
  rw [closure_Ioc zero_ne_one]
  exact Set.left_mem_Icc.mpr zero_le_one

/-- General-dimension non-vacuity: for any `1 ≤ q ≤ n` and `z₀ ∈ ℂ^n`, `g_σ(x) = z₀ + stdEmbed(x)`
over `S = (0, 1]` is a normalized family with `(C₀, c₀) = (1, 1)` approaching `z₀`. -/
theorem normalizedFamily_shifted_stdEmbed {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (z₀ : Cn n) :
    normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ x => z₀ + stdEmbed hqn x) 1 1 ∧
      familyApproaches (Set.Ioc (0 : ℝ) 1) (fun _ x => z₀ + stdEmbed hqn x) z₀ := by
  have h0 : normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ x => stdEmbed hqn x) 1 1 :=
    { hq_pos := hq1
      hq_le := hqn
      index_subset := fun _ hσ => hσ.1
      zero_mem_closure := zero_mem_closure_Ioc_one
      C₀_pos := zero_lt_one
      c₀_pos := zero_lt_one
      holo := fun _ _ => (stdEmbed hqn).differentiable.differentiableOn
      fderiv_le := fun _ _ x _ => by
        rw [(stdEmbed hqn).fderiv]
        exact opNorm_stdEmbed_le_one hqn
      exists_minor := fun _ _ => by
        refine exists_strictMono_holJacMinor_of_castLE hqn _ 0 ?_
        simp [holJacMinor, holJacSubmatrix_stdEmbed] }
  refine ⟨h0.add_const z₀, ?_⟩
  have hconst : (fun _ : ℝ => z₀ + stdEmbed hqn 0) = fun _ : ℝ => z₀ := by
    funext _
    simp
  unfold familyApproaches
  rw [hconst]
  exact tendsto_const_nhds

/-! ## 2. Tangential `q`-balls on the Siegel hypersurface in `ℂ^{q+1}` (`1 ≤ q`) -/

/-- Siegel model defining function `r(z₀, z₁, …, z_q) = 2 Re(z₀) + ∑_{ν=0}^{q-1} ‖z_{ν+1}‖²`
on `ℂ^{q+1}`. -/
noncomputable def rSiegel (q : ℕ) (z : Cn (q + 1)) : ℝ :=
  2 * (z 0).re + ∑ ν : Fin q, ‖z ν.succ‖ ^ 2

/-- Siegel model domain `Ω_Siegel = {z ∈ ℂ^{q+1} : rSiegel q z < 0}`. -/
def siegelDom (q : ℕ) : Set (Cn (q + 1)) :=
  {z : Cn (q + 1) | rSiegel q z < 0}

/-- Tangential `q`-plane embedding `x ↦ (0, x) = ∑_ν x_ν e_{ν+1}` into `ℂ^{q+1}`. -/
noncomputable def tanEmbed (q : ℕ) : Cn q →L[ℂ] Cn (q + 1) :=
  matrixToCLM (Matrix.of fun (i : Fin (q + 1)) (ν : Fin q) => if i = ν.succ then 1 else 0)

@[simp] theorem tanEmbed_apply_zero (q : ℕ) (x : Cn q) :
    tanEmbed q x 0 = 0 := by
  simp [tanEmbed, (Fin.succ_ne_zero _).symm]

@[simp] theorem tanEmbed_apply_succ (q : ℕ) (x : Cn q) (ν : Fin q) :
    tanEmbed q x ν.succ = x ν := by
  simp [tanEmbed, Fin.succ_inj]

theorem norm_tanEmbed_apply (q : ℕ) (x : Cn q) :
    ‖tanEmbed q x‖ = ‖x‖ := by
  have hsq : ‖tanEmbed q x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [tanEmbed_apply_zero, tanEmbed_apply_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem opNorm_tanEmbed_le_one (q : ℕ) :
    ‖tanEmbed q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, norm_tanEmbed_apply]

theorem holJacSubmatrix_tanEmbed (q : ℕ) (x : Cn q) :
    holJacSubmatrix (tanEmbed q) x Fin.succ = (1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [holJacSubmatrix, ← clmMatrix_fderiv_eq_holJacMatrix (tanEmbed q).differentiableAt,
    (tanEmbed q).fderiv, tanEmbed, clmMatrix_matrixToCLM]
  ext μ ν
  simp [Matrix.one_apply, Fin.succ_inj]

@[simp] theorem rSiegel_tanEmbed (q : ℕ) (x : Cn q) :
    rSiegel q (tanEmbed q x) = ‖x‖ ^ 2 := by
  simp [rSiegel, EuclideanSpace.norm_sq_eq]

private theorem tendsto_neg_inv_succ_complex :
    Filter.Tendsto (fun k : ℕ => Complex.ofReal (-(((k + 1 : ℕ) : ℝ)⁻¹)))
      Filter.atTop (𝓝 (0 : ℂ)) := by
  have hinv : Filter.Tendsto (fun k : ℕ => -(((k + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (𝓝 (-(0 : ℝ))) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).neg
  rw [neg_zero] at hinv
  have hc := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hinv
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun _ => rfl

/-- `Catlin.C87.W6.setting` holds on `(siegelDom q, Set.univ, 0, rSiegel q)` for every `1 ≤ q`. -/
theorem setting_siegelDom {q : ℕ} (hq : 1 ≤ q) :
    W6.setting (q + 1) q (siegelDom q) Set.univ 0 (rSiegel q) := by
  let L0 : Cn (q + 1) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (q + 1))).restrictScalars ℝ))
  let Lre : Fin q → Cn (q + 1) →L[ℝ] ℝ := fun ν =>
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) ν.succ).restrictScalars ℝ)
  let Lim : Fin q → Cn (q + 1) →L[ℝ] ℝ := fun ν =>
    Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) ν.succ).restrictScalars ℝ)
  have hr_eq : rSiegel q = fun z => L0 z + ∑ ν : Fin q, (Lre ν z ^ 2 + Lim ν z ^ 2) := by
    funext z
    simp [rSiegel, L0, Lre, Lim, Complex.sq_norm, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  refine
    { hq_pos := hq
      hq_le := Nat.le_succ q
      mem_nhd := Set.mem_univ 0
      mem_frontier := ?_
      isDefiningOn :=
        { isOpen := isOpen_univ
          smooth := ?_
          dr_ne := ?_
          mem_iff := fun _ _ => Iff.rfl } }
  · refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun k => Complex.ofReal (-(((k + 1 : ℕ) : ℝ)⁻¹)) • Cn.e (0 : Fin (q + 1)),
        fun k => ?_, ?_⟩
      · let t : ℝ := -(((k + 1 : ℕ) : ℝ)⁻¹)
        change rSiegel q (Complex.ofReal t • Cn.e (0 : Fin (q + 1))) < 0
        have ht_neg : t < 0 := neg_neg_of_pos (by positivity)
        have htail : ∑ ν : Fin q,
            ‖(Complex.ofReal t • Cn.e (0 : Fin (q + 1))) ν.succ‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun ν _ => ?_
          have hne : ν.succ ≠ (0 : Fin (q + 1)) := Fin.succ_ne_zero ν
          simp [hne]
        unfold rSiegel
        rw [htail, add_zero]
        have h0c : ((Complex.ofReal t • Cn.e (0 : Fin (q + 1))) 0).re = t := by
          have happ : (Complex.ofReal t • (Cn.e (0 : Fin (q + 1)) : Cn (q + 1))) 0 =
              Complex.ofReal t * (Cn.e (0 : Fin (q + 1)) : Cn (q + 1)) 0 := rfl
          have he0 : (Cn.e (0 : Fin (q + 1)) : Cn (q + 1)) 0 = 1 := by simp [Cn.e]
          rw [happ, he0, mul_one, Complex.ofReal_re]
        rw [h0c]
        linarith
      · simpa using tendsto_neg_inv_succ_complex.smul_const (Cn.e (0 : Fin (q + 1)))
    · intro hint
      have h0 : (0 : Cn (q + 1)) ∈ siegelDom q := interior_subset hint
      change rSiegel q 0 < 0 at h0
      simp [rSiegel] at h0
  · rw [hr_eq]
    exact (L0.contDiff.add (ContDiff.sum fun ν _ =>
      ((Lre ν).contDiff.pow 2).add ((Lim ν).contDiff.pow 2))).contDiffOn
  · intro z _ h0
    have hsum : HasFDerivAt (fun w : Cn (q + 1) => ∑ ν : Fin q, (Lre ν w ^ 2 + Lim ν w ^ 2))
        (∑ ν : Fin q, (((2 * Lre ν z) • Lre ν) + ((2 * Lim ν z) • Lim ν))) z := by
      refine HasFDerivAt.fun_sum fun ν _ => ?_
      have h1 : HasFDerivAt (fun w => Lre ν w ^ 2) ((2 * Lre ν z) • Lre ν) z := by
        simpa [pow_one] using (Lre ν).hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun w => Lim ν w ^ 2) ((2 * Lim ν z) • Lim ν) z := by
        simpa [pow_one] using (Lim ν).hasFDerivAt.pow 2
      exact h1.add h2
    have hd : HasFDerivAt (rSiegel q)
        (L0 + ∑ ν : Fin q, (((2 * Lre ν z) • Lre ν) + ((2 * Lim ν z) • Lim ν))) z := by
      rw [hr_eq]
      exact L0.hasFDerivAt.add hsum
    have hev : fderiv ℝ (rSiegel q) z (Cn.e 0) = 2 := by
      rw [hd.fderiv]
      have htail0 : (∑ ν : Fin q, (((2 * Lre ν z) • Lre ν) + ((2 * Lim ν z) • Lim ν)))
          (Cn.e 0) = 0 := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun ν _ => ?_
        have hne : ν.succ ≠ (0 : Fin (q + 1)) := Fin.succ_ne_zero ν
        simp [Lre, Lim, hne]
      simp [L0, Cn.e, htail0]
    rw [h0] at hev
    norm_num at hev

/-- End-to-end sanity check (`1 ≤ q`): the tangential `q`-ball family `g_σ(x) = (0, x)` on the
Siegel hypersurface in `ℂ^{q+1}` is a normalized family with `(C₀, c₀) = (1, 1)`, approaches `0`,
and has order of contact `≥ 2`. -/
theorem normalizedFamily_siegel_tangent {q : ℕ} (hq : 1 ≤ q) :
    normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ => tanEmbed q) 1 1 ∧
      familyApproaches (Set.Ioc (0 : ℝ) 1) (fun _ => tanEmbed q) 0 ∧
      familyOrderOfContactGe (Set.Ioc (0 : ℝ) 1) (fun _ => tanEmbed q)
        Set.univ (rSiegel q) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      { hq_pos := hq
        hq_le := Nat.le_succ q
        index_subset := fun _ hσ => hσ.1
        zero_mem_closure := zero_mem_closure_Ioc_one
        C₀_pos := zero_lt_one
        c₀_pos := zero_lt_one
        holo := fun _ _ => (tanEmbed q).differentiable.differentiableOn
        fderiv_le := fun _ _ x _ => by
          rw [(tanEmbed q).fderiv]
          exact opNorm_tanEmbed_le_one q
        exists_minor := fun _ _ =>
          ⟨Fin.succ, Fin.strictMono_succ, by simp [holJacMinor, holJacSubmatrix_tanEmbed]⟩ }
  · unfold familyApproaches
    have h0 : (fun _ : ℝ => tanEmbed q 0) = fun _ : ℝ => (0 : Cn (q + 1)) := by
      funext _; simp
    rw [h0]
    exact tendsto_const_nhds
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun σ _ _ => ⟨Set.subset_univ _, fun x hx => ?_⟩⟩
    have hx_lt : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [rSiegel_tanEmbed, abs_of_nonneg (sq_nonneg ‖x‖), one_mul, Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2

/-! ## 3. Sharpness (`¬ orderOfContactGe η` for `η > 2`) and discrete interior family -/

private theorem norm_ofReal_smul_e {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (j : Fin m) :
    ‖Complex.ofReal c • (Cn.e j : Cn m)‖ = c := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have h1 : ‖(Cn.e j : Cn m)‖ = 1 := by simp [Cn.e]
  rw [h1, mul_one]

/-- Non-triviality / sharpness check: the tangential family `g_σ(x) = (0, x)` on the Siegel
hypersurface does **not** have order of contact `≥ η` for any `η > 2`. -/
theorem not_orderOfContactGe_siegel_tangent_of_gt_two {q : ℕ} (hq : 1 ≤ q) {η : ℝ}
    (hη : 2 < η) :
    ¬ familyOrderOfContactGe (Set.Ioc (0 : ℝ) 1) (fun _ => tanEmbed q)
        Set.univ (rSiegel q) η := by
  rintro ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  have hsub_pos : 0 < η - 2 := sub_pos.mpr hη
  have htend0 : Filter.Tendsto (fun σ : ℝ => σ ^ (η - 2)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc := (Real.continuousAt_rpow_const 0 (η - 2) (Or.inr hsub_pos.le)).tendsto
    rwa [Real.zero_rpow hsub_pos.ne'] at hc
  have htend : Filter.Tendsto (fun σ : ℝ => C₁ * σ ^ (η - 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (C₁ * 0)) :=
    (htend0.mono_left nhdsWithin_le_nhds).const_mul C₁
  rw [mul_zero] at htend
  have hev1 : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), ‖C₁ * σ ^ (η - 2) - 0‖ < (1 / 4 : ℝ) :=
    Metric.tendsto_nhds.mp htend (1 / 4) (by norm_num)
  have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), σ ∈ Set.Ioo (0 : ℝ) (min 1 σ₁) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one hσ₁)
  obtain ⟨σ, hsmall, hmem⟩ := (hev1.and hev2).exists
  have hσ_pos : 0 < σ := hmem.1
  have hσ_le_one : σ ≤ 1 := (lt_min_iff.mp hmem.2).1.le
  have hσ_lt_σ₁ : σ < σ₁ := (lt_min_iff.mp hmem.2).2
  let i₀ : Fin q := ⟨0, hq⟩
  let x₀ : Cn q := Complex.ofReal (σ / 2) • Cn.e i₀
  have hx₀_norm : ‖x₀‖ = σ / 2 := norm_ofReal_smul_e (half_pos hσ_pos).le i₀
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Cn q) σ := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    exact half_lt_self hσ_pos
  have hle := (hbd σ ⟨hσ_pos, hσ_le_one⟩ hσ_lt_σ₁).2 x₀ hx₀_ball
  rw [rSiegel_tanEmbed, hx₀_norm, abs_of_nonneg (sq_nonneg (σ / 2))] at hle
  have hrpow_split : C₁ * σ ^ η = (C₁ * σ ^ (η - 2)) * σ ^ 2 := by
    have hsplit : σ ^ η = σ ^ (η - 2) * σ ^ (2 : ℝ) := by
      rw [← Real.rpow_add hσ_pos, sub_add_cancel]
    rw [hsplit, Real.rpow_two]
    ring
  have hsmall' : C₁ * σ ^ (η - 2) < 1 / 4 := by
    have hnn : 0 ≤ C₁ * σ ^ (η - 2) := mul_nonneg hC₁.le (Real.rpow_nonneg hσ_pos.le _)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn] at hsmall
    exact hsmall
  have hstrict : C₁ * σ ^ η < (σ / 2) ^ 2 := by
    rw [hrpow_split]
    calc (C₁ * σ ^ (η - 2)) * σ ^ 2 < (1 / 4) * σ ^ 2 :=
          mul_lt_mul_of_pos_right hsmall' (pow_pos hσ_pos 2)
      _ = (σ / 2) ^ 2 := by ring
  linarith

/-- Discrete scale set `seqScales = {1 / (k + 1) : k ∈ ℕ} ⊆ (0, 1]`. -/
def seqScales : Set ℝ :=
  Set.range fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹

/-- `σ`-dependent interior Siegel family `g_σ(x) = (-σ², x)` (`M_σ ⊆ Ω_Siegel`, `g_σ(0) ≠ 0`). -/
noncomputable def siegelInteriorFamily (q : ℕ) (σ : ℝ) (x : Cn q) : Cn (q + 1) :=
  Complex.ofReal (-(σ ^ 2)) • Cn.e (0 : Fin (q + 1)) + tanEmbed q x

/-- Complete verification on the discrete, `σ`-dependent interior family `siegelInteriorFamily`:
satisfies `normalizedFamily`, `g_σ(0) ≠ 0`, `familyApproaches _ _ 0`, `M_σ ⊆ siegelDom q`, and
`familyOrderOfContactGe _ _ Set.univ (rSiegel q) 2`. -/
theorem siegelInteriorFamily_props {q : ℕ} (hq : 1 ≤ q) :
    normalizedFamily seqScales (siegelInteriorFamily q) 1 1 ∧
      (∀ σ ∈ seqScales, siegelInteriorFamily q σ 0 ≠ 0) ∧
      familyApproaches seqScales (siegelInteriorFamily q) 0 ∧
      (∀ σ ∈ seqScales, manifoldImage (siegelInteriorFamily q) σ ⊆ siegelDom q) ∧
      familyOrderOfContactGe seqScales (siegelInteriorFamily q)
        Set.univ (rSiegel q) 2 := by
  have hsub_pos : seqScales ⊆ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨k, rfl⟩
    change (0 : ℝ) < (((k + 1 : ℕ) : ℝ))⁻¹
    positivity
  have htend_seq : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹)
      Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hcl_seq : (0 : ℝ) ∈ closure seqScales :=
    mem_closure_of_tendsto htend_seq
      (Filter.Eventually.of_forall fun k => ⟨k, rfl⟩)
  have hsub_Ioc : seqScales ⊆ Set.Ioc (0 : ℝ) 1 := by
    rintro _ ⟨k, rfl⟩
    refine ⟨by positivity, ?_⟩
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
  have hfam : normalizedFamily seqScales (siegelInteriorFamily q) 1 1 :=
    { hq_pos := hq
      hq_le := Nat.le_succ q
      index_subset := hsub_pos
      zero_mem_closure := hcl_seq
      C₀_pos := zero_lt_one
      c₀_pos := zero_lt_one
      holo := fun σ _ =>
        (differentiableOn_const _).add (tanEmbed q).differentiable.differentiableOn
      fderiv_le := fun σ _ x _ => by
        have hf : HasFDerivAt (siegelInteriorFamily q σ) (tanEmbed q) x :=
          (tanEmbed q).hasFDerivAt.const_add
            (Complex.ofReal (-(σ ^ 2)) • Cn.e (0 : Fin (q + 1)))
        rw [hf.fderiv]
        exact opNorm_tanEmbed_le_one q
      exists_minor := fun σ hσ => by
        have htan := ((normalizedFamily_siegel_tangent hq).1.restrict_index
          hsub_Ioc hcl_seq).add_const
          (Complex.ofReal (-(σ ^ 2)) • Cn.e (0 : Fin (q + 1)))
        exact htan.exists_minor σ hσ }
  have h0coord : ∀ (σ : ℝ) (x : Cn q), (siegelInteriorFamily q σ x 0).re = -(σ ^ 2) := by
    intro σ x
    have htan0 : tanEmbed q x 0 = 0 := tanEmbed_apply_zero q x
    have happ : siegelInteriorFamily q σ x 0 =
        Complex.ofReal (-(σ ^ 2)) * (Cn.e (0 : Fin (q + 1)) 0) + tanEmbed q x 0 := rfl
    rw [happ, htan0, add_zero]
    have he0 : (Cn.e (0 : Fin (q + 1)) : Cn (q + 1)) 0 = 1 := by simp [Cn.e]
    rw [he0, mul_one, Complex.ofReal_re]
  have hne0 : ∀ σ ∈ seqScales, siegelInteriorFamily q σ 0 ≠ 0 := by
    intro σ hσ h0
    have hσ_pos : 0 < σ := hsub_pos hσ
    have hc0 := congrArg (fun z : Cn (q + 1) => (z 0).re) h0
    rw [h0coord] at hc0
    have hzero : ((0 : Cn (q + 1)) 0).re = 0 := rfl
    rw [hzero] at hc0
    nlinarith [pow_pos hσ_pos 2]
  have happr : familyApproaches seqScales (siegelInteriorFamily q) 0 := by
    rw [familyApproaches_iff_metric hsub_pos]
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun σ hσ hlt => ?_⟩
    have hσ_pos : 0 < σ := hsub_pos hσ
    have hσ_lt1 : σ < 1 := (lt_min_iff.mp hlt).1
    have hσ_ltε : σ < ε := (lt_min_iff.mp hlt).2
    have hval0 : siegelInteriorFamily q σ 0 - 0 =
        -(Complex.ofReal (σ ^ 2) • Cn.e (0 : Fin (q + 1))) := by
      apply Cn.ext
      intro k
      simp [siegelInteriorFamily]
    have hnorm0 : ‖siegelInteriorFamily q σ 0 - 0‖ = σ ^ 2 := by
      rw [hval0, norm_neg]
      exact norm_ofReal_smul_e (sq_nonneg σ) 0
    rw [hnorm0]
    calc σ ^ 2 = σ * σ := sq σ
      _ < 1 * σ := mul_lt_mul_of_pos_right hσ_lt1 hσ_pos
      _ = σ := one_mul σ
      _ < ε := hσ_ltε
  have hr_val : ∀ (σ : ℝ) (x : Cn q),
      rSiegel q (siegelInteriorFamily q σ x) = -2 * σ ^ 2 + ‖x‖ ^ 2 := by
    intro σ x
    have hsucc : ∀ ν : Fin q, siegelInteriorFamily q σ x ν.succ = x ν := by
      intro ν
      have hne : ν.succ ≠ (0 : Fin (q + 1)) := Fin.succ_ne_zero ν
      have happ : siegelInteriorFamily q σ x ν.succ =
          Complex.ofReal (-(σ ^ 2)) * (Cn.e (0 : Fin (q + 1)) ν.succ) +
            tanEmbed q x ν.succ := rfl
      have he : (Cn.e (0 : Fin (q + 1)) : Cn (q + 1)) ν.succ = 0 := by simp [Cn.e, hne]
      rw [happ, he, mul_zero, zero_add, tanEmbed_apply_succ]
    unfold rSiegel
    rw [h0coord]
    simp only [hsucc, ← EuclideanSpace.norm_sq_eq]
    ring
  have himg : ∀ σ ∈ seqScales, manifoldImage (siegelInteriorFamily q) σ ⊆ siegelDom q := by
    intro σ hσ
    rintro _ ⟨x, hx, rfl⟩
    have hσ_pos : 0 < σ := hsub_pos hσ
    have hx_lt : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_sq : ‖x‖ ^ 2 < σ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_pos hσ_pos])
    change rSiegel q (siegelInteriorFamily q σ x) < 0
    rw [hr_val]
    nlinarith [hx_sq, pow_pos hσ_pos 2]
  have hcontact : familyOrderOfContactGe seqScales (siegelInteriorFamily q)
      Set.univ (rSiegel q) 2 := by
    refine ⟨3, 1, by norm_num, zero_lt_one, fun σ _ _ => ⟨Set.subset_univ _, fun x hx => ?_⟩⟩
    have hx_lt : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_sq : ‖x‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2
    rw [hr_val, Real.rpow_two, abs_le]
    constructor <;> nlinarith [hx_sq, sq_nonneg ‖x‖, sq_nonneg σ]
  exact ⟨hfam, hne0, happr, himg, hcontact⟩

/-! ## 4. Degenerate / junk-value checks -/

theorem sanity_not_normalizedFamily_zero_q :
    ¬ normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ (_ : Cn 0) => (0 : Cn 2)) 1 1 :=
  not_normalizedFamily_zero _ _ 1 1

theorem sanity_not_normalizedFamily_q_gt_n :
    ¬ normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ (_ : Cn 3) => (0 : Cn 2)) 1 1 :=
  not_normalizedFamily_of_gt (by decide) _ _ 1 1

theorem sanity_not_normalizedFamily_dim_zero :
    ¬ normalizedFamily (Set.Ioc (0 : ℝ) 1) (fun _ (_ : Cn 1) => (0 : Cn 0)) 1 1 :=
  not_normalizedFamily_dim_zero _ _ 1 1

theorem sanity_not_normalizedFamily_empty :
    ¬ normalizedFamily (∅ : Set ℝ) (fun _ (x : Cn 1) => x) 1 1 :=
  not_normalizedFamily_empty _ 1 1

end Catlin.Sanity.W6b
