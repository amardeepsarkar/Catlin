import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta
import Catlin.Standard.FourierSobolev.KN.BoundaryCoords
import Catlin.Standard.FourierSobolev.KN.CommutatorQ1

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.GradCommutator

(K4) `partialDirWeak_locFormTanBessel_commutator`:
`‖∂_k(T u) - T(∂_k u)‖² ≤ C · (tanRegGradEnergy r_prev χ₁ u + commLowerEnergy u + ‖∇u‖²)`,
uniformly in `δ > 0`.

Proof plan.
1. (`gradComm_smooth`) the bound for `φ ∈ SmoothDomQ`: in the boundary chart `T` acts as
   `χ̃ · Λ^r_δ (χ φ)~`, `Λ^r_δ` commutes with every chart derivative (tangential multiplier,
   applied slice by slice), so the commutator consists of cutoff/frame derivative terms
   (order `r ≤ r_prev + ε`) and `[b_j, Λ^r_δ] ∂_{y_j}` (order `r - 1 ≤ r_prev` on `∇φ`).
2. (closure, fixed `δ`) approximate `u ∈ InSmoothH1Closure` by `φ_j ∈ SmoothDomQ`; the right-hand
   side is continuous along `φ_j → u` (`rhs_tendsto`) and so is the left-hand side
   (`lhs_tendsto`), then pass to the limit.
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section GradCommutatorHelpers

/-! ### Generic `L²` continuity helpers -/

/-- `L²` convergence of forms implies convergence of the squared norms. -/
private lemma l2NormSq_tendsto_of_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {f : ℕ → PQForm n p q} {g : PQForm n p q} (hf : ∀ j, C83.W9.MemL2Form S (f j))
    (hg : C83.W9.MemL2Form S g)
    (h : Tendsto (fun j => S.l2NormSq (f j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => S.l2NormSq (f j)) atTop (𝓝 (S.l2NormSq g)) := by
  let x : ℕ → L2G S p q := fun j => L2G.ofForm (f j) (hf j)
  let y : L2G S p q := L2G.ofForm g hg
  have hxy : ∀ j, ‖x j - y‖ ^ 2 = S.l2NormSq (f j - g) := fun j => by
    rw [L2G.norm_sq_eq]
    apply l2NormSq_congr_ae
    filter_upwards [L2G.rep_sub (x j) y, L2G.rep_ofForm (hf j), L2G.rep_ofForm hg]
      with z h1 h2 h3
    rw [h1, Pi.sub_apply]
    exact congrArg₂ (· - ·) h2 h3
  have hx : ∀ j, ‖x j‖ ^ 2 = S.l2NormSq (f j) := fun j => by
    rw [L2G.norm_sq_eq]
    exact l2NormSq_congr_ae (L2G.rep_ofForm (hf j))
  have hy : ‖y‖ ^ 2 = S.l2NormSq g := by
    rw [L2G.norm_sq_eq]
    exact l2NormSq_congr_ae (L2G.rep_ofForm hg)
  have h1 : Tendsto (fun j => ‖x j - y‖) atTop (𝓝 0) := by
    have := h.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun j => ?_
    rw [← hxy j, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Tendsto x atTop (𝓝 y) := tendsto_iff_norm_sub_tendsto_zero.mpr h1
  have h3 := (h2.norm).pow 2
  rw [hy] at h3
  exact h3.congr hx

/-- Squared-norm convergence along an `L²`-Lipschitz seminorm. -/
private lemma tendsto_sq_of_sqrt_lipschitz {n p q : ℕ} {S : C83.W9.Setting n}
    {E : PQForm n p q → ℝ} (hE0 : ∀ u, 0 ≤ E u) {C : ℝ}
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hlip : ∀ j, |Real.sqrt (E (f j)) - Real.sqrt (E g)| ≤ C * S.l2Norm (f j - g))
    (h : Tendsto (fun j => S.l2NormSq (f j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => E (f j)) atTop (𝓝 (E g)) := by
  have hn : Tendsto (fun j => S.l2Norm (f j - g)) atTop (𝓝 0) := by
    simpa [C83.W9.Setting.l2Norm] using h.sqrt
  have hs : Tendsto (fun j => Real.sqrt (E (f j))) atTop (𝓝 (Real.sqrt (E g))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _)
      (fun j => (Real.norm_eq_abs _).le.trans (hlip j)) ?_
    simpa using hn.const_mul C
  have := hs.pow 2
  simp only [Real.sq_sqrt (hE0 _)] at this
  exact this

/-- `‖a - b‖² = l2NormSq (f - h)` for `L2G` representatives. -/
private lemma l2G_norm_sub_sq {n p q : ℕ} {S : C83.W9.Setting n} (a b : L2G S p q)
    {f h : PQForm n p q} (ha : a.rep =ᵐ[S.dVg.restrict S.Ω] f)
    (hb : b.rep =ᵐ[S.dVg.restrict S.Ω] h) : ‖a - b‖ ^ 2 = S.l2NormSq (f - h) := by
  rw [L2G.norm_sq_eq]
  apply l2NormSq_congr_ae
  filter_upwards [L2G.rep_sub a b, ha, hb] with z h1 h2 h3
  rw [h1]
  simp only [Pi.sub_apply]
  rw [h2, h3]

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²` in `L²(Ω, dV_g)`. -/
private lemma l2NormSq_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} {a b : PQForm n p q}
    (ha : C83.W9.MemL2Form S a) (hb : C83.W9.MemL2Form S b) :
    S.l2NormSq (a - b) ≤ 2 * S.l2NormSq a + 2 * S.l2NormSq b := by
  let x : L2G S p q := L2G.ofForm a ha
  let y : L2G S p q := L2G.ofForm b hb
  have hxy := l2G_norm_sub_sq x y (L2G.rep_ofForm ha) (L2G.rep_ofForm hb)
  have hx : ‖x‖ ^ 2 = S.l2NormSq a := by
    rw [L2G.norm_sq_eq]; exact l2NormSq_congr_ae (L2G.rep_ofForm ha)
  have hy : ‖y‖ ^ 2 = S.l2NormSq b := by
    rw [L2G.norm_sq_eq]; exact l2NormSq_congr_ae (L2G.rep_ofForm hb)
  rw [← hxy, ← hx, ← hy]
  have h := norm_sub_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]

/-- Completeness of `L²(Ω, dV_g)` in `l2NormSq` form. -/
private lemma l2_cauchy_limit {n p q : ℕ} {S : C83.W9.Setting n} {g : ℕ → PQForm n p q}
    (hg : ∀ j, C83.W9.MemL2Form S (g j))
    (hc : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, S.l2NormSq (g i - g j) < ε) :
    ∃ G, C83.W9.MemL2Form S G ∧ Tendsto (fun j => S.l2NormSq (g j - G)) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := L2G.norm_equiv_lp (p := p) (q := q) S
  let x : ℕ → L2G S p q := fun j => L2G.ofForm (g j) (hg j)
  have hcau : CauchySeq (fun j => (x j).toLp) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (c₁ * ε ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← L2G.toLp_sub]
    have h1 := (hbd (x i - x j)).1
    rw [l2G_norm_sub_sq _ _ (L2G.rep_ofForm (hg i)) (L2G.rep_ofForm (hg j))] at h1
    have h2 := hN i hi j hj
    have h3 : ‖(x i - x j).toLp‖ ^ 2 < ε ^ 2 := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith [norm_nonneg (x i - x j).toLp]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcau
  let y : L2G S p q := ⟨F⟩
  refine ⟨y.rep, y.memL2, ?_⟩
  have hF' : Tendsto (fun j => ‖(x j - y).toLp‖) atTop (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.mp hF
    refine this.congr fun j => ?_
    rw [L2G.toLp_sub]
  refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_)
    (by simpa using (hF'.pow 2).const_mul c₂)
  rw [← l2G_norm_sub_sq (x j) y (L2G.rep_ofForm (hg j)) Filter.EventuallyEq.rfl]
  exact (hbd _).2

/-- Cauchy property from a bound `a i j ≤ c (b i + b j)` with `b → 0`. -/
private lemma cauchy_of_le_add {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hab : ∀ i j, a i j ≤ c * (b i + b j)) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, a i j < ε := by
  intro ε hε
  have hε' : 0 < ε / (2 * (c + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds hε'))
  refine ⟨N, fun i hi j hj => ?_⟩
  have h1 := hN i hi
  have h2 := hN j hj
  have hsum : b i + b j < ε / (c + 1) := by
    have : ε / (2 * (c + 1)) + ε / (2 * (c + 1)) = ε / (c + 1) := by field_simp; ring
    linarith
  refine lt_of_le_of_lt (hab i j) ?_
  rcases le_or_gt (b i + b j) 0 with h | h
  · nlinarith
  · have hc1 : (c + 1) * (b i + b j) < ε := by
      rw [lt_div_iff₀ (by positivity)] at hsum; linarith
    nlinarith

end GradCommutatorHelpers

section GradCommutatorFixedDelta

/-- Placeholder for lib-p10-kn-tanBesselFixedDeltaL2.
Fixed-`δ` `L²` package for `T`: `T` maps `L²(Ω, dV_g)` boundedly into itself and is linear
up to `dV_g`-null sets on `Ω`. (At fixed `δ > 0` the symbol of `Λ_tan^{r, δ, m}` is bounded,
`tanBesselReg_bounds` part 1; the frame change and the cutoff are bounded on `tsupport χ`.) -/
private lemma tanBessel_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ∧
        S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
          C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - v) =ᵐ[S.dVg.restrict S.Ω]
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ v) :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ

/-- Fixed-`δ` `L²`-Lipschitz bound for the tangential energy: at fixed `δ > 0` the symbol of
`Λ_tan^{t, δ, m}` is bounded (`t ≤ 2m`), the frame change is bounded on `tsupport χ₁ ⊆ U`, and
`u ↦ Λ_tan^{t,δ,m} (χ₁ u)~` is linear, so `tanRegEnergy ≤ C ‖·‖²` and `√tanRegEnergy` is Lipschitz in `L²(Ω, dV_g)`. -/
private lemma sqrt_tanRegEnergy_lipschitz {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ U) (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u → tanRegEnergy S sys t δ m χ₁ u ≤ C * S.l2NormSq u) ∧
      ∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
      |Real.sqrt (tanRegEnergy S sys t δ m χ₁ u) - Real.sqrt (tanRegEnergy S sys t δ m χ₁ v)| ≤
        C * S.l2Norm (u - v) :=
  by
    obtain ⟨C, hC, hle, htri⟩ :=
      Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2
        (p := p) (q := q) S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub t m hm hδ
    have hsymm : ∀ a b : PQForm n p q, S.l2NormSq (a - b) = S.l2NormSq (b - a) := by
      intro a b
      have hf : ∀ z, S.fiberNormSq z ((a - b) z) = S.fiberNormSq z ((b - a) z) := by
        intro z
        have hz : (a - b) z = (-1 : ℂ) • (b - a) z := by simp [Pi.sub_apply, neg_one_smul]
        rw [hz]
        unfold C83.W9.Setting.fiberNormSq C87.fiberMetricNormSq
        rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right]
        simp
      unfold C83.W9.Setting.l2NormSq
      simp_rw [hf]
    have key : ∀ a b : PQForm n p q, C83.W9.MemL2Form S a → C83.W9.MemL2Form S b →
        Real.sqrt (tanRegEnergy S sys t δ m χ₁ a) ≤
          Real.sqrt (tanRegEnergy S sys t δ m χ₁ b) + Real.sqrt C * S.l2Norm (a - b) := by
      intro a b ha hb
      have hab := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub ha hb
      have h1 := htri b (a - b) hb hab
      rw [add_sub_cancel] at h1
      have h2 : Real.sqrt (tanRegEnergy S sys t δ m χ₁ (a - b)) ≤
          Real.sqrt C * S.l2Norm (a - b) := by
        rw [C83.W9.Setting.l2Norm, ← Real.sqrt_mul hC]
        exact Real.sqrt_le_sqrt (hle _ hab)
      linarith
    refine ⟨max C (Real.sqrt C), le_trans hC (le_max_left _ _), fun u hu => ?_,
      fun u v hu hv => ?_⟩
    · exact (hle u hu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.l2NormSq_nonneg u))
    · have hn : S.l2Norm (v - u) = S.l2Norm (u - v) := by
        rw [C83.W9.Setting.l2Norm, C83.W9.Setting.l2Norm, hsymm]
      have hk1 := key u v hu hv
      have hk2 := key v u hv hu
      rw [hn] at hk2
      have hn0 : 0 ≤ S.l2Norm (u - v) := Real.sqrt_nonneg _
      have hCm : Real.sqrt C * S.l2Norm (u - v) ≤ max C (Real.sqrt C) * S.l2Norm (u - v) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hn0
      rw [abs_sub_le_iff]
      constructor <;> linarith

/-- Fixed-`δ` continuity of `tanRegEnergy` along `L²`-convergent sequences. -/
private lemma tanRegEnergy_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ U) (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ j, C83.W9.MemL2Form S (f j)) (hg : C83.W9.MemL2Form S g)
    (h : Tendsto (fun j => S.l2NormSq (f j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => tanRegEnergy S sys t δ m χ₁ (f j)) atTop
      (𝓝 (tanRegEnergy S sys t δ m χ₁ g)) := by
  obtain ⟨C, -, -, hlip⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q) S sys hU hU_sub
    hχ₁_cd hχ₁_cs hχ₁_sub t m hm hδ
  exact tendsto_sq_of_sqrt_lipschitz (E := tanRegEnergy S sys t δ m χ₁)
    (tanRegEnergy_nonneg S sys t δ m χ₁) (fun j => hlip _ _ (hf j) hg) h

end GradCommutatorFixedDelta

open private
  normSqH normSqH_nonneg normSqH_congr_halfSpace normSqH_sum_le normSqH_add_le normSqH_sub_le
  normSqH_bdd_mul_le normSqH_eq_integral_norm_sq normSq_integrableOn
  T_tan memLp_T_tan memLp_mul_bounded memLp_sum memLp_tanBesselL2_halfSpace
  SliceCCInfOnHalfSpace sliceCCInf_of_contDiff_hasCompactSupport sliceCCInf_mul_contDiff
  sliceCCInf_add sliceCCInf_sub sliceCCInf_sum
  contDiff_cutoff_chart contDiff_cutoff_chart_mul
  tanBesselL2_eq_of_eqOn_halfSpace tanBesselL2_add_halfSpace tanBesselL2_sum_halfSpace
  T_tan_add_halfSpace T_tan_sum_halfSpace
  partialChart_T_tan_comm_L2_le mul_T_tan_comm_L2_le
  toReal_tanBesselL2_halfSpace_mono_le toReal_tanBesselL2_halfSpace_mul_le
  q1_tildeCoeff_compact_schwartz_lift q1_tildeCoeff_tanBesselL2_lintegral_eq
  coeffIJ_smul_at coeffIJ_congr_at coeffIJ_zero_at coeffIJ_ofCoeff_pqForm
  ofCoeff_pqForm_eq_zero_at isOpen_image_subset_Uc
  memLp_tildeCoeff_of_compact_cutoff halfSpaceOpen_eq measurableSet_halfSpaceOpen
  partialChart_T_tan_comm_eq
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private
  l2Inner_pullback_chart chartSpace_basis_decomp contDiffOn_coeffIJ
  from Catlin.Standard.FourierSobolev.KN.BoundaryCoords

section GradCommutatorSmooth

/-! ### Frame-chart transition matrices and coordinate derivative coefficients -/

private noncomputable def frameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (a b : FormIdx n p q) (z : Cn n) : ℂ :=
  ((C87.frameMatrix fun i => sys.L i z).submatrix b.1.toTuple a.1.toTuple).det *
    (((C87.frameMatrix fun i => sys.L i z).map conj).submatrix b.2.toTuple a.2.toTuple).det

private noncomputable def invFrameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (b c : FormIdx n p q) (z : Cn n) : ℂ :=
  (((C87.frameMatrix fun i => sys.L i z)⁻¹).submatrix c.1.toTuple b.1.toTuple).det *
    ((((C87.frameMatrix fun i => sys.L i z)⁻¹).map conj).submatrix c.2.toTuple b.2.toTuple).det

private noncomputable def frameDerivMat {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k : Fin (2 * n)) (a c : FormIdx n p q) (z : Cn n) : ℂ :=
  ∑ b : FormIdx n p q, fderiv ℝ (frameMatEntry sys a b) z (coordVec n k) * invFrameMatEntry sys b c z

private noncomputable def chartPushCoeff {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k μ : Fin (2 * n)) (y : C87.ChartSpace n) : ℂ :=
  (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv y) (coordVec n k)) : ℂ)

private noncomputable def chartPullCoeff {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (μ j : Fin (2 * n)) (y : C87.ChartSpace n) : ℂ :=
  ((W9KohnNirenberg.cnRealEquiv n (fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ)) j : ℝ) : ℂ)

/-! ### Support vanishing and chart pullback upper bound -/

private lemma locFormTanBessel_eq_zero_of_notMem_tsupport {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (r δ : ℝ) (m : ℕ) {χ : Cn n → ℝ}
    (u : PQForm n p q) {z : Cn n} (hz : z ∉ tsupport χ) :
    TangentialBesselOp.locFormTanBessel S sys r δ m χ u z = 0 := by
  have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
  dsimp only [TangentialBesselOp.locFormTanBessel]
  refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
  simp [hχ0]

private lemma classicalDir_eq_zero_of_notMem_tsupport {n p q : ℕ} (S : C83.W9.Setting n)
    (k : Fin (2 * n)) {K : Set (Cn n)} (hK : IsClosed K) {u : PQForm n p q}
    (hu : ∀ z, z ∉ K → u z = 0) {z : Cn n} (hzΩ : z ∈ S.Ω) (hzK : z ∉ K) :
    classicalDir S k u z = 0 := by
  apply FormFiber.ext
  intro I J
  change C83.W9.fderivLim S.Ω (PQForm.coeff u I J) z (coordVec n k) = 0
  rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ]
  have hev : PQForm.coeff u I J =ᶠ[𝓝 z] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Kᶜ, hK.isOpen_compl.mem_nhds hzK, fun w hw => by simp [PQForm.coeff, hu w hw]⟩
  rw [hev.fderiv_eq]
  simp

/-- Step 1: Chart pullback upper bound for `L²` forms supported in a compact subset `K ⊆ U ⊆ Uc`. -/
private lemma l2NormSq_le_sum_normSqH {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ W : PQForm n p q,
      C83.W9.MemL2Form S W →
      (∀ z ∈ S.Ω, z ∉ K → W z = 0) →
      S.l2NormSq W ≤ M * ∑ a : FormIdx n p q, normSqH (C83.W9.tildeCoeff sys W a.1 a.2) := by
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hK_Uc : K ⊆ sys.Uc := hK_sub.trans hU_sub
  have hKy_comp : IsCompact Ky :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_Uc)
  have hKy_sub_Uc : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono hK_Uc
  let Ky' : Set (C87.ChartSpace n) := Ky ∪ {sys.Ψ S.z₀}
  have hKy'_comp : IsCompact Ky' := hKy_comp.union isCompact_singleton
  have hKy'_ne : Ky'.Nonempty := ⟨sys.Ψ S.z₀, Or.inr rfl⟩
  have hKy'_sub : Ky' ⊆ sys.Ψ '' sys.Uc :=
    Set.union_subset hKy_sub_Uc (Set.singleton_subset_iff.mpr ⟨S.z₀, sys.z₀_mem_Uc, rfl⟩)
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hKy'_comp.exists_isMaxOn hKy'_ne (sys.contDiffOn_tildeKappa.continuousOn.mono hKy'_sub)
  let M : ℝ := sys.tildeKappa y_max
  have hM0 : 0 ≤ M := (sys.tildeKappa_pos (hKy'_sub hy_max_mem)).le
  have hM_le : ∀ y ∈ Ky, sys.tildeKappa y ≤ M := fun y hy => hy_max (Or.inl hy)
  refine ⟨M, hM0, fun W hW_l2 hW_van => ?_⟩
  have htilde_van : ∀ y ∈ C83.W9.HalfSpaceOpen n, y ∉ Ky →
      ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys W a.1 a.2 y = 0 := by
    intro y hyH hyKy a
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
      have hzK : sys.Ψinv y ∉ K := fun hm => hyKy ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
      have hzΩ : sys.Ψinv y ∈ S.Ω := by
        have hr : S.r (sys.Ψinv y) < 0 := by
          rw [← sys.last_eq_r (sys.Ψinv y) hzUc, sys.right_inv hyUc]
          exact hyH
        exact (S.isDefining_r.mem_iff (sys.Ψinv y) (sys.Uc_sub_Vr hzUc)).mpr hr
      have hWz0 : W (sys.Ψinv y) = 0 := hW_van (sys.Ψinv y) hzΩ hzK
      have hhy : y.2 ≤ 0 := le_of_lt hyH
      dsimp only [C83.W9.tildeCoeff]
      simp only [hyUc, hhy, and_self, ↓reduceIte]
      exact coeffIJ_zero_at sys W a.1 a.2 hWz0
    · dsimp only [C83.W9.tildeCoeff]
      simp only [hyUc, false_and, ↓reduceIte]
  -- Express `S.l2NormSq W` as `(S.l2Inner W W).re`.
  have hinner_self : S.l2Inner W W = (S.l2NormSq W : ℂ) := by
    unfold C83.W9.Setting.l2Inner C83.W9.Setting.l2NormSq
    trans (∫ z in S.Ω, (S.fiberNormSq z (W z) : ℂ) ∂S.dVg)
    · refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      exact C87.fiberMetricInner_self_eq_normSq (S.isHermitian_G (S.sub_Nhd hz)) (W z)
    · exact integral_ofReal
  have hvan_dom : ∀ z ∈ S.Ω, z ∉ U → S.fiberInner z (W z) (W z) = 0 := fun z hzΩ hzU => by
    rw [hW_van z hzΩ (fun hm => hzU (hK_sub hm))]
    simp [C83.W9.Setting.fiberInner]
  have hvan_img : ∀ y ∈ C87.halfSpaceOpen (2 * n - 1), y ∉ sys.Ψ '' U →
      (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys W c.1 c.2 y)) * (sys.tildeKappa y : ℂ) = 0 := fun y hyH hyU => by
    have hyKy : y ∉ Ky := fun hm => hyU (Set.image_mono hK_sub hm)
    have hsum0 : ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys W c.1 c.2 y) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [htilde_van y hyH hyKy c, zero_mul]
    rw [hsum0, zero_mul]
  have hpull := l2Inner_pullback_chart S sys hU hU_sub W W hvan_dom hvan_img
  have hreal_eq : S.l2NormSq W =
      ∫ y in C83.W9.HalfSpaceOpen n,
        (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) * sys.tildeKappa y := by
    have h1 : S.l2Inner W W =
        ((∫ y in C83.W9.HalfSpaceOpen n,
          (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) * sys.tildeKappa y : ℝ) : ℂ) := by
      rw [hpull]
      trans (∫ y in C87.halfSpaceOpen (2 * n - 1),
          (((∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) * sys.tildeKappa y : ℝ) : ℂ))
      · refine MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · exact integral_ofReal
    rw [hinner_self] at h1
    exact Complex.ofReal_injective h1
  -- Domination on `HalfSpaceOpen n` using `MemLp 2` of `tildeCoeff`.
  obtain ⟨_, _, _, htc_l2, _⟩ :=
    memLp_tildeCoeff_of_compact_cutoff (p := p) (q := q) S sys hK_comp hK_Uc hW_l2 hW_van
  have htc_mem : ∀ c : FormIdx n p q,
      MemLp (C83.W9.tildeCoeff sys W c.1 c.2) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun c => (htc_l2 c.1 c.2).1
  have htc_int : ∀ c : FormIdx n p q,
      IntegrableOn (fun y => ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2)
        (C83.W9.HalfSpaceOpen n) volume := fun c => normSq_integrableOn (htc_mem c)
  have hsum_int : IntegrableOn
      (fun y => ∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2)
      (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum _ fun c _ => htc_int c
  have hκ_ind_aesm : AEStronglyMeasurable (Ky.indicator sys.tildeKappa)
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    have h1 : AEStronglyMeasurable sys.tildeKappa (volume.restrict Ky) :=
      (sys.contDiffOn_tildeKappa.continuousOn.mono hKy_sub_Uc).aestronglyMeasurable
        hKy_comp.isClosed.measurableSet
    exact ((aestronglyMeasurable_indicator_iff hKy_comp.isClosed.measurableSet).mpr h1).mono_measure
      Measure.restrict_le_self
  have hLHS_eq_ind : ∀ y ∈ C83.W9.HalfSpaceOpen n,
      (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) * sys.tildeKappa y =
        (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) *
          Ky.indicator sys.tildeKappa y := fun y hyH => by
    by_cases hyKy : y ∈ Ky
    · simp [Set.indicator, hyKy]
    · have hsum0 : ∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [htilde_van y hyH hyKy c, norm_zero, sq, mul_zero]
      simp [hsum0]
  have hLHS_int : IntegrableOn
      (fun y => (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) *
        Ky.indicator sys.tildeKappa y) (C83.W9.HalfSpaceOpen n) volume := by
    refine (hsum_int.const_mul M).mono' (hsum_int.aestronglyMeasurable.mul hκ_ind_aesm) ?_
    filter_upwards [ae_restrict_mem (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet] with y _
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _)]
    by_cases hyKy : y ∈ Ky
    · rw [Set.indicator_of_mem hyKy, abs_of_nonneg (sys.tildeKappa_pos (hKy_sub_Uc hyKy)).le]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le y hyKy) (Finset.sum_nonneg fun c _ => sq_nonneg _)
    · rw [Set.indicator_of_notMem hyKy, abs_zero, mul_zero]
      exact mul_nonneg hM0 (Finset.sum_nonneg fun c _ => sq_nonneg _)
  have hmono : (∫ y in C83.W9.HalfSpaceOpen n,
        (∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2) * sys.tildeKappa y) ≤
      ∫ y in C83.W9.HalfSpaceOpen n,
        M * ∑ c : FormIdx n p q, ‖C83.W9.tildeCoeff sys W c.1 c.2 y‖ ^ 2 := by
    rw [MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet hLHS_eq_ind]
    refine MeasureTheory.setIntegral_mono_on hLHS_int (hsum_int.const_mul M)
      (C87.isOpen_halfSpaceOpen _).measurableSet fun y _ => ?_
    by_cases hyKy : y ∈ Ky
    · rw [Set.indicator_of_mem hyKy, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le y hyKy) (Finset.sum_nonneg fun c _ => sq_nonneg _)
    · rw [Set.indicator_of_notMem hyKy, mul_zero]
      exact mul_nonneg hM0 (Finset.sum_nonneg fun c _ => sq_nonneg _)
  rw [hreal_eq]
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun c _ => htc_int c]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (normSqH_eq_integral_norm_sq (htc_mem c)).symm

/-! ### Step 2: Smoothness and pointwise frame-chart formulas for `classicalDir` -/

private lemma contDiffOn_frameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (a b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (frameMatEntry sys a b) sys.Uc := by
  have hL : ∀ (j i : Fin n), ContDiffOn ℝ ∞ (fun z => sys.L j z i) sys.Uc := fun j i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L j) i
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun i => sys.L i z).submatrix b.1.toTuple a.1.toTuple).det) sys.Uc := by
    have heq : (fun z => ((C87.frameMatrix fun i => sys.L i z).submatrix b.1.toTuple a.1.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, sys.L (a.1.toTuple r) z (b.1.toTuple (σ r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [Units.smul_def, zsmul_eq_mul, C87.frameMatrix]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hL (a.1.toTuple r) (b.1.toTuple (σ r)))
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun i => sys.L i z).map conj).submatrix b.2.toTuple a.2.toTuple).det) sys.Uc := by
    have heq : (fun z => (((C87.frameMatrix fun i => sys.L i z).map conj).submatrix b.2.toTuple a.2.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj (sys.L (a.2.toTuple r) z (b.2.toTuple (σ r))) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [Units.smul_def, zsmul_eq_mul, C87.frameMatrix]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn
        (hL (a.2.toTuple r) (b.2.toTuple (σ r))))
  exact hdet1.mul hdet2

private lemma contDiffOn_invFrameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (b c : FormIdx n p q) :
    ContDiffOn ℝ ∞ (invFrameMatEntry sys b c) sys.Uc := by
  have hdet_ne : ∀ z ∈ sys.Uc, (C87.frameMatrix fun i => sys.L i z).det ≠ 0 :=
    fun z hz => (sys.orthonormal_L hz).det_frameMatrix_ne_zero
  have hco : ∀ a i : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun j => sys.L j z)⁻¹ a i) sys.Uc := fun a i =>
    Catlin.Standard.Holomorphic.contDiffOn_dualCoframeAt sys.smooth_L hdet_ne a i
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun i => sys.L i z)⁻¹).submatrix c.1.toTuple b.1.toTuple).det) sys.Uc := by
    have heq : (fun z => (((C87.frameMatrix fun i => sys.L i z)⁻¹).submatrix c.1.toTuple b.1.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, (C87.frameMatrix fun j => sys.L j z)⁻¹ (c.1.toTuple (σ r)) (b.1.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hco (c.1.toTuple (σ r)) (b.1.toTuple r))
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => ((((C87.frameMatrix fun i => sys.L i z)⁻¹).map conj).submatrix c.2.toTuple b.2.toTuple).det) sys.Uc := by
    have heq : (fun z => ((((C87.frameMatrix fun i => sys.L i z)⁻¹).map conj).submatrix c.2.toTuple b.2.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj ((C87.frameMatrix fun j => sys.L j z)⁻¹ (c.2.toTuple (σ r)) (b.2.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn
        (hco (c.2.toTuple (σ r)) (b.2.toTuple r)))
  exact hdet1.mul hdet2

private lemma contDiffOn_gradComm_coeffs {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) :
    (∀ (k : Fin (2 * n)) (a c : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => frameDerivMat sys k a c (sys.Ψinv y)) (sys.Ψ '' sys.Uc)) ∧
    (∀ k μ : Fin (2 * n), ContDiffOn ℝ ∞ (chartPushCoeff sys k μ) (sys.Ψ '' sys.Uc)) ∧
    (∀ μ j : Fin (2 * n), ContDiffOn ℝ ∞ (chartPullCoeff sys μ j) (sys.Ψ '' sys.Uc)) := by
  refine ⟨fun k a c => ?_, fun k μ => ?_, fun μ j => ?_⟩
  · have hM_cd : ContDiffOn ℝ ∞ (frameDerivMat sys k a c) sys.Uc := by
      unfold frameDerivMat
      refine ContDiffOn.sum fun b _ => ?_
      have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (frameMatEntry sys a b) z (coordVec n k)) sys.Uc :=
        ((contDiffOn_frameMatEntry sys a b).fderiv_of_isOpen sys.isOpen_Uc (by simp)).clm_apply
          contDiffOn_const
      exact hfd.mul (contDiffOn_invFrameMatEntry sys b c)
    exact hM_cd.comp sys.smooth_Ψinv (fun y hy => sys.mapsTo_Ψinv hy)
  · have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ sys.Ψ z (coordVec n k)) sys.Uc :=
      (sys.smooth_Ψ.fderiv_of_isOpen sys.isOpen_Uc (by simp)).clm_apply contDiffOn_const
    have hcomp : ContDiffOn ℝ ∞ (fun y => fderiv ℝ sys.Ψ (sys.Ψinv y) (coordVec n k)) (sys.Ψ '' sys.Uc) :=
      hfd.comp sys.smooth_Ψinv (fun y hy => sys.mapsTo_Ψinv hy)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((C87.chartCoordCLM n μ).contDiff.comp_contDiffOn hcomp)
  · have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ)) (sys.Ψ '' sys.Uc) :=
      (sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image (by simp)).clm_apply contDiffOn_const
    have heq : ContDiffOn ℝ ∞ (fun y => W9KohnNirenberg.cnRealEquiv n
        (fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ)) j) (sys.Ψ '' sys.Uc) :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ).contDiff.comp
        (W9KohnNirenberg.cnRealEquiv n).toContinuousLinearEquiv.contDiff).comp_contDiffOn hfd
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn heq

private lemma coordVec_basis_decomp {n : ℕ} (v : Cn n) :
    v = ∑ j : Fin (2 * n), (W9KohnNirenberg.cnRealEquiv n v j) • coordVec n j := by
  have hsum_eval : ∀ (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)))
      (i : Fin (2 * n)), (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := fun s f i => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  apply (W9KohnNirenberg.cnRealEquiv n).injective
  ext i
  rw [map_sum, hsum_eval]
  simp only [map_smul, coordVec, LinearIsometryEquiv.apply_symm_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma coeffIJ_eq_sum_frameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (v : PQForm n p q) (a : FormIdx n p q) (w : Cn n) :
    sys.coeffIJ v a.1 a.2 w =
      ∑ b : FormIdx n p q, frameMatEntry sys a b w * PQForm.coeff v b.1 b.2 w := by
  change FormFiber.coeff (C87.frameCoeff (fun i => sys.L i w) (v w)) a.1 a.2 = _
  dsimp only [C87.frameCoeff, C87.exteriorMap, frameMatEntry]
  rw [FormFiber.coeff_ofCoeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  change FormFiber.coeff (v w) I' J' * _ * _ = _ * _ * FormFiber.coeff (v w) I' J'
  ring

private lemma pqCoeff_eq_sum_invFrameMatEntry {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (v : PQForm n p q) (b : FormIdx n p q)
    {w : Cn n} (hw : w ∈ sys.Uc) :
    PQForm.coeff v b.1 b.2 w =
      ∑ c : FormIdx n p q, invFrameMatEntry sys b c w * sys.coeffIJ v c.1 c.2 w := by
  have hinv := C87.ofFrameCoeff_frameCoeff (sys.orthonormal_L hw).det_frameMatrix_ne_zero (v w)
  change FormFiber.coeff (v w) b.1 b.2 = _
  rw [← hinv]
  dsimp only [C87.ofFrameCoeff, C87.exteriorMap, invFrameMatEntry]
  rw [FormFiber.coeff_ofCoeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  change FormFiber.coeff (C87.frameCoeff (fun i => sys.L i w) (v w)) I' J' * _ * _ =
    _ * _ * FormFiber.coeff (C87.frameCoeff (fun i => sys.L i w) (v w)) I' J'
  ring

private lemma tildeCoeff_classicalDir_and_partialChart {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (U ∩ S.Ω)) (a : FormIdx n p q) :
    (∀ k : Fin (2 * n),
      C83.W9.tildeCoeff sys (classicalDir S k u) a.1 a.2 y =
        (∑ μ : Fin (2 * n),
          chartPushCoeff sys k μ y * C87.partialChart μ (C83.W9.tildeCoeff sys u a.1 a.2) y) -
        ∑ c : FormIdx n p q,
          frameDerivMat sys k a c (sys.Ψinv y) * C83.W9.tildeCoeff sys u c.1 c.2 y) ∧
    (∀ μ : Fin (2 * n),
      C87.partialChart μ (C83.W9.tildeCoeff sys u a.1 a.2) y =
        ∑ j : Fin (2 * n), chartPullCoeff sys μ j y *
          (C83.W9.tildeCoeff sys (classicalDir S j u) a.1 a.2 y +
            ∑ c : FormIdx n p q,
              frameDerivMat sys j a c (sys.Ψinv y) * C83.W9.tildeCoeff sys u c.1 c.2 y)) := by
  let O : Set (Cn n) := U ∩ S.Ω
  have hO_open : IsOpen O := hU.inter S.isOpen_Ω
  have hO_Uc : O ⊆ sys.Uc := Set.inter_subset_left.trans hU_sub
  have hΨO_open : IsOpen (sys.Ψ '' O) := isOpen_image_subset_Uc sys hO_open hO_Uc
  let z : Cn n := sys.Ψinv y
  have ⟨w₀, hw₀O, hyw₀⟩ := hy
  have hzO : z ∈ O := by
    dsimp only [z]; rw [← hyw₀, sys.left_inv w₀ (hO_Uc hw₀O)]; exact hw₀O
  have hzUc : z ∈ sys.Uc := hO_Uc hzO
  have hzΩ : z ∈ S.Ω := hzO.2
  have hy_Uc : y ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, by dsimp only [z]; rw [← hyw₀, sys.left_inv w₀ (hO_Uc hw₀O)]⟩
  have hΨz : sys.Ψ z = y := sys.right_inv hy_Uc
  have hy_neg : y.2 < 0 := by
    have : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := ⟨z, ⟨hzΩ, hzUc⟩, hΨz⟩
    rw [sys.image_inter_Ω] at this
    exact this.2
  have hu_cdΩ : ContDiffOn ℝ ∞ u S.Ω := by
    rw [contDiffOn_infty]
    intro m; simpa using (hu m).1
  have hu_cdO : ContDiffOn ℝ ∞ u O := hu_cdΩ.mono Set.inter_subset_right
  have hu_coeff_cd : ∀ b : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff u b.1 b.2) O := fun b =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hu_cdO b
  have htilde_eq_on : ∀ w ∈ O, ∀ b : FormIdx n p q,
      C83.W9.tildeCoeff sys u b.1 b.2 (sys.Ψ w) = sys.coeffIJ u b.1 b.2 w := by
    intro w hw b
    have hw_Uc : sys.Ψ w ∈ sys.Ψ '' sys.Uc := ⟨w, hO_Uc hw, rfl⟩
    have hw_neg : (sys.Ψ w).2 < 0 := by
      have : sys.Ψ w ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := ⟨w, ⟨hw.2, hO_Uc hw⟩, rfl⟩
      rw [sys.image_inter_Ω] at this
      exact this.2
    simp only [C83.W9.tildeCoeff, hw_Uc, hw_neg.le, and_self, ↓reduceIte, sys.left_inv w (hO_Uc hw)]
  have htilde_eq_y : ∀ (v : PQForm n p q) (b : FormIdx n p q),
      C83.W9.tildeCoeff sys v b.1 b.2 y = sys.coeffIJ v b.1 b.2 z := fun v b => by
    simp only [C83.W9.tildeCoeff, hy_Uc, hy_neg.le, and_self, ↓reduceIte, z]
  have hcore : ∀ k : Fin (2 * n),
      fderiv ℝ (sys.coeffIJ u a.1 a.2) z (coordVec n k) =
        sys.coeffIJ (classicalDir S k u) a.1 a.2 z +
          ∑ c : FormIdx n p q, frameDerivMat sys k a c z * sys.coeffIJ u c.1 c.2 z := by
    intro k
    have hfun : sys.coeffIJ u a.1 a.2 =
        fun w => ∑ b : FormIdx n p q, frameMatEntry sys a b w * PQForm.coeff u b.1 b.2 w :=
      funext fun w => coeffIJ_eq_sum_frameMatEntry sys u a w
    have hterm_diff : ∀ b : FormIdx n p q,
        HasFDerivAt (fun w => frameMatEntry sys a b w * PQForm.coeff u b.1 b.2 w)
          (frameMatEntry sys a b z • fderiv ℝ (PQForm.coeff u b.1 b.2) z +
            PQForm.coeff u b.1 b.2 z • fderiv ℝ (frameMatEntry sys a b) z) z := by
      intro b
      have hf1 : DifferentiableAt ℝ (frameMatEntry sys a b) z :=
        ((contDiffOn_frameMatEntry sys a b).differentiableOn (by simp)).differentiableAt
          (sys.isOpen_Uc.mem_nhds hzUc)
      have hf2 : DifferentiableAt ℝ (PQForm.coeff u b.1 b.2) z :=
        ((hu_coeff_cd b).differentiableOn (by simp)).differentiableAt (hO_open.mem_nhds hzO)
      exact hf1.hasFDerivAt.mul hf2.hasFDerivAt
    have hsum_fd : fderiv ℝ (sys.coeffIJ u a.1 a.2) z =
        ∑ b : FormIdx n p q,
          (frameMatEntry sys a b z • fderiv ℝ (PQForm.coeff u b.1 b.2) z +
            PQForm.coeff u b.1 b.2 z • fderiv ℝ (frameMatEntry sys a b) z) := by
      rw [hfun]
      exact (HasFDerivAt.fun_sum fun b _ => hterm_diff b).fderiv
    rw [hsum_fd, sum_apply]
    simp_rw [add_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [coeffIJ_eq_sum_frameMatEntry sys (classicalDir S k u) a z]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [smul_apply, smul_eq_mul]
      congr 1
      change fderiv ℝ (PQForm.coeff u b.1 b.2) z (coordVec n k) =
        C83.W9.fderivLim S.Ω (PQForm.coeff u b.1 b.2) z (coordVec n k)
      rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ]
    · simp only [smul_apply, smul_eq_mul]
      have hsub : (∑ b : FormIdx n p q,
          PQForm.coeff u b.1 b.2 z * fderiv ℝ (frameMatEntry sys a b) z (coordVec n k)) =
          ∑ b : FormIdx n p q, ∑ c : FormIdx n p q,
            (fderiv ℝ (frameMatEntry sys a b) z (coordVec n k) * invFrameMatEntry sys b c z) *
              sys.coeffIJ u c.1 c.2 z := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pqCoeff_eq_sum_invFrameMatEntry sys u b hzUc, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul]
      rfl
  have hcoeff_diff : DifferentiableAt ℝ (sys.coeffIJ u a.1 a.2) z :=
    ((contDiffOn_coeffIJ sys hO_Uc hu_cdO a.1 a.2).differentiableOn (by simp)).differentiableAt
      (hO_open.mem_nhds hzO)
  have htilde_cd : ContDiffOn ℝ ∞ (C83.W9.tildeCoeff sys u a.1 a.2) (sys.Ψ '' O) := by
    have hco : ContDiffOn ℝ ∞ (fun y' => sys.coeffIJ u a.1 a.2 (sys.Ψinv y')) (sys.Ψ '' O) :=
      (contDiffOn_coeffIJ sys hO_Uc hu_cdO a.1 a.2).comp
        (sys.smooth_Ψinv.mono (Set.image_mono hO_Uc))
        (fun y' hy' => by rcases hy' with ⟨w, hw, rfl⟩; rw [sys.left_inv w (hO_Uc hw)]; exact hw)
    refine hco.congr fun y' hy' => ?_
    rcases hy' with ⟨w, hw, rfl⟩
    rw [sys.left_inv w (hO_Uc hw)]
    exact htilde_eq_on w hw a
  have htilde_diff : DifferentiableAt ℝ (C83.W9.tildeCoeff sys u a.1 a.2) y :=
    (htilde_cd.differentiableOn (by simp)).differentiableAt (hΨO_open.mem_nhds hy)
  have hΨ_diff : DifferentiableAt ℝ sys.Ψ z :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hzUc)
  have hΨinv_diff : DifferentiableAt ℝ sys.Ψinv y :=
    (sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds hy_Uc)
  refine ⟨fun k => ?_, fun μ => ?_⟩
  · have hev : sys.coeffIJ u a.1 a.2 =ᶠ[𝓝 z] (C83.W9.tildeCoeff sys u a.1 a.2) ∘ sys.Ψ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨O, hO_open.mem_nhds hzO, fun w hw => (htilde_eq_on w hw a).symm⟩
    have hfd_eq : fderiv ℝ (sys.coeffIJ u a.1 a.2) z =
        (fderiv ℝ (C83.W9.tildeCoeff sys u a.1 a.2) y).comp (fderiv ℝ sys.Ψ z) := by
      rw [hev.fderiv_eq, fderiv_comp z (by rwa [hΨz]) hΨ_diff, hΨz]
    have hpush : fderiv ℝ (sys.coeffIJ u a.1 a.2) z (coordVec n k) =
        ∑ μ : Fin (2 * n), chartPushCoeff sys k μ y *
          C87.partialChart μ (C83.W9.tildeCoeff sys u a.1 a.2) y := by
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [chartSpace_basis_decomp S.hn (fderiv ℝ sys.Ψ z (coordVec n k))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, Complex.real_smul]
      rfl
    have hk := hcore k
    rw [hpush] at hk
    rw [htilde_eq_y (classicalDir S k u) a]
    simp_rw [htilde_eq_y u]
    linear_combination -hk
  · have hev : C83.W9.tildeCoeff sys u a.1 a.2 =ᶠ[𝓝 y] (sys.coeffIJ u a.1 a.2) ∘ sys.Ψinv := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Ψ '' O, hΨO_open.mem_nhds hy, fun y' hy' => ?_⟩
      rcases hy' with ⟨w, hw, rfl⟩
      rw [Function.comp_apply, sys.left_inv w (hO_Uc hw)]
      exact htilde_eq_on w hw a
    have hfd_eq : fderiv ℝ (C83.W9.tildeCoeff sys u a.1 a.2) y =
        (fderiv ℝ (sys.coeffIJ u a.1 a.2) z).comp (fderiv ℝ sys.Ψinv y) := by
      rw [hev.fderiv_eq, fderiv_comp y hcoeff_diff hΨinv_diff]
    dsimp only [C87.partialChart]
    rw [hfd_eq, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [coordVec_basis_decomp (fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul, hcore j]
    simp_rw [htilde_eq_y (classicalDir S j u), htilde_eq_y u]
    rfl

/-! ### Step 3: Localized chart commutator identities on `H₋` -/

private lemma tildeCoeff_sub_apply {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u v : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q)
    (y : C87.ChartSpace n) :
    C83.W9.tildeCoeff sys (u - v) I J y =
      C83.W9.tildeCoeff sys u I J y - C83.W9.tildeCoeff sys v I J y := by
  dsimp only [C83.W9.tildeCoeff]
  split_ifs with h
  · dsimp only [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, PQForm.coeff]
    have hsub : (u - v) (sys.Ψinv y) = u (sys.Ψinv y) + (-1 : ℂ) • v (sys.Ψinv y) := by
      simp [Pi.sub_apply, sub_eq_add_neg]
    rw [hsub, C87.frameCoeff_add, C87.frameCoeff_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · ring

private lemma tildeCoeff_locFormTanBessel_eq_T_tan {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {r δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm0 : r ≤ (2 * m : ℝ))
    {χ χ₁ : Cn n → ℝ} (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {χtd : C87.ChartSpace n → ℝ}
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (u : PQForm n p q) (G : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hG_cd : ∀ a, ContDiff ℝ ∞ (G a))
    (hG_eq : ∀ a (y : C87.ChartSpace n), y.2 ≤ 0 →
      G a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) a.1 a.2 y)
    (a : FormIdx n p q) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) a.1 a.2 y =
      T_tan r δ m χtd (G a) y := by
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hsl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hG_cd a)) hχC_cs.mul_right
  have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
      C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 w = (χtd w : ℂ) * G a w := by
    intro w hw
    rw [hG_eq a w hw.le]
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · have htc1 : C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) a.1 a.2 w =
          sys.coeffIJ (fun z => (χ₁ z : ℂ) • u z) a.1 a.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 w =
          sys.coeffIJ (fun z => (χ z : ℂ) • u z) a.1 a.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      rw [htc1, htc2, ← coeffIJ_smul_at sys (χtd w : ℂ) _ a.1 a.2 (sys.Ψinv w)]
      refine coeffIJ_congr_at sys a.1 a.2 ?_
      rw [hχtd_in w hwUc, smul_smul]
      by_cases hts : sys.Ψinv w ∈ tsupport χ
      · rw [hχ_eq _ hts, Complex.ofReal_one, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hts]
    · have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 w = 0 := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, false_and, ↓reduceIte]
      rw [htc2, hχtd_out w hwUc, Complex.ofReal_zero, zero_mul]
  dsimp only [T_tan]
  rw [← tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hsl heq_w hy]
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · have hzUc := sys.mapsTo_Ψinv hyUc
    have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) a.1 a.2 y =
        sys.coeffIJ (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) a.1 a.2 (sys.Ψinv y) := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
    rw [htc, hχtd_in y hyUc]
    dsimp only [TangentialBesselOp.locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hzUc]
    simp only [hzUc, ↓reduceIte, sys.right_inv hyUc]
  · have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) a.1 a.2 y = 0 := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
    rw [htc, hχtd_out y hyUc, Complex.ofReal_zero, zero_mul]

private lemma gradComm_chart_identities {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (χtd η₁ : C87.ChartSpace n → ℝ)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hχtd_ts_U : tsupport χtd ⊆ sys.Ψ '' U)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (b_push a_pull : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ)
    (m_mat : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (p_pull : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (hb_cd : ∀ k μ, ContDiff ℝ ∞ (b_push k μ))
    (hb_def : ∀ k μ y, y ∈ sys.Ψ '' sys.Uc → b_push k μ y = (η₁ y : ℂ) * chartPushCoeff sys k μ y)
    (ha_def : ∀ μ j y, y ∈ sys.Ψ '' sys.Uc → a_pull μ j y = (η₁ y : ℂ) * chartPullCoeff sys μ j y)
    (hm_cd : ∀ k a c, ContDiff ℝ ∞ (m_mat k a c))
    (hm_def : ∀ k a c y, y ∈ sys.Ψ '' sys.Uc →
      m_mat k a c y = (η₁ y : ℂ) * frameDerivMat sys k a c (sys.Ψinv y))
    (hp_def : ∀ μ a c y, p_pull μ a c y = ∑ j : Fin (2 * n), a_pull μ j y * m_mat j a c y)
    {r δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q)
    (G_φ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (G_dφ : Fin (2 * n) → FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGφ_cd : ∀ a, ContDiff ℝ ∞ (G_φ a)) (hGφ_cs : ∀ a, HasCompactSupport (G_φ a))
    (hGφ_eq : ∀ a (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_φ a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • φ z) a.1 a.2 y)
    (hGdφ_cd : ∀ j a, ContDiff ℝ ∞ (G_dφ j a))
    (hGdφ_eq : ∀ j a (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_dφ j a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j φ z) a.1 a.2 y) :
    let T : PQForm n p q → PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ
    (∀ (k : Fin (2 * n)) (a : FormIdx n p q) (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys (classicalDir S k (T φ) - T (classicalDir S k φ)) a.1 a.2 y =
        (∑ μ : Fin (2 * n),
          (b_push k μ y *
              (C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
                T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y) +
            (b_push k μ y * T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y -
              T_tan r δ m χtd (fun w => b_push k μ w * C87.partialChart μ (G_φ a) w) y))) -
        ∑ c : FormIdx n p q,
          (m_mat k a c y * T_tan r δ m χtd (G_φ c) y -
            T_tan r δ m χtd (fun w => m_mat k a c w * G_φ c w) y)) ∧
    (∀ (μ : Fin (2 * n)) (a : FormIdx n p q) (w : C87.ChartSpace n), w.2 < 0 →
      (χtd w : ℂ) * C87.partialChart μ (G_φ a) w =
        (∑ j : Fin (2 * n), ((χtd w : ℂ) * a_pull μ j w) * G_dφ j a w) +
          ∑ c : FormIdx n p q, ((χtd w : ℂ) * p_pull μ a c w) * G_φ c w) := by
  intro T
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_U.trans (Set.image_mono hU_sub)
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) :=
    isOpen_lt continuous_snd continuous_const
  have hTφ_sm : T φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hφ
  have hTφ_eq : ∀ a (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys (T φ) a.1 a.2 y = T_tan r δ m χtd (G_φ a) y :=
    fun a _ hy => tildeCoeff_locFormTanBessel_eq_T_tan sys hδ m hm0 hχ_eq hχtd_in hχtd_out
      hχtd_cd hχtd_cs φ G_φ hGφ_cd hGφ_eq a hy
  have hTdφ_eq : ∀ k a (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys (T (classicalDir S k φ)) a.1 a.2 y = T_tan r δ m χtd (G_dφ k a) y :=
    fun k a _ hy => tildeCoeff_locFormTanBessel_eq_T_tan sys hδ m hm0 hχ_eq hχtd_in hχtd_out
      hχtd_cd hχtd_cs (classicalDir S k φ) (G_dφ k) (hGdφ_cd k) (hGdφ_eq k) a hy
  have hts_mem_UΩ : ∀ {y : C87.ChartSpace n}, y ∈ tsupport χtd → y.2 < 0 → y ∈ sys.Ψ '' (U ∩ S.Ω) := by
    intro y hy_ts hy_neg
    obtain ⟨z, hzU, rfl⟩ := hχtd_ts_U hy_ts
    have hzΩ : z ∈ S.Ω := by
      have hr : S.r z < 0 := by rwa [← sys.last_eq_r z (hU_sub hzU)]
      exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hU_sub hzU))).mpr hr
    exact ⟨z, ⟨hzU, hzΩ⟩, rfl⟩
  have hsupp_open : IsOpen (Function.support χtd ∩ {w : C87.ChartSpace n | w.2 < 0}) :=
    (isOpen_ne_fun hχtd_cd.continuous continuous_const).inter hH_open
  have hGφ_eq_on_supp : ∀ w, χtd w ≠ 0 → w.2 < 0 →
      (∀ a, G_φ a w = C83.W9.tildeCoeff sys φ a.1 a.2 w) ∧
      (∀ j a, G_dφ j a w = C83.W9.tildeCoeff sys (classicalDir S j φ) a.1 a.2 w) ∧
      (∀ μ a, C87.partialChart μ (G_φ a) w =
        C87.partialChart μ (C83.W9.tildeCoeff sys φ a.1 a.2) w) := by
    intro w hw_ne hw_neg
    have hpt : ∀ (u : PQForm n p q) (a : FormIdx n p q) {w' : C87.ChartSpace n},
        χtd w' ≠ 0 → w'.2 < 0 →
        C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) a.1 a.2 w' =
          C83.W9.tildeCoeff sys u a.1 a.2 w' := by
      intro u a w' hw'_ne hw'_neg
      have hw'_ts : w' ∈ tsupport χtd := subset_tsupport χtd hw'_ne
      have hw'_Uc : w' ∈ sys.Ψ '' sys.Uc := hχtd_ts_img hw'_ts
      have hχ_ne : χ (sys.Ψinv w') ≠ 0 := by rwa [← hχtd_in w' hw'_Uc]
      have hχ₁1 : χ₁ (sys.Ψinv w') = 1 := hχ_eq _ (subset_tsupport χ hχ_ne)
      dsimp only [C83.W9.tildeCoeff]
      simp only [hw'_Uc, hw'_neg.le, and_self, ↓reduceIte]
      exact coeffIJ_congr_at sys a.1 a.2 (by simp [hχ₁1])
    refine ⟨fun a => by rw [hGφ_eq a w hw_neg.le, hpt φ a hw_ne hw_neg],
      fun j a => by rw [hGdφ_eq j a w hw_neg.le, hpt (classicalDir S j φ) a hw_ne hw_neg],
      fun μ a => ?_⟩
    have hev : G_φ a =ᶠ[𝓝 w] C83.W9.tildeCoeff sys φ a.1 a.2 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Function.support χtd ∩ {w' : C87.ChartSpace n | w'.2 < 0},
          hsupp_open.mem_nhds ⟨hw_ne, hw_neg⟩,
          fun w' hw' => by rw [hGφ_eq a w' hw'.2.le, hpt φ a hw'.1 hw'.2]⟩
    simp only [C87.partialChart, hev.fderiv_eq]
  have hGdφ_supp_formula : ∀ k a (w : C87.ChartSpace n), χtd w ≠ 0 → w.2 < 0 →
      G_dφ k a w =
        (∑ μ : Fin (2 * n), b_push k μ w * C87.partialChart μ (G_φ a) w) -
          ∑ c : FormIdx n p q, m_mat k a c w * G_φ c w := by
    intro k a w hw_ne hw_neg
    have hw_ts : w ∈ tsupport χtd := subset_tsupport χtd hw_ne
    have hw_Uc : w ∈ sys.Ψ '' sys.Uc := hχtd_ts_img hw_ts
    have hη1 : η₁ w = 1 := hη₁_ts w hw_ts
    obtain ⟨hG, hGd, hGp⟩ := hGφ_eq_on_supp w hw_ne hw_neg
    have hform := (tildeCoeff_classicalDir_and_partialChart sys hU hU_sub hφ.1
      (hts_mem_UΩ hw_ts hw_neg) a).1 k
    rw [hGd k a, hform]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hb_def k μ w hw_Uc, hη1, Complex.ofReal_one, one_mul, hGp μ a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hm_def k a c w hw_Uc, hη1, Complex.ofReal_one, one_mul, hG c]
  have hpart2 : ∀ (μ : Fin (2 * n)) (a : FormIdx n p q) (w : C87.ChartSpace n), w.2 < 0 →
      (χtd w : ℂ) * C87.partialChart μ (G_φ a) w =
        (∑ j : Fin (2 * n), ((χtd w : ℂ) * a_pull μ j w) * G_dφ j a w) +
          ∑ c : FormIdx n p q, ((χtd w : ℂ) * p_pull μ a c w) * G_φ c w := by
    intro μ a w hw_neg
    by_cases hw_ne : χtd w ≠ 0
    · have hw_ts : w ∈ tsupport χtd := subset_tsupport χtd hw_ne
      have hw_Uc : w ∈ sys.Ψ '' sys.Uc := hχtd_ts_img hw_ts
      have hη1 : η₁ w = 1 := hη₁_ts w hw_ts
      obtain ⟨hG, hGd, hGp⟩ := hGφ_eq_on_supp w hw_ne hw_neg
      have hform := (tildeCoeff_classicalDir_and_partialChart sys hU hU_sub hφ.1
        (hts_mem_UΩ hw_ts hw_neg) a).2 μ
      have hinner : C87.partialChart μ (G_φ a) w =
          (∑ j : Fin (2 * n), a_pull μ j w * G_dφ j a w) +
            ∑ c : FormIdx n p q, p_pull μ a c w * G_φ c w := by
        rw [hGp μ a, hform]
        have hstep1 : (∑ j : Fin (2 * n), chartPullCoeff sys μ j w *
            (C83.W9.tildeCoeff sys (classicalDir S j φ) a.1 a.2 w +
              ∑ c : FormIdx n p q,
                frameDerivMat sys j a c (sys.Ψinv w) * C83.W9.tildeCoeff sys φ c.1 c.2 w)) =
            (∑ j : Fin (2 * n), a_pull μ j w * G_dφ j a w) +
              ∑ j : Fin (2 * n), ∑ c : FormIdx n p q,
                (a_pull μ j w * m_mat j a c w) * G_φ c w := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha_def μ j w hw_Uc, hη1, Complex.ofReal_one, one_mul, hGd j a, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hm_def j a c w hw_Uc, hη1, Complex.ofReal_one, one_mul, hG c]
          ring
        rw [hstep1]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hp_def μ a c w, Finset.sum_mul]
      rw [hinner, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · push Not at hw_ne
      simp [hw_ne]
  refine ⟨fun k a y hy_neg => ?_, hpart2⟩
  have hDT_eq : C83.W9.tildeCoeff sys (classicalDir S k (T φ)) a.1 a.2 y =
      (∑ μ : Fin (2 * n), b_push k μ y * C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y) -
        ∑ c : FormIdx n p q, m_mat k a c y * T_tan r δ m χtd (G_φ c) y := by
    by_cases hy_ts : y ∈ tsupport χtd
    · have hy_Uc : y ∈ sys.Ψ '' sys.Uc := hχtd_ts_img hy_ts
      have hη1 : η₁ y = 1 := hη₁_ts y hy_ts
      have hform := (tildeCoeff_classicalDir_and_partialChart sys hU hU_sub hTφ_sm.1
        (hts_mem_UΩ hy_ts hy_neg) a).1 k
      rw [hform]
      have hev_T : C83.W9.tildeCoeff sys (T φ) a.1 a.2 =ᶠ[𝓝 y] T_tan r δ m χtd (G_φ a) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{w : C87.ChartSpace n | w.2 < 0}, hH_open.mem_nhds hy_neg,
            fun w hw => hTφ_eq a w hw⟩
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hb_def k μ y hy_Uc, hη1, Complex.ofReal_one, one_mul]
        simp only [C87.partialChart, hev_T.fderiv_eq]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [hm_def k a c y hy_Uc, hη1, Complex.ofReal_one, one_mul, hTφ_eq c y hy_neg]
    · have hT0 : ∀ c, T_tan r δ m χtd (G_φ c) y = 0 := fun c => by
        simp [T_tan, image_eq_zero_of_notMem_tsupport hy_ts]
      have hdT0 : ∀ μ, C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y = 0 := fun μ => by
        have hev0 : T_tan r δ m χtd (G_φ a) =ᶠ[𝓝 y] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport χtd)ᶜ, (isClosed_tsupport χtd).isOpen_compl.mem_nhds hy_ts,
              fun w hw => by simp [T_tan, image_eq_zero_of_notMem_tsupport hw]⟩
        simp [C87.partialChart, hev0.fderiv_eq]
      have hLHS0 : C83.W9.tildeCoeff sys (classicalDir S k (T φ)) a.1 a.2 y = 0 := by
        by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
        · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
          have hzΩ : sys.Ψinv y ∈ S.Ω := by
            have hr : S.r (sys.Ψinv y) < 0 := by
              rw [← sys.last_eq_r (sys.Ψinv y) hzUc, sys.right_inv hyUc]
              exact hy_neg
            exact (S.isDefining_r.mem_iff (sys.Ψinv y) (sys.Uc_sub_Vr hzUc)).mpr hr
          have hz_not_ts : sys.Ψinv y ∉ tsupport χ := by
            rw [notMem_tsupport_iff_eventuallyEq]
            have hχtd0 : χtd =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_ts
            obtain ⟨V, hV_nhds, hV0⟩ := Filter.eventuallyEq_iff_exists_mem.mp hχtd0
            have hcont : ContinuousAt sys.Ψ (sys.Ψinv y) :=
              sys.smooth_Ψ.continuousOn.continuousAt (sys.isOpen_Uc.mem_nhds hzUc)
            have hpre : sys.Ψ ⁻¹' V ∩ sys.Uc ∈ 𝓝 (sys.Ψinv y) := by
              refine Filter.inter_mem ?_ (sys.isOpen_Uc.mem_nhds hzUc)
              have hV' : V ∈ 𝓝 (sys.Ψ (sys.Ψinv y)) := by rwa [sys.right_inv hyUc]
              exact hcont.preimage_mem_nhds hV'
            refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Ψ ⁻¹' V ∩ sys.Uc, hpre, fun w hw => ?_⟩
            have h1 : χtd (sys.Ψ w) = 0 := hV0 hw.1
            have h2 : χtd (sys.Ψ w) = χ w := by
              rw [hχtd_in (sys.Ψ w) ⟨w, hw.2, rfl⟩, sys.left_inv w hw.2]
            exact h2.symm.trans h1
          have hcz0 : classicalDir S k (T φ) (sys.Ψinv y) = 0 :=
            classicalDir_eq_zero_of_notMem_tsupport S k (isClosed_tsupport χ)
              (fun w hw => locFormTanBessel_eq_zero_of_notMem_tsupport S sys r δ m φ hw) hzΩ hz_not_ts
          dsimp only [C83.W9.tildeCoeff]
          simp only [hyUc, hy_neg.le, and_self, ↓reduceIte]
          exact coeffIJ_zero_at sys _ a.1 a.2 hcz0
        · dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
      simp [hLHS0, hT0, hdT0]
  have hTd_split : C83.W9.tildeCoeff sys (T (classicalDir S k φ)) a.1 a.2 y =
      (∑ μ : Fin (2 * n),
        T_tan r δ m χtd (fun w => b_push k μ w * C87.partialChart μ (G_φ a) w) y) -
      ∑ c : FormIdx n p q,
        T_tan r δ m χtd (fun w => m_mat k a c w * G_φ c w) y := by
    rw [hTdφ_eq k a y hy_neg]
    let f₁ : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w =>
      b_push k μ w * C87.partialChart μ (G_φ a) w
    let f₂ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c w =>
      m_mat k a c w * G_φ c w
    have hpd_cd : ∀ μ, ContDiff ℝ ∞ (C87.partialChart μ (G_φ a)) := fun μ =>
      ((hGφ_cd a).fderiv_right (by simp)).clm_apply contDiff_const
    have hpd_cs : ∀ μ, HasCompactSupport (C87.partialChart μ (G_φ a)) := fun μ => by
      refine HasCompactSupport.of_support_subset_isCompact (hGφ_cs a).isCompact fun w hw => ?_
      by_contra hnot
      have hev0 : G_φ a =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hw (by simp [C87.partialChart, hev0.fderiv_eq])
    have hf1_sl : ∀ μ, SliceCCInfOnHalfSpace (f₁ μ) := fun μ =>
      sliceCCInf_of_contDiff_hasCompactSupport ((hb_cd k μ).mul (hpd_cd μ)) (hpd_cs μ).mul_left
    have hf2_sl : ∀ c, SliceCCInfOnHalfSpace (f₂ c) := fun c =>
      sliceCCInf_of_contDiff_hasCompactSupport ((hm_cd k a c).mul (hGφ_cd c)) (hGφ_cs c).mul_left
    have hS1_sl : SliceCCInfOnHalfSpace (fun w => ∑ μ : Fin (2 * n), f₁ μ w) :=
      sliceCCInf_sum Finset.univ f₁ (fun μ _ => hf1_sl μ)
    have hS2_sl : SliceCCInfOnHalfSpace (fun w => ∑ c : FormIdx n p q, f₂ c w) :=
      sliceCCInf_sum Finset.univ f₂ (fun c _ => hf2_sl c)
    have hneg_sl : SliceCCInfOnHalfSpace (fun w => -∑ c : FormIdx n p q, f₂ c w) := by
      have heq : (fun w => -∑ c : FormIdx n p q, f₂ c w) =
          fun w => (-1 : ℂ) * ∑ c : FormIdx n p q, f₂ c w := funext fun w => by ring
      rw [heq]; exact sliceCCInf_mul_contDiff contDiff_const hS2_sl
    have hRHS_sl : SliceCCInfOnHalfSpace (fun w =>
        (χtd w : ℂ) * ((∑ μ : Fin (2 * n), f₁ μ w) + (-∑ c : FormIdx n p q, f₂ c w))) :=
      sliceCCInf_mul_contDiff (Complex.ofRealCLM.contDiff.comp hχtd_cd)
        (sliceCCInf_add hS1_sl hneg_sl)
    have heq_χ : ∀ w : C87.ChartSpace n, w.2 < 0 →
        (χtd w : ℂ) * G_dφ k a w =
          (χtd w : ℂ) * ((∑ μ : Fin (2 * n), f₁ μ w) + (-∑ c : FormIdx n p q, f₂ c w)) := by
      intro w hw
      by_cases hw_ne : χtd w ≠ 0
      · rw [hGdφ_supp_formula k a w hw_ne hw]; simp only [f₁, f₂, sub_eq_add_neg]
      · push Not at hw_ne; simp [hw_ne]
    have hT_congr : T_tan r δ m χtd (G_dφ k a) y =
        T_tan r δ m χtd (fun w => (∑ μ : Fin (2 * n), f₁ μ w) + (-∑ c : FormIdx n p q, f₂ c w)) y := by
      dsimp only [T_tan]
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hRHS_sl heq_χ hy_neg]
    have hT_neg : T_tan r δ m χtd (fun w => -∑ c : FormIdx n p q, f₂ c w) y =
        -T_tan r δ m χtd (fun w => ∑ c : FormIdx n p q, f₂ c w) y := by
      have h0 : T_tan r δ m χtd (fun w => (∑ c : FormIdx n p q, f₂ c w) + (-∑ c : FormIdx n p q, f₂ c w)) y = 0 := by
        have hzero : ∀ w : C87.ChartSpace n, w.2 < 0 →
            (χtd w : ℂ) * ((∑ c : FormIdx n p q, f₂ c w) + (-∑ c : FormIdx n p q, f₂ c w)) =
              (0 : C87.ChartSpace n → ℂ) w := fun w _ => by simp
        have h0_sl : SliceCCInfOnHalfSpace (0 : C87.ChartSpace n → ℂ) :=
          sliceCCInf_of_contDiff_hasCompactSupport contDiff_const HasCompactSupport.zero
        dsimp only [T_tan]
        rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 h0_sl hzero hy_neg]
        have hadd0 := tanBesselL2_add_halfSpace r δ m hδ hm0 h0_sl h0_sl hy_neg
        have h00 : (fun _ : C87.ChartSpace n => (0 : ℂ) + (0 : ℂ)) = (0 : C87.ChartSpace n → ℂ) :=
          funext fun _ => add_zero 0
        have htz : TangentialBesselOp.tanBesselL2 r δ m (0 : C87.ChartSpace n → ℂ) y = 0 := by
          change TangentialBesselOp.tanBesselL2 r δ m (fun _ => (0 : ℂ) + (0 : ℂ)) y = _ at hadd0
          rw [h00] at hadd0
          linear_combination -hadd0
        rw [htz, mul_zero]
      rw [T_tan_add_halfSpace r δ m hδ hm0 χtd hχtd_cd hS2_sl hneg_sl hy_neg] at h0
      linear_combination h0
    rw [hT_congr, T_tan_add_halfSpace r δ m hδ hm0 χtd hχtd_cd hS1_sl hneg_sl hy_neg,
      hT_neg, T_tan_sum_halfSpace r δ m hδ hm0 χtd hχtd_cd Finset.univ f₁ (fun μ _ => hf1_sl μ) hy_neg,
      T_tan_sum_halfSpace r δ m hδ hm0 χtd hχtd_cd Finset.univ f₂ (fun c _ => hf2_sl c) hy_neg,
      sub_eq_add_neg]
  rw [tildeCoeff_sub_apply, hDT_eq, hTd_split]
  have hcomb1 :
      (∑ μ : Fin (2 * n), b_push k μ y * C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y) -
      (∑ μ : Fin (2 * n), T_tan r δ m χtd (fun w => b_push k μ w * C87.partialChart μ (G_φ a) w) y) =
      ∑ μ : Fin (2 * n),
        (b_push k μ y *
            (C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
              T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y) +
          (b_push k μ y * T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y -
            T_tan r δ m χtd (fun w => b_push k μ w * C87.partialChart μ (G_φ a) w) y)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hcomb2 :
      (∑ c : FormIdx n p q, m_mat k a c y * T_tan r δ m χtd (G_φ c) y) -
      (∑ c : FormIdx n p q, T_tan r δ m χtd (fun w => m_mat k a c w * G_φ c w) y) =
      ∑ c : FormIdx n p q,
        (m_mat k a c y * T_tan r δ m χtd (G_φ c) y -
          T_tan r δ m χtd (fun w => m_mat k a c w * G_φ c w) y) := by
    rw [← Finset.sum_sub_distrib]
  linear_combination hcomb1 - hcomb2

/-! ### Step 4: Uniform-in-`δ` chart commutator `normSqH` bound -/

private lemma gradComm_partB_inner_bound {n p q : ℕ}
    {r_prev ε δ : ℝ} (m : ℕ) (hδ : 0 < δ) (hrp_le : r_prev ≤ (2 * m : ℝ))
    (hrp_le_re : r_prev ≤ r_prev + ε) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    {χtd : C87.ChartSpace n → ℝ}
    {a_pull : Fin (2 * n) → C87.ChartSpace n → ℂ}
    {p_pull : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hχa_cd : ∀ j, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * a_pull j w))
    (hχa_cs : ∀ j, HasCompactSupport (fun w => (χtd w : ℂ) * a_pull j w))
    (hχp_cd : ∀ c, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * p_pull c w))
    (hχp_cs : ∀ c, HasCompactSupport (fun w => (χtd w : ℂ) * p_pull c w))
    {C_χa C_χp : ℝ}
    (hCχa_bd : ∀ j {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
        (fun w => ((χtd w : ℂ) * a_pull j w) * f w)) ≤
        C_χa * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f))
    (hCχp_nn : 0 ≤ C_χp)
    (hCχp_bd : ∀ c {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
        (fun w => ((χtd w : ℂ) * p_pull c w) * f w)) ≤
        C_χp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f))
    {G_φ : FormIdx n p q → C87.ChartSpace n → ℂ}
    {G_dφ : Fin (2 * n) → C87.ChartSpace n → ℂ}
    (hGφ_cd : ∀ c, ContDiff ℝ ∞ (G_φ c)) (hGφ_cs : ∀ c, HasCompactSupport (G_φ c))
    (hGdφ_cd : ∀ j, ContDiff ℝ ∞ (G_dφ j)) (hGdφ_cs : ∀ j, HasCompactSupport (G_dφ j))
    {u_deriv : C87.ChartSpace n → ℂ}
    (hid : ∀ w : C87.ChartSpace n, w.2 < 0 →
      (χtd w : ℂ) * u_deriv w =
        (∑ j : Fin (2 * n), ((χtd w : ℂ) * a_pull j w) * G_dφ j w) +
          ∑ c : FormIdx n p q, ((χtd w : ℂ) * p_pull c w) * G_φ c w) :
    normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (fun w => (χtd w : ℂ) * u_deriv w)) ≤
      2 * (Fintype.card (Fin (2 * n)) : ℝ) * C_χa *
          (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j))) +
        2 * (Fintype.card (FormIdx n p q) : ℝ) * C_χp *
          (∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c))) := by
  let g₁ : Fin (2 * n) → C87.ChartSpace n → ℂ := fun j w => ((χtd w : ℂ) * a_pull j w) * G_dφ j w
  let g₂ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c w => ((χtd w : ℂ) * p_pull c w) * G_φ c w
  have hGφ_sl : ∀ c, SliceCCInfOnHalfSpace (G_φ c) :=
    fun c => sliceCCInf_of_contDiff_hasCompactSupport (hGφ_cd c) (hGφ_cs c)
  have hGφ_mem : ∀ c, MemLp (G_φ c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    ((hGφ_cd c).continuous.memLp_of_hasCompactSupport (hGφ_cs c) : MemLp _ 2 volume).restrict _
  have hGdφ_sl : ∀ j, SliceCCInfOnHalfSpace (G_dφ j) :=
    fun j => sliceCCInf_of_contDiff_hasCompactSupport (hGdφ_cd j) (hGdφ_cs j)
  have hGdφ_mem : ∀ j, MemLp (G_dφ j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j =>
    ((hGdφ_cd j).continuous.memLp_of_hasCompactSupport (hGdφ_cs j) : MemLp _ 2 volume).restrict _
  have hg1_sl : ∀ j, SliceCCInfOnHalfSpace (g₁ j) := fun j =>
    sliceCCInf_of_contDiff_hasCompactSupport ((hχa_cd j).mul (hGdφ_cd j)) (hχa_cs j).mul_right
  have hg2_sl : ∀ c, SliceCCInfOnHalfSpace (g₂ c) := fun c =>
    sliceCCInf_of_contDiff_hasCompactSupport ((hχp_cd c).mul (hGφ_cd c)) (hχp_cs c).mul_right
  have hg1_mem : ∀ j, MemLp (g₁ j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j =>
    memLp_mul_bounded (hχa_cd j) (hχa_cs j) (hGdφ_mem j)
  have hg2_mem : ∀ c, MemLp (g₂ c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    memLp_mul_bounded (hχp_cd c) (hχp_cs c) (hGφ_mem c)
  have hS1_sl := sliceCCInf_sum Finset.univ g₁ (fun j _ => hg1_sl j)
  have hS2_sl := sliceCCInf_sum Finset.univ g₂ (fun c _ => hg2_sl c)
  have hcongr : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (fun w => (χtd w : ℂ) * u_deriv w)) =
      normSqH (fun y =>
        (∑ j : Fin (2 * n), TangentialBesselOp.tanBesselL2 r_prev δ m (g₁ j) y) +
          ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (g₂ c) y) := by
    refine normSqH_congr_halfSpace fun y hy => ?_
    rw [tanBesselL2_eq_of_eqOn_halfSpace r_prev δ m hδ hrp_le (sliceCCInf_add hS1_sl hS2_sl)
          (fun w hw => hid w hw) hy,
        tanBesselL2_add_halfSpace r_prev δ m hδ hrp_le hS1_sl hS2_sl hy,
        tanBesselL2_sum_halfSpace r_prev δ m hδ hrp_le Finset.univ g₁ (fun j _ => hg1_sl j) hy,
        tanBesselL2_sum_halfSpace r_prev δ m hδ hrp_le Finset.univ g₂ (fun c _ => hg2_sl c) hy]
  have hL1_mem : ∀ j, MemLp (TangentialBesselOp.tanBesselL2 r_prev δ m (g₁ j)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun j => (memLp_tanBesselL2_halfSpace r_prev m hrp_le hδ (hg1_mem j)).1
  have hL2_mem : ∀ c, MemLp (TangentialBesselOp.tanBesselL2 r_prev δ m (g₂ c)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun c => (memLp_tanBesselL2_halfSpace r_prev m hrp_le hδ (hg2_mem c)).1
  have h1 : normSqH (fun y => ∑ j : Fin (2 * n), TangentialBesselOp.tanBesselL2 r_prev δ m (g₁ j) y) ≤
      (Fintype.card (Fin (2 * n)) : ℝ) * C_χa *
        ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j)) := by
    calc normSqH (fun y => ∑ j : Fin (2 * n), TangentialBesselOp.tanBesselL2 r_prev δ m (g₁ j) y)
        ≤ (Fintype.card (Fin (2 * n)) : ℝ) *
            ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (g₁ j)) :=
          normSqH_sum_le _ hL1_mem
      _ ≤ (Fintype.card (Fin (2 * n)) : ℝ) * ∑ j : Fin (2 * n),
            C_χa * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j)) := by
          gcongr with j _
          exact hCχa_bd j (hGdφ_sl j) (hGdφ_mem j)
      _ = (Fintype.card (Fin (2 * n)) : ℝ) * C_χa *
            ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j)) := by
          rw [← Finset.mul_sum, mul_assoc]
  have h2 : normSqH (fun y => ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (g₂ c) y) ≤
      (Fintype.card (FormIdx n p q) : ℝ) * C_χp *
        ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) := by
    calc normSqH (fun y => ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (g₂ c) y)
        ≤ (Fintype.card (FormIdx n p q) : ℝ) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (g₂ c)) :=
          normSqH_sum_le _ hL2_mem
      _ ≤ (Fintype.card (FormIdx n p q) : ℝ) * ∑ c : FormIdx n p q,
            C_χp * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) := by
          gcongr with c _
          exact (hCχp_bd c (hGφ_sl c) (hGφ_mem c)).trans
            (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le hrp_le_re m hre_le hδ (hGφ_sl c) (hGφ_mem c))
              hCχp_nn)
      _ = (Fintype.card (FormIdx n p q) : ℝ) * C_χp *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) := by
          rw [← Finset.mul_sum, mul_assoc]
  rw [hcongr]
  have hadd := normSqH_add_le (memLp_sum Finset.univ _ fun j _ => hL1_mem j)
    (memLp_sum Finset.univ _ fun c _ => hL2_mem c)
  nlinarith [hadd, h1, h2]

private lemma gradComm_comp_bound {n p q : ℕ}
    {r_prev r ε δ : ℝ} (m : ℕ) (hδ : 0 < δ)
    (hm0 : r ≤ (2 * m : ℝ)) (hrp_le : r_prev ≤ (2 * m : ℝ))
    (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr1_le_rp : r - 1 ≤ r_prev) (hr1_le_re : r - 1 ≤ r_prev + ε)
    {χtd : C87.ChartSpace n → ℝ} (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    {b_push : Fin (2 * n) → C87.ChartSpace n → ℂ}
    {m_mat : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hb_cd : ∀ μ, ContDiff ℝ ∞ (b_push μ)) (hb_cs : ∀ μ, HasCompactSupport (b_push μ))
    (hm_cd : ∀ c, ContDiff ℝ ∞ (m_mat c)) (hm_cs : ∀ c, HasCompactSupport (m_mat c))
    {B_push C_A C_B C_C C_χ C_χa C_χp : ℝ}
    (hB_nn : 0 ≤ B_push) (hB_le : ∀ μ y, ‖b_push μ y‖ ≤ B_push)
    (hCB_nn : 0 ≤ C_B) (hCC_nn : 0 ≤ C_C) (hCχ_nn : 0 ≤ C_χ)
    (hCA_bd : ∀ μ {G : C87.ChartSpace n → ℂ}, ContDiff ℝ ∞ G → HasCompactSupport G →
      normSqH (fun y => C87.partialChart μ (T_tan r δ m χtd G) y -
        T_tan r δ m χtd (C87.partialChart μ G) y) ≤
        C_A * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G))
    (hCB_bd : ∀ μ {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (fun y => b_push μ y * T_tan r δ m χtd f y -
        T_tan r δ m χtd (fun w => b_push μ w * f w) y) ≤
        C_B * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)))
    (hCC_bd : ∀ c {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (fun y => m_mat c y * T_tan r δ m χtd f y -
        T_tan r δ m χtd (fun w => m_mat c w * f w) y) ≤
        C_C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)))
    (hCχ_bd : ∀ {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) ≤
        C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m f))
    {G_φ : FormIdx n p q → C87.ChartSpace n → ℂ}
    {G_dφ_a : Fin (2 * n) → C87.ChartSpace n → ℂ}
    (hGφ_cd : ∀ c, ContDiff ℝ ∞ (G_φ c)) (hGφ_cs : ∀ c, HasCompactSupport (G_φ c))
    (a : FormIdx n p q)
    (hpartB_inner : ∀ μ : Fin (2 * n),
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
          (fun w => (χtd w : ℂ) * C87.partialChart μ (G_φ a) w)) ≤
        2 * (Fintype.card (Fin (2 * n)) : ℝ) * C_χa *
            (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
          2 * (Fintype.card (FormIdx n p q) : ℝ) * C_χp *
            (∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c))))
    {lhs : C87.ChartSpace n → ℂ}
    (hid1 : ∀ y : C87.ChartSpace n, y.2 < 0 →
      lhs y =
        (∑ μ : Fin (2 * n),
          (b_push μ y *
              (C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
                T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y) +
            (b_push μ y * T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y -
              T_tan r δ m χtd (fun w => b_push μ w * C87.partialChart μ (G_φ a) w) y))) -
        ∑ c : FormIdx n p q,
          (m_mat c y * T_tan r δ m χtd (G_φ c) y -
            T_tan r δ m χtd (fun w => m_mat c w * G_φ c w) y)) :
    let N_dir : ℝ := (Fintype.card (Fin (2 * n)) : ℝ)
    let N_form : ℝ := (Fintype.card (FormIdx n p q) : ℝ)
    let E_phi : ℝ := ∑ c : FormIdx n p q,
      normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c))
    normSqH lhs ≤
      4 * N_dir ^ 2 * B_push ^ 2 * C_A *
          normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) +
        8 * N_dir ^ 3 * C_B * C_χa *
          (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
        (8 * N_dir ^ 2 * N_form * C_B * C_χp + 2 * N_form * C_C * C_χ) * E_phi := by
  intro N_dir N_form E_phi
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hGφ_sl : ∀ c, SliceCCInfOnHalfSpace (G_φ c) :=
    fun c => sliceCCInf_of_contDiff_hasCompactSupport (hGφ_cd c) (hGφ_cs c)
  have hGφ_mem : ∀ c, MemLp (G_φ c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    ((hGφ_cd c).continuous.memLp_of_hasCompactSupport (hGφ_cs c) : MemLp _ 2 volume).restrict _
  have hpd_cd : ∀ μ, ContDiff ℝ ∞ (C87.partialChart μ (G_φ a)) := fun μ =>
    ((hGφ_cd a).fderiv_right (by simp)).clm_apply contDiff_const
  have hpd_cs : ∀ μ, HasCompactSupport (C87.partialChart μ (G_φ a)) := fun μ => by
    refine HasCompactSupport.of_support_subset_isCompact (hGφ_cs a).isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_φ a =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hw (by simp [C87.partialChart, hev0.fderiv_eq])
  have hpd_sl : ∀ μ, SliceCCInfOnHalfSpace (C87.partialChart μ (G_φ a)) :=
    fun μ => sliceCCInf_of_contDiff_hasCompactSupport (hpd_cd μ) (hpd_cs μ)
  have hpd_mem : ∀ μ, MemLp (C87.partialChart μ (G_φ a)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun μ => ((hpd_cd μ).continuous.memLp_of_hasCompactSupport (hpd_cs μ) : MemLp _ 2 volume).restrict _
  let termA : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ y =>
    b_push μ y * (C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
      T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y)
  let termB : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ y =>
    b_push μ y * T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y -
      T_tan r δ m χtd (fun w => b_push μ w * C87.partialChart μ (G_φ a) w) y
  let termC : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    m_mat c y * T_tan r δ m χtd (G_φ c) y -
      T_tan r δ m χtd (fun w => m_mat c w * G_φ c w) y
  have hA_diff_mem : ∀ μ, MemLp (fun y => C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
      T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    intro μ
    let dχ : C87.ChartSpace n → ℂ := C87.partialChart μ (fun z => (χtd z : ℂ))
    have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hdχ_cs : HasCompactSupport dχ := by
      refine HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => ?_
      by_contra hnot
      have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hw (by simp [dχ, C87.partialChart, hev0.fderiv_eq])
    have h1 : MemLp (fun y => dχ y * TangentialBesselOp.tanBesselL2 r δ m
        (fun w => (χtd w : ℂ) * G_φ a w) y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hdχ_cd hdχ_cs
        (memLp_tanBesselL2_halfSpace r m hm0 hδ (memLp_mul_bounded hχC_cd hχC_cs (hGφ_mem a))).1
    have h2 : MemLp (fun y => (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
        (fun w => dχ w * G_φ a w) y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs
        (memLp_tanBesselL2_halfSpace r m hm0 hδ (memLp_mul_bounded hdχ_cd hdχ_cs (hGφ_mem a))).1
    refine (h1.add h2).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
    exact (partialChart_T_tan_comm_eq r hδ m hm0 hχtd_cd hχtd_cs (hGφ_cd a) (hGφ_cs a)
      (fun _ _ => rfl) μ hy).symm
  have hA_mem : ∀ μ, MemLp (termA μ) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun μ => memLp_mul_bounded (hb_cd μ) (hb_cs μ) (hA_diff_mem μ)
  have hB_mem : ∀ μ, MemLp (termB μ) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun μ =>
    (memLp_mul_bounded (hb_cd μ) (hb_cs μ)
        (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs (hpd_mem μ))).sub
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (memLp_mul_bounded (hb_cd μ) (hb_cs μ) (hpd_mem μ)))
  have hC_mem : ∀ c, MemLp (termC c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    (memLp_mul_bounded (hm_cd c) (hm_cs c)
        (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs (hGφ_mem c))).sub
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (memLp_mul_bounded (hm_cd c) (hm_cs c) (hGφ_mem c)))
  have hA_bd : ∀ μ, normSqH (termA μ) ≤
      B_push ^ 2 * C_A * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) := by
    intro μ
    calc normSqH (termA μ)
        ≤ B_push ^ 2 * normSqH (fun y => C87.partialChart μ (T_tan r δ m χtd (G_φ a)) y -
            T_tan r δ m χtd (C87.partialChart μ (G_φ a)) y) :=
          normSqH_bdd_mul_le hB_nn (hB_le μ) (hA_diff_mem μ)
      _ ≤ B_push ^ 2 * (C_A * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a))) :=
          mul_le_mul_of_nonneg_left (hCA_bd μ (hGφ_cd a) (hGφ_cs a)) (sq_nonneg _)
      _ = B_push ^ 2 * C_A * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) := by ring
  have hB_bd : ∀ μ, normSqH (termB μ) ≤
      C_B * (2 * N_dir * C_χa *
            (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
          2 * N_form * C_χp * E_phi) := by
    intro μ
    have h1 := hCB_bd μ (hpd_sl μ) (hpd_mem μ)
    have h2 := toReal_tanBesselL2_halfSpace_mono_le hr1_le_rp m hrp_le hδ
      (sliceCCInf_mul_contDiff hχC_cd (hpd_sl μ)) (memLp_mul_bounded hχC_cd hχC_cs (hpd_mem μ))
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hpartB_inner μ)) hCB_nn)
  have hC_bd : ∀ c, normSqH (termC c) ≤
      C_C * C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) := by
    intro c
    have h1 := hCC_bd c (hGφ_sl c) (hGφ_mem c)
    have h2 := hCχ_bd (hGφ_sl c) (hGφ_mem c)
    have h3 := toReal_tanBesselL2_halfSpace_mono_le hr1_le_re m hre_le hδ (hGφ_sl c) (hGφ_mem c)
    calc normSqH (termC c)
        ≤ C_C * (C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c))) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCχ_nn)) hCC_nn)
      _ = C_C * C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) := by ring
  rw [normSqH_congr_halfSpace hid1]
  have hsub := normSqH_sub_le
    (memLp_sum Finset.univ (fun μ y => termA μ y + termB μ y) fun μ _ => (hA_mem μ).add (hB_mem μ))
    (memLp_sum Finset.univ termC fun c _ => hC_mem c)
  have hsum1 : normSqH (fun y => ∑ μ : Fin (2 * n), (termA μ y + termB μ y)) ≤
      2 * N_dir ^ 2 * B_push ^ 2 * C_A *
          normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) +
        4 * N_dir ^ 3 * C_B * C_χa *
          (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
        4 * N_dir ^ 2 * N_form * C_B * C_χp * E_phi := by
    have hs := normSqH_sum_le (fun μ y => termA μ y + termB μ y) fun μ => (hA_mem μ).add (hB_mem μ)
    have hterm : ∑ μ : Fin (2 * n), normSqH (fun y => termA μ y + termB μ y) ≤
        N_dir * (2 * (B_push ^ 2 * C_A *
            normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a))) +
          2 * (C_B * (2 * N_dir * C_χa * (∑ j : Fin (2 * n),
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
            2 * N_form * C_χp * E_phi))) := by
      calc ∑ μ : Fin (2 * n), normSqH (fun y => termA μ y + termB μ y)
          ≤ ∑ μ : Fin (2 * n), (2 * normSqH (termA μ) + 2 * normSqH (termB μ)) :=
            Finset.sum_le_sum fun μ _ => normSqH_add_le (hA_mem μ) (hB_mem μ)
        _ ≤ ∑ _μ : Fin (2 * n),
              (2 * (B_push ^ 2 * C_A *
                  normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a))) +
                2 * (C_B * (2 * N_dir * C_χa * (∑ j : Fin (2 * n),
                    normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ_a j))) +
                  2 * N_form * C_χp * E_phi))) :=
            Finset.sum_le_sum fun μ _ => add_le_add
              (mul_le_mul_of_nonneg_left (hA_bd μ) (by norm_num))
              (mul_le_mul_of_nonneg_left (hB_bd μ) (by norm_num))
        _ = N_dir * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := hs.trans (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _))
    linarith
  have hsum2 : normSqH (fun y => ∑ c : FormIdx n p q, termC c y) ≤
      N_form * C_C * C_χ * E_phi := by
    calc normSqH (fun y => ∑ c : FormIdx n p q, termC c y)
        ≤ N_form * ∑ c : FormIdx n p q, normSqH (termC c) := normSqH_sum_le termC hC_mem
      _ ≤ N_form * ∑ c : FormIdx n p q,
            C_C * C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hC_bd c) (Nat.cast_nonneg _)
      _ = N_form * C_C * C_χ * E_phi := by rw [← Finset.mul_sum]; dsimp only [E_phi]; ring
  linarith

private structure GradCommSetup {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (U : Set (Cn n)) (χ : Cn n → ℝ)
    (ε r_prev r : ℝ) (m : ℕ) where
  χtd : C87.ChartSpace n → ℝ
  η₁ : C87.ChartSpace n → ℝ
  b_push : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ
  a_pull : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ
  m_mat : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ
  p_pull : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ
  hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y)
  hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0
  hχtd_cd : ContDiff ℝ ∞ χtd
  hχtd_cs : HasCompactSupport χtd
  hχtd_ts_U : tsupport χtd ⊆ sys.Ψ '' U
  hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1
  hb_cd : ∀ k μ, ContDiff ℝ ∞ (b_push k μ)
  hb_cs : ∀ k μ, HasCompactSupport (b_push k μ)
  hb_def : ∀ k μ y, y ∈ sys.Ψ '' sys.Uc → b_push k μ y = (η₁ y : ℂ) * chartPushCoeff sys k μ y
  ha_def : ∀ μ j y, y ∈ sys.Ψ '' sys.Uc → a_pull μ j y = (η₁ y : ℂ) * chartPullCoeff sys μ j y
  hm_cd : ∀ k a c, ContDiff ℝ ∞ (m_mat k a c)
  hm_cs : ∀ k a c, HasCompactSupport (m_mat k a c)
  hm_def : ∀ k a c y, y ∈ sys.Ψ '' sys.Uc →
    m_mat k a c y = (η₁ y : ℂ) * frameDerivMat sys k a c (sys.Ψinv y)
  hp_def : ∀ μ a c y, p_pull μ a c y = ∑ j : Fin (2 * n), a_pull μ j y * m_mat j a c y
  hχa_cd : ∀ μ j, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * a_pull μ j w)
  hχa_cs : ∀ μ j, HasCompactSupport (fun w => (χtd w : ℂ) * a_pull μ j w)
  hχp_cd : ∀ μ a c, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * p_pull μ a c w)
  hχp_cs : ∀ μ a c, HasCompactSupport (fun w => (χtd w : ℂ) * p_pull μ a c w)
  B_push : ℝ
  C_A : ℝ
  C_B : ℝ
  C_C : ℝ
  C_χ : ℝ
  C_χa : ℝ
  C_χp : ℝ
  hB_nn : 0 ≤ B_push
  hB_le : ∀ k μ y, ‖b_push k μ y‖ ≤ B_push
  hCA_nn : 0 ≤ C_A
  hCB_nn : 0 ≤ C_B
  hCC_nn : 0 ≤ C_C
  hCχ_nn : 0 ≤ C_χ
  hCχa_nn : 0 ≤ C_χa
  hCχp_nn : 0 ≤ C_χp
  hCA_bd : ∀ {δ : ℝ}, 0 < δ → ∀ μ {G : C87.ChartSpace n → ℂ},
    ContDiff ℝ ∞ G → HasCompactSupport G →
    normSqH (fun y => C87.partialChart μ (T_tan r δ m χtd G) y -
      T_tan r δ m χtd (C87.partialChart μ G) y) ≤
      C_A * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G)
  hCB_bd : ∀ {δ : ℝ}, 0 < δ → ∀ k μ {f : C87.ChartSpace n → ℂ},
    SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
    normSqH (fun y => b_push k μ y * T_tan r δ m χtd f y -
      T_tan r δ m χtd (fun w => b_push k μ w * f w) y) ≤
      C_B * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w))
  hCC_bd : ∀ {δ : ℝ}, 0 < δ → ∀ k a c {f : C87.ChartSpace n → ℂ},
    SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
    normSqH (fun y => m_mat k a c y * T_tan r δ m χtd f y -
      T_tan r δ m χtd (fun w => m_mat k a c w * f w) y) ≤
      C_C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w))
  hCχ_bd : ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
    SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
    normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) ≤
      C_χ * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m f)
  hCχa_bd : ∀ {δ : ℝ}, 0 < δ → ∀ μ j {f : C87.ChartSpace n → ℂ},
    SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
    normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
      (fun w => ((χtd w : ℂ) * a_pull μ j w) * f w)) ≤
      C_χa * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f)
  hCχp_bd : ∀ {δ : ℝ}, 0 < δ → ∀ μ a c {f : C87.ChartSpace n → ℂ},
    SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
    normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
      (fun w => ((χtd w : ℂ) * p_pull μ a c w) * f w)) ≤
      C_χp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f)

private lemma gradComm_exists_setup {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    Nonempty (GradCommSetup (p := p) (q := q) S sys U χ ε r_prev r m) := by
  classical
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hr_le : r ≤ r_prev + ε := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hr1_le_2m : r - 1 ≤ (2 * m : ℝ) := by linarith
  let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, hχtd_ts_U⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hmem => hnot ⟨sys.Ψinv y, hmem, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, _, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image hKy_sub_img
  obtain ⟨hM_cd, hB_cd, hA_cd⟩ := contDiffOn_gradComm_coeffs (p := p) (q := q) sys
  let b_push : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun k μ y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * chartPushCoeff sys k μ y else 0
  let a_pull : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ j y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * chartPullCoeff sys μ j y else 0
  let m_mat : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun k a c y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * frameDerivMat sys k a c (sys.Ψinv y) else 0
  let p_pull : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun μ a c y =>
    ∑ j : Fin (2 * n), a_pull μ j y * m_mat j a c y
  have hb_lift : ∀ k μ, ContDiff ℝ ∞ (b_push k μ) ∧ HasCompactSupport (b_push k μ) := fun k μ => by
    have h := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hB_cd k μ)
    exact ⟨h.1, h.2.1⟩
  have ha_lift : ∀ μ j, ContDiff ℝ ∞ (a_pull μ j) ∧ HasCompactSupport (a_pull μ j) := fun μ j => by
    have h := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hA_cd μ j)
    exact ⟨h.1, h.2.1⟩
  have hm_lift : ∀ k a c, ContDiff ℝ ∞ (m_mat k a c) ∧ HasCompactSupport (m_mat k a c) := fun k a c => by
    have h := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hM_cd k a c)
    exact ⟨h.1, h.2.1⟩
  have hχa_cd : ∀ μ j, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * a_pull μ j w) :=
    fun μ j => hχC_cd.mul (ha_lift μ j).1
  have hχa_cs : ∀ μ j, HasCompactSupport (fun w => (χtd w : ℂ) * a_pull μ j w) :=
    fun _ _ => hχC_cs.mul_right
  have hχp_cd : ∀ μ a c, ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * p_pull μ a c w) :=
    fun μ a c => hχC_cd.mul (ContDiff.sum fun j _ => (ha_lift μ j).1.mul (hm_lift j a c).1)
  have hχp_cs : ∀ μ a c, HasCompactSupport (fun w => (χtd w : ℂ) * p_pull μ a c w) :=
    fun _ _ _ => hχC_cs.mul_right
  have hb_bdd_ex : ∀ k μ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖b_push k μ y‖ ≤ B := fun k μ => by
    obtain ⟨B₀, hB₀⟩ := (hb_lift k μ).2.exists_bound_of_continuous (hb_lift k μ).1.continuous
    exact ⟨max B₀ 0, le_max_right _ _, fun y => (hB₀ y).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_le using hb_bdd_ex
  choose CA_fn hCA_nn hCA_bd using fun μ : Fin (2 * n) =>
    partialChart_T_tan_comm_L2_le r_prev r ε m hr_le hre_le χtd hχtd_cd hχtd_cs μ
  choose CB_fn hCB_nn hCB_bd using fun (k μ : Fin (2 * n)) =>
    mul_T_tan_comm_L2_le r m hm0 χtd hχtd_cd hχtd_cs (b_push k μ) (hb_lift k μ).1 (hb_lift k μ).2
  choose CC_fn hCC_nn hCC_bd using fun (k : Fin (2 * n)) (a c : FormIdx n p q) =>
    mul_T_tan_comm_L2_le r m hm0 χtd hχtd_cd hχtd_cs (m_mat k a c) (hm_lift k a c).1 (hm_lift k a c).2
  obtain ⟨C_χ, hCχ_nn, hCχ_bd⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r - 1) m hr1_le_2m
  choose Cχa_fn hCχa_nn hCχa_bd using fun (μ j : Fin (2 * n)) =>
    toReal_tanBesselL2_halfSpace_mul_le (hχa_cd μ j) (hχa_cs μ j) r_prev m hrp_le
  choose Cχp_fn hCχp_nn hCχp_bd using fun (μ : Fin (2 * n)) (a c : FormIdx n p q) =>
    toReal_tanBesselL2_halfSpace_mul_le (hχp_cd μ a c) (hχp_cs μ a c) r_prev m hrp_le
  refine ⟨{
    χtd := χtd, η₁ := η₁, b_push := b_push, a_pull := a_pull, m_mat := m_mat, p_pull := p_pull
    hχtd_in := fun y hy => by dsimp only [χtd]; simp [hy]
    hχtd_out := fun y hy => by dsimp only [χtd]; simp [hy]
    hχtd_cd := hχtd_cd, hχtd_cs := hχtd_cs, hχtd_ts_U := hχtd_ts_U
    hη₁_ts := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
    hb_cd := fun k μ => (hb_lift k μ).1, hb_cs := fun k μ => (hb_lift k μ).2
    hb_def := fun k μ y hy => by dsimp only [b_push]; simp [hy]
    ha_def := fun μ j y hy => by dsimp only [a_pull]; simp [hy]
    hm_cd := fun k a c => (hm_lift k a c).1, hm_cs := fun k a c => (hm_lift k a c).2
    hm_def := fun k a c y hy => by dsimp only [m_mat]; simp [hy]
    hp_def := fun _ _ _ _ => rfl
    hχa_cd := hχa_cd, hχa_cs := hχa_cs, hχp_cd := hχp_cd, hχp_cs := hχp_cs
    B_push := ∑ k : Fin (2 * n), ∑ μ : Fin (2 * n), B_fn k μ
    C_A := ∑ μ : Fin (2 * n), CA_fn μ
    C_B := ∑ k : Fin (2 * n), ∑ μ : Fin (2 * n), CB_fn k μ
    C_C := ∑ k : Fin (2 * n), ∑ a : FormIdx n p q, ∑ c : FormIdx n p q, CC_fn k a c
    C_χ := C_χ
    C_χa := ∑ μ : Fin (2 * n), ∑ j : Fin (2 * n), Cχa_fn μ j
    C_χp := ∑ μ : Fin (2 * n), ∑ a : FormIdx n p q, ∑ c : FormIdx n p q, Cχp_fn μ a c
    hB_nn := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun μ _ => hB_nn k μ
    hB_le := fun k μ y => (hB_le k μ y).trans
      ((Finset.single_le_sum (fun μ' _ => hB_nn k μ') (Finset.mem_univ μ)).trans
        (Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun μ' _ => hB_nn k' μ') (Finset.mem_univ k)))
    hCA_nn := Finset.sum_nonneg fun μ _ => hCA_nn μ
    hCB_nn := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun μ _ => hCB_nn k μ
    hCC_nn := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hCC_nn k a c
    hCχ_nn := hCχ_nn
    hCχa_nn := Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun j _ => hCχa_nn μ j
    hCχp_nn := Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hCχp_nn μ a c
    hCA_bd := fun {_} hδ μ {_} hcd hcs => (hCA_bd μ hδ hcd hcs (fun _ _ => rfl)).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun μ' _ => hCA_nn μ') (Finset.mem_univ μ)) (normSqH_nonneg _))
    hCB_bd := fun {_} hδ k μ {_} hsl hmem => (hCB_bd k μ hδ hsl hmem).trans
      (mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun μ' _ => hCB_nn k μ') (Finset.mem_univ μ)).trans
          (Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun μ' _ => hCB_nn k' μ') (Finset.mem_univ k)))
        (normSqH_nonneg _))
    hCC_bd := fun {_} hδ k a c {_} hsl hmem => (hCC_bd k a c hδ hsl hmem).trans
      (mul_le_mul_of_nonneg_right
        (((Finset.single_le_sum (fun c' _ => hCC_nn k a c') (Finset.mem_univ c)).trans
          (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun c' _ => hCC_nn k a' c') (Finset.mem_univ a))).trans
          (Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun a' _ =>
            Finset.sum_nonneg fun c' _ => hCC_nn k' a' c') (Finset.mem_univ k)))
        (normSqH_nonneg _))
    hCχ_bd := fun {_} hδ {_} hsl hmem => hCχ_bd hδ hsl hmem
    hCχa_bd := fun {_} hδ μ j {_} hsl hmem => (hCχa_bd μ j hδ hsl hmem).trans
      (mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun j' _ => hCχa_nn μ j') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun μ' _ => Finset.sum_nonneg fun j' _ => hCχa_nn μ' j') (Finset.mem_univ μ)))
        (normSqH_nonneg _))
    hCχp_bd := fun {_} hδ μ a c {_} hsl hmem => (hCχp_bd μ a c hδ hsl hmem).trans
      (mul_le_mul_of_nonneg_right
        (((Finset.single_le_sum (fun c' _ => hCχp_nn μ a c') (Finset.mem_univ c)).trans
          (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun c' _ => hCχp_nn μ a' c') (Finset.mem_univ a))).trans
          (Finset.single_le_sum (fun μ' _ => Finset.sum_nonneg fun a' _ =>
            Finset.sum_nonneg fun c' _ => hCχp_nn μ' a' c') (Finset.mem_univ μ)))
        (normSqH_nonneg _))
  }⟩

private lemma gradComm_sum_algebra {ι : Type*} [Fintype ι]
    (L A B : ι → ℝ) (cA cB cE E : ℝ) (hE_eq : E = ∑ a : ι, A a)
    (hpt : ∀ a : ι, L a ≤ cA * A a + cB * B a + cE * E) :
    ∑ a : ι, L a ≤ cB * (∑ a : ι, B a) + (cA + (Fintype.card ι : ℝ) * cE) * E := by
  calc ∑ a : ι, L a
      ≤ ∑ a : ι, (cA * A a + cB * B a + cE * E) := Finset.sum_le_sum fun a _ => hpt a
    _ = cA * (∑ a : ι, A a) + cB * (∑ a : ι, B a) + (Fintype.card ι : ℝ) * (cE * E) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring
    _ = cB * (∑ a : ι, B a) + (cA + (Fintype.card ι : ℝ) * cE) * E := by rw [← hE_eq]; ring

private lemma gradComm_chart_bound_of_lifts {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    (st : GradCommSetup (p := p) (q := q) S sys U χ ε r_prev r m)
    {δ : ℝ} (hδ : 0 < δ) {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q)
    (k : Fin (2 * n))
    (G_φ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (G_dφ : Fin (2 * n) → FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGφ_cd : ∀ a, ContDiff ℝ ∞ (G_φ a)) (hGφ_cs : ∀ a, HasCompactSupport (G_φ a))
    (hGφ_eq : ∀ a (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_φ a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • φ z) a.1 a.2 y)
    (hGdφ_cd : ∀ j a, ContDiff ℝ ∞ (G_dφ j a)) (hGdφ_cs : ∀ j a, HasCompactSupport (G_dφ j a))
    (hGdφ_eq : ∀ j a (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_dφ j a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j φ z) a.1 a.2 y) :
    (∑ a : FormIdx n p q,
      normSqH (C83.W9.tildeCoeff sys
        (classicalDir S k (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (classicalDir S k φ)) a.1 a.2)) ≤
      max (8 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 3 * st.C_B * st.C_χa)
          (4 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * st.B_push ^ 2 * st.C_A +
            8 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * (Fintype.card (FormIdx n p q) : ℝ) ^ 2 *
              st.C_B * st.C_χp +
            2 * (Fintype.card (FormIdx n p q) : ℝ) ^ 2 * st.C_C * st.C_χ) *
        ((∑ j : Fin (2 * n),
            tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ)) +
          tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ) := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hr1_le_rp : r - 1 ≤ r_prev := by linarith
  have hr1_le_re : r - 1 ≤ r_prev + ε := by linarith
  have hrp_le_re : r_prev ≤ r_prev + ε := by linarith
  have hEφ_eq : tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ =
      ∑ a : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) := by
    unfold tanRegEnergy
    exact q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q) (r_prev + ε) δ m hδ hre_le
      (fun a => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • φ z) a.1 a.2) G_φ
      (fun a => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGφ_cd a) (hGφ_cs a),
        ((hGφ_cd a).continuous.memLp_of_hasCompactSupport (hGφ_cs a) : MemLp _ 2 volume).restrict _⟩)
      hGφ_eq
  have hEdφ_eq : ∀ j : Fin (2 * n),
      tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ) =
        ∑ a : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j a)) := by
    intro j
    unfold tanRegEnergy
    exact q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q) r_prev δ m hδ hrp_le
      (fun a => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j φ z) a.1 a.2) (G_dφ j)
      (fun a => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGdφ_cd j a) (hGdφ_cs j a),
        ((hGdφ_cd j a).continuous.memLp_of_hasCompactSupport (hGdφ_cs j a) : MemLp _ 2 volume).restrict _⟩)
      (hGdφ_eq j)
  obtain ⟨hid1, hid2⟩ := gradComm_chart_identities S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ_eq
    st.χtd st.η₁ st.hχtd_in st.hχtd_out st.hχtd_cd st.hχtd_cs st.hχtd_ts_U st.hη₁_ts
    st.b_push st.a_pull st.m_mat st.p_pull
    st.hb_cd st.hb_def st.ha_def st.hm_cd st.hm_def st.hp_def
    hδ m hm hφ G_φ G_dφ hGφ_cd hGφ_cs hGφ_eq hGdφ_cd hGdφ_eq
  set N_dir : ℝ := (Fintype.card (Fin (2 * n)) : ℝ)
  set N_form : ℝ := (Fintype.card (FormIdx n p q) : ℝ)
  have hcomp : ∀ a : FormIdx n p q,
      normSqH (C83.W9.tildeCoeff sys
          (classicalDir S k (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ (classicalDir S k φ)) a.1 a.2) ≤
        4 * N_dir ^ 2 * st.B_push ^ 2 * st.C_A *
            normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)) +
          8 * N_dir ^ 3 * st.C_B * st.C_χa *
            (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j a))) +
          (8 * N_dir ^ 2 * N_form * st.C_B * st.C_χp + 2 * N_form * st.C_C * st.C_χ) *
            tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ := by
    intro a
    have hB_in : ∀ μ : Fin (2 * n),
        normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m
            (fun w => (st.χtd w : ℂ) * C87.partialChart μ (G_φ a) w)) ≤
          2 * N_dir * st.C_χa *
              (∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j a))) +
            2 * N_form * st.C_χp *
              (∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ c))) :=
      fun μ => gradComm_partB_inner_bound m hδ hrp_le hrp_le_re hre_le
        (st.hχa_cd μ) (st.hχa_cs μ) (st.hχp_cd μ a) (st.hχp_cs μ a)
        (fun j {_} hsl hmem => st.hCχa_bd hδ μ j hsl hmem) st.hCχp_nn
        (fun c {_} hsl hmem => st.hCχp_bd hδ μ a c hsl hmem)
        hGφ_cd hGφ_cs (fun j => hGdφ_cd j a) (fun j => hGdφ_cs j a) (hid2 μ a)
    have hc := gradComm_comp_bound m hδ hm0 hrp_le hre_le hr1_le_rp hr1_le_re st.hχtd_cd st.hχtd_cs
      (st.hb_cd k) (st.hb_cs k) (st.hm_cd k a) (st.hm_cs k a)
      st.hB_nn (st.hB_le k) st.hCB_nn st.hCC_nn st.hCχ_nn
      (fun μ {_} hcd hcs => st.hCA_bd hδ μ hcd hcs)
      (fun μ {_} hsl hmem => st.hCB_bd hδ k μ hsl hmem)
      (fun c {_} hsl hmem => st.hCC_bd hδ k a c hsl hmem)
      (fun {_} hsl hmem => st.hCχ_bd hδ hsl hmem)
      hGφ_cd hGφ_cs a hB_in (hid1 k a)
    rw [hEφ_eq]
    exact hc
  have hsum := gradComm_sum_algebra
    (fun a => normSqH (C83.W9.tildeCoeff sys
      (classicalDir S k (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (classicalDir S k φ)) a.1 a.2))
    (fun a => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_φ a)))
    (fun a => ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j a)))
    (4 * N_dir ^ 2 * st.B_push ^ 2 * st.C_A)
    (8 * N_dir ^ 3 * st.C_B * st.C_χa)
    (8 * N_dir ^ 2 * N_form * st.C_B * st.C_χp + 2 * N_form * st.C_C * st.C_χ)
    (tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ) hEφ_eq hcomp
  have hswap : (∑ a : FormIdx n p q, ∑ j : Fin (2 * n),
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_dφ j a))) =
      ∑ j : Fin (2 * n), tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hEdφ_eq j).symm
  have hcoeff : 4 * N_dir ^ 2 * st.B_push ^ 2 * st.C_A +
      N_form * (8 * N_dir ^ 2 * N_form * st.C_B * st.C_χp + 2 * N_form * st.C_C * st.C_χ) =
      4 * N_dir ^ 2 * st.B_push ^ 2 * st.C_A +
        8 * N_dir ^ 2 * N_form ^ 2 * st.C_B * st.C_χp +
        2 * N_form ^ 2 * st.C_C * st.C_χ := by ring
  rw [hswap, hcoeff] at hsum
  have hEg_nn : 0 ≤ ∑ j : Fin (2 * n), tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ) :=
    Finset.sum_nonneg fun j _ => tanRegEnergy_nonneg _ _ _ _ _ _ _
  have hEp_nn : 0 ≤ tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ := tanRegEnergy_nonneg _ _ _ _ _ _ _
  refine hsum.trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hEg_nn)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hEp_nn)

private lemma gradComm_chart_bound_fixed {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    (st : GradCommSetup (p := p) (q := q) S sys U χ ε r_prev r m)
    {δ : ℝ} (hδ : 0 < δ) {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q)
    (k : Fin (2 * n)) :
    (∑ a : FormIdx n p q,
      normSqH (C83.W9.tildeCoeff sys
        (classicalDir S k (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (classicalDir S k φ)) a.1 a.2)) ≤
      max (8 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 3 * st.C_B * st.C_χa)
          (4 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * st.B_push ^ 2 * st.C_A +
            8 * (Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * (Fintype.card (FormIdx n p q) : ℝ) ^ 2 *
              st.C_B * st.C_χp +
            2 * (Fintype.card (FormIdx n p q) : ℝ) ^ 2 * st.C_C * st.C_χ) *
        ((∑ j : Fin (2 * n),
            tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ)) +
          tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ) := by
  have hφ₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • φ z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hφ.1
  have hφ₁_van : ∀ z : Cn n, z ∉ tsupport χ₁ → (fun w => (χ₁ w : ℂ) • φ w) z = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨G_φ, hGφ⟩ := Classical.axiomOfChoice fun a : FormIdx n p q =>
    q1_tildeCoeff_compact_schwartz_lift sys hU_sub hχ₁_cs.isCompact hχ₁_sub hφ₁_sm hφ₁_van a.1 a.2
  have hdφ₁_sm : ∀ j : Fin (2 * n),
      C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • classicalDir S j φ z) := fun j =>
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_classicalDir S j hφ.1)
  have hdφ₁_van : ∀ (j : Fin (2 * n)) (z : Cn n),
      z ∉ tsupport χ₁ → (fun w => (χ₁ w : ℂ) • classicalDir S j φ w) z = 0 := fun _ z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨G_dφ, hGdφ⟩ := Classical.axiomOfChoice fun j : Fin (2 * n) =>
    Classical.axiomOfChoice fun a : FormIdx n p q =>
      q1_tildeCoeff_compact_schwartz_lift sys hU_sub hχ₁_cs.isCompact hχ₁_sub
        (hdφ₁_sm j) (hdφ₁_van j) a.1 a.2
  exact gradComm_chart_bound_of_lifts S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ_eq
    hε0 hε1 hr_lo hr_hi m hm st hδ hφ k G_φ G_dφ
    (fun a => (hGφ a).1) (fun a => (hGφ a).2.1) (fun a => (hGφ a).2.2)
    (fun j a => (hGdφ j a).1) (fun j a => (hGdφ j a).2.1) (fun j a => (hGdφ j a).2.2)

private lemma gradComm_chart_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ φ : PQForm n p q, φ ∈ SmoothDomQ S p q →
      ∀ k : Fin (2 * n),
        (∑ a : FormIdx n p q,
          normSqH (C83.W9.tildeCoeff sys
            (classicalDir S k (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) -
              TangentialBesselOp.locFormTanBessel S sys r δ m χ (classicalDir S k φ)) a.1 a.2)) ≤
          C * ((∑ j : Fin (2 * n),
                tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ)) +
              tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ) := by
  obtain ⟨st⟩ := gradComm_exists_setup (p := p) (q := q) S sys hU_sub hχ_cd hχ_cs hχ_sub
    hε0 hε1 hr_lo hr_hi m hm
  let N_dir : ℝ := (Fintype.card (Fin (2 * n)) : ℝ)
  let N_form : ℝ := (Fintype.card (FormIdx n p q) : ℝ)
  let C_grad : ℝ := 8 * N_dir ^ 3 * st.C_B * st.C_χa
  let C_phi : ℝ := 4 * N_dir ^ 2 * st.B_push ^ 2 * st.C_A +
    8 * N_dir ^ 2 * N_form ^ 2 * st.C_B * st.C_χp +
    2 * N_form ^ 2 * st.C_C * st.C_χ
  refine ⟨max C_grad C_phi, ?_, fun {_} hδ φ hφ k =>
    gradComm_chart_bound_fixed S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub
      hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hr_lo hr_hi m hm st hδ hφ k⟩
  have h1 : 0 ≤ C_grad := by
    dsimp only [C_grad]; have := st.hCB_nn; have := st.hCχa_nn; positivity
  exact h1.trans (le_max_left _ _)

/-- (K4, smooth level) The commutator bound for `φ ∈ SmoothDomQ`, uniformly in `δ > 0`. -/
private lemma gradComm_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ φ : PQForm n p q, φ ∈ SmoothDomQ S p q →
      ∀ k : Fin (2 * n),
      S.l2NormSq (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) k -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (partialDirWeak S φ k)) ≤
        C * (tanRegGradEnergy S sys r_prev δ m χ₁ φ + commLowerEnergy S sys ε r_prev δ m χ₁ φ +
          gradL2NormSq S φ) := by
  let _ := hp
  let _ := hrp0
  obtain ⟨M, hM0, hpull⟩ := l2NormSq_le_sum_normSqH (p := p) (q := q) S sys hU hU_sub
    hχ_cs.isCompact hχ_sub
  obtain ⟨C₀, hC₀0, hchart⟩ := gradComm_chart_bound (p := p) (q := q) S sys hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hr_lo hr_hi m hm
  refine ⟨M * C₀ + 1, by positivity, fun {δ} hδ φ hφ k => ?_⟩
  let T : PQForm n p q → PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ
  have hTφ_sm : T φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hφ
  have hD_Tφ : partialDirWeak S (T φ) k =ᵐ[S.dVg.restrict S.Ω] classicalDir S k (T φ) :=
    partialDirWeak_eq_ae_classicalDir k hTφ_sm.1
  have hD_φ : ∀ j : Fin (2 * n),
      partialDirWeak S φ j =ᵐ[S.dVg.restrict S.Ω] classicalDir S j φ :=
    fun j => partialDirWeak_eq_ae_classicalDir j hφ.1
  have hdk_l2 : ∀ j : Fin (2 * n), C83.W9.MemL2Form S (classicalDir S j φ) := fun j =>
    (isWeakCoordDeriv_of_smoothOnClosureW9 S j hφ.1).2.1
  have hdt_l2 : C83.W9.MemL2Form S (classicalDir S k (T φ)) :=
    (isWeakCoordDeriv_of_smoothOnClosureW9 S k hTφ_sm.1).2.1
  -- Replace `partialDirWeak` with `classicalDir` inside `T` via fixed-`δ` `L²` boundedness.
  obtain ⟨Cδ, hCδ0, hTbd, hTsub⟩ :=
    tanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  have hdiff0 : S.l2NormSq (partialDirWeak S φ k - classicalDir S k φ) = 0 := by
    rw [← S.l2NormSq_zero (p := p) (q := q)]
    apply l2NormSq_congr_ae
    filter_upwards [hD_φ k] with z hz
    simp [Pi.sub_apply, hz]
  have hTdiff0 : S.l2NormSq (T (partialDirWeak S φ k) - T (classicalDir S k φ)) = 0 := by
    have h1 : S.l2NormSq (T (partialDirWeak S φ k) - T (classicalDir S k φ)) =
        S.l2NormSq (T (partialDirWeak S φ k - classicalDir S k φ)) := by
      apply l2NormSq_congr_ae
      exact (hTsub _ _ (partialDirWeak_memL2 S φ k) (hdk_l2 k)).symm
    have h2 : S.l2NormSq (T (partialDirWeak S φ k - classicalDir S k φ)) ≤
        Cδ * S.l2NormSq (partialDirWeak S φ k - classicalDir S k φ) :=
      (hTbd _ (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
        (partialDirWeak_memL2 S φ k) (hdk_l2 k))).2
    rw [hdiff0, mul_zero] at h2
    exact le_antisymm (h1.le.trans h2) (S.l2NormSq_nonneg _)
  have hT_eq_ae : T (partialDirWeak S φ k) =ᵐ[S.dVg.restrict S.Ω] T (classicalDir S k φ) := by
    let x : L2G S p q := L2G.ofForm (T (partialDirWeak S φ k)) (hTbd _ (partialDirWeak_memL2 S φ k)).1
    let y : L2G S p q := L2G.ofForm (T (classicalDir S k φ)) (hTbd _ (hdk_l2 k)).1
    have hxy : ‖x - y‖ ^ 2 = 0 := by
      rw [L2G.norm_sq_eq, ← hTdiff0]
      apply l2NormSq_congr_ae
      filter_upwards [L2G.rep_sub x y, L2G.rep_ofForm (hTbd _ (partialDirWeak_memL2 S φ k)).1,
        L2G.rep_ofForm (hTbd _ (hdk_l2 k)).1] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      rfl
    have hxy_eq : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxy))
    filter_upwards [L2G.rep_ofForm (hTbd _ (partialDirWeak_memL2 S φ k)).1,
      L2G.rep_ofForm (hTbd _ (hdk_l2 k)).1] with z h1 h2
    dsimp only [T]
    rw [← h1, ← h2]
    exact congrFun (congrArg L2G.rep hxy_eq) z
  have hLHS_eq : S.l2NormSq (partialDirWeak S (T φ) k - T (partialDirWeak S φ k)) =
      S.l2NormSq (classicalDir S k (T φ) - T (classicalDir S k φ)) := by
    apply l2NormSq_congr_ae
    filter_upwards [hD_Tφ, hT_eq_ae] with z h1 h2
    simp only [Pi.sub_apply, h1, h2]
  -- Replace `partialDirWeak` with `classicalDir` inside `tanRegGradEnergy`.
  have hGrad_eq : tanRegGradEnergy S sys r_prev δ m χ₁ φ =
      ∑ j : Fin (2 * n), tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ) := by
    obtain ⟨Cl, -, -, hlip⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q) S sys hU hU_sub
      hχ₁_cd hχ₁_cs hχ₁_sub r_prev m (by linarith) hδ
    unfold tanRegGradEnergy
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : S.l2Norm (partialDirWeak S φ j - classicalDir S j φ) = 0 := by
      have hsq : S.l2NormSq (partialDirWeak S φ j - classicalDir S j φ) = 0 := by
        rw [← S.l2NormSq_zero (p := p) (q := q)]
        apply l2NormSq_congr_ae
        filter_upwards [hD_φ j] with z hz
        simp [Pi.sub_apply, hz]
      simp [C83.W9.Setting.l2Norm, hsq]
    have habs := hlip _ _ (partialDirWeak_memL2 S φ j) (hdk_l2 j)
    rw [hj0, mul_zero] at habs
    have hsqrt : Real.sqrt (tanRegEnergy S sys r_prev δ m χ₁ (partialDirWeak S φ j)) =
        Real.sqrt (tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ)) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp habs)
    have hsq := congrArg (· ^ 2) hsqrt
    rwa [Real.sq_sqrt (tanRegEnergy_nonneg _ _ _ _ _ _ _),
      Real.sq_sqrt (tanRegEnergy_nonneg _ _ _ _ _ _ _)] at hsq
  -- Apply Step 1 (pullback) and Step 4 (chart commutator bound).
  have hW_l2 : C83.W9.MemL2Form S (classicalDir S k (T φ) - T (classicalDir S k φ)) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hdt_l2 (hTbd _ (hdk_l2 k)).1
  have hW_van : ∀ z ∈ S.Ω, z ∉ tsupport χ →
      (classicalDir S k (T φ) - T (classicalDir S k φ)) z = 0 := fun z hzΩ hzχ => by
    simp only [Pi.sub_apply]
    dsimp only [T]
    rw [classicalDir_eq_zero_of_notMem_tsupport S k (isClosed_tsupport χ)
          (fun w hw => locFormTanBessel_eq_zero_of_notMem_tsupport S sys r δ m φ hw) hzΩ hzχ,
        locFormTanBessel_eq_zero_of_notMem_tsupport S sys r δ m (classicalDir S k φ) hzχ,
        sub_self]
  have hE_le : tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ ≤ commLowerEnergy S sys ε r_prev δ m χ₁ φ := by
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.weakDbar φ)
    have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.dbarStar φ)
    have := Q1Diag_nonneg S φ
    linarith
  have hRHS_nn : 0 ≤ tanRegGradEnergy S sys r_prev δ m χ₁ φ +
      commLowerEnergy S sys ε r_prev δ m χ₁ φ + gradL2NormSq S φ := by
    have := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ φ
    have := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ φ
    have := gradL2NormSq_nonneg S φ
    linarith
  rw [hLHS_eq]
  calc S.l2NormSq (classicalDir S k (T φ) - T (classicalDir S k φ))
      ≤ M * ∑ a : FormIdx n p q, normSqH (C83.W9.tildeCoeff sys
          (classicalDir S k (T φ) - T (classicalDir S k φ)) a.1 a.2) := hpull _ hW_l2 hW_van
    _ ≤ M * (C₀ * ((∑ j : Fin (2 * n),
            tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j φ)) +
          tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ)) :=
        mul_le_mul_of_nonneg_left (hchart hδ φ hφ k) hM0
    _ = (M * C₀) * (tanRegGradEnergy S sys r_prev δ m χ₁ φ +
          tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ) := by rw [← hGrad_eq, mul_assoc]
    _ ≤ (M * C₀ + 1) * (tanRegGradEnergy S sys r_prev δ m χ₁ φ +
          commLowerEnergy S sys ε r_prev δ m χ₁ φ + gradL2NormSq S φ) := by
        have hsum_le : tanRegGradEnergy S sys r_prev δ m χ₁ φ +
            tanRegEnergy S sys (r_prev + ε) δ m χ₁ φ ≤
            tanRegGradEnergy S sys r_prev δ m χ₁ φ +
              commLowerEnergy S sys ε r_prev δ m χ₁ φ + gradL2NormSq S φ := by
          linarith [gradL2NormSq_nonneg S φ]
        have hMC0 : 0 ≤ M * C₀ := mul_nonneg hM0 hC₀0
        nlinarith

end GradCommutatorSmooth

section GradCommutatorClosure

/-- `L²` convergences along an approximating sequence of `u ∈ InSmoothH1Closure`. -/
private lemma approx_l2_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {u : PQForm n p q}
    (hu : InSmoothH1Closure S p q u) {φ : ℕ → PQForm n p q}
    (hφ : ∀ j, φ j ∈ SmoothDomQ S p q)
    (hlim : Tendsto (fun j => S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => S.l2NormSq (φ j - u)) atTop (𝓝 0) ∧
    Tendsto (fun j => S.l2NormSq (S.weakDbar (φ j) - S.weakDbar u)) atTop (𝓝 0) ∧
    Tendsto (fun j => S.l2NormSq (S.dbarStar (φ j) - S.dbarStar u)) atTop (𝓝 0) ∧
    ∀ k : Fin (2 * n),
      Tendsto (fun j => S.l2NormSq (partialDirWeak S (φ j) k - partialDirWeak S u k))
        atTop (𝓝 0) := by
  have hφQ : ∀ j, φ j ∈ C83.W9.DomQ S p q := fun j => smoothDomQ_subset_domQ hp hqn (hφ j)
  have huQ : u ∈ C83.W9.DomQ S p q := hu.1
  have hB : ∀ j, S.Q1Diag (φ j - u) ≤ S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u) :=
    fun j => le_add_of_nonneg_right (gradL2NormSq_nonneg S _)
  have hQ : ∀ j, S.QDiag (φ j - u) ≤ S.Q1Diag (φ j - u) := fun j => by
    unfold C83.W9.Setting.Q1Diag
    linarith [S.l2NormSq_nonneg (φ j - u)]
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim
    exact (l2NormSq_le_Q1Diag S _).trans (hB j)
  · refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hφQ j).1 huQ.1)]
    refine le_trans ?_ ((hQ j).trans (hB j))
    unfold C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar (φ j - u))]
  · refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hφQ j).2 huQ.2)]
    refine le_trans ?_ ((hQ j).trans (hB j))
    unfold C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar (φ j - u))]
  · refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim
    have h1 : ∃ g, IsWeakCoordDeriv S k (φ j) g :=
      ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k (hφ j).1⟩
    rw [← l2NormSq_congr_ae (partialDirWeak_sub_ae k h1 (hu.2.1 k))]
    have hg : S.l2NormSq (partialDirWeak S (φ j - u) k) ≤ gradL2NormSq S (φ j - u) :=
      Finset.single_le_sum (f := fun k => S.l2NormSq (partialDirWeak S (φ j - u) k))
        (fun k _ => S.l2NormSq_nonneg _) (Finset.mem_univ k)
    linarith [Q1Diag_nonneg S (φ j - u)]

/-- (Closure, RHS) The right-hand side is continuous along the approximating sequence. -/
private lemma rhs_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ U)
    {ε r_prev : ℝ} (m : ℕ) (hm1 : r_prev ≤ (2 * m : ℝ)) (hm2 : r_prev + ε ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {u : PQForm n p q}
    (hu : InSmoothH1Closure S p q u) {φ : ℕ → PQForm n p q}
    (hφ : ∀ j, φ j ∈ SmoothDomQ S p q)
    (hlim : Tendsto (fun j => S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => tanRegGradEnergy S sys r_prev δ m χ₁ (φ j) +
        commLowerEnergy S sys ε r_prev δ m χ₁ (φ j) + gradL2NormSq S (φ j)) atTop
      (𝓝 (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
        gradL2NormSq S u)) := by
  obtain ⟨h0, hdb, hds, hgr⟩ := approx_l2_tendsto hp hq1 hqn hu hφ hlim
  have hφL : ∀ j, C83.W9.MemL2Form S (φ j) ∧ C83.W9.MemL2Form S (S.weakDbar (φ j)) ∧
      C83.W9.MemL2Form S (S.dbarStar (φ j)) := fun j =>
    memL2Form_weakDbar_of_domQ (smoothDomQ_subset_domQ hp hqn (hφ j))
  have huL := memL2Form_weakDbar_of_domQ hu.1
  have hE : ∀ {q' : ℕ} (t : ℝ), t ≤ (2 * m : ℝ) → ∀ {f : ℕ → PQForm n p q'} {g : PQForm n p q'},
      (∀ j, C83.W9.MemL2Form S (f j)) → C83.W9.MemL2Form S g →
      Tendsto (fun j => S.l2NormSq (f j - g)) atTop (𝓝 0) →
      Tendsto (fun j => tanRegEnergy S sys t δ m χ₁ (f j)) atTop
        (𝓝 (tanRegEnergy S sys t δ m χ₁ g)) := fun {q'} t ht {f} {g} hf hg h =>
    tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub t m ht hδ hf hg h
  have hgrad : Tendsto (fun j => tanRegGradEnergy S sys r_prev δ m χ₁ (φ j)) atTop
      (𝓝 (tanRegGradEnergy S sys r_prev δ m χ₁ u)) := by
    unfold tanRegGradEnergy
    exact tendsto_finsetSum _ fun k _ =>
      hE r_prev hm1 (fun j => partialDirWeak_memL2 S _ k) (partialDirWeak_memL2 S _ k) (hgr k)
  have hlow : Tendsto (fun j => commLowerEnergy S sys ε r_prev δ m χ₁ (φ j)) atTop
      (𝓝 (commLowerEnergy S sys ε r_prev δ m χ₁ u)) := by
    have t1 : Tendsto (fun j => tanRegEnergy S sys (r_prev + ε) δ m χ₁ (φ j)) atTop
        (𝓝 (tanRegEnergy S sys (r_prev + ε) δ m χ₁ u)) :=
      hE (r_prev + ε) hm2 (f := φ) (g := u) (fun j => (hφL j).1) huL.1 h0
    have t2 : Tendsto (fun j => tanRegEnergy S sys r_prev δ m χ₁ (S.weakDbar (φ j))) atTop
        (𝓝 (tanRegEnergy S sys r_prev δ m χ₁ (S.weakDbar u))) :=
      hE r_prev hm1 (f := fun j => S.weakDbar (φ j)) (g := S.weakDbar u)
        (fun j => (hφL j).2.1) huL.2.1 hdb
    have t3 : Tendsto (fun j => tanRegEnergy S sys r_prev δ m χ₁ (S.dbarStar (φ j))) atTop
        (𝓝 (tanRegEnergy S sys r_prev δ m χ₁ (S.dbarStar u))) :=
      hE r_prev hm1 (f := fun j => S.dbarStar (φ j)) (g := S.dbarStar u)
        (fun j => (hφL j).2.2) huL.2.2 hds
    have t4 : Tendsto (fun j => S.l2NormSq (S.weakDbar (φ j))) atTop
        (𝓝 (S.l2NormSq (S.weakDbar u))) :=
      l2NormSq_tendsto_of_tendsto (f := fun j => S.weakDbar (φ j)) (g := S.weakDbar u)
        (fun j => (hφL j).2.1) huL.2.1 hdb
    have t5 : Tendsto (fun j => S.l2NormSq (S.dbarStar (φ j))) atTop
        (𝓝 (S.l2NormSq (S.dbarStar u))) :=
      l2NormSq_tendsto_of_tendsto (f := fun j => S.dbarStar (φ j)) (g := S.dbarStar u)
        (fun j => (hφL j).2.2) huL.2.2 hds
    have t6 : Tendsto (fun j => S.l2NormSq (φ j)) atTop (𝓝 (S.l2NormSq u)) :=
      l2NormSq_tendsto_of_tendsto (f := φ) (g := u) (fun j => (hφL j).1) huL.1 h0
    have := ((t1.add t2).add t3).add ((t4.add t5).add t6)
    exact this
  have hg2 : Tendsto (fun j => gradL2NormSq S (φ j)) atTop (𝓝 (gradL2NormSq S u)) := by
    unfold gradL2NormSq
    exact tendsto_finsetSum _ fun k _ =>
      l2NormSq_tendsto_of_tendsto (fun j => partialDirWeak_memL2 S _ k)
        (partialDirWeak_memL2 S _ k) (hgr k)
  exact (hgrad.add hlow).add hg2

/-- (Closure, LHS) At fixed `δ > 0`, the commutator is `L²`-continuous along the approximating
sequence: `∂_k(T φ_j) - T(∂_k φ_j) → ∂_k(T u) - T(∂_k u)` in `L²`. Uses the smooth bound on
`φ_i - φ_j` (Cauchy property of `∂_k(T φ_j)`), the fixed-`δ` `L²` package, completeness of `L²`
and `isWeakCoordDeriv_tendsto`. -/
private lemma lhs_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    {ε r_prev r : ℝ} (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    (hm1 : r_prev ≤ (2 * m : ℝ)) (hm2 : r_prev + ε ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {C : ℝ}
    (hsmooth : ∀ φ : PQForm n p q, φ ∈ SmoothDomQ S p q → ∀ k : Fin (2 * n),
      S.l2NormSq (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ φ) k -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (partialDirWeak S φ k)) ≤
        C * (tanRegGradEnergy S sys r_prev δ m χ₁ φ + commLowerEnergy S sys ε r_prev δ m χ₁ φ +
          gradL2NormSq S φ))
    {u : PQForm n p q} (hu : InSmoothH1Closure S p q u) {φ : ℕ → PQForm n p q}
    (hφ : ∀ j, φ j ∈ SmoothDomQ S p q)
    (hlim : Tendsto (fun j => S.Q1Diag (φ j - u) + gradL2NormSq S (φ j - u)) atTop (𝓝 0))
    (k : Fin (2 * n)) :
    Tendsto (fun j =>
        S.l2NormSq (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j)) k -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (partialDirWeak S (φ j) k)))
      atTop
      (𝓝 (S.l2NormSq (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (partialDirWeak S u k)))) := by
  classical
  obtain ⟨CT, hCT0, hTL2, hTlin⟩ := tanBessel_l2_package (p := p) (q := q) S sys hU hU_sub
    hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨h0, hdb, hds, hgr⟩ := approx_l2_tendsto hp hq1 hqn hu hφ hlim
  set T := TangentialBesselOp.locFormTanBessel S sys r δ m χ with hTdef
  have hφQ : ∀ j, φ j ∈ C83.W9.DomQ S p q := fun j => smoothDomQ_subset_domQ hp hqn (hφ j)
  have huL := memL2Form_weakDbar_of_domQ hu.1
  have hφL := fun j => memL2Form_weakDbar_of_domQ (hφQ j)
  have hTsm : ∀ w ∈ SmoothDomQ S p q, T w ∈ SmoothDomQ S p q := fun w hw =>
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hw
  have hDex : ∀ w ∈ SmoothDomQ S p q, ∃ g, IsWeakCoordDeriv S k w g := fun w hw =>
    ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k hw.1⟩
  -- `T` is `L²`-continuous at fixed `δ`
  have hTc : ∀ {f : ℕ → PQForm n p q} {g : PQForm n p q}, (∀ j, C83.W9.MemL2Form S (f j)) →
      C83.W9.MemL2Form S g → Tendsto (fun j => S.l2NormSq (f j - g)) atTop (𝓝 0) →
      Tendsto (fun j => S.l2NormSq (T (f j) - T g)) atTop (𝓝 0) := by
    intro f g hf hg h
    refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_)
      (by simpa using h.const_mul CT)
    rw [← l2NormSq_congr_ae (hTlin _ _ (hf j) hg)]
    exact (hTL2 _ (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hf j) hg)).2
  have hT0 := hTc (fun j => (hφL j).1) huL.1 h0
  have hT1 := hTc (fun j => partialDirWeak_memL2 S (φ j) k) (partialDirWeak_memL2 S u k) (hgr k)
  -- fixed-`δ` bound of the right-hand side by `Q₁ + ‖∇·‖²`
  obtain ⟨CE, hCE0, hEb⟩ : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ w ∈ SmoothDomQ S p q,
      tanRegGradEnergy S sys r_prev δ m χ₁ w + commLowerEnergy S sys ε r_prev δ m χ₁ w +
        gradL2NormSq S w ≤ CE * (S.Q1Diag w + gradL2NormSq S w) := by
    obtain ⟨C0, hC00, hb0, -⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q) S sys hU hU_sub
      hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hm1 hδ
    obtain ⟨C1, hC10, hb1, -⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q) S sys hU hU_sub
      hχ₁_cd hχ₁_cs hχ₁_sub (r_prev + ε) m hm2 hδ
    obtain ⟨C2, hC20, hb2, -⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q + 1) S sys hU
      hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hm1 hδ
    obtain ⟨C3, hC30, hb3, -⟩ := sqrt_tanRegEnergy_lipschitz (p := p) (q := q - 1) S sys hU
      hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev m hm1 hδ
    refine ⟨C0 + C1 + C2 + C3 + 2, by positivity, fun w hw => ?_⟩
    have hwL := memL2Form_weakDbar_of_domQ (smoothDomQ_subset_domQ hp hqn hw)
    have hg : tanRegGradEnergy S sys r_prev δ m χ₁ w ≤ C0 * gradL2NormSq S w := by
      unfold tanRegGradEnergy gradL2NormSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hb0 _ (partialDirWeak_memL2 S w k)
    have h1 := hb1 w hwL.1
    have h2 := hb2 _ hwL.2.1
    have h3 := hb3 _ hwL.2.2
    have hQ : S.Q1Diag w =
        S.l2NormSq (S.weakDbar w) + S.l2NormSq (S.dbarStar w) + S.l2NormSq w := rfl
    have hc : commLowerEnergy S sys ε r_prev δ m χ₁ w =
        tanRegEnergy S sys (r_prev + ε) δ m χ₁ w +
          tanRegEnergy S sys r_prev δ m χ₁ (S.weakDbar w) +
          tanRegEnergy S sys r_prev δ m χ₁ (S.dbarStar w) + S.Q1Diag w := rfl
    rw [hc]
    have n1 := S.l2NormSq_nonneg w
    have n2 := S.l2NormSq_nonneg (S.weakDbar w)
    have n3 := S.l2NormSq_nonneg (S.dbarStar w)
    have n4 := gradL2NormSq_nonneg S w
    rw [hQ]
    nlinarith [mul_nonneg hC00 n4, mul_nonneg hC10 n1, mul_nonneg hC20 n2, mul_nonneg hC30 n3,
      mul_nonneg hC00 n1, mul_nonneg hC00 n2, mul_nonneg hC00 n3, mul_nonneg hC10 n2,
      mul_nonneg hC10 n3, mul_nonneg hC10 n4, mul_nonneg hC20 n1, mul_nonneg hC20 n3,
      mul_nonneg hC20 n4, mul_nonneg hC30 n1, mul_nonneg hC30 n2, mul_nonneg hC30 n4]
  -- Cauchy property of `∂_k (T φ_j)`
  set D : ℕ → PQForm n p q := fun j => partialDirWeak S (T (φ j)) k with hDdef
  let b : ℕ → ℝ := fun j => S.l2NormSq (φ j - u) +
    S.l2NormSq (S.weakDbar (φ j) - S.weakDbar u) +
    S.l2NormSq (S.dbarStar (φ j) - S.dbarStar u) +
    ∑ l : Fin (2 * n), S.l2NormSq (partialDirWeak S (φ j) l - partialDirWeak S u l)
  have hb : Tendsto b atTop (𝓝 0) := by
    have := ((h0.add hdb).add hds).add (tendsto_finsetSum (Finset.univ : Finset (Fin (2 * n)))
      fun l _ => hgr l)
    simpa using this
  have hM : ∀ i j, S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j) ≤ 2 * (b i + b j) := by
    intro i j
    have e0 : φ i - φ j = (φ i - u) - (φ j - u) := by abel
    have hs0 := l2NormSq_sub_le' (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (hφL i).1 huL.1) (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (hφL j).1 huL.1)
    rw [← e0] at hs0
    have hs1 : S.l2NormSq (S.weakDbar (φ i - φ j)) ≤
        2 * S.l2NormSq (S.weakDbar (φ i) - S.weakDbar u) +
          2 * S.l2NormSq (S.weakDbar (φ j) - S.weakDbar u) := by
      rw [l2NormSq_congr_ae (weakDbar_sub_ae (hφQ i).1 (hφQ j).1)]
      have := l2NormSq_sub_le'
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφL i).2.1 huL.2.1)
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφL j).2.1 huL.2.1)
      rwa [sub_sub_sub_cancel_right] at this
    have hs2 : S.l2NormSq (S.dbarStar (φ i - φ j)) ≤
        2 * S.l2NormSq (S.dbarStar (φ i) - S.dbarStar u) +
          2 * S.l2NormSq (S.dbarStar (φ j) - S.dbarStar u) := by
      rw [l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hφQ i).2 (hφQ j).2)]
      have := l2NormSq_sub_le'
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφL i).2.2 huL.2.2)
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hφL j).2.2 huL.2.2)
      rwa [sub_sub_sub_cancel_right] at this
    have hs3 : gradL2NormSq S (φ i - φ j) ≤
        2 * ∑ l : Fin (2 * n), S.l2NormSq (partialDirWeak S (φ i) l - partialDirWeak S u l) +
        2 * ∑ l : Fin (2 * n), S.l2NormSq (partialDirWeak S (φ j) l - partialDirWeak S u l) := by
      unfold gradL2NormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [l2NormSq_congr_ae (partialDirWeak_sub_ae l ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9
        S l (hφ i).1⟩ ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S l (hφ j).1⟩)]
      have := l2NormSq_sub_le'
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
          (partialDirWeak_memL2 S (φ i) l) (partialDirWeak_memL2 S u l))
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
          (partialDirWeak_memL2 S (φ j) l) (partialDirWeak_memL2 S u l))
      rwa [sub_sub_sub_cancel_right] at this
    have hQ : S.Q1Diag (φ i - φ j) = S.l2NormSq (S.weakDbar (φ i - φ j)) +
        S.l2NormSq (S.dbarStar (φ i - φ j)) + S.l2NormSq (φ i - φ j) := rfl
    simp only [b]
    linarith
  have hcauchy : ∀ ε' > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, S.l2NormSq (D i - D j) < ε' := by
    refine cauchy_of_le_add (c := 2 * (2 * |C| * CE + 2 * CT) + 1) (by positivity)
      (fun i j => ?_) hb
    have hw : φ i - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ i) (hφ j)
    -- `D i - D j = ∂_k (T (φ i - φ j))` a.e.
    have hDD : D i - D j =ᵐ[S.dVg.restrict S.Ω] partialDirWeak S (T (φ i - φ j)) k := by
      have e1 := partialDirWeak_sub_ae k (hDex _ (hTsm _ (hφ i))) (hDex _ (hTsm _ (hφ j)))
      have e2 := partialDirWeak_congr_ae k (hTlin _ _ (hφL i).1 (hφL j).1)
        (hDex _ (hTsm _ hw))
      exact e1.symm.trans e2.symm
    rw [l2NormSq_congr_ae hDD]
    have hsplit : partialDirWeak S (T (φ i - φ j)) k =
        (partialDirWeak S (T (φ i - φ j)) k - T (partialDirWeak S (φ i - φ j) k)) +
          T (partialDirWeak S (φ i - φ j) k) := by abel
    have hTd := hTL2 _ (partialDirWeak_memL2 S (φ i - φ j) k)
    have hAL : C83.W9.MemL2Form S
        (partialDirWeak S (T (φ i - φ j)) k - T (partialDirWeak S (φ i - φ j) k)) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
        (partialDirWeak_memL2 S _ k) hTd.1
    have hadd := l2NormSq_add_le hAL hTd.1
    rw [← hsplit] at hadd
    have hA := hsmooth _ hw k
    have hE := hEb _ hw
    have hgk : S.l2NormSq (partialDirWeak S (φ i - φ j) k) ≤ gradL2NormSq S (φ i - φ j) :=
      Finset.single_le_sum (f := fun k => S.l2NormSq (partialDirWeak S (φ i - φ j) k))
        (fun k _ => S.l2NormSq_nonneg _) (Finset.mem_univ k)
    have hMij := hM i j
    have hQ0 := Q1Diag_nonneg S (φ i - φ j)
    have hG0 := gradL2NormSq_nonneg S (φ i - φ j)
    have hR0 : 0 ≤ tanRegGradEnergy S sys r_prev δ m χ₁ (φ i - φ j) +
        commLowerEnergy S sys ε r_prev δ m χ₁ (φ i - φ j) + gradL2NormSq S (φ i - φ j) := by
      linarith [tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ (φ i - φ j),
        commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ (φ i - φ j)]
    have hCabs : C * (tanRegGradEnergy S sys r_prev δ m χ₁ (φ i - φ j) +
        commLowerEnergy S sys ε r_prev δ m χ₁ (φ i - φ j) + gradL2NormSq S (φ i - φ j)) ≤
        |C| * (CE * (S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hR0).trans
        (mul_le_mul_of_nonneg_left hE (abs_nonneg C))
    have hbij : 0 ≤ b i + b j := by
      have := le_trans (add_nonneg hQ0 hG0) hMij
      linarith
    have hCE' : |C| * (CE * (S.Q1Diag (φ i - φ j) + gradL2NormSq S (φ i - φ j))) ≤
        |C| * CE * (2 * (b i + b j)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hMij (mul_nonneg (abs_nonneg C) hCE0)
    have hT' : CT * S.l2NormSq (partialDirWeak S (φ i - φ j) k) ≤ CT * (2 * (b i + b j)) :=
      mul_le_mul_of_nonneg_left (hgk.trans (by linarith)) hCT0
    nlinarith [hTd.2, abs_nonneg C]
  obtain ⟨G, hG, hDG⟩ := l2_cauchy_limit (fun j => partialDirWeak_memL2 S (T (φ j)) k) hcauchy
  have hTuL : C83.W9.MemL2Form S (T u) := (hTL2 u huL.1).1
  have hwd : IsWeakCoordDeriv S k (T u) G :=
    isWeakCoordDeriv_tendsto k
      (fun j => hasWeakCoordDeriv_exists k (hDex _ (hTsm _ (hφ j)))) hTuL hG
      (by simpa [C83.W9.Setting.l2Norm] using hT0.sqrt)
      (by simpa [C83.W9.Setting.l2Norm] using hDG.sqrt)
  have hDu : partialDirWeak S (T u) k =ᵐ[S.dVg.restrict S.Ω] G :=
    partialDirWeak_eq_ae_of_isWeakCoordDeriv k hwd
  have hAφL : ∀ j, C83.W9.MemL2Form S (D j - T (partialDirWeak S (φ j) k)) := fun j =>
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (partialDirWeak_memL2 S _ k)
      (hTL2 _ (partialDirWeak_memL2 S _ k)).1
  have hAuL : C83.W9.MemL2Form S (partialDirWeak S (T u) k - T (partialDirWeak S u k)) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (partialDirWeak_memL2 S _ k)
      (hTL2 _ (partialDirWeak_memL2 S _ k)).1
  refine l2NormSq_tendsto_of_tendsto hAφL hAuL ?_
  refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_)
    (by simpa using (hDG.const_mul 2).add (hT1.const_mul 2))
  have e : (D j - T (partialDirWeak S (φ j) k)) -
      (partialDirWeak S (T u) k - T (partialDirWeak S u k)) =
      (D j - partialDirWeak S (T u) k) -
        (T (partialDirWeak S (φ j) k) - T (partialDirWeak S u k)) := by abel
  rw [e]
  have h1 := l2NormSq_sub_le'
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (partialDirWeak_memL2 S (T (φ j)) k) (partialDirWeak_memL2 S (T u) k))
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (hTL2 _ (partialDirWeak_memL2 S (φ j) k)).1 (hTL2 _ (partialDirWeak_memL2 S u k)).1)
  have h2 : S.l2NormSq (D j - partialDirWeak S (T u) k) = S.l2NormSq (D j - G) := by
    apply l2NormSq_congr_ae
    filter_upwards [hDu] with z hz
    simp only [Pi.sub_apply, hz]
  rw [h2] at h1
  exact h1

end GradCommutatorClosure

/-- (K4) `[∂_{x_k}, T]` commutator, uniformly in `δ > 0`:
`‖∂_k(T u) - T(∂_k u)‖² ≤ C · (tanRegGradEnergy r_prev χ₁ u + commLowerEnergy u + ‖∇u‖²)`.
The commutator consists of cutoff and frame derivatives (tangential order `r ≤ r_prev + ε`) and
`[b, Λ^r_δ] ∂_{y_j}` of tangential order `r - 1 ≤ r_prev` on `∇u`. -/
theorem partialDirWeak_locFormTanBessel_commutator {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, InSmoothH1Closure S p q u →
      ∀ k : Fin (2 * n),
      S.l2NormSq (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (partialDirWeak S u k)) ≤
        C * (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
          gradL2NormSq S u) := by
  obtain ⟨C, hC, hsmooth⟩ := gradComm_smooth S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub
    hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C, hC, fun {δ} hδ u hu k => ?_⟩
  obtain ⟨φ, hφ, hlim⟩ := hu.2.2
  have hm1 : r_prev ≤ (2 * m : ℝ) := by linarith
  have hm2 : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hL := lhs_tendsto S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub
    m hm hm1 hm2 hδ (fun φ hφ k => hsmooth hδ φ hφ k) hu hφ hlim k
  have hR := rhs_tendsto S sys hp hq1 hqn hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub (ε := ε) m hm1 hm2 hδ
    hu hφ hlim
  exact le_of_tendsto_of_tendsto' hL (hR.const_mul C) fun j => hsmooth hδ (φ j) (hφ j) k

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
