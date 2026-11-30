import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.AnalyticGeometry.AnalyticGerms

/-!
# Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries

Convergent multivariable Taylor series on open polydiscs, Cauchy coefficient bounds, local ring
structure of `HoloGerm n` (`O_n`), and polydisc `ℓ¹` majorant algebra.

Supporting infrastructure for `pf-p10-weierstrass-series`, `WeierstrassPrep`, and `WeierstrassDiv`.

## Main declarations

* `monomCn`, `taylorCoeff`, `germTaylorCoeff`, `SeriesSummableAt`, `polydiscL1Norm`,
  `seriesEval`, `seriesMul`, `PolydiscL1`, `polydiscL1Coeff`.
* `isUnit_iff_eval0_ne_zero`, `instIsLocalRingHoloGerm`, `maximalIdeal_holoGerm_eq_maxIdeal`.
* `norm_taylorCoeff_le_of_openPolydisc`, `hasSum_taylor_of_openPolydisc`.
* `seriesSummableAt_mul`, `polydiscL1Norm_mul_le`, `polydiscL1Norm_scale_le_of_eval_zero`.
* `holoGerm_polydisc_series_repr` (target of `pf-p10-weierstrass-series`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries

/-! ### Core definitions -/

/-- Multivariable monomial `z^α = ∏ k, (z k)^(α k)` on `ℂⁿ`. -/
def monomCn {n : ℕ} (α : Fin n → ℕ) (z : Cn n) : ℂ :=
  ∏ k : Fin n, (z k) ^ (α k)

/-- Holomorphic multivariable Taylor coefficient `∂^α f(0) / α!` of `f : ℂⁿ → ℂ` at `0`. -/
noncomputable def taylorCoeff {n : ℕ} (f : Cn n → ℂ) (α : Fin n → ℕ) : ℂ :=
  wirt α 0 f 0 / (midxFact α : ℂ)

/-- Multi-index Taylor coefficient `∂^α g(0) / α!` of a holomorphic germ `g ∈ O_n`. -/
noncomputable def germTaylorCoeff {n : ℕ} (g : HoloGerm n) (α : Fin n → ℕ) : ℂ :=
  taylorCoeff g.repFn α

/-- Absolute `ℓ¹`-summability of a power series `c` on the polydisc of polyradius `ρ`. -/
def SeriesSummableAt {n : ℕ} (ρ : Fin n → ℝ) (c : (Fin n → ℕ) → ℂ) : Prop :=
  Summable (fun α : Fin n → ℕ => ‖c α‖ * ∏ k : Fin n, (ρ k) ^ (α k))

/-- Polydisc `ℓ¹` majorant norm `∑' α, ‖c α‖ * ∏ k, (ρ k)^(α k)`. -/
noncomputable def polydiscL1Norm {n : ℕ} (ρ : Fin n → ℝ) (c : (Fin n → ℕ) → ℂ) : ℝ :=
  ∑' α : Fin n → ℕ, ‖c α‖ * ∏ k : Fin n, (ρ k) ^ (α k)

/-- Evaluation of a formal power series `∑' α, c α * z^α` at `z ∈ ℂⁿ`. -/
noncomputable def seriesEval {n : ℕ} (c : (Fin n → ℕ) → ℂ) (z : Cn n) : ℂ :=
  ∑' α : Fin n → ℕ, c α * monomCn α z

/-- Cauchy product of multivariable power series coefficient families. -/
noncomputable def seriesMul {n : ℕ} (c₁ c₂ : (Fin n → ℕ) → ℂ) (α : Fin n → ℕ) : ℂ :=
  ∑ β ∈ Finset.Iic α, c₁ β * c₂ (α - β)

/-- Weighted `ℓ¹` Banach space of power series convergent on the polydisc of polyradius `ρ`,
represented via the weighted coefficients `x α = c α * ∏ k, (ρ k)^(α k)`. -/
noncomputable abbrev PolydiscL1 {n : ℕ} (_ρ : Fin n → ℝ) :=
  lp (fun _ : (Fin n → ℕ) => ℂ) 1

/-- Recover the unweighted power-series coefficient `c α` from a weighted `PolydiscL1 ρ` vector. -/
noncomputable def polydiscL1Coeff {n : ℕ} (ρ : Fin n → ℝ) (x : PolydiscL1 ρ)
    (α : Fin n → ℕ) : ℂ :=
  x α / ∏ k : Fin n, (ρ k : ℂ) ^ (α k)

/-! ### 1. Germ well-definedness, units, and local ring instance -/

theorem taylorCoeff_congr_eventuallyEq {n : ℕ} {f₁ f₂ : Cn n → ℂ}
    (h : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂) (α : Fin n → ℕ) :
    taylorCoeff f₁ α = taylorCoeff f₂ α := by
  unfold taylorCoeff
  have hev : wirt α 0 f₁ =ᶠ[𝓝 (0 : Cn n)] wirt α 0 f₂ := by
    rw [Standard.Calculus.wirt_eq_foldOp, Standard.Calculus.wirt_eq_foldOp]
    exact Standard.Calculus.foldOp_eventuallyEq_nhds
      (Standard.Calculus.wirtFirstOrderOps n) (Sum.elim α 0)
      (Standard.Calculus.enumSum n) h
  rw [hev.self_of_nhds]

@[simp] theorem germTaylorCoeff_ofHoloOn {n : ℕ} {U : Set (Cn n)} (f : Cn n → ℂ)
    (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U) (hf : DifferentiableOn ℂ f U) (α : Fin n → ℕ) :
    germTaylorCoeff (HoloGerm.ofHoloOn f hU h0 hf) α = taylorCoeff f α :=
  taylorCoeff_congr_eventuallyEq (HoloGerm.repFn_eventuallyEq_ofHoloOn f hU h0 hf) α

private theorem repFn_zero_eq_eval0 {n : ℕ} (g : HoloGerm n) : g.repFn 0 = g.eval0 :=
  congrArg Filter.Germ.value g.coe_repFn

@[simp] theorem germTaylorCoeff_zero_idx {n : ℕ} (g : HoloGerm n) :
    germTaylorCoeff g 0 = g.eval0 := by
  simp [germTaylorCoeff, taylorCoeff, wirt_zero, midxFact_zero, repFn_zero_eq_eval0]

theorem isUnit_iff_eval0_ne_zero {n : ℕ} (g : HoloGerm n) : IsUnit g ↔ g.eval0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ((HoloGerm.eval0AlgHom n).toRingHom.isUnit_map u.isUnit).ne_zero
  · intro hne
    have h0 : g.repFn 0 ≠ 0 := by rwa [repFn_zero_eq_eval0]
    have hc : ContinuousAt g.repFn 0 :=
      g.differentiableOn_repFn.continuousOn.continuousAt (g.isOpen_repDom.mem_nhds g.zero_mem_repDom)
    obtain ⟨V, hV_sub, hVo, h0V⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (g.isOpen_repDom.mem_nhds g.zero_mem_repDom) (hc.eventually_ne h0))
    let h : HoloGerm n :=
      HoloGerm.ofHoloOn (fun z => (g.repFn z)⁻¹) hVo h0V
        ((g.differentiableOn_repFn.mono fun z hz => (hV_sub hz).1).inv
          fun z hz => (hV_sub hz).2)
    have hgh : g * h = 1 := by
      apply Subtype.ext
      change g.1 * h.1 = (1 : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      rw [← g.coe_repFn]
      change (↑(fun z => g.repFn z * (g.repFn z)⁻¹) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
        ↑(fun _ : Cn n => (1 : ℂ))
      rw [Filter.Germ.coe_eq]
      exact Filter.eventually_of_mem (hVo.mem_nhds h0V) fun z hz => mul_inv_cancel₀ (hV_sub hz).2
    exact IsUnit.of_mul_eq_one h hgh

noncomputable instance instIsLocalRingHoloGerm (n : ℕ) : IsLocalRing (HoloGerm n) := by
  have : Nontrivial (HoloGerm n) := (HoloGerm.eval0AlgHom n).toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
  simp_rw [isUnit_iff_eval0_ne_zero] at hab ⊢
  have hadd : (a + b).eval0 = a.eval0 + b.eval0 := map_add (HoloGerm.eval0AlgHom n) a b
  rw [hadd] at hab
  by_cases ha : a.eval0 = 0
  · right
    intro hb
    exact hab (by simp [ha, hb])
  · exact Or.inl ha

theorem maximalIdeal_holoGerm_eq_maxIdeal (n : ℕ) :
    IsLocalRing.maximalIdeal (HoloGerm n) = maxIdeal n := by
  ext g
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_eval0_ne_zero, not_not,
    mem_maxIdeal_iff]

/-! ### 2. Multi-index geometric sum & Cauchy coefficient bound -/

private theorem hasSum_geomSeriesProd (n : ℕ) :
    ∀ (r : Fin n → ℝ), (∀ k, 0 ≤ r k) → (∀ k, r k < 1) →
      HasSum (fun α : Fin n → ℕ => ∏ k : Fin n, (r k) ^ (α k)) (∏ k : Fin n, (1 - r k)⁻¹) := by
  induction n with
  | zero =>
    intro r _ _
    have huniq : (fun α : Fin 0 → ℕ => ∏ k : Fin 0, (r k) ^ (α k)) = fun _ => 1 := by
      funext α; simp
    rw [huniq]
    have hs := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    have hsum1 : (∑ _b : Fin 0 → ℕ, (1 : ℝ)) = 1 := by simp
    have hprod1 : (∏ k : Fin 0, (1 - r k)⁻¹) = 1 := by simp
    rwa [hsum1, ← hprod1] at hs
  | succ m ih =>
    intro r hr0 hr1
    let r' : Fin m → ℝ := fun k => r k.castSucc
    let f : (Fin m → ℕ) → ℝ := fun α => ∏ k : Fin m, (r' k) ^ (α k)
    let g : ℕ → ℝ := fun j => (r (Fin.last m)) ^ j
    have hih : HasSum f (∏ k : Fin m, (1 - r' k)⁻¹) :=
      ih r' (fun k => hr0 k.castSucc) (fun k => hr1 k.castSucc)
    have hlast : HasSum g (1 - r (Fin.last m))⁻¹ :=
      hasSum_geometric_of_lt_one (hr0 _) (hr1 _)
    have hf0 : 0 ≤ f := fun α => Finset.prod_nonneg fun k _ => pow_nonneg (hr0 _) _
    have hg0 : 0 ≤ g := fun j => pow_nonneg (hr0 _) _
    have hsum : Summable (fun p : (Fin m → ℕ) × ℕ => f p.1 * g p.2) :=
      Summable.mul_of_nonneg hih.summable hlast.summable hf0 hg0
    have hprod := hih.mul hlast hsum
    let e : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun α => (Fin.init α, α (Fin.last m))
        left_inv := fun p => by
          dsimp only
          rw [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun α => Fin.snoc_init_self α }
    have hprod' := (e.symm.hasSum_iff).mpr hprod
    rw [← Fin.prod_univ_castSucc (fun k => (1 - r k)⁻¹)] at hprod'
    refine hprod'.congr_fun fun α => ?_
    rw [Fin.prod_univ_castSucc]
    simp [e, f, g, r', Fin.init]

theorem geomSeriesProd_summable {n : ℕ} {r : Fin n → ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k < 1) :
    Summable (fun α : Fin n → ℕ => ∏ k : Fin n, (r k) ^ (α k)) :=
  (hasSum_geomSeriesProd n r hr0 hr1).summable

theorem geomSeriesProd_tsum {n : ℕ} {r : Fin n → ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k < 1) :
    (∑' α : Fin n → ℕ, ∏ k : Fin n, (r k) ^ (α k)) = ∏ k : Fin n, (1 - r k)⁻¹ :=
  (hasSum_geomSeriesProd n r hr0 hr1).tsum_eq

theorem norm_taylorCoeff_le_of_openPolydisc {n : ℕ} {ρ : Fin n → ℝ} {A : ℝ}
    {f : Cn n → ℂ} (hρ : ∀ k, 0 < ρ k)
    (hf : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) ρ))
    (hA : ∀ z ∈ openPolydisc (0 : Cn n) ρ, ‖f z‖ ≤ A) (α : Fin n → ℕ) :
    ‖taylorCoeff f α‖ ≤ A / ∏ k : Fin n, (ρ k) ^ (α k) := by
  have hw := norm_wirt_le_of_openPolydisc hρ hf hA α
  have hfact_pos : (0 : ℝ) < midxFact α := Nat.cast_pos.mpr (midxFact_pos α)
  have hnorm : ‖taylorCoeff f α‖ = ‖wirt α 0 f 0‖ / (midxFact α : ℝ) := by
    rw [taylorCoeff, norm_div, Complex.norm_natCast]
  rw [hnorm, div_le_iff₀ hfact_pos]
  calc ‖wirt α 0 f 0‖
      ≤ (midxFact α : ℝ) * A / ∏ k : Fin n, (ρ k) ^ (α k) := hw
    _ = (A / ∏ k : Fin n, (ρ k) ^ (α k)) * (midxFact α : ℝ) := by ring

/-! ### 3. Convergence of Taylor series on `openPolydisc 0 ρ` -/

private theorem convex_openPolydisc {n : ℕ} (x : Cn n) (ρ : Fin n → ℝ) :
    Convex ℝ (openPolydisc x ρ) := by
  intro y hy z hz a b ha hb hab k
  have hdiff : (a • y + b • z) k - x k = a • (y k - x k) + b • (z k - x k) := by
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
    calc (a : ℂ) * y k + (b : ℂ) * z k - x k
        = (a : ℂ) * y k + (b : ℂ) * z k - ((a : ℂ) + b) * x k := by rw [h1, one_mul]
      _ = (a : ℂ) * (y k - x k) + (b : ℂ) * (z k - x k) := by ring
  rw [hdiff]
  calc ‖a • (y k - x k) + b • (z k - x k)‖
      ≤ ‖a • (y k - x k)‖ + ‖b • (z k - x k)‖ := norm_add_le _ _
    _ = a * ‖y k - x k‖ + b * ‖z k - x k‖ := by
        simp [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ρ k + b * ρ k := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hz k
        · have hlt1 : a * ‖y k - x k‖ < a * ρ k := mul_lt_mul_of_pos_left (hy k) ha_pos
          have hle2 : b * ‖z k - x k‖ ≤ b * ρ k := mul_le_mul_of_nonneg_left (hz k).le hb
          linarith
    _ = ρ k := by rw [← add_mul, hab, one_mul]

private theorem differentiable_monomCn {n : ℕ} (α : Fin n → ℕ) :
    Differentiable ℂ (monomCn α) := by
  intro z
  unfold monomCn
  exact (HasFDerivAt.finsetProd fun k _ =>
    ((EuclideanSpace.proj (𝕜 := ℂ) k : Cn n →L[ℂ] ℂ).differentiableAt.pow (α k)).hasFDerivAt).differentiableAt

private theorem seriesSummableAt_taylorCoeff_aux {n : ℕ} {R ρ : Fin n → ℝ} {A : ℝ}
    {f : Cn n → ℂ} (hR : ∀ k, 0 < R k) (hρ0 : ∀ k, 0 ≤ ρ k) (hρR : ∀ k, ρ k < R k)
    (hf : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) R))
    (hA : ∀ z ∈ openPolydisc (0 : Cn n) R, ‖f z‖ ≤ A) :
    SeriesSummableAt ρ (taylorCoeff f) := by
  have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0 (self_mem_openPolydisc 0 hR))
  have hr0 : ∀ k, 0 ≤ ρ k / R k := fun k => div_nonneg (hρ0 k) (hR k).le
  have hr1 : ∀ k, ρ k / R k < 1 := fun k => (div_lt_one (hR k)).mpr (hρR k)
  have hgeom : Summable (fun α : Fin n → ℕ => A * ∏ k : Fin n, (ρ k / R k) ^ (α k)) :=
    (geomSeriesProd_summable hr0 hr1).mul_left A
  refine Summable.of_nonneg_of_le (fun α => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun k _ => pow_nonneg (hρ0 k) _)) (fun α => ?_) hgeom
  have hρprod_nn : 0 ≤ ∏ k : Fin n, (ρ k) ^ (α k) :=
    Finset.prod_nonneg fun k _ => pow_nonneg (hρ0 k) (α k)
  calc ‖taylorCoeff f α‖ * ∏ k : Fin n, (ρ k) ^ (α k)
      ≤ (A / ∏ k : Fin n, (R k) ^ (α k)) * ∏ k : Fin n, (ρ k) ^ (α k) :=
        mul_le_mul_of_nonneg_right (norm_taylorCoeff_le_of_openPolydisc hR hf hA α) hρprod_nn
    _ = A * ((∏ k : Fin n, (ρ k) ^ (α k)) / ∏ k : Fin n, (R k) ^ (α k)) := by ring
    _ = A * ∏ k : Fin n, (ρ k / R k) ^ (α k) := by
        rw [← Finset.prod_div_distrib]
        simp_rw [div_pow]

private theorem norm_monomCn_le {n : ℕ} {ρ : Fin n → ℝ} {z : Cn n}
    (hz : ∀ k, ‖z k‖ ≤ ρ k) (α : Fin n → ℕ) :
    ‖monomCn α z‖ ≤ ∏ k : Fin n, (ρ k) ^ (α k) := by
  unfold monomCn
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz k) (α k)

private theorem summable_seriesEval_of_le {n : ℕ} {ρ : Fin n → ℝ}
    (_hρ : ∀ k, 0 ≤ ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c)
    {z : Cn n} (hz : ∀ k, ‖z k‖ ≤ ρ k) :
    Summable (fun α : Fin n → ℕ => c α * monomCn α z) := by
  refine Summable.of_norm_bounded hc fun α => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_monomCn_le hz α) (norm_nonneg _)

private theorem norm_seriesEval_le_aux {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c)
    {z : Cn n} (hz : ∀ k, ‖z k‖ ≤ ρ k) :
    ‖seriesEval c z‖ ≤ polydiscL1Norm ρ c := by
  have hsum := summable_seriesEval_of_le hρ hc hz
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine hsum.norm.tsum_le_tsum (fun α => ?_) hc
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_monomCn_le hz α) (norm_nonneg _)

private theorem differentiableOn_seriesEval_aux {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 < ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c) :
    DifferentiableOn ℂ (seriesEval c) (openPolydisc (0 : Cn n) ρ) := by
  intro z₀ hz₀
  cases n with
  | zero =>
    have hconst : seriesEval c = fun _ => seriesEval c z₀ :=
      funext fun z => congrArg (seriesEval c) (Subsingleton.elim z z₀)
    rw [hconst]
    exact differentiableWithinAt_const _
  | succ m =>
    let d : Fin (m + 1) → ℝ := fun k => ρ k - ‖z₀ k‖
    have hd_pos : ∀ k, 0 < d k := fun k => sub_pos.mpr (by simpa [openPolydisc] using hz₀ k)
    set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hd_pos k
    set R : ℝ := δ / 3
    have hR_pos : 0 < R := by positivity
    have h2R_lt : 2 * R < δ := by dsimp [R]; linarith
    have hball2_sub : Metric.ball z₀ (2 * R) ⊆ openPolydisc (0 : Cn (m + 1)) ρ := by
      intro z hz k
      have hk_le : ‖(z - z₀) k‖ ≤ ‖z - z₀‖ := PiLp.norm_apply_le (z - z₀) k
      have hdist : ‖z - z₀‖ < 2 * R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hδ_le : δ ≤ ρ k - ‖z₀ k‖ := Finset.inf'_le d (Finset.mem_univ k)
      have hz_tri : ‖z k‖ ≤ ‖z₀ k‖ + ‖z k - z₀ k‖ := by
        calc ‖z k‖ = ‖z₀ k + (z k - z₀ k)‖ := by ring_nf
          _ ≤ ‖z₀ k‖ + ‖z k - z₀ k‖ := norm_add_le _ _
      have hz_sub : ‖z k - z₀ k‖ = ‖(z - z₀) k‖ := rfl
      simp only [PiLp.zero_apply, sub_zero]
      linarith [hz_tri, hz_sub, hk_le, hdist, hδ_le, h2R_lt]
    let g : (Fin (m + 1) → ℕ) → Cn (m + 1) → ℂ := fun α z => c α * monomCn α z
    let u : (Fin (m + 1) → ℕ) → ℝ := fun α => ‖c α‖ * ∏ k : Fin (m + 1), (ρ k) ^ (α k)
    have hg_diff : ∀ α, Differentiable ℂ (g α) := fun α =>
      (differentiable_monomCn α).const_mul (c α)
    have hg_bound : ∀ α (z : Cn (m + 1)), z ∈ Metric.ball z₀ (2 * R) → ‖g α z‖ ≤ u α := by
      intro α z hz
      have hz_poly : ∀ k, ‖z k‖ ≤ ρ k := fun k => by
        simpa [openPolydisc] using (hball2_sub hz k).le
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_monomCn_le hz_poly α) (norm_nonneg _)
    have hfderiv_bound : ∀ α (z : Cn (m + 1)), z ∈ Metric.ball z₀ R →
        ‖fderiv ℂ (g α) z‖ ≤ u α / R := by
      intro α z hz
      have hz2 : z ∈ Metric.ball z₀ (2 * R) := Metric.ball_subset_ball (by linarith) hz
      have h1 := norm_fderiv_le_of_ball ((hg_diff α).differentiableOn) (hg_bound α) hz2
      have hdist : R ≤ 2 * R - dist z z₀ := by
        have hlt : dist z z₀ < R := Metric.mem_ball.mp hz
        linarith
      have hu_nn : 0 ≤ u α :=
        mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k).le _)
      exact h1.trans (div_le_div_of_nonneg_left hu_nn hR_pos hdist)
    have htend_deriv := tendstoUniformlyOn_tsum (hc.div_const R) hfderiv_bound
    let F : Finset (Fin (m + 1) → ℕ) → Cn (m + 1) → ℂ := fun s z => ∑ α ∈ s, g α z
    let F' : Finset (Fin (m + 1) → ℕ) → Cn (m + 1) → (Cn (m + 1) →L[ℂ] ℂ) :=
      fun s z => fderiv ℂ (F s) z
    have hF'_eq : ∀ s z, F' s z = ∑ α ∈ s, fderiv ℂ (g α) z := fun s z =>
      fderiv_fun_sum fun α _ => (hg_diff α).differentiableAt
    have htend_F' : TendstoUniformlyOn F' (fun z => ∑' α, fderiv ℂ (g α) z)
        Filter.atTop (Metric.ball z₀ R) := by
      simpa only [F', hF'_eq] using htend_deriv
    have hF_has : ∀ s z, z ∈ Metric.ball z₀ R → HasFDerivAt (F s) (F' s z) z := by
      intro s z _
      exact (DifferentiableAt.fun_sum fun α _ => (hg_diff α).differentiableAt).hasFDerivAt
    have hF_lim : ∀ z ∈ Metric.ball z₀ R,
        Filter.Tendsto (fun s => F s z) Filter.atTop (𝓝 (seriesEval c z)) := by
      intro z hz
      have hz_poly : ∀ k, ‖z k‖ ≤ ρ k := fun k => by
        have hz2 : z ∈ Metric.ball z₀ (2 * R) := Metric.ball_subset_ball (by linarith) hz
        simpa [openPolydisc] using (hball2_sub hz2 k).le
      exact (summable_seriesEval_of_le (fun k => (hρ k).le) hc hz_poly).hasSum
    exact (hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball htend_F' hF_has hF_lim
      (Metric.mem_ball_self hR_pos)).differentiableAt.differentiableWithinAt

theorem hasSum_taylor_of_openPolydisc {n : ℕ} {ρ : Fin n → ℝ} {A : ℝ}
    {f : Cn n → ℂ} (hρ : ∀ k, 0 < ρ k)
    (hf : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) ρ))
    (hA : ∀ z ∈ openPolydisc (0 : Cn n) ρ, ‖f z‖ ≤ A)
    {z : Cn n} (hz : z ∈ openPolydisc (0 : Cn n) ρ) :
    HasSum (fun α : Fin n → ℕ => taylorCoeff f α * monomCn α z) (f z) := by
  let r : Fin n → ℝ := fun k => (‖z k‖ + ρ k) / 2
  have hr0 : ∀ k, 0 < r k := fun k => by
    have hk := hρ k
    have hn : 0 ≤ ‖z k‖ := norm_nonneg _
    dsimp [r]; linarith
  have hrρ : ∀ k, r k < ρ k := fun k => by
    have hk : ‖z k‖ < ρ k := by simpa [openPolydisc] using hz k
    dsimp [r]; linarith
  have hzr : z ∈ openPolydisc (0 : Cn n) r := fun k => by
    have hk : ‖z k‖ < ρ k := by simpa [openPolydisc] using hz k
    simpa [r] using (by linarith : ‖z k‖ < (‖z k‖ + ρ k) / 2)
  have hsub_rρ : openPolydisc (0 : Cn n) r ⊆ openPolydisc (0 : Cn n) ρ := fun w hw k =>
    (hw k).trans (hrρ k)
  have hc : SeriesSummableAt r (taylorCoeff f) :=
    seriesSummableAt_taylorCoeff_aux hρ (fun k => (hr0 k).le) hrρ hf hA
  have hse_diff : DifferentiableOn ℂ (seriesEval (taylorCoeff f)) (openPolydisc (0 : Cn n) r) :=
    differentiableOn_seriesEval_aux hr0 hc
  obtain ⟨R₀, hR₀_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_openPolydisc (0 : Cn n) r) 0 (self_mem_openPolydisc 0 hr0)
  let g : Cn n → Cn 1 := fun y => Cn.mk fun _ => f y
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn n) R₀) := fun y hy =>
    (differentiableAt_complex_cn_iff.mpr fun _ =>
      (hf.mono (hball_sub.trans hsub_rρ)).differentiableAt (Metric.isOpen_ball.mem_nhds hy)).differentiableWithinAt
  have heq_ball : ∀ x ∈ Metric.ball (0 : Cn n) R₀, seriesEval (taylorCoeff f) x = f x := by
    intro x hx
    have hsum_hom := hasSum_holoHomogMap_of_ball hg_diff hx
    have hsum_proj := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).hasSum hsum_hom
    have hproj_val : (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) : Cn 1 →L[ℂ] ℂ) (g x) = f x := rfl
    rw [hproj_val] at hsum_proj
    have hsum_poly : HasSum (fun ℓ : ℕ => Poly.toFn (holoHomogPoly ℓ f 0) x) (f x) := by
      refine hsum_proj.congr_fun fun ℓ => ?_
      change Poly.toFn (holoHomogPoly ℓ f 0) x = (holoHomogMap ℓ g 0 (x - 0)) 0
      simp [holoHomogMap, g]
    have hx_r : ∀ k, ‖x k‖ ≤ r k := fun k => by
      simpa [openPolydisc] using (hball_sub hx k).le
    have hsum_x : Summable (fun α : Fin n → ℕ => taylorCoeff f α * monomCn α x) :=
      summable_seriesEval_of_le (fun k => (hr0 k).le) hc hx_r
    let e : (Σ ℓ : ℕ, ↥(Standard.Calculus.midxEq (Fin n) ℓ)) ≃ (Fin n → ℕ) :=
      { toFun := fun p => p.2.1
        invFun := fun α => ⟨midxAbs α, ⟨α, Standard.Calculus.mem_midxEq.mpr rfl⟩⟩
        left_inv := fun ⟨ℓ, ⟨α, hα⟩⟩ => by
          have h := Standard.Calculus.mem_midxEq.mp hα
          subst h
          rfl
        right_inv := fun _ => rfl }
    have hsum_sig : Summable ((fun α : Fin n → ℕ => taylorCoeff f α * monomCn α x) ∘ e) :=
      (e.summable_iff).mpr hsum_x
    have hfib : ∀ ℓ : ℕ,
        (∑' α : ↥(Standard.Calculus.midxEq (Fin n) ℓ), taylorCoeff f α.1 * monomCn α.1 x) =
          Poly.toFn (holoHomogPoly ℓ f 0) x := by
      intro ℓ
      rw [tsum_fintype,
        Finset.sum_coe_sort (Standard.Calculus.midxEq (Fin n) ℓ)
          (fun α => taylorCoeff f α * monomCn α x),
        toFn_holoHomogPoly]
      rfl
    have htsum_eq : seriesEval (taylorCoeff f) x =
        ∑' ℓ : ℕ, Poly.toFn (holoHomogPoly ℓ f 0) x := by
      unfold seriesEval
      rw [← e.tsum_eq (fun α => taylorCoeff f α * monomCn α x)]
      change (∑' p : Σ ℓ : ℕ, ↥(Standard.Calculus.midxEq (Fin n) ℓ),
        ((fun α => taylorCoeff f α * monomCn α x) ∘ e) p) = _
      rw [hsum_sig.tsum_sigma' fun ℓ => (hasSum_fintype _).summable]
      exact tsum_congr hfib
    rw [htsum_eq, hsum_poly.tsum_eq]
  have hev : (fun x => seriesEval (taylorCoeff f) x - f x) =ᶠ[𝓝 (0 : Cn n)] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR₀_pos) fun x hx => ?_
    simp [heq_ball x hx]
  have hzero := holo_eqOn_zero_of_convex (isOpen_openPolydisc 0 r) (convex_openPolydisc 0 r)
    (hse_diff.sub (hf.mono hsub_rρ)) (self_mem_openPolydisc 0 hr0) hev
  have hfz : seriesEval (taylorCoeff f) z = f z := sub_eq_zero.mp (hzero hzr)
  have hsum_z : Summable (fun α : Fin n → ℕ => taylorCoeff f α * monomCn α z) :=
    summable_seriesEval_of_le (fun k => (hr0 k).le) hc fun k => by
      simpa [openPolydisc] using (hzr k).le
  rw [← hfz]
  exact hsum_z.hasSum

/-! ### 4. Polydisc `ℓ¹` majorant algebra & algebraic closure -/

private def sigmaIicEquiv (n : ℕ) :
    (Σ α : Fin n → ℕ, ↥(Finset.Iic α)) ≃ (Fin n → ℕ) × (Fin n → ℕ) where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Finset.mem_Iic.mpr le_self_add⟩⟩
  left_inv p := by
    rcases p with ⟨α, ⟨β, hβ⟩⟩
    have hadd : β + (α - β) = α := funext fun k => Nat.add_sub_of_le (Finset.mem_Iic.mp hβ k)
    refine Sigma.ext hadd (Subtype.heq_iff_coe_eq (fun x => ?_) |>.mpr rfl)
    dsimp only
    rw [hadd]
  right_inv p := by
    ext k <;> simp [Pi.add_apply, Pi.sub_apply]

private theorem summable_and_tsum_cauchyProd {n : ℕ} {R : Type*}
    [NormedCommRing R] [CompleteSpace R] {f g : (Fin n → ℕ) → R}
    (hf : Summable fun α => ‖f α‖) (hg : Summable fun α => ‖g α‖) :
    Summable (fun α => ∑ β ∈ Finset.Iic α, f β * g (α - β)) ∧
      (∑' α, ∑ β ∈ Finset.Iic α, f β * g (α - β)) = (∑' β, f β) * (∑' γ, g γ) := by
  let h : (Fin n → ℕ) × (Fin n → ℕ) → R := fun p => f p.1 * g p.2
  have hprod_norm : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => ‖h p‖) :=
    hf.mul_norm hg
  have hsig_norm : Summable (fun p : Σ α : Fin n → ℕ, ↥(Finset.Iic α) =>
      ‖f p.2.1 * g (p.1 - p.2.1)‖) := by
    change Summable ((fun p => ‖h p‖) ∘ sigmaIicEquiv n)
    exact (sigmaIicEquiv n).summable_iff.mpr hprod_norm
  have hsig : Summable (fun p : Σ α : Fin n → ℕ, ↥(Finset.Iic α) =>
      f p.2.1 * g (p.1 - p.2.1)) :=
    hsig_norm.of_norm
  have hsum : Summable (fun α => ∑ β ∈ Finset.Iic α, f β * g (α - β)) := by
    have hs := hsig.sigma' fun α => (hasSum_fintype _).summable
    refine hs.congr fun α => ?_
    dsimp only
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.Iic α) (fun β => f β * g (α - β))]
  refine ⟨hsum, ?_⟩
  have htsum_sig := hsig.tsum_sigma' fun α => (hasSum_fintype _).summable
  have htsum_eq : (∑' α, ∑ β ∈ Finset.Iic α, f β * g (α - β)) =
      ∑' p : Σ α : Fin n → ℕ, ↥(Finset.Iic α), h (sigmaIicEquiv n p) := by
    change _ = ∑' p : Σ α : Fin n → ℕ, ↥(Finset.Iic α), f p.2.1 * g (p.1 - p.2.1)
    rw [htsum_sig]
    refine tsum_congr fun α => ?_
    dsimp only
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.Iic α) (fun β => f β * g (α - β))]
  rw [htsum_eq, (sigmaIicEquiv n).tsum_eq h, tsum_mul_tsum_of_summable_norm hf hg]

private theorem seriesSummableAt_mul_aux {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {c₁ c₂ : (Fin n → ℕ) → ℂ}
    (h₁ : SeriesSummableAt ρ c₁) (h₂ : SeriesSummableAt ρ c₂) :
    SeriesSummableAt ρ (seriesMul c₁ c₂) ∧
      polydiscL1Norm ρ (seriesMul c₁ c₂) ≤ polydiscL1Norm ρ c₁ * polydiscL1Norm ρ c₂ := by
  let f : (Fin n → ℕ) → ℝ := fun β => ‖c₁ β‖ * ∏ k : Fin n, (ρ k) ^ (β k)
  let g : (Fin n → ℕ) → ℝ := fun γ => ‖c₂ γ‖ * ∏ k : Fin n, (ρ k) ^ (γ k)
  have hf_norm : Summable (fun β => ‖f β‖) := by
    refine h₁.congr fun β => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _))]
  have hg_norm : Summable (fun γ => ‖g γ‖) := by
    refine h₂.congr fun γ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _))]
  obtain ⟨hsum_maj, htsum_maj⟩ := summable_and_tsum_cauchyProd hf_norm hg_norm
  have hle : ∀ α : Fin n → ℕ,
      ‖seriesMul c₁ c₂ α‖ * ∏ k : Fin n, (ρ k) ^ (α k) ≤
        ∑ β ∈ Finset.Iic α, f β * g (α - β) := by
    intro α
    have hprod_nn : 0 ≤ ∏ k : Fin n, (ρ k) ^ (α k) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _
    calc ‖seriesMul c₁ c₂ α‖ * ∏ k : Fin n, (ρ k) ^ (α k)
        ≤ (∑ β ∈ Finset.Iic α, ‖c₁ β * c₂ (α - β)‖) * ∏ k : Fin n, (ρ k) ^ (α k) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hprod_nn
      _ = ∑ β ∈ Finset.Iic α, ‖c₁ β * c₂ (α - β)‖ * ∏ k : Fin n, (ρ k) ^ (α k) :=
          Finset.sum_mul _ _ _
      _ = ∑ β ∈ Finset.Iic α, f β * g (α - β) := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hle_β : β ≤ α := Finset.mem_Iic.mp hβ
          have hsplit : (∏ k : Fin n, (ρ k) ^ (α k)) =
              (∏ k : Fin n, (ρ k) ^ (β k)) * (∏ k : Fin n, (ρ k) ^ ((α - β) k)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [← pow_add, Pi.sub_apply, Nat.add_sub_of_le (hle_β k)]
          rw [norm_mul, hsplit]
          dsimp [f, g]
          ring
  have hsum : SeriesSummableAt ρ (seriesMul c₁ c₂) :=
    Summable.of_nonneg_of_le (fun α => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _)) hle hsum_maj
  refine ⟨hsum, ?_⟩
  exact (hsum.tsum_le_tsum hle hsum_maj).trans_eq htsum_maj

theorem seriesSummableAt_mul {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {c₁ c₂ : (Fin n → ℕ) → ℂ}
    (h₁ : SeriesSummableAt ρ c₁) (h₂ : SeriesSummableAt ρ c₂) :
    SeriesSummableAt ρ (seriesMul c₁ c₂) :=
  (seriesSummableAt_mul_aux hρ h₁ h₂).1

theorem polydiscL1Norm_mul_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {c₁ c₂ : (Fin n → ℕ) → ℂ}
    (h₁ : SeriesSummableAt ρ c₁) (h₂ : SeriesSummableAt ρ c₂) :
    polydiscL1Norm ρ (seriesMul c₁ c₂) ≤ polydiscL1Norm ρ c₁ * polydiscL1Norm ρ c₂ :=
  (seriesSummableAt_mul_aux hρ h₁ h₂).2

theorem differentiableOn_seriesEval_of_seriesSummableAt {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 < ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c) :
    DifferentiableOn ℂ (seriesEval c) (openPolydisc (0 : Cn n) ρ) :=
  differentiableOn_seriesEval_aux hρ hc

theorem norm_seriesEval_le_polydiscL1Norm {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c)
    {z : Cn n} (hz : ∀ k, ‖z k‖ ≤ ρ k) :
    ‖seriesEval c z‖ ≤ polydiscL1Norm ρ c :=
  norm_seriesEval_le_aux hρ hc hz

theorem taylorCoeff_seriesEval_of_seriesSummableAt {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 < ρ k) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c)
    (α : Fin n → ℕ) :
    taylorCoeff (seriesEval c) α = c α := by
  cases n with
  | zero =>
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    have hse : seriesEval c 0 = c 0 := by
      unfold seriesEval
      rw [tsum_fintype]
      refine (Finset.sum_eq_single (0 : Fin 0 → ℕ)
        (fun β _ hβ => absurd (Subsingleton.elim β 0) hβ)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      simp [monomCn]
    simp only [taylorCoeff, wirt_zero, midxFact_zero, Nat.cast_one, div_one, hse]
  | succ m =>
    set N : ℕ := midxAbs α
    let P : Catlin.Poly (Fin (m + 1)) :=
      ∑ β ∈ Standard.Calculus.midxLe (Fin (m + 1)) N,
        MvPolynomial.C (c β) * Catlin.Poly.zmono β 0
    have hP_deg : P.totalDegree ≤ N := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro β hβ
      rw [Standard.Calculus.mem_midxLe] at hβ
      unfold Catlin.Poly.zmono
      rw [MvPolynomial.C_mul_monomial, mul_one]
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      have hsum : ((Catlin.Poly.biIdx β 0).sum fun _ e => e) = midxAbs β := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
        simp [Catlin.Poly.biIdx_inl, Catlin.Poly.biIdx_inr, midxAbs]
      exact hsum.le.trans hβ
    have hP_toFn : ∀ z : Cn (m + 1),
        Catlin.Poly.toFn P z =
          ∑ β ∈ Standard.Calculus.midxLe (Fin (m + 1)) N, c β * monomCn β z := by
      intro z
      unfold P Catlin.Poly.toFn
      simp only [map_sum, Catlin.Poly.zeval, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      change Catlin.Poly.toFn (Catlin.Poly.zmono β 0) z = monomCn β z
      rw [Standard.Calculus.toFn_zmono_eq_wirtMonomial]
      simp [Standard.Calculus.wirtMonomial, monomCn]
    have hP_zcoeff : Catlin.Poly.zcoeff P α 0 = c α := by
      classical
      unfold P Catlin.Poly.zcoeff
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ β : Fin (m + 1) → ℕ,
          (MvPolynomial.C (c β) * Catlin.Poly.zmono β 0).coeff (Catlin.Poly.biIdx α 0) =
            if β = α then c α else 0 := by
        intro β
        rw [MvPolynomial.coeff_C_mul]
        have hm := Catlin.Poly.zcoeff_zmono β 0 α 0
        unfold Catlin.Poly.zcoeff at hm
        rw [hm]
        by_cases hβα : β = α
        · subst hβα; simp
        · simp [hβα]
      simp_rw [hterm]
      rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα])
        (fun hnot => absurd (Standard.Calculus.mem_midxLe.mpr (le_refl N)) hnot)]
      simp
    set R₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
    have hR₀_pos : 0 < R₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hρ k
    have hR₀_le : ∀ k, R₀ ≤ ρ k := fun k => Finset.inf'_le ρ (Finset.mem_univ k)
    have hbigO : (fun z : Cn (m + 1) => seriesEval c z - Catlin.Poly.toFn P z) =O[𝓝 0]
        (fun z : Cn (m + 1) => ‖z‖ ^ (N + 1)) := by
      refine Asymptotics.IsBigO.of_bound (polydiscL1Norm ρ c / R₀ ^ (N + 1)) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Cn (m + 1)) hR₀_pos] with z hz
      have hz_norm : ‖z‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_poly : ∀ k, ‖z k‖ ≤ ρ k := fun k =>
        (PiLp.norm_apply_le z k).trans (hz_norm.le.trans (hR₀_le k))
      have hsum_z := summable_seriesEval_of_le (fun k => (hρ k).le) hc hz_poly
      let s := Standard.Calculus.midxLe (Fin (m + 1)) N
      have hsub_eq : seriesEval c z - Catlin.Poly.toFn P z =
          ∑' β : {β : Fin (m + 1) → ℕ // β ∉ s}, c β.1 * monomCn β.1 z := by
        unfold seriesEval
        rw [hP_toFn z, ← hsum_z.sum_add_tsum_subtype_compl s]
        ring
      rw [hsub_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
      have hterm_le : ∀ β : {β : Fin (m + 1) → ℕ // β ∉ s},
          ‖c β.1 * monomCn β.1 z‖ ≤
            (‖z‖ / R₀) ^ (N + 1) * (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k)) := by
        rintro ⟨β, hβ⟩
        have hβ_gt : N + 1 ≤ midxAbs β := by
          have hnot : ¬ midxAbs β ≤ N := fun h => hβ (Standard.Calculus.mem_midxLe.mpr h)
          omega
        have hmon : ‖monomCn β z‖ ≤ ‖z‖ ^ midxAbs β := by
          unfold monomCn
          rw [norm_prod]
          calc ∏ k : Fin (m + 1), ‖(z k) ^ (β k)‖
              = ∏ k : Fin (m + 1), ‖z k‖ ^ (β k) := by simp_rw [norm_pow]
            _ ≤ ∏ k : Fin (m + 1), ‖z‖ ^ (β k) :=
                Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _)
                  fun k _ => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z k) _
            _ = ‖z‖ ^ midxAbs β := by
                simp only [midxAbs]
                induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
                | empty => simp
                | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        have hpow_le : ‖z‖ ^ midxAbs β ≤ (‖z‖ / R₀) ^ (N + 1) * ∏ k : Fin (m + 1), (ρ k) ^ (β k) := by
          have h1 : ‖z‖ ^ midxAbs β = ‖z‖ ^ (N + 1) * ‖z‖ ^ (midxAbs β - (N + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le hβ_gt]
          have h2 : ‖z‖ ^ (midxAbs β - (N + 1)) ≤ R₀ ^ (midxAbs β - (N + 1)) :=
            pow_le_pow_left₀ (norm_nonneg _) hz_norm.le _
          have h3 : ‖z‖ ^ (N + 1) * R₀ ^ (midxAbs β - (N + 1)) =
              (‖z‖ / R₀) ^ (N + 1) * R₀ ^ midxAbs β := by
            have hR₀_split : R₀ ^ midxAbs β = R₀ ^ (N + 1) * R₀ ^ (midxAbs β - (N + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hβ_gt]
            rw [hR₀_split, div_pow]
            field_simp [pow_ne_zero (N + 1) hR₀_pos.ne']
          have h4 : R₀ ^ midxAbs β ≤ ∏ k : Fin (m + 1), (ρ k) ^ (β k) := by
            have hR₀_prod : R₀ ^ midxAbs β = ∏ k : Fin (m + 1), R₀ ^ (β k) := by
              simp only [midxAbs]
              induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
              | empty => simp
              | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
            rw [hR₀_prod]
            exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg hR₀_pos.le _)
              fun k _ => pow_le_pow_left₀ hR₀_pos.le (hR₀_le k) _
          calc ‖z‖ ^ midxAbs β
              = ‖z‖ ^ (N + 1) * ‖z‖ ^ (midxAbs β - (N + 1)) := h1
            _ ≤ ‖z‖ ^ (N + 1) * R₀ ^ (midxAbs β - (N + 1)) :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) _)
            _ = (‖z‖ / R₀) ^ (N + 1) * R₀ ^ midxAbs β := h3
            _ ≤ (‖z‖ / R₀) ^ (N + 1) * ∏ k : Fin (m + 1), (ρ k) ^ (β k) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hmon (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)).trans_eq (by ring))
      have hsum_sub : Summable (fun β : {β : Fin (m + 1) → ℕ // β ∉ s} =>
          c β.1 * monomCn β.1 z) :=
        hsum_z.subtype _
      have hsum_maj_sub : Summable (fun β : {β : Fin (m + 1) → ℕ // β ∉ s} =>
          (‖z‖ / R₀) ^ (N + 1) * (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k))) :=
        (hc.subtype _).mul_left _
      have h1 : ‖∑' β : {β : Fin (m + 1) → ℕ // β ∉ s}, c β.1 * monomCn β.1 z‖ ≤
          ∑' β : {β : Fin (m + 1) → ℕ // β ∉ s},
            (‖z‖ / R₀) ^ (N + 1) * (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k)) :=
        (norm_tsum_le_tsum_norm hsum_sub.norm).trans
          (hsum_sub.norm.tsum_le_tsum hterm_le hsum_maj_sub)
      have h2 : (∑' β : {β : Fin (m + 1) → ℕ // β ∉ s},
          (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k))) ≤ polydiscL1Norm ρ c :=
        (hc.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k).le _))
          (fun _ => le_rfl) hc
      calc ‖∑' β : {β : Fin (m + 1) → ℕ // β ∉ s}, c β.1 * monomCn β.1 z‖
          ≤ ∑' β : {β : Fin (m + 1) → ℕ // β ∉ s},
              (‖z‖ / R₀) ^ (N + 1) * (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k)) := h1
        _ = (‖z‖ / R₀) ^ (N + 1) *
              ∑' β : {β : Fin (m + 1) → ℕ // β ∉ s},
                (‖c β.1‖ * ∏ k : Fin (m + 1), (ρ k) ^ (β.1 k)) := tsum_mul_left
        _ ≤ (‖z‖ / R₀) ^ (N + 1) * polydiscL1Norm ρ c :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (polydiscL1Norm ρ c / R₀ ^ (N + 1)) * ‖z‖ ^ (N + 1) := by
            rw [div_pow]; ring
    have hcd : ContDiffOn ℝ (N + 1 : ℕ) (seriesEval c) (openPolydisc (0 : Cn (m + 1)) ρ) :=
      (differentiableOn_seriesEval_of_seriesSummableAt hρ hc).contDiffOn_real
        (isOpen_openPolydisc 0 ρ) (by simp)
    have huniq := Standard.Calculus.wirtTaylorPoly_unique (isOpen_openPolydisc (0 : Cn (m + 1)) ρ)
      (self_mem_openPolydisc 0 hρ) hcd hP_deg hbigO
    have hcoeff := congrArg (fun Q => Catlin.Poly.zcoeff Q α 0) huniq
    rw [hP_zcoeff, Standard.Calculus.zcoeff_wirtTaylorPoly] at hcoeff
    simpa [N, taylorCoeff, midxFact_zero] using hcoeff.symm

theorem seriesEval_mul_of_seriesSummableAt {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ k, 0 < ρ k) {c₁ c₂ : (Fin n → ℕ) → ℂ}
    (h₁ : SeriesSummableAt ρ c₁) (h₂ : SeriesSummableAt ρ c₂)
    {z : Cn n} (hz : z ∈ openPolydisc (0 : Cn n) ρ) :
    seriesEval (seriesMul c₁ c₂) z = seriesEval c₁ z * seriesEval c₂ z := by
  have hz_le : ∀ k, ‖z k‖ ≤ ρ k := fun k => by simpa [openPolydisc] using (hz k).le
  have hf1 : Summable (fun β => ‖c₁ β * monomCn β z‖) :=
    (summable_seriesEval_of_le (fun k => (hρ k).le) h₁ hz_le).norm
  have hf2 : Summable (fun γ => ‖c₂ γ * monomCn γ z‖) :=
    (summable_seriesEval_of_le (fun k => (hρ k).le) h₂ hz_le).norm
  obtain ⟨_, htsum⟩ := summable_and_tsum_cauchyProd hf1 hf2
  rw [seriesEval, seriesEval, seriesEval, ← htsum]
  refine tsum_congr fun α => ?_
  rw [seriesMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hle_β : β ≤ α := Finset.mem_Iic.mp hβ
  have hmon : monomCn β z * monomCn (α - β) z = monomCn α z := by
    unfold monomCn
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add, Pi.sub_apply, Nat.add_sub_of_le (hle_β k)]
  rw [← hmon]
  ring

private theorem exists_closedBall_and_polydisc_of_isOpen {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U) :
    ∃ (R : ℝ) (ρ : Fin n → ℝ), 0 < R ∧ (∀ k, 0 < ρ k) ∧
      Metric.closedBall (0 : Cn n) R ⊆ U ∧
      openPolydisc (0 : Cn n) ρ ⊆ Metric.closedBall (0 : Cn n) R := by
  obtain ⟨R₀, hR₀_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  set R : ℝ := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  set ρ : Fin n → ℝ := fun _ => R / (n + 1 : ℝ)
  have hρ_pos : ∀ k, 0 < ρ k := fun _ => div_pos hR_pos (by positivity)
  have hcb_sub : Metric.closedBall (0 : Cn n) R ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀_pos)).trans hball
  have hpoly_sub : openPolydisc (0 : Cn n) ρ ⊆ Metric.closedBall (0 : Cn n) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin n, ‖z k‖ ^ 2
          ≤ ∑ _k : Fin n, (R / (n + 1 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk : ‖z k‖ < R / (n + 1 : ℝ) := by simpa [openPolydisc, ρ] using hz k
            exact pow_le_pow_left₀ (norm_nonneg _) hk.le 2
        _ = (n : ℝ) * (R / (n + 1 : ℝ)) ^ 2 := by simp
        _ = ((n : ℝ) / (n + 1 : ℝ) ^ 2) * R ^ 2 := by rw [div_pow]; ring
        _ ≤ 1 * R ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
            rw [div_le_one (by positivity)]
            nlinarith
        _ = R ^ 2 := one_mul _
    nlinarith [norm_nonneg z]
  exact ⟨R, ρ, hR_pos, hρ_pos, hcb_sub, hpoly_sub⟩

private theorem exists_polydisc_series_of_holoOn {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U) {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ (r : Fin n → ℝ), (∀ k, 0 < r k) ∧
      openPolydisc (0 : Cn n) r ⊆ U ∧
      SeriesSummableAt r (taylorCoeff f) ∧
      ∀ z ∈ openPolydisc (0 : Cn n) r, seriesEval (taylorCoeff f) z = f z := by
  obtain ⟨R, ρ, hR_pos, hρ_pos, hcb_sub, hpoly_sub⟩ :=
    exists_closedBall_and_polydisc_of_isOpen hU h0
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hcb_sub)
  let r : Fin n → ℝ := fun k => ρ k / 2
  have hr_pos : ∀ k, 0 < r k := fun k => half_pos (hρ_pos k)
  have hr_lt : ∀ k, r k < ρ k := fun k => half_lt_self (hρ_pos k)
  have hsub_rρ : openPolydisc (0 : Cn n) r ⊆ openPolydisc (0 : Cn n) ρ := fun z hz k =>
    (hz k).trans (hr_lt k)
  have hA : ∀ z ∈ openPolydisc (0 : Cn n) ρ, ‖f z‖ ≤ B := fun z hz => hB z (hpoly_sub hz)
  have hfρ : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) ρ) :=
    hf.mono (hpoly_sub.trans hcb_sub)
  refine ⟨r, hr_pos, hsub_rρ.trans (hpoly_sub.trans hcb_sub),
    seriesSummableAt_taylorCoeff_aux hρ_pos (fun k => (hr_pos k).le) hr_lt hfρ hA, ?_⟩
  intro z hz
  exact (hasSum_taylor_of_openPolydisc hρ_pos hfρ hA (hsub_rρ hz)).tsum_eq

private theorem seriesSummableAt_mono {n : ℕ} {r R : Fin n → ℝ} (hr : ∀ k, 0 ≤ r k)
    (hsub : ∀ k, r k ≤ R k) {c : (Fin n → ℕ) → ℂ} (hR : SeriesSummableAt R c) :
    SeriesSummableAt r c :=
  hR.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun k _ => pow_nonneg (hr k) _))
    fun _ => mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hr k) _)
        fun k _ => pow_le_pow_left₀ (hr k) (hsub k) _) (norm_nonneg _)

private theorem exists_common_polydisc_series {n : ℕ} (f g : HoloGerm n) :
    ∃ r : Fin n → ℝ, (∀ k, 0 < r k) ∧
      SeriesSummableAt r (germTaylorCoeff f) ∧
      SeriesSummableAt r (germTaylorCoeff g) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) r, seriesEval (germTaylorCoeff f) z = f.repFn z) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) r, seriesEval (germTaylorCoeff g) z = g.repFn z) := by
  have hU : IsOpen (f.repDom ∩ g.repDom) := f.isOpen_repDom.inter g.isOpen_repDom
  have h0 : (0 : Cn n) ∈ f.repDom ∩ g.repDom := ⟨f.zero_mem_repDom, g.zero_mem_repDom⟩
  have hf_diff : DifferentiableOn ℂ f.repFn (f.repDom ∩ g.repDom) :=
    f.differentiableOn_repFn.mono Set.inter_subset_left
  have hg_diff : DifferentiableOn ℂ g.repFn (f.repDom ∩ g.repDom) :=
    g.differentiableOn_repFn.mono Set.inter_subset_right
  obtain ⟨r₁, hr₁, _, hs₁, hev₁⟩ := exists_polydisc_series_of_holoOn hU h0 hf_diff
  obtain ⟨r₂, hr₂, _, hs₂, hev₂⟩ := exists_polydisc_series_of_holoOn hU h0 hg_diff
  let r : Fin n → ℝ := fun k => min (r₁ k) (r₂ k)
  have hr : ∀ k, 0 < r k := fun k => lt_min (hr₁ k) (hr₂ k)
  have hle1 : ∀ k, r k ≤ r₁ k := fun k => min_le_left _ _
  have hle2 : ∀ k, r k ≤ r₂ k := fun k => min_le_right _ _
  exact ⟨r, hr,
    seriesSummableAt_mono (fun k => (hr k).le) hle1 hs₁,
    seriesSummableAt_mono (fun k => (hr k).le) hle2 hs₂,
    fun z hz => hev₁ z fun k => (hz k).trans_le (hle1 k),
    fun z hz => hev₂ z fun k => (hz k).trans_le (hle2 k)⟩

theorem germTaylorCoeff_add {n : ℕ} (f g : HoloGerm n) (α : Fin n → ℕ) :
    germTaylorCoeff (f + g) α = germTaylorCoeff f α + germTaylorCoeff g α := by
  obtain ⟨r, hr, hs1r, hs2r, hev₁, hev₂⟩ := exists_common_polydisc_series f g
  let c : (Fin n → ℕ) → ℂ := fun β => germTaylorCoeff f β + germTaylorCoeff g β
  have hsc : SeriesSummableAt r c := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (hr k).le _)) (fun β => ?_) (hs1r.add hs2r)
    have hnn : 0 ≤ ∏ k : Fin n, (r k) ^ (β k) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (hr k).le _
    calc ‖c β‖ * ∏ k : Fin n, (r k) ^ (β k)
        ≤ (‖germTaylorCoeff f β‖ + ‖germTaylorCoeff g β‖) * ∏ k : Fin n, (r k) ^ (β k) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) hnn
      _ = ‖germTaylorCoeff f β‖ * (∏ k : Fin n, (r k) ^ (β k)) +
            ‖germTaylorCoeff g β‖ * (∏ k : Fin n, (r k) ^ (β k)) := add_mul _ _ _
  have hev_fg : (f + g).repFn =ᶠ[𝓝 (0 : Cn n)] seriesEval c := by
    have hrep : (f + g).repFn =ᶠ[𝓝 (0 : Cn n)] (f.repFn + g.repFn) := by
      rw [← Filter.Germ.coe_eq]
      change (↑(f + g).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑f.repFn + ↑g.repFn
      rw [(f + g).coe_repFn, f.coe_repFn, g.coe_repFn]
      rfl
    have hev_poly : (f.repFn + g.repFn) =ᶠ[𝓝 (0 : Cn n)] seriesEval c := by
      refine Filter.eventually_of_mem
        ((isOpen_openPolydisc (0 : Cn n) r).mem_nhds (self_mem_openPolydisc 0 hr)) fun z hz => ?_
      have hz_le : ∀ k, ‖z k‖ ≤ r k := fun k => by simpa [openPolydisc] using (hz k).le
      have hs1z := summable_seriesEval_of_le (fun k => (hr k).le) hs1r hz_le
      have hs2z := summable_seriesEval_of_le (fun k => (hr k).le) hs2r hz_le
      calc (f.repFn + g.repFn) z = f.repFn z + g.repFn z := rfl
        _ = seriesEval (germTaylorCoeff f) z + seriesEval (germTaylorCoeff g) z := by
            rw [← hev₁ z hz, ← hev₂ z hz]
        _ = ∑' β, (germTaylorCoeff f β * monomCn β z + germTaylorCoeff g β * monomCn β z) :=
            (hs1z.tsum_add hs2z).symm
        _ = seriesEval c z := by
            refine tsum_congr fun β => ?_; simp [c, add_mul]
    exact hrep.trans hev_poly
  change taylorCoeff (f + g).repFn α = c α
  rw [taylorCoeff_congr_eventuallyEq hev_fg α, taylorCoeff_seriesEval_of_seriesSummableAt hr hsc α]

theorem germTaylorCoeff_smul {n : ℕ} (c : ℂ) (f : HoloGerm n) (α : Fin n → ℕ) :
    germTaylorCoeff (c • f) α = c * germTaylorCoeff f α := by
  obtain ⟨r, hr, _, hsf, hev⟩ := exists_polydisc_series_of_holoOn f.isOpen_repDom f.zero_mem_repDom
    f.differentiableOn_repFn
  let cf : (Fin n → ℕ) → ℂ := fun β => c * germTaylorCoeff f β
  have hscf : SeriesSummableAt r cf := by
    refine (hsf.mul_left ‖c‖).congr fun β => ?_
    change ‖c‖ * (‖germTaylorCoeff f β‖ * ∏ k, (r k) ^ (β k)) =
      ‖c * germTaylorCoeff f β‖ * ∏ k, (r k) ^ (β k)
    rw [norm_mul, mul_assoc]
  have hev_cf : (c • f).repFn =ᶠ[𝓝 (0 : Cn n)] seriesEval cf := by
    have hrep : (c • f).repFn =ᶠ[𝓝 (0 : Cn n)] (fun z => c * f.repFn z) := by
      rw [← Filter.Germ.coe_eq]
      have hsm : (c • f : HoloGerm n) = HoloGerm.constRingHom n c * f := Algebra.smul_def c f
      rw [(c • f).coe_repFn, hsm]
      change (HoloGerm.constRingHom n c).1 * f.1 = ↑(fun z : Cn n => c * f.repFn z)
      rw [← f.coe_repFn]
      rfl
    have hev_poly : (fun z => c * f.repFn z) =ᶠ[𝓝 (0 : Cn n)] seriesEval cf := by
      refine Filter.eventually_of_mem
        ((isOpen_openPolydisc (0 : Cn n) r).mem_nhds (self_mem_openPolydisc 0 hr)) fun z hz => ?_
      dsimp only
      rw [← hev z hz]
      unfold seriesEval
      rw [← tsum_mul_left]
      refine tsum_congr fun β => ?_
      simp [cf, germTaylorCoeff, mul_assoc]
    exact hrep.trans hev_poly
  change taylorCoeff (c • f).repFn α = cf α
  rw [taylorCoeff_congr_eventuallyEq hev_cf α, taylorCoeff_seriesEval_of_seriesSummableAt hr hscf α]

theorem germTaylorCoeff_mul {n : ℕ} (f g : HoloGerm n) (α : Fin n → ℕ) :
    germTaylorCoeff (f * g) α = seriesMul (germTaylorCoeff f) (germTaylorCoeff g) α := by
  obtain ⟨r, hr, hs1r, hs2r, hev₁, hev₂⟩ := exists_common_polydisc_series f g
  have hsmul : SeriesSummableAt r (seriesMul (germTaylorCoeff f) (germTaylorCoeff g)) :=
    seriesSummableAt_mul (fun k => (hr k).le) hs1r hs2r
  have hev_fg : (f * g).repFn =ᶠ[𝓝 (0 : Cn n)]
      seriesEval (seriesMul (germTaylorCoeff f) (germTaylorCoeff g)) := by
    have hrep : (f * g).repFn =ᶠ[𝓝 (0 : Cn n)] (f.repFn * g.repFn) := by
      rw [← Filter.Germ.coe_eq]
      change (↑(f * g).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑f.repFn * ↑g.repFn
      rw [(f * g).coe_repFn, f.coe_repFn, g.coe_repFn]
      rfl
    have hev_poly : (f.repFn * g.repFn) =ᶠ[𝓝 (0 : Cn n)]
        seriesEval (seriesMul (germTaylorCoeff f) (germTaylorCoeff g)) := by
      refine Filter.eventually_of_mem
        ((isOpen_openPolydisc (0 : Cn n) r).mem_nhds (self_mem_openPolydisc 0 hr)) fun z hz => ?_
      calc (f.repFn * g.repFn) z = f.repFn z * g.repFn z := rfl
        _ = seriesEval (germTaylorCoeff f) z * seriesEval (germTaylorCoeff g) z := by
            rw [← hev₁ z hz, ← hev₂ z hz]
        _ = seriesEval (seriesMul (germTaylorCoeff f) (germTaylorCoeff g)) z :=
            (seriesEval_mul_of_seriesSummableAt hr hs1r hs2r hz).symm
    exact hrep.trans hev_poly
  change taylorCoeff (f * g).repFn α = _
  rw [taylorCoeff_congr_eventuallyEq hev_fg α, taylorCoeff_seriesEval_of_seriesSummableAt hr hsmul α]

theorem eq_zero_of_germTaylorCoeff_eq_zero {n : ℕ} {g : HoloGerm n}
    (h : ∀ α : Fin n → ℕ, germTaylorCoeff g α = 0) : g = 0 := by
  obtain ⟨r, hr, _, _, hev⟩ := exists_polydisc_series_of_holoOn g.isOpen_repDom g.zero_mem_repDom
    g.differentiableOn_repFn
  apply Subtype.ext
  rw [← g.coe_repFn]
  change (↑g.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(0 : Cn n → ℂ)
  rw [Filter.Germ.coe_eq]
  refine Filter.eventually_of_mem
    ((isOpen_openPolydisc (0 : Cn n) r).mem_nhds (self_mem_openPolydisc 0 hr)) fun z hz => ?_
  rw [← hev z hz]
  have hzero : (fun α : Fin n → ℕ => germTaylorCoeff g α * monomCn α z) = 0 := by
    funext α; simp [h α]
  change seriesEval (germTaylorCoeff g) z = 0
  unfold seriesEval
  rw [hzero]
  exact tsum_zero

theorem seriesSummableAt_taylorCoeff_of_openPolydisc {n : ℕ} {R ρ : Fin n → ℝ} {A : ℝ}
    {f : Cn n → ℂ} (hR : ∀ k, 0 < R k) (hρ0 : ∀ k, 0 ≤ ρ k) (hρR : ∀ k, ρ k < R k)
    (hf : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) R))
    (hA : ∀ z ∈ openPolydisc (0 : Cn n) R, ‖f z‖ ≤ A) :
    SeriesSummableAt ρ (taylorCoeff f) :=
  seriesSummableAt_taylorCoeff_aux hR hρ0 hρR hf hA

theorem polydiscL1Norm_scale_le_of_eval_zero {n : ℕ} {R : Fin n → ℝ} {A θ : ℝ}
    {f : Cn n → ℂ} (hR : ∀ k, 0 < R k)
    (hf : DifferentiableOn ℂ f (openPolydisc (0 : Cn n) R))
    (hA : ∀ z ∈ openPolydisc (0 : Cn n) R, ‖f z‖ ≤ A)
    (hf0 : f 0 = 0) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    polydiscL1Norm (fun k => θ * R k) (taylorCoeff f) ≤ A * ((1 - θ)⁻¹ ^ n - 1) := by
  have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0 (self_mem_openPolydisc 0 hR))
  have hθR_nn : ∀ k, 0 ≤ θ * R k := fun k => mul_nonneg hθ0.le (hR k).le
  have hθR_lt : ∀ k, θ * R k < R k := fun k => mul_lt_of_lt_one_left (hR k) hθ1
  have hsum_lhs := seriesSummableAt_taylorCoeff_aux hR hθR_nn hθR_lt hf hA
  have hf_zero_coeff : taylorCoeff f 0 = 0 := by
    simp [taylorCoeff, wirt_zero, midxFact_zero, hf0]
  let p : (Fin n → ℕ) → ℝ := fun α => ∏ k : Fin n, θ ^ (α k)
  have hp_sum : Summable p := geomSeriesProd_summable (fun _ => hθ0.le) (fun _ => hθ1)
  have hp_tsum : (∑' α : Fin n → ℕ, p α) = (1 - θ)⁻¹ ^ n := by
    have ht := geomSeriesProd_tsum (n := n) (fun _ => hθ0.le) (fun _ => hθ1)
    simpa [p] using ht
  let g : (Fin n → ℕ) → ℝ := fun α => A * p α - if α = 0 then A else 0
  have hg_sum : Summable g := (hp_sum.mul_left A).sub (hasSum_ite_eq 0 A).summable
  have hle : ∀ α : Fin n → ℕ,
      ‖taylorCoeff f α‖ * ∏ k : Fin n, (θ * R k) ^ (α k) ≤ g α := by
    intro α
    by_cases hα : α = 0
    · subst hα
      simp [g, p, hf_zero_coeff]
    · have hnn : 0 ≤ ∏ k : Fin n, (θ * R k) ^ (α k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (hθR_nn k) _
      have hbd := norm_taylorCoeff_le_of_openPolydisc hR hf hA α
      have hrw : (A / ∏ k : Fin n, (R k) ^ (α k)) * ∏ k : Fin n, (θ * R k) ^ (α k) = A * p α := by
        have hRprod_ne : (∏ k : Fin n, (R k) ^ (α k)) ≠ 0 :=
          (Finset.prod_pos fun k _ => pow_pos (hR k) _).ne'
        have hmul_prod : (∏ k : Fin n, (θ * R k) ^ (α k)) = p α * ∏ k : Fin n, (R k) ^ (α k) := by
          simp only [p, mul_pow, Finset.prod_mul_distrib]
        rw [hmul_prod]
        field_simp [hRprod_ne]
      calc ‖taylorCoeff f α‖ * ∏ k : Fin n, (θ * R k) ^ (α k)
          ≤ (A / ∏ k : Fin n, (R k) ^ (α k)) * ∏ k : Fin n, (θ * R k) ^ (α k) :=
            mul_le_mul_of_nonneg_right hbd hnn
        _ = A * p α := hrw
        _ = g α := by simp [g, hα]
  have htsum_g : (∑' α : Fin n → ℕ, g α) = A * ((1 - θ)⁻¹ ^ n - 1) := by
    have h1 : (∑' α : Fin n → ℕ, g α) =
        (∑' α : Fin n → ℕ, A * p α) - ∑' α : Fin n → ℕ, (if α = 0 then A else 0) :=
      (hp_sum.mul_left A).tsum_sub (hasSum_ite_eq 0 A).summable
    rw [h1, tsum_mul_left, hp_tsum, tsum_ite_eq]
    ring
  exact (hsum_lhs.tsum_le_tsum hle hg_sum).trans_eq htsum_g

private theorem norm_polydiscL1Coeff_mul {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x : PolydiscL1 ρ) (α : Fin n → ℕ) :
    ‖polydiscL1Coeff ρ x α‖ * ∏ k : Fin n, (ρ k) ^ (α k) = ‖x α‖ := by
  have hd_pos : 0 < ∏ k : Fin n, (ρ k) ^ (α k) :=
    Finset.prod_pos fun k _ => pow_pos (hρ k) (α k)
  have hd_norm : ‖∏ k : Fin n, (ρ k : ℂ) ^ (α k)‖ = ∏ k : Fin n, (ρ k) ^ (α k) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ k).le]
  calc ‖polydiscL1Coeff ρ x α‖ * ∏ k : Fin n, (ρ k) ^ (α k)
      = (‖x α‖ / ‖∏ k : Fin n, (ρ k : ℂ) ^ (α k)‖) * ∏ k : Fin n, (ρ k) ^ (α k) := by
        rw [polydiscL1Coeff, norm_div]
    _ = (‖x α‖ / ∏ k : Fin n, (ρ k) ^ (α k)) * ∏ k : Fin n, (ρ k) ^ (α k) := by
        rw [hd_norm]
    _ = ‖x α‖ := div_mul_cancel₀ _ hd_pos.ne'

theorem seriesSummableAt_polydiscL1Coeff {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x : PolydiscL1 ρ) :
    SeriesSummableAt ρ (polydiscL1Coeff ρ x) := by
  have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hx
  exact hx.congr fun α => (norm_polydiscL1Coeff_mul hρ x α).symm

theorem norm_polydiscL1_eq {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x : PolydiscL1 ρ) :
    ‖x‖ = polydiscL1Norm ρ (polydiscL1Coeff ρ x) := by
  rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
  exact tsum_congr fun α => (norm_polydiscL1Coeff_mul hρ x α).symm

theorem polydiscL1Coeff_add {n : ℕ} (ρ : Fin n → ℝ) (x y : PolydiscL1 ρ) (α : Fin n → ℕ) :
    polydiscL1Coeff ρ (x + y) α = polydiscL1Coeff ρ x α + polydiscL1Coeff ρ y α := by
  simp [polydiscL1Coeff, add_div]

theorem polydiscL1Coeff_smul {n : ℕ} (ρ : Fin n → ℝ) (c : ℂ) (x : PolydiscL1 ρ) (α : Fin n → ℕ) :
    polydiscL1Coeff ρ (c • x) α = c * polydiscL1Coeff ρ x α := by
  simp [polydiscL1Coeff, lp.coeFn_smul, mul_div_assoc]

theorem exists_polydiscL1_of_seriesSummableAt {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k)
    {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ c) :
    ∃ x : PolydiscL1 ρ, ∀ α : Fin n → ℕ, polydiscL1Coeff ρ x α = c α := by
  let f : (Fin n → ℕ) → ℂ := fun α => c α * ∏ k : Fin n, (ρ k : ℂ) ^ (α k)
  have hf_mem : Memℓp f 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine hc.congr fun α => ?_
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ k).le]
  refine ⟨⟨f, hf_mem⟩, fun α => ?_⟩
  have hne : (∏ k : Fin n, (ρ k : ℂ) ^ (α k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hρ k).ne')
  change (c α * ∏ k : Fin n, (ρ k : ℂ) ^ (α k)) / ∏ k : Fin n, (ρ k : ℂ) ^ (α k) = c α
  exact mul_div_cancel_right₀ (c α) hne

/-! ### 5. Target theorem of `pf-p10-weierstrass-series` -/

/-- Convergent multivariable Taylor representation and Cauchy coefficient bounds on an open
polydisc for any holomorphic germ `f ∈ O_n`. -/
theorem holoGerm_polydisc_series_repr {n : ℕ} (f : HoloGerm n) :
    ∃ (ρ : Fin n → ℝ) (A : ℝ),
      (∀ k : Fin n, 0 < ρ k) ∧ 0 ≤ A ∧
      openPolydisc (0 : Cn n) ρ ⊆ f.repDom ∧
      DifferentiableOn ℂ f.repFn (openPolydisc (0 : Cn n) ρ) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) ρ, ‖f.repFn z‖ ≤ A) ∧
      (∀ α : Fin n → ℕ, ‖germTaylorCoeff f α‖ ≤ A / ∏ k : Fin n, (ρ k) ^ (α k)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) ρ,
        HasSum (fun α : Fin n → ℕ => germTaylorCoeff f α * monomCn α z) (f.repFn z)) := by
  obtain ⟨R, ρ, hR_pos, hρ_pos, hcb_sub, hpoly_sub⟩ :=
    exists_closedBall_and_polydisc_of_isOpen f.isOpen_repDom f.zero_mem_repDom
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
    (f.differentiableOn_repFn.continuousOn.mono hcb_sub)
  have hA0 : 0 ≤ B := (norm_nonneg (f.repFn 0)).trans (hB 0 (Metric.mem_closedBall_self hR_pos.le))
  have hsub_dom : openPolydisc (0 : Cn n) ρ ⊆ f.repDom := hpoly_sub.trans hcb_sub
  have hf_diff : DifferentiableOn ℂ f.repFn (openPolydisc (0 : Cn n) ρ) :=
    f.differentiableOn_repFn.mono hsub_dom
  have hA : ∀ z ∈ openPolydisc (0 : Cn n) ρ, ‖f.repFn z‖ ≤ B := fun z hz => hB z (hpoly_sub hz)
  refine ⟨ρ, B, hρ_pos, hA0, hsub_dom, hf_diff, hA,
    fun α => norm_taylorCoeff_le_of_openPolydisc hρ_pos hf_diff hA α,
    fun z hz => hasSum_taylor_of_openPolydisc hρ_pos hf_diff hA hz⟩

end Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
