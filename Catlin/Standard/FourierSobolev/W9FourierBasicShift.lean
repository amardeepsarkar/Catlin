import Catlin.C83.W9c.AmpObjects
import Catlin.Cited.W9Gagliardo
import Catlin.Standard.FourierSobolev.W9Fourier

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicShift

Tangential Bessel shift `|||Λ^σ f|||_m = |||f|||_{m+σ}` on `L²(ℍ)` under `|||f|||_σ < ⊤`
(blueprint `c83:aux:W9-fourier-basic` step (1), Plancherel `found:W9-fourier` (a)).

## Main declarations

* `fourier_toLp_ae_eq_fourierIntegralRd`: the unitary `L²` Fourier transform agrees a.e. with the
  classical integral on `L¹ ∩ L²`.
* `fourierInvIntegralRd_ae_eq_symm`: the classical inverse Fourier integral of `h ∈ L¹ ∩ L²` agrees
  a.e. with the `L²` inverse Fourier transform.
* `sliceTangentialNormSq_sliceBessel`: slicewise shift
  `|||Λ^σ g|||_m² = |||g|||_{m+σ}²` when `|||g|||_σ² < ⊤`.
* `measurable_sliceTangentialNormSq`: measurability in `t` of the slice norms of a strongly
  measurable function.
* `tangentialBessel_norm_shift`: the shift identity on `L²(ℍ)`.
-/

set_option autoImplicit false

open Catlin Catlin.C83.W9
open scoped ContDiff ENNReal ComplexConjugate

namespace Catlin.Standard.FourierSobolev.W9FourierBasicShift

open MeasureTheory

section Slice

variable {d : ℕ}

/-- The unitary `L²` Fourier transform agrees a.e. with `fourierIntegralRd` on `L¹ ∩ L²`. -/
theorem fourier_toLp_ae_eq_fourierIntegralRd {g : C87.TangentialSpace d → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (C87.fourier d (hg2.toLp g) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      C87.fourierIntegralRd g := by
  have h1 := Catlin.Cited.fourier_ae_eq_mathlib_dilated (hg2.toLp g)
  have h2 := Catlin.Standard.FourierSobolev.dilationToDbarL2_ae_volume
    (E := C87.TangentialSpace d) (FourierTransform.fourier (hg2.toLp g))
  have h3 :=
    Catlin.Standard.FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hg1 hg2
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  rw [e1]
  have e4 : (Catlin.Standard.FourierSobolev.fourierHatL2Isom (C87.TangentialSpace d)
      (hg2.toLp g) : C87.TangentialSpace d → ℂ) ξ =
      (Catlin.Standard.FourierSobolev.dilationToDbarL2 (C87.TangentialSpace d)
        (FourierTransform.fourier (hg2.toLp g)) : C87.TangentialSpace d → ℂ) ξ := rfl
  rw [e4, e2] at e3
  rw [e3]
  rfl

theorem norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

/-- Continuity of the classical inverse Fourier integral of an integrable function. -/
theorem continuous_fourierInvIntegralRd {h : C87.TangentialSpace d → ℂ}
    (hh : Integrable h volume) : Continuous (C87.fourierInvIntegralRd h) := by
  unfold C87.fourierInvIntegralRd
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ => ‖h ξ‖) ?_ ?_ hh.norm ?_
  · intro x
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hh.aestronglyMeasurable
  · intro x
    filter_upwards with ξ
    rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]
  · filter_upwards with ξ
    exact Continuous.mul (by fun_prop) continuous_const

/-- The classical inverse Fourier integral of `h ∈ L¹ ∩ L²` agrees a.e. with the `L²` inverse
Fourier transform `(C87.fourier d).symm h`. -/
theorem fourierInvIntegralRd_ae_eq_symm {h : C87.TangentialSpace d → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    C87.fourierInvIntegralRd h =ᵐ[volume]
      ((C87.fourier d).symm (hh2.toLp h) : C87.TangentialSpace d → ℂ) := by
  set v := (C87.fourier d).symm (hh2.toLp h) with hv
  have hG_loc : LocallyIntegrable (C87.fourierInvIntegralRd h) volume :=
    (continuous_fourierInvIntegralRd hh1).locallyIntegrable
  have hv_loc : LocallyIntegrable (v : C87.TangentialSpace d → ℂ) volume :=
    (Lp.memLp v).locallyIntegrable one_le_two
  refine ae_eq_of_integral_contDiff_smul_eq hG_loc hv_loc fun χ hχs hχc => ?_
  have hχcont : Continuous χ := hχs.continuous
  set φ : C87.TangentialSpace d → ℂ := fun x => (χ x : ℂ) with hφ
  have hφ_cont : Continuous φ := Complex.continuous_ofReal.comp hχcont
  have hφ_supp : HasCompactSupport φ := hχc.comp_left Complex.ofReal_zero
  have hφ1 : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hφ2 : MemLp φ 2 volume := hφ_cont.memLp_of_hasCompactSupport hφ_supp
  set c : ℂ := (C87.fourierScale d : ℂ) with hc
  let F : C87.TangentialSpace d → C87.TangentialSpace d → ℂ := fun x ξ =>
    c * Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * φ x * h ξ
  -- Fubini
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hdom : Integrable (fun p : C87.TangentialSpace d × C87.TangentialSpace d =>
        ‖c‖ * (‖φ p.1‖ * ‖h p.2‖)) (volume.prod volume) :=
      (hφ1.norm.mul_prod hh1.norm).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous fun p : C87.TangentialSpace d × C87.TangentialSpace d =>
          c * Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * φ p.1 := by fun_prop
      exact hcont.aestronglyMeasurable.mul hh1.aestronglyMeasurable.comp_snd
    · filter_upwards with p
      simp only [Function.uncurry, F, norm_mul, norm_cexp_I_mul_ofReal, mul_one]
      exact le_of_eq (by ring)
  have hswap := integral_integral_swap hFint
  have hL : ∫ x, χ x • C87.fourierInvIntegralRd h x = ∫ x, ∫ ξ, F x ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [C87.fourierInvIntegralRd, Complex.real_smul, F]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hφ, hc]
    ring
  have hconjF : ∀ ξ, conj (C87.fourierIntegralRd φ ξ) * h ξ = ∫ x, F x ξ := by
    intro ξ
    simp only [C87.fourierIntegralRd, map_mul, Complex.conj_ofReal, F]
    rw [← integral_conj, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, hφ, hc,
      neg_neg]
    ring
  have hR : ∫ x, χ x • (v : C87.TangentialSpace d → ℂ) x =
      ∫ ξ, conj (C87.fourierIntegralRd φ ξ) * h ξ := by
    have e1 : inner ℂ (hφ2.toLp φ) v = ∫ x, χ x • (v : C87.TangentialSpace d → ℂ) x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ2.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', Complex.real_smul]
      simp only [hφ, Complex.conj_ofReal]
    have e2 : inner ℂ (hφ2.toLp φ) v =
        inner ℂ (C87.fourier d (hφ2.toLp φ)) (hh2.toLp h) := by
      rw [← C87.inner_fourier, hv, LinearIsometryEquiv.apply_symm_apply]
    have e3 : inner ℂ (C87.fourier d (hφ2.toLp φ)) (hh2.toLp h) =
        ∫ ξ, conj (C87.fourierIntegralRd φ ξ) * h ξ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourier_toLp_ae_eq_fourierIntegralRd hφ1 hφ2, hh2.coeFn_toLp] with ξ h1 h2
      rw [RCLike.inner_apply', h1, h2]
    rw [← e1, e2, e3]
  rw [hL, hswap, hR]
  exact (integral_congr_ae (Filter.Eventually.of_forall hconjF)).symm

theorem continuous_japaneseBracket_rpow (s : ℝ) :
    Continuous fun ξ : C87.TangentialSpace d => C87.japaneseBracket ξ ^ s := by
  have hjb : Continuous fun ξ : C87.TangentialSpace d => C87.japaneseBracket ξ := by
    unfold C87.japaneseBracket
    fun_prop
  exact hjb.rpow_const fun ξ => Or.inl (C87.japaneseBracket_pos ξ).ne'

theorem japaneseBracket_rpow_two_mul_add (m σ : ℝ) (ξ : C87.TangentialSpace d) :
    C87.japaneseBracket ξ ^ (2 * (m + σ)) =
      C87.japaneseBracket ξ ^ (2 * m) * (C87.japaneseBracket ξ ^ σ) ^ 2 := by
  have hpos := C87.japaneseBracket_pos ξ
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 1
  push_cast
  ring

/-- Slicewise tangential Bessel shift: for `|||g|||_σ² < ⊤`, `Λ^σ g ∈ L²` and
`|||Λ^σ g|||_m² = |||g|||_{m+σ}²`. -/
theorem sliceTangentialNormSq_sliceBessel {σ : ℝ} (m : ℝ) {g : C87.TangentialSpace d → ℂ}
    (hfin : sliceTangentialNormSq σ g < ⊤) :
    sliceTangentialNormSq m (sliceBessel σ g) = sliceTangentialNormSq (m + σ) g := by
  classical
  have hg : MemLp g 2 volume := by
    by_contra hg
    simp [sliceTangentialNormSq, hg] at hfin
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn] at hfin
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn, sliceTangentialNormSq_eq_sobolevNormSqFn]
  set u : C87.L2Rd d := hg.toLp g with hu
  set W : C87.TangentialSpace d → ℂ := (C87.fourier d u : C87.TangentialSpace d → ℂ) with hW
  set k : C87.TangentialSpace d → ℂ :=
    fun ξ => ((C87.japaneseBracket ξ ^ σ : ℝ) : ℂ) * W ξ with hk_def
  have hfin' : ∫⁻ ξ, ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * σ) * ‖W ξ‖ ^ 2) < ⊤ := by
    simpa [C87.sobolevNormSqFn, hg, C87.sobolevNormSqL2, hu, hW] using hfin
  have hnormk : ∀ ξ, ‖k ξ‖ ^ 2 = C87.japaneseBracket ξ ^ (2 * σ) * ‖W ξ‖ ^ 2 := by
    intro ξ
    have hpos := C87.japaneseBracket_pos ξ
    simp only [hk_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos σ), mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  have hkm : AEStronglyMeasurable k volume :=
    (Complex.continuous_ofReal.comp (continuous_japaneseBracket_rpow σ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  have hk : MemLp k 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hkm).mpr ⟨(hkm.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => by positivity)]
    simp only [hnormk]
    exact hfin'
  have key : ∃ hΛ : MemLp (sliceBessel σ g) 2 volume,
      (C87.fourier d (hΛ.toLp (sliceBessel σ g)) : C87.TangentialSpace d → ℂ) =ᵐ[volume] k := by
    by_cases hint : Integrable g volume ∧
        Integrable (fun ξ => besselSymbol σ ξ * C87.fourierIntegralRd g ξ) volume
    · obtain ⟨hg1, hh1⟩ := hint
      have hΛeq : sliceBessel σ g = C87.fourierInvIntegralRd
          (fun ξ => besselSymbol σ ξ * C87.fourierIntegralRd g ξ) := by
        unfold sliceBessel
        rw [dif_pos hg, if_pos ⟨hg1, hh1⟩]
      have hhk : (fun ξ => besselSymbol σ ξ * C87.fourierIntegralRd g ξ) =ᵐ[volume] k := by
        filter_upwards [fourier_toLp_ae_eq_fourierIntegralRd hg1 hg] with ξ hξ
        simp only [hk_def, hW, hu, besselSymbol_eq_japaneseBracket, hξ]
      have hh2 : MemLp (fun ξ => besselSymbol σ ξ * C87.fourierIntegralRd g ξ) 2 volume :=
        hk.ae_eq hhk.symm
      have hae := fourierInvIntegralRd_ae_eq_symm hh1 hh2
      have hΛ : MemLp (sliceBessel σ g) 2 volume := by
        rw [hΛeq]
        exact (Lp.memLp _).ae_eq hae.symm
      refine ⟨hΛ, ?_⟩
      have hto : hΛ.toLp (sliceBessel σ g) = (C87.fourier d).symm (hh2.toLp _) := by
        rw [← Lp.toLp_coeFn ((C87.fourier d).symm (hh2.toLp _)) (Lp.memLp _)]
        refine MemLp.toLp_congr _ _ ?_
        rw [hΛeq]
        exact hae
      rw [hto, LinearIsometryEquiv.apply_symm_apply]
      exact hh2.coeFn_toLp.trans hhk
    · have hΛeq : sliceBessel σ g = (C87.besselPotentialL2 σ u : C87.TangentialSpace d → ℂ) := by
        unfold sliceBessel
        rw [dif_pos hg, if_neg hint]
      have hΛ : MemLp (sliceBessel σ g) 2 volume := by
        rw [hΛeq]
        exact Lp.memLp _
      refine ⟨hΛ, ?_⟩
      have hto : hΛ.toLp (sliceBessel σ g) = C87.besselPotentialL2 σ u := by
        rw [← Lp.toLp_coeFn (C87.besselPotentialL2 σ u) (Lp.memLp _)]
        exact MemLp.toLp_congr _ _ (by rw [hΛeq])
      rw [hto]
      have hm : C87.HasMultiplierProduct (fun ξ => ((C87.japaneseBracket ξ ^ σ : ℝ) : ℂ))
          (C87.fourier d u) := ⟨hk.toLp k, hk.coeFn_toLp⟩
      exact C87.fourier_fourierMultiplierL2_ae hm
  obtain ⟨hΛ, hΛF⟩ := key
  simp only [C87.sobolevNormSqFn, dif_pos hΛ, dif_pos hg, C87.sobolevNormSqL2]
  refine lintegral_congr_ae ?_
  filter_upwards [hΛF] with ξ hξ
  have e2 : C87.japaneseBracket ξ ^ (2 * σ) = (C87.japaneseBracket ξ ^ σ) ^ 2 := by
    have := japaneseBracket_rpow_two_mul_add 0 σ ξ
    simpa using this
  rw [hξ, hnormk, japaneseBracket_rpow_two_mul_add, e2]
  simp only [hW, hu]
  congr 1
  ring

/-- The slice norms depend only on the a.e. class of the slice. -/
theorem sliceTangentialNormSq_congr_ae (s : ℝ) {g₁ g₂ : C87.TangentialSpace d → ℂ}
    (h : g₁ =ᵐ[volume] g₂) : sliceTangentialNormSq s g₁ = sliceTangentialNormSq s g₂ := by
  classical
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn, sliceTangentialNormSq_eq_sobolevNormSqFn]
  by_cases h1 : MemLp g₁ 2 volume
  · have h2 : MemLp g₂ 2 volume := h1.ae_eq h
    simp only [C87.sobolevNormSqFn, dif_pos h1, dif_pos h2]
    rw [MemLp.toLp_congr h1 h2 h]
  · have h2 : ¬ MemLp g₂ 2 volume := fun h2 => h1 (h2.ae_eq h.symm)
    simp only [C87.sobolevNormSqFn, dif_neg h1, dif_neg h2]

end Slice

section Measurability

/-- A map into a second-countable metric space is measurable as soon as all distance functions
`a ↦ dist (T a) v` are measurable. -/
theorem measurable_of_forall_dist {α X : Type*} [MeasurableSpace α] [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {T : α → X}
    (h : ∀ v : X, Measurable fun a => dist (T a) v) : Measurable T := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  refine measurable_of_isOpen fun U hU => ?_
  let P : Set (X × ℚ) := {p | p.1 ∈ D ∧ 0 < p.2 ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ U}
  have hPc : P.Countable :=
    (hDc.prod (Set.countable_univ (α := ℚ))).mono fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩
  have heq : T ⁻¹' U = ⋃ p ∈ P, {a | dist (T a) p.1 < (p.2 : ℝ)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro ha
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (T a) ha
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
      have hq0' : (0 : ℝ) < q := hq0
      obtain ⟨v, hvD, hv⟩ := hDd.exists_dist_lt (T a) hq0'
      refine ⟨(v, q), ⟨hvD, Rat.cast_pos.mp hq0', ?_⟩, hv⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball] at hy ⊢
      calc dist y (T a) ≤ dist y v + dist v (T a) := dist_triangle _ _ _
        _ < q + q := add_lt_add hy (by rwa [dist_comm] at hv)
        _ < ε := by linarith
    · rintro ⟨p, ⟨_, _, hsub⟩, hp⟩
      exact hsub (Metric.mem_ball.mpr hp)
  rw [heq]
  exact MeasurableSet.biUnion hPc fun p _ => measurableSet_lt (h p.1) measurable_const

variable {d : ℕ}

/-- `∫⁻ |v|² = ‖v‖ₑ²` on `L²`. -/
theorem lintegral_ofReal_norm_sq_eq_enorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖(v : α → ℂ) x‖ ^ 2) ∂μ = ‖v‖ₑ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖(v : α → ℂ) x‖ ^ 2)) =
      fun x => ‖(v : α → ℂ) x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2), Lp.enorm_def,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_natCast]
  norm_num

/-- Measurability of the slice Sobolev norm `|||g|||_s²` in `t` for a strongly measurable `f₀`,
with `S`-valued measurability provided through an arbitrary Borel structure on `L²(ℝ^d)`. -/
theorem measurable_sliceTangentialNormSq (s : ℝ) {f₀ : C87.TangentialSpace d × ℝ → ℂ}
    (hf₀ : StronglyMeasurable f₀) :
    Measurable fun t : ℝ => sliceTangentialNormSq s (fun x => f₀ (x, t)) := by
  classical
  let _ : MeasurableSpace (C87.L2Rd d) := borel _
  have _ : BorelSpace (C87.L2Rd d) := ⟨rfl⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  -- Step 1: measurability of `sobolevNormSqL2 s` on `L²`.
  let w : C87.TangentialSpace d → ℝ := fun ξ => C87.japaneseBracket ξ ^ (2 * s)
  have hw : Continuous w := continuous_japaneseBracket_rpow (2 * s)
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ => (Real.rpow_pos_of_pos (C87.japaneseBracket_pos ξ) _).le
  let ψ : ℕ → C87.TangentialSpace d → ℂ := fun N ξ => ((Real.sqrt (min (w ξ) N) : ℝ) : ℂ)
  have hψc : ∀ N, Continuous (ψ N) := fun N =>
    Complex.continuous_ofReal.comp ((hw.min continuous_const).sqrt)
  have hψb : ∀ N, ∃ C : ℝ, ∀ ξ, ‖ψ N ξ‖ ≤ C := fun N => ⟨Real.sqrt N, fun ξ => by
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)⟩
  let M : ℕ → C87.L2Rd d →L[ℂ] C87.L2Rd d := fun N =>
    Catlin.Standard.FourierSobolev.mulL2CLM (ψ N) (hψc N) (hψb N)
  have hΦ : ∀ u : C87.L2Rd d, C87.sobolevNormSqL2 s u = ⨆ N : ℕ, ‖M N (C87.fourier d u)‖ₑ ^ 2 := by
    intro u
    set W := C87.fourier d u
    have hWm : AEMeasurable (fun ξ => ‖(W : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) volume :=
      (Lp.aestronglyMeasurable W).norm.aemeasurable.pow_const 2
    have hN : ∀ N : ℕ, ‖M N W‖ₑ ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal (min (w ξ) N * ‖(W : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) := by
      intro N
      rw [← lintegral_ofReal_norm_sq_eq_enorm_sq]
      refine lintegral_congr_ae ?_
      filter_upwards [Catlin.Standard.FourierSobolev.mulL2CLM_ae (hψc N) (hψb N) W]
        with ξ hξ
      rw [hξ, norm_mul, mul_pow]
      congr 2
      simp only [ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (le_min (hw0 ξ) (Nat.cast_nonneg N))
    simp only [hN]
    unfold C87.sobolevNormSqL2
    rw [← lintegral_iSup']
    · refine lintegral_congr fun ξ => ?_
      apply le_antisymm
      · refine le_iSup_of_le ⌈w ξ⌉₊ ?_
        rw [min_eq_left (Nat.le_ceil _)]
      · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    · intro N
      exact ((hw.min continuous_const).measurable.aemeasurable.mul hWm).ennreal_ofReal
    · filter_upwards with ξ
      intro N₁ N₂ hN
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact min_le_min_left _ (by exact_mod_cast hN)
  have hΦm : Measurable (C87.sobolevNormSqL2 (d := d) s) := by
    have : C87.sobolevNormSqL2 (d := d) s = fun u => ⨆ N : ℕ, ‖M N (C87.fourier d u)‖ₑ ^ 2 :=
      funext hΦ
    rw [this]
    refine Measurable.iSup fun N => ?_
    exact ((ENNReal.continuous_pow 2).comp
      (continuous_enorm.comp ((M N).continuous.comp (C87.fourier d).continuous))).measurable
  -- Step 2: the set of `L²` slices.
  have hslice : ∀ t, StronglyMeasurable (fun x => f₀ (x, t)) := fun t =>
    hf₀.comp_measurable measurable_prodMk_right
  let L : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖f₀ (x, t)‖ₑ ^ (2 : ℝ)
  have hL : Measurable L := (hf₀.measurable.enorm.pow_const (2 : ℝ)).lintegral_prod_left'
  have hS : ∀ t, MemLp (fun x => f₀ (x, t)) 2 volume ↔ L t < ⊤ := fun t => by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top (hslice t).aestronglyMeasurable]
    simp [L]
  have hSm : MeasurableSet {t | L t < ⊤} := measurableSet_lt hL measurable_const
  -- Step 3: the slice map into `L²`.
  let T : ℝ → C87.L2Rd d := fun t =>
    if h : MemLp (fun x => f₀ (x, t)) 2 volume then h.toLp _ else 0
  have hT : Measurable T := by
    refine measurable_of_forall_dist fun v => ?_
    have hv : StronglyMeasurable (v : C87.TangentialSpace d → ℂ) := Lp.stronglyMeasurable v
    let D : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖f₀ (x, t) - (v : C87.TangentialSpace d → ℂ) x‖ₑ ^ (2 : ℝ)
    have hD : Measurable D :=
      ((hf₀.measurable.sub (hv.measurable.comp measurable_fst)).enorm.pow_const
        (2 : ℝ)).lintegral_prod_left'
    have heq : (fun t => dist (T t) v) =
        fun t => if L t < ⊤ then (D t ^ (1 / 2 : ℝ)).toReal else dist (0 : C87.L2Rd d) v := by
      funext t
      by_cases ht : MemLp (fun x => f₀ (x, t)) 2 volume
      · rw [if_pos ((hS t).mp ht)]
        simp only [T, dif_pos ht]
        rw [Lp.dist_def, eLpNorm_congr_ae (ht.coeFn_toLp.sub (Filter.EventuallyEq.refl _ _)),
          eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
            ((hslice t).aestronglyMeasurable.sub (Lp.aestronglyMeasurable v)),
          eLpNorm'_eq_lintegral_enorm]
        simp [D]
      · rw [if_neg (fun h => ht ((hS t).mpr h))]
        simp only [T, dif_neg ht]
    rw [heq]
    exact Measurable.ite hSm (hD.pow_const _).ennreal_toReal measurable_const
  have heq : (fun t => sliceTangentialNormSq s (fun x => f₀ (x, t))) =
      fun t => if L t < ⊤ then C87.sobolevNormSqL2 s (T t) else ⊤ := by
    funext t
    rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
    by_cases ht : MemLp (fun x => f₀ (x, t)) 2 volume
    · rw [if_pos ((hS t).mp ht)]
      simp only [C87.sobolevNormSqFn, T, dif_pos ht]
    · rw [if_neg (fun h => ht ((hS t).mpr h))]
      simp only [C87.sobolevNormSqFn, dif_neg ht]
  rw [heq]
  exact Measurable.ite hSm (hΦm.comp hT) measurable_const

end Measurability

/-- Tangential Bessel shift (used by c83:aux:W9-fourier-basic, step (1)):
`|||Λ^{σ₁} f|||_m = |||f|||_{m+σ₁}` for `f ∈ L²(ℍ)` with `|||f|||_{σ₁} < ⊤`. -/
theorem tangentialBessel_norm_shift {n : ℕ} (m σ₁ : ℝ) :
    ∀ f : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      scalarTangentialNorm σ₁ f < ⊤ →
        scalarTangentialNorm m (tangentialBessel σ₁ f) = scalarTangentialNorm (m + σ₁) f := by
  intro f hf hσ
  have hset : HalfSpace n =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
    ext y
    simp [C87.halfSpaceClosed]
  have hμ : MeasureTheory.volume.restrict (HalfSpace n) =
      (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_univ]
  rw [hμ] at hf
  set ν : Measure ℝ := volume.restrict (Set.Iic (0 : ℝ)) with hν
  -- a strongly measurable representative and a.e. equality of slices
  have hfm := hf.aestronglyMeasurable
  set f₀ := hfm.mk f with hf₀
  have hff₀ : f =ᵐ[(volume : Measure (C87.TangentialSpace (2 * n - 1))).prod ν] f₀ :=
    hfm.ae_eq_mk
  have hswap : (fun p : ℝ × C87.TangentialSpace (2 * n - 1) => f p.swap) =ᵐ[ν.prod volume]
      fun p => f₀ p.swap :=
    (Measure.measurePreserving_swap (μ := ν)
      (ν := (volume : Measure (C87.TangentialSpace (2 * n - 1))))).quasiMeasurePreserving.ae_eq_comp
      hff₀
  have hslices : ∀ᵐ t ∂ν, (fun x => f (x, t)) =ᵐ[volume] fun x => f₀ (x, t) :=
    Measure.ae_ae_eq_curry_of_prod hswap
  -- finiteness of the slice norms
  have hsq : scalarTangentialNormSq σ₁ f < ⊤ := by
    have h2 := sq_scalarTangentialNorm σ₁ f
    rw [← h2]
    exact ENNReal.pow_lt_top hσ
  have hF₀m := measurable_sliceTangentialNormSq σ₁ hfm.stronglyMeasurable_mk
  have hint : ∫⁻ t, sliceTangentialNormSq σ₁ (fun x => f₀ (x, t)) ∂ν < ⊤ := by
    have : ∫⁻ t, sliceTangentialNormSq σ₁ (fun x => f₀ (x, t)) ∂ν =
        scalarTangentialNormSq σ₁ f := by
      unfold scalarTangentialNormSq
      refine lintegral_congr_ae ?_
      filter_upwards [hslices] with t ht
      exact (sliceTangentialNormSq_congr_ae σ₁ ht).symm
    rw [this]
    exact hsq
  have hfin : ∀ᵐ t ∂ν, sliceTangentialNormSq σ₁ (fun x => f (x, t)) < ⊤ := by
    filter_upwards [ae_lt_top hF₀m hint.ne, hslices] with t ht hts
    rwa [sliceTangentialNormSq_congr_ae σ₁ hts]
  have hSq : scalarTangentialNormSq m (tangentialBessel σ₁ f) =
      scalarTangentialNormSq (m + σ₁) f := by
    unfold scalarTangentialNormSq
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with t ht
    have e : (fun x' => tangentialBessel σ₁ f (x', t)) = sliceBessel σ₁ (fun x' => f (x', t)) := by
      funext x'
      rfl
    rw [e]
    exact sliceTangentialNormSq_sliceBessel m ht
  unfold scalarTangentialNorm
  rw [hSq]

end Catlin.Standard.FourierSobolev.W9FourierBasicShift
