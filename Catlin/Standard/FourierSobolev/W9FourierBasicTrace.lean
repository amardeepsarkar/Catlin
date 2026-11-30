import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9FourierBasicShift

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicTrace

Boundary trace Fourier multiplier formula for the tangential Bessel potential `Λ^s` on `C_c^∞(ℍ)`:
for `f` smooth up to `t = 0` on `ℍ = { (x', t) | t ≤ 0 }` and compactly supported on `ℍ`, the
boundary slice `x' ↦ f (x', 0)` lies in `C_c^∞(ℝ^{2n-1})`, `sliceBessel s` acts as a Schwartz
Fourier multiplier, and
`fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' = besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ'`
everywhere (with the corresponding a.e. equality for `partialFourier`).
-/

set_option autoImplicit false

namespace Catlin.Standard.FourierSobolev.W9FourierBasicTrace

open Catlin Catlin.C83.W9
open MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

private theorem smoothHalfSpace_of_smoothOnHalfSpaceW9 {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y
    simp [C87.halfSpaceOpen]
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
      Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
    ext y
    simp [C87.halfSpaceClosed]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hopen]
  · rwa [← hclosed]
  · intro m hm1 hmk
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, ?_, ?_⟩
    · rwa [← hclosed]
    · intro y hy
      exact hDm_eq y (hopen ▸ hy)

private theorem contDiff_boundarySlice {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', 0)) := by
  obtain ⟨F, hF_cd, hF_eq⟩ :=
    Catlin.Standard.FourierSobolev.seeley_prod (smoothHalfSpace_of_smoothOnHalfSpaceW9 hf)
  have hfun : (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', 0)) =
      fun x' => F (x', (0 : ℝ)) := by
    funext x'
    exact (hF_eq ⟨Set.mem_univ x', Set.mem_Iic.mpr le_rfl⟩).symm
  rw [hfun]
  exact hF_cd.comp (contDiff_id.prodMk contDiff_const)

private theorem hasCompactSupport_boundarySlice {n : ℕ}
    {f : C87.ChartSpace n → ℂ}
    (hK : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', 0)) := by
  obtain ⟨K, hKc, hKvan⟩ := hK
  refine HasCompactSupport.intro (hKc.image continuous_fst) fun x' hx' => ?_
  refine hKvan (x', 0) (show (0 : ℝ) ≤ 0 from le_rfl) fun hmem => hx' ?_
  exact ⟨(x', 0), hmem, rfl⟩

private theorem hasTemperateGrowth_besselSymbol {d : ℕ} (s : ℝ) :
    (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth := by
  have h :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow
      (H := C87.TangentialSpace d) s
  have heq : (besselSymbol s : C87.TangentialSpace d → ℂ) =
      fun ξ => ((Catlin.Standard.FourierSobolev.TangentialMultiplier.japaneseBracket' ξ ^ s :
        ℝ) : ℂ) := by
    funext ξ
    exact besselSymbol_eq_japaneseBracket s ξ
  rwa [heq]

private theorem fourierIntegralRd_eq_unitary {d : ℕ}
    (g : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd g ξ =
      Catlin.Standard.FourierSobolev.unitaryFourierIntegral g ξ := by
  unfold C87.fourierIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private theorem fourierInvIntegralRd_eq_unitary {d : ℕ}
    (h : C87.TangentialSpace d → ℂ) (x : C87.TangentialSpace d) :
    C87.fourierInvIntegralRd h x =
      Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral h x := by
  unfold C87.fourierInvIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private theorem sliceBessel_eq_unitaryFourierMultCLM {d : ℕ} (s : ℝ)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) :
    sliceBessel s (gS : C87.TangentialSpace d → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM
        (besselSymbol s) gS : C87.TangentialSpace d → ℂ) := by
  classical
  have hg2 : MemLp (gS : C87.TangentialSpace d → ℂ) 2 volume := gS.memLp 2
  have hg1 : Integrable (gS : C87.TangentialSpace d → ℂ) volume := gS.integrable
  have hm : (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  let hS : 𝓢(C87.TangentialSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (C87.fourierSchwartz d gS)
  have hSeq : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      (hS : C87.TangentialSpace d → ℂ) := by
    funext ξ
    change besselSymbol s ξ * C87.fourierIntegralRd (fun x => gS x) ξ = hS ξ
    rw [← C87.fourierSchwartz_apply_eq_integral gS ξ]
    simp [hS, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hh1 : Integrable (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ)
      volume := by
    rw [hSeq]
    exact hS.integrable
  funext x'
  unfold sliceBessel
  simp only [hg2, ↓reduceDIte, hg1, hh1, and_self, ↓reduceIte]
  rw [fourierInvIntegralRd_eq_unitary]
  have h1 : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      fun ξ => besselSymbol s ξ *
        Catlin.Standard.FourierSobolev.unitaryFourierIntegral (gS : _ → ℂ) ξ := by
    funext ξ
    rw [fourierIntegralRd_eq_unitary]
  rw [h1]
  exact Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultFn_schwartz
    hm gS x'

private theorem fourierIntegralRd_unitaryFourierMultCLM {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) (ξ' : C87.TangentialSpace d) :
    C87.fourierIntegralRd
        ((Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM m gS :
          𝓢(C87.TangentialSpace d, ℂ)) : C87.TangentialSpace d → ℂ) ξ' =
      m ξ' * C87.fourierIntegralRd (gS : C87.TangentialSpace d → ℂ) ξ' := by
  let uS := Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM m gS
  rw [← C87.fourierSchwartz_apply_eq_integral uS ξ',
    ← C87.fourierSchwartz_apply_eq_integral gS ξ']
  simp only [C87.fourierSchwartz, ContinuousLinearEquiv.trans_apply,
    FourierTransform.fourierCLE_apply, C87.dilationSchwartzCLE_apply]
  have hm' :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm
  have hu_fourier : 𝓕 uS =
      SchwartzMap.smulLeftCLM ℂ (fun η : C87.TangentialSpace d => m ((2 * Real.pi) • η))
        (𝓕 gS) := by
    dsimp [uS, Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM]
    rw [SchwartzMap.fourierMultiplierCLM_apply]
    exact FourierTransform.fourier_fourierInv_eq _
  rw [hu_fourier, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
  ring

private theorem partialFourier_boundary_ae_eq_fourierHatIntegral {n : ℕ}
    {F : C87.ChartSpace n → ℂ}
    (h1 : Integrable (fun x' => F (x', 0)) volume)
    (h2 : MemLp (fun x' => F (x', 0)) 2 volume) :
    (fun ξ' : C87.TangentialSpace (2 * n - 1) => partialFourier F (ξ', 0)) =ᵐ[volume]
      fourierHatIntegral (fun x' => F (x', 0)) := by
  filter_upwards [W9FourierBasicShift.fourier_toLp_ae_eq_fourierIntegralRd h1 h2] with ξ' hξ'
  unfold partialFourier
  simp only [h2, ↓reduceDIte]
  unfold fourierHatL2
  rw [hξ', fourierIntegralRd_eq_scale_mul_fourierHatIntegral, ← mul_assoc]
  have hcancel :
      ((Real.sqrt (2 * Real.pi) : ℂ) ^ (2 * n - 1)) *
        (C87.fourierScale (2 * n - 1) : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold C87.fourierScale
    rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_pow,
      Complex.ofReal_one]
  rw [hcancel, one_mul]

/-- Boundary Fourier multiplier formula for the tangential Bessel potential `Λ^s` on functions
smooth up to `t = 0` on `ℍ` with compact support on `ℍ`. -/
theorem tangentialBessel_boundary_fourier {n : ℕ} (s : ℝ) :
  ∀ f : C87.ChartSpace n → ℂ,
    SmoothOnHalfSpaceW9 Set.univ f →
    (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
    (∀ ξ' : C87.TangentialSpace (2 * n - 1),
      fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' =
        besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ') ∧
    ((fun ξ' : C87.TangentialSpace (2 * n - 1) =>
        partialFourier (tangentialBessel s f) (ξ', 0)) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ' => besselSymbol s ξ' * partialFourier f (ξ', 0)) := by
  intro f hf hK
  have hgsmooth := contDiff_boundarySlice hf
  have hgsupp := hasCompactSupport_boundarySlice hK
  let gS : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) := hgsupp.toSchwartzMap hgsmooth
  have hgeq : (fun x' => f (x', 0)) = (gS : C87.TangentialSpace (2 * n - 1) → ℂ) := rfl
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  let uS : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM
      (besselSymbol s) gS
  have hΛeq : (fun x' => tangentialBessel s f (x', 0)) =
      (uS : C87.TangentialSpace (2 * n - 1) → ℂ) := by
    change sliceBessel s (fun x' => f (x', 0)) = (uS : C87.TangentialSpace (2 * n - 1) → ℂ)
    rw [hgeq]
    exact sliceBessel_eq_unitaryFourierMultCLM s gS
  have hpt : ∀ ξ' : C87.TangentialSpace (2 * n - 1),
      fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' =
        besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ' := by
    intro ξ'
    have hmul := fourierIntegralRd_unitaryFourierMultCLM hm gS ξ'
    rw [← hΛeq, ← hgeq] at hmul
    simp only [fourierIntegralRd_eq_scale_mul_fourierHatIntegral] at hmul
    have hsc : (C87.fourierScale (2 * n - 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (C87.fourierScale_pos (2 * n - 1)).ne'
    have hmul' : (C87.fourierScale (2 * n - 1) : ℂ) *
          fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' =
        (C87.fourierScale (2 * n - 1) : ℂ) *
          (besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ') := by
      rw [hmul]
      ring
    exact mul_left_cancel₀ hsc hmul'
  refine ⟨hpt, ?_⟩
  have hg1 : Integrable (fun x' => f (x', 0)) volume := by
    rw [hgeq]
    exact gS.integrable
  have hg2 : MemLp (fun x' => f (x', 0)) 2 volume := by
    rw [hgeq]
    exact gS.memLp 2
  have hΛ1 : Integrable (fun x' => tangentialBessel s f (x', 0)) volume := by
    rw [hΛeq]
    exact uS.integrable
  have hΛ2 : MemLp (fun x' => tangentialBessel s f (x', 0)) 2 volume := by
    rw [hΛeq]
    exact uS.memLp 2
  filter_upwards [partialFourier_boundary_ae_eq_fourierHatIntegral hΛ1 hΛ2,
    partialFourier_boundary_ae_eq_fourierHatIntegral hg1 hg2] with ξ' hL hR
  rw [hL, hR, hpt ξ']

end Catlin.Standard.FourierSobolev.W9FourierBasicTrace
