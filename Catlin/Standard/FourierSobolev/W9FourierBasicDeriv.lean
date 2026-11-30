import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.FourierSobolev.FourierL2

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicDeriv

Tangential derivative bounds for the W9 tangential Sobolev norm on `C_c^∞(ℍ)`
(blueprint `c83:aux:W9-fourier-basic` (1), last clause):
`|||∂_i f|||_{m-1} ≤ |||f|||_m` and `‖∂^γ f‖_{L²(ℍ)} ≤ |||f|||_{|γ|}`.

## Method

Only the slices `t < 0` matter (`{t = 0}` is null). For `t < 0` the slice `x' ↦ f(x', t)` is
`C^∞` with compact support, the half-space partials agree with the plain partials there, and the
tangential partials of `f` restrict to the coordinate partials of the slice. The Fourier transform
of `∂_i g` is `i ξ_i ĝ`, and `|ξ_i|² (1 + |ξ|²)^{s} ≤ (1 + |ξ|²)^{s + 1}`; iterating gives the
multi-index bound, and slicewise Plancherel plus Tonelli bound the flat norm.

## Main declarations

* `tangentialDeriv_bounds`: the bounds as consumed by `Catlin.C83.W9.fourierBasic`.
-/

set_option autoImplicit false

open Catlin Catlin.C83.W9
open scoped ContDiff ENNReal

namespace Catlin.Standard.FourierSobolev.W9FourierBasicDeriv

open MeasureTheory

section Slice

variable {d : ℕ}

/-- Fourier transform of a coordinate partial derivative of a `C_c^∞` function:
`ℱ(∂_i g)(ξ) = i ξ_i ℱ g(ξ)`. -/
theorem fourierIntegralRd_fderiv_single {g : C87.TangentialSpace d → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (i : Fin d)
    (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) ξ =
      Complex.I * (ξ i : ℂ) * C87.fourierIntegralRd g ξ := by
  have h := Catlin.Standard.FourierSobolev.unitaryFourierIntegral_fderiv_single_of_compactSupport
    hsm hsupp i ξ
  have heq : ∀ f : C87.TangentialSpace d → ℂ,
      C87.fourierIntegralRd f ξ = Catlin.Standard.FourierSobolev.unitaryFourierIntegral f ξ := by
    intro f
    simp only [C87.fourierIntegralRd, Catlin.Standard.FourierSobolev.unitaryFourierIntegral,
      finrank_euclideanSpace_fin, C87.fourierScale, Catlin.Standard.FourierSobolev.unitaryScale]
  rw [heq, heq, h]

/-- On `C_c^∞(ℝ^d)` the `L²` Fourier transform is a.e. the classical integral. -/
theorem fourier_toLp_ae {g : C87.TangentialSpace d → ℂ} (hsm : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (hg : MemLp g 2 volume) :
    (C87.fourier d (hg.toLp g) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      C87.fourierIntegralRd g := by
  let S := hsupp.toSchwartzMap hsm
  have h1 : hg.toLp g = S.toLp 2 volume := rfl
  rw [h1, C87.toLp_fourierSchwartz]
  filter_upwards [(C87.fourierSchwartz d S).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, C87.fourierSchwartz_apply_eq_integral]
  rfl

/-- The slice norm of a `C_c^∞` function through the classical Fourier integral. -/
theorem sliceTangentialNormSq_eq_of_contDiff {g : C87.TangentialSpace d → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (s : ℝ) :
    sliceTangentialNormSq s g =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖C87.fourierIntegralRd g ξ‖ ^ 2) := by
  have hg : MemLp g 2 volume := hsm.continuous.memLp_of_hasCompactSupport hsupp
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
  unfold C87.sobolevNormSqFn C87.sobolevNormSqL2
  simp only [hg, ↓reduceDIte]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_toLp_ae hsm hsupp hg] with ξ hξ
  have hjb : C87.japaneseBracket ξ ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
    have harg : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
    unfold C87.japaneseBracket
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul harg]
    congr 1
    ring
  rw [hξ, hjb]

/-- One coordinate derivative costs one order: `|||∂_i g|||_s² ≤ |||g|||_{s+1}²` on `C_c^∞(ℝ^d)`. -/
theorem sliceTangentialNormSq_fderiv_le {g : C87.TangentialSpace d → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (i : Fin d) (s : ℝ) :
    sliceTangentialNormSq s (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) ≤
      sliceTangentialNormSq (s + 1) g := by
  have hsm' : ContDiff ℝ ∞ (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (contDiff_infty_iff_fderiv.mp hsm).2.clm_apply contDiff_const
  have hsupp' : HasCompactSupport (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    hsupp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  rw [sliceTangentialNormSq_eq_of_contDiff hsm' hsupp', sliceTangentialNormSq_eq_of_contDiff hsm hsupp]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  rw [fourierIntegralRd_fderiv_single hsm hsupp]
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hξi : (ξ i) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    have h1 : ‖ξ i‖ ^ 2 ≤ ∑ j, ‖ξ j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
    linarith
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.rpow_add hpos, Real.rpow_one, mul_assoc ((1 + ‖ξ‖ ^ 2) ^ s)]
  gcongr

end Slice

section HalfSpace

variable {d : ℕ}

/-- `C^∞` on the open half-space `{t < 0}` and vanishing there outside a compact set. -/
def GoodOpen (h : C87.TangentialSpace d × ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ h (C87.halfSpaceOpen d) ∧
    ∃ K : Set (C87.TangentialSpace d × ℝ), IsCompact K ∧
      ∀ y ∈ C87.halfSpaceOpen d, y ∉ K → h y = 0

theorem GoodOpen.partialTangential {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h)
    (i : Fin d) : GoodOpen (C87.partialTangential i h) := by
  obtain ⟨hs, K, hK, hz⟩ := hh
  have hopen := C87.isOpen_halfSpaceOpen d
  refine ⟨?_, K, hK, fun y hy hyK => ?_⟩
  · exact ((contDiffOn_infty_iff_fderiv_of_isOpen hopen).mp hs).2.clm_apply contDiffOn_const
  · have hev : h =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hy, hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz1 hz2
      exact hz z hz1 hz2
    simp [C87.partialTangential, hev.fderiv_eq]

theorem GoodOpen.iterate {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h) (i : Fin d)
    (k : ℕ) : GoodOpen ((C87.partialTangential i)^[k] h) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.partialTangential i

theorem GoodOpen.foldr (γ : Fin d → ℕ) (l : List (Fin d)) {h : C87.TangentialSpace d × ℝ → ℂ}
    (hh : GoodOpen h) :
    GoodOpen (l.foldr (fun i g => (C87.partialTangential i)^[γ i] g) h) := by
  induction l with
  | nil => exact hh
  | cons a l ih => exact ih.iterate a (γ a)

theorem GoodOpen.slice_contDiff {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h)
    {t : ℝ} (ht : t < 0) : ContDiff ℝ ∞ (fun x : C87.TangentialSpace d => h (x, t)) :=
  hh.1.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ht)

theorem GoodOpen.slice_hasCompactSupport {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h)
    {t : ℝ} (ht : t < 0) : HasCompactSupport (fun x : C87.TangentialSpace d => h (x, t)) := by
  obtain ⟨-, K, hK, hz⟩ := hh
  exact HasCompactSupport.intro (hK.image continuous_fst)
    fun x hx => hz (x, t) ht fun hxK => hx ⟨(x, t), hxK, rfl⟩

theorem GoodOpen.slice_partialTangential {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h)
    (i : Fin d) {t : ℝ} (ht : t < 0) (x : C87.TangentialSpace d) :
    C87.partialTangential i h (x, t) =
      fderiv ℝ (fun x' : C87.TangentialSpace d => h (x', t)) x (EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ h (x, t) :=
    (hh.1.differentiableOn (by simp)).differentiableAt
      ((C87.isOpen_halfSpaceOpen d).mem_nhds (show (x, t) ∈ C87.halfSpaceOpen d from ht))
  have hin : HasFDerivAt (fun x' : C87.TangentialSpace d => ((x', t) : C87.TangentialSpace d × ℝ))
      ((ContinuousLinearMap.id ℝ (C87.TangentialSpace d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hcomp := (hd.hasFDerivAt.comp x hin).fderiv
  rw [show (fun x' : C87.TangentialSpace d => h (x', t)) = h ∘ fun x' => (x', t) from rfl, hcomp]
  simp [C87.partialTangential, C87.tangentialUnit]

theorem GoodOpen.sliceNorm_partialTangential_le {h : C87.TangentialSpace d × ℝ → ℂ}
    (hh : GoodOpen h) (i : Fin d) {t : ℝ} (ht : t < 0) (s : ℝ) :
    sliceTangentialNormSq s (fun x => C87.partialTangential i h (x, t)) ≤
      sliceTangentialNormSq (s + 1) (fun x => h (x, t)) := by
  rw [show (fun x => C87.partialTangential i h (x, t)) =
      fun x => fderiv ℝ (fun x' => h (x', t)) x (EuclideanSpace.single i 1) from
    funext (hh.slice_partialTangential i ht)]
  exact sliceTangentialNormSq_fderiv_le (hh.slice_contDiff ht) (hh.slice_hasCompactSupport ht) i s

theorem GoodOpen.sliceNorm_iterate_le {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h)
    (i : Fin d) {t : ℝ} (ht : t < 0) (k : ℕ) (s : ℝ) :
    sliceTangentialNormSq s (fun x => (C87.partialTangential i)^[k] h (x, t)) ≤
      sliceTangentialNormSq (s + k) (fun x => h (x, t)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ((hh.iterate i k).sliceNorm_partialTangential_le i ht s).trans ?_
    convert ih (s + 1) using 2
    push_cast
    ring

theorem GoodOpen.sliceNorm_foldr_le (γ : Fin d → ℕ) (l : List (Fin d))
    {h : C87.TangentialSpace d × ℝ → ℂ} (hh : GoodOpen h) {t : ℝ} (ht : t < 0) (s : ℝ) :
    sliceTangentialNormSq s
        (fun x => l.foldr (fun i g => (C87.partialTangential i)^[γ i] g) h (x, t)) ≤
      sliceTangentialNormSq (s + ((l.map γ).sum : ℕ)) (fun x => h (x, t)) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    refine ((hh.foldr γ l).sliceNorm_iterate_le a ht (γ a) s).trans ?_
    convert ih (s + γ a) using 2
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

/-- Half-space partials of `u` are plain partials of `v` on `{t < 0}` when `u = v` there. -/
theorem eqOn_partialTangentialH {u v : C87.TangentialSpace d × ℝ → ℂ}
    (huv : Set.EqOn u v (C87.halfSpaceOpen d)) (i : Fin d) :
    Set.EqOn (partialTangentialH i u) (C87.partialTangential i v) (C87.halfSpaceOpen d) := by
  intro y hy
  have hev : u =ᶠ[nhds y] v :=
    Filter.eventuallyEq_of_mem ((C87.isOpen_halfSpaceOpen d).mem_nhds hy) huv
  simp only [partialTangentialH, fderivHalfSpace_eq_of_mem_open u hy, C87.partialTangential,
    hev.fderiv_eq]

theorem eqOn_iterate_partialTangentialH {u v : C87.TangentialSpace d × ℝ → ℂ}
    (huv : Set.EqOn u v (C87.halfSpaceOpen d)) (i : Fin d) (k : ℕ) :
    Set.EqOn ((partialTangentialH i)^[k] u) ((C87.partialTangential i)^[k] v)
      (C87.halfSpaceOpen d) := by
  induction k with
  | zero => exact huv
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eqOn_partialTangentialH ih i

theorem eqOn_foldr_partialTangentialH (γ : Fin d → ℕ) (l : List (Fin d))
    (f : C87.TangentialSpace d × ℝ → ℂ) :
    Set.EqOn (l.foldr (fun i h => (partialTangentialH i)^[γ i] h) f)
      (l.foldr (fun i g => (C87.partialTangential i)^[γ i] g) f) (C87.halfSpaceOpen d) := by
  induction l with
  | nil => exact Set.eqOn_refl _ _
  | cons a l ih => exact eqOn_iterate_partialTangentialH ih a (γ a)

end HalfSpace

section Norms

variable {n : ℕ}

/-- `∫⁻ |g|² = ‖g‖_{L²}²` in `ENNReal` form. -/
private theorem lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg, ← ENNReal.rpow_natCast]
  norm_num

/-- Slicewise Plancherel: `|||g|||_0² = ‖g‖_{L²(ℝ^d)}²` for `g ∈ L²(ℝ^d)`. -/
private theorem sliceTangentialNormSq_zero_eq {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    sliceTangentialNormSq 0 g = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
  unfold C87.sobolevNormSqFn C87.sobolevNormSqL2
  simp only [hg, ↓reduceDIte]
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [lintegral_ofReal_norm_sq_eq (Lp.aestronglyMeasurable _),
    lintegral_ofReal_norm_sq_eq hg.aestronglyMeasurable]
  have h1 : eLpNorm (⇑(C87.fourier d (hg.toLp g))) 2 volume = eLpNorm (⇑(hg.toLp g)) 2 volume := by
    rw [← Lp.enorm_def, ← Lp.enorm_def, enorm_eq_nnnorm, enorm_eq_nnnorm,
      LinearIsometryEquiv.nnnorm_map]
  rw [h1, eLpNorm_congr_ae hg.coeFn_toLp]

theorem scalarTangentialNormSq_eq_Iio (s : ℝ) (u : C87.ChartSpace n → ℂ) :
    scalarTangentialNormSq s u =
      ∫⁻ t in Set.Iio (0 : ℝ), sliceTangentialNormSq s (fun x => u (x, t)) := by
  unfold scalarTangentialNormSq
  exact setLIntegral_congr Iio_ae_eq_Iic.symm

/-- Tonelli inequality for the flat norm (no measurability needed). -/
theorem flatNormSqENN_le_iterated (u : C87.ChartSpace n → ℂ) :
    C87.flatNormSqENN u ≤
      ∫⁻ t in Set.Iic (0 : ℝ), ∫⁻ x, ENNReal.ofReal (‖u (x, t)‖ ^ 2) := by
  unfold C87.flatNormSqENN
  have hset : C87.halfSpaceClosed (2 * n - 1) =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
    ext y
    simp [C87.halfSpaceClosed]
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_prod_swap]
  exact lintegral_prod_le _

theorem scalarTangentialNormSq_le_of_eqOn_partialTangential {u h : C87.ChartSpace n → ℂ}
    (hh : GoodOpen h) (i : Fin (2 * n - 1))
    (huv : Set.EqOn u (C87.partialTangential i h) (C87.halfSpaceOpen (2 * n - 1))) (s : ℝ) :
    scalarTangentialNormSq s u ≤ scalarTangentialNormSq (s + 1) h := by
  rw [scalarTangentialNormSq_eq_Iio, scalarTangentialNormSq_eq_Iio]
  refine setLIntegral_mono' measurableSet_Iio fun t ht => ?_
  have hsl : (fun x => u (x, t)) = fun x => C87.partialTangential i h (x, t) :=
    funext fun x => huv (show (x, t) ∈ C87.halfSpaceOpen (2 * n - 1) from ht)
  rw [hsl]
  exact hh.sliceNorm_partialTangential_le i ht s

theorem flatNormSqENN_le_of_eqOn_foldr {u f : C87.ChartSpace n → ℂ} (hf : GoodOpen f)
    (γ : Fin (2 * n - 1) → ℕ)
    (huv : Set.EqOn u
      ((List.finRange (2 * n - 1)).foldr (fun i g => (C87.partialTangential i)^[γ i] g) f)
      (C87.halfSpaceOpen (2 * n - 1))) :
    C87.flatNormSqENN u ≤ scalarTangentialNormSq (tanMultiOrder γ : ℝ) f := by
  refine (flatNormSqENN_le_iterated u).trans ?_
  rw [setLIntegral_congr Iio_ae_eq_Iic.symm, scalarTangentialNormSq_eq_Iio]
  refine setLIntegral_mono' measurableSet_Iio fun t ht => ?_
  have ht' : t < 0 := ht
  have hg := hf.foldr γ (List.finRange (2 * n - 1))
  have hord : tanMultiOrder γ = ((List.finRange (2 * n - 1)).map γ).sum := by
    rw [tanMultiOrder, Fin.sum_univ_def]
  calc ∫⁻ x, ENNReal.ofReal (‖u (x, t)‖ ^ 2)
      = ∫⁻ x, ENNReal.ofReal (‖(List.finRange (2 * n - 1)).foldr
          (fun i g => (C87.partialTangential i)^[γ i] g) f (x, t)‖ ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [huv (show (x, t) ∈ C87.halfSpaceOpen (2 * n - 1) from ht')]
    _ = sliceTangentialNormSq 0 (fun x => (List.finRange (2 * n - 1)).foldr
          (fun i g => (C87.partialTangential i)^[γ i] g) f (x, t)) :=
        (sliceTangentialNormSq_zero_eq
          ((hg.slice_contDiff ht').continuous.memLp_of_hasCompactSupport
            (hg.slice_hasCompactSupport ht'))).symm
    _ ≤ sliceTangentialNormSq (0 + (((List.finRange (2 * n - 1)).map γ).sum : ℕ))
          (fun x => f (x, t)) := hf.sliceNorm_foldr_le γ _ ht' 0
    _ = sliceTangentialNormSq (tanMultiOrder γ : ℝ) (fun x => f (x, t)) := by
        rw [zero_add, hord]

end Norms

/-- Used by c83:aux:W9-fourier-basic, step (1), derivative clause: on `C_c^∞(ℍ)`,
`|||∂_i f|||_{m-1} ≤ |||f|||_m` (half-space and plain partials) and
`‖∂^γ f‖_{L²(ℍ)} ≤ |||f|||_{|γ|}` (half-space and plain iterated partials). -/
theorem tangentialDeriv_bounds {n : ℕ} (m : ℝ) :
  ∀ f : C87.ChartSpace n → ℂ,
    SmoothOnHalfSpaceW9 Set.univ f →
    (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
    (∀ i : Fin (2 * n - 1),
      scalarTangentialNorm (m - 1) (partialTangentialH i f) ≤ scalarTangentialNorm m f ∧
      scalarTangentialNorm (m - 1) (C87.partialTangential i f) ≤ scalarTangentialNorm m f) ∧
    (∀ γ : Fin (2 * n - 1) → ℕ,
      (C87.flatNormSqENN
          ((List.finRange (2 * n - 1)).foldr
            (fun i h => (partialTangentialH i)^[γ i] h) f)) ^ (1 / 2 : ℝ) ≤
        scalarTangentialNorm (tanMultiOrder γ : ℝ) f ∧
      (C87.flatNormSqENN (partialTangentialMidx γ f)) ^ (1 / 2 : ℝ) ≤
        scalarTangentialNorm (tanMultiOrder γ : ℝ) f) := by
  intro f hf hK
  have hg : GoodOpen f := by
    refine ⟨contDiffOn_infty.mpr fun k => ?_, ?_⟩
    · have h1 := (hf k).1
      rwa [Set.univ_inter] at h1
    · obtain ⟨K, hKc, hz⟩ := hK
      exact ⟨K, hKc, fun y hy hyK =>
        hz y (show y.2 ≤ 0 from le_of_lt (show y.2 < 0 from hy)) hyK⟩
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨fun i => ⟨?_, ?_⟩, fun γ => ⟨?_, ?_⟩⟩
  · have h1 := scalarTangentialNormSq_le_of_eqOn_partialTangential hg i
      (eqOn_partialTangentialH (Set.eqOn_refl f _) i) (m - 1)
    rw [sub_add_cancel] at h1
    exact ENNReal.rpow_le_rpow h1 hhalf
  · have h1 := scalarTangentialNormSq_le_of_eqOn_partialTangential hg i
      (Set.eqOn_refl (C87.partialTangential i f) _) (m - 1)
    rw [sub_add_cancel] at h1
    exact ENNReal.rpow_le_rpow h1 hhalf
  · exact ENNReal.rpow_le_rpow
      (flatNormSqENN_le_of_eqOn_foldr hg γ (eqOn_foldr_partialTangentialH γ _ f)) hhalf
  · exact ENNReal.rpow_le_rpow (flatNormSqENN_le_of_eqOn_foldr hg γ (Set.eqOn_refl _ _)) hhalf

end Catlin.Standard.FourierSobolev.W9FourierBasicDeriv
