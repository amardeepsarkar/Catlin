import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.TangentialMultiplier

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicSmooth

Smoothness up to the boundary `t = 0`, uniform derivative bounds, and commutation with
half-space tangential and normal derivatives for the tangential Bessel potential `Λ^s` on
`C_c^∞(ℍ)`.

## Main declarations

* `tangentialBessel_smooth`: `Λ^s` preserves `SmoothOnHalfSpaceW9 Set.univ`, has bounded
  derivatives of every order on `HalfSpaceOpen n` and bounded iterated half-space derivatives on
  `HalfSpace n`, and commutes with iterated `partialNormalH` and `partialTangentialH` on
  `HalfSpace n`.
-/

set_option autoImplicit false

namespace Catlin.Standard.FourierSobolev.W9FourierBasicSmooth

open Catlin Catlin.C83.W9
open MeasureTheory
open scoped ContDiff ENNReal FourierTransform LineDeriv SchwartzMap Topology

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

private theorem exists_schwartz_eqOn_halfSpace {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f)
    (hK : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ G : 𝓢(C87.ChartSpace n, ℂ), Set.EqOn f (G : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F₀, hF₀_cd, hF₀_eq⟩ :=
    Catlin.Standard.FourierSobolev.seeley_prod (smoothHalfSpace_of_smoothOnHalfSpaceW9 hf)
  obtain ⟨K, hKc, hKvan⟩ := hK
  obtain ⟨χ, hχ_sm, hχ_supp, -, -, hχ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKc isOpen_univ
      (Set.subset_univ K)
  let F : C87.ChartSpace n → ℂ := fun y => (χ y : ℂ) * F₀ y
  have hF_sm : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hχ_sm).mul hF₀_cd
  have hF_supp : HasCompactSupport F := (hχ_supp.comp_left Complex.ofReal_zero).mul_right
  refine ⟨hF_supp.toSchwartzMap hF_sm, fun y hy => ?_⟩
  have hy' : y ∈ Set.univ ×ˢ Set.Iic (0 : ℝ) := ⟨Set.mem_univ _, hy⟩
  have hF₀y : F₀ y = f y := hF₀_eq hy'
  change f y = (χ y : ℂ) * F₀ y
  by_cases hyK : y ∈ K
  · rw [hχ_one y hyK, hF₀y, Complex.ofReal_one, one_mul]
  · have hfy : f y = 0 := hKvan y hy hyK
    rw [hF₀y, hfy, mul_zero]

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

private theorem tangentialBessel_schwartz {n : ℕ} (s : ℝ)
    (G : 𝓢(C87.ChartSpace n, ℂ)) :
    tangentialBessel s (G : C87.ChartSpace n → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) G : C87.ChartSpace n → ℂ) := by
  funext ⟨x', t⟩
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  let gt : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
      (C87.TangentialSpace (2 * n - 1)) t G
  have hgt : (gt : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x => G (x, t) := rfl
  change sliceBessel s (fun x => G (x, t)) x' =
    (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
      (besselSymbol s) G : C87.ChartSpace n → ℂ) (x', t)
  rw [← hgt, sliceBessel_eq_unitaryFourierMultCLM s gt,
    ← Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
      hm G t]
  rfl

private theorem tangentialBessel_eqOn_tangentialMultCLM {n : ℕ} (s : ℝ)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (tangentialBessel s h)
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) H : C87.ChartSpace n → ℂ)
      (HalfSpace n) :=
  (eqOn_tangentialBessel_halfSpace s heq).trans fun y _ => by
    rw [tangentialBessel_schwartz]

private theorem smoothOnHalfSpaceW9_of_eqOn_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {U : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (U : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    SmoothOnHalfSpaceW9 Set.univ h := by
  intro k
  have hU : ContDiff ℝ ∞ (U : C87.ChartSpace n → ℂ) := U.smooth ⊤
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = HalfSpaceOpen n := Set.univ_inter _
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) = HalfSpace n := by
    rw [Set.univ_inter, closure_halfSpaceOpen_eq_closed (2 * n - 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hopen]
    exact ((hU.of_le (by simp)).contDiffOn).congr fun y hy =>
      heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hy)
  · rw [hclosed]
    exact hU.continuous.continuousOn.congr fun y hy => heq hy
  · intro m _ _
    refine ⟨iteratedFDeriv ℝ m (U : C87.ChartSpace n → ℂ), ?_, fun y hy => ?_⟩
    · exact (hU.continuous_iteratedFDeriv (by simp)).continuousOn
    · rw [hopen] at hy
      have hev : (U : C87.ChartSpace n → ℂ) =ᶠ[𝓝 y] h :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨HalfSpaceOpen n, (C87.isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy,
            fun z hz => (heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hz)).symm⟩
      exact (hev.iteratedFDeriv ℝ m).eq_of_nhds

private theorem iteratedFDeriv_bound_of_eqOn_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {U : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (U : C87.ChartSpace n → ℂ) (HalfSpace n)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ HalfSpaceOpen n, ‖iteratedFDeriv ℝ k h y‖ ≤ B := by
  refine ⟨SchwartzMap.seminorm ℝ 0 k U, apply_nonneg _ _, fun y hy => ?_⟩
  have hev : h =ᶠ[𝓝 y] (U : C87.ChartSpace n → ℂ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨HalfSpaceOpen n, (C87.isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy,
        fun z hz => heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hz)⟩
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa using SchwartzMap.le_seminorm ℝ 0 k U y

private noncomputable def schwartzDiffOp {n : ℕ}
    (a : ℕ) (β : Fin (2 * n - 1) → ℕ) (H : 𝓢(C87.ChartSpace n, ℂ)) :
    𝓢(C87.ChartSpace n, ℂ) :=
  (LineDeriv.lineDerivOp ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)))^[a]
    ((List.finRange (2 * n - 1)).foldr
      (fun i S => (LineDeriv.lineDerivOp (C87.tangentialUnit i))^[β i] S) H)

private theorem eqOn_fderivHalfSpace_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n))
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    fderivHalfSpace h y = fderiv ℝ (H : C87.ChartSpace n → ℂ) y :=
  fderivHalfSpace_eq_of_ext isOpen_univ (H.smooth 1).contDiffOn
    (fun _ hz => (heq hz.2).symm) (Set.mem_univ y) hy

private theorem eqOn_partialTangentialH_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) (i : Fin (2 * n - 1)) :
    Set.EqOn (partialTangentialH i h)
      ((∂_{C87.tangentialUnit i} H : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
  intro y hy
  simp only [partialTangentialH, eqOn_fderivHalfSpace_schwartz heq hy]
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (C87.tangentialUnit i) H y).symm

private theorem eqOn_partialNormalH_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (partialNormalH h)
      ((∂_{((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ))} H :
        𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
  intro y hy
  simp only [partialNormalH, eqOn_fderivHalfSpace_schwartz heq hy]
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv
    ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)) H y).symm

private theorem eqOn_iterate_partialTangentialH_schwartz {n : ℕ} (i : Fin (2 * n - 1)) (k : ℕ)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn ((partialTangentialH i)^[k] h)
      ((((LineDeriv.lineDerivOp (C87.tangentialUnit i))^[k] H :
        𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ))
      (HalfSpace n) := by
  induction k generalizing h H with
  | zero => exact heq
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact eqOn_partialTangentialH_schwartz (ih heq) i

private theorem eqOn_foldr_partialTangentialH_schwartz {n : ℕ}
    (β : Fin (2 * n - 1) → ℕ) (l : List (Fin (2 * n - 1)))
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn
      (l.foldr (fun i g => (partialTangentialH i)^[β i] g) h)
      (((l.foldr (fun i S => (LineDeriv.lineDerivOp (C87.tangentialUnit i))^[β i] S) H :
        𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ))
      (HalfSpace n) := by
  induction l with
  | nil => exact heq
  | cons i l ih =>
      simp only [List.foldr_cons]
      exact eqOn_iterate_partialTangentialH_schwartz i (β i) ih

private theorem eqOn_iterate_partialNormalH_schwartz {n : ℕ} (a : ℕ)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn ((partialNormalH)^[a] h)
      ((((LineDeriv.lineDerivOp ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)))^[a] H :
        𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ))
      (HalfSpace n) := by
  induction a generalizing h H with
  | zero => exact heq
  | succ a ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact eqOn_partialNormalH_schwartz (ih heq)

private theorem eqOn_diffOp_schwartz {n : ℕ} (a : ℕ) (β : Fin (2 * n - 1) → ℕ)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn
      ((partialNormalH)^[a]
        ((List.finRange (2 * n - 1)).foldr
          (fun i g => (partialTangentialH i)^[β i] g) h))
      (schwartzDiffOp a β H : C87.ChartSpace n → ℂ)
      (HalfSpace n) :=
  eqOn_iterate_partialNormalH_schwartz a (eqOn_foldr_partialTangentialH_schwartz β _ heq)

private theorem iterate_lineDerivOp_tangentialMultCLM {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : m.HasTemperateGrowth)
    (v : C87.ChartSpace n) (k : ℕ) (G : 𝓢(C87.ChartSpace n, ℂ)) :
    (LineDeriv.lineDerivOp v)^[k]
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m G) =
      Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m
        ((LineDeriv.lineDerivOp v)^[k] G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Catlin.Standard.FourierSobolev.TangentialMultiplier.lineDerivOp_tangentialMultCLM hm]

private theorem foldr_lineDerivOp_tangentialMultCLM {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : m.HasTemperateGrowth)
    (β : Fin (2 * n - 1) → ℕ) (l : List (Fin (2 * n - 1)))
    (G : 𝓢(C87.ChartSpace n, ℂ)) :
    l.foldr (fun i S => (LineDeriv.lineDerivOp (C87.tangentialUnit i))^[β i] S)
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m G) =
      Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m
        (l.foldr (fun i S => (LineDeriv.lineDerivOp (C87.tangentialUnit i))^[β i] S) G) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [List.foldr_cons, ih,
        iterate_lineDerivOp_tangentialMultCLM hm (C87.tangentialUnit i) (β i)]

private theorem schwartzDiffOp_tangentialMultCLM {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : m.HasTemperateGrowth)
    (a : ℕ) (β : Fin (2 * n - 1) → ℕ) (G : 𝓢(C87.ChartSpace n, ℂ)) :
    schwartzDiffOp a β
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m G) =
      Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM m
        (schwartzDiffOp a β G) := by
  unfold schwartzDiffOp
  rw [foldr_lineDerivOp_tangentialMultCLM hm,
    iterate_lineDerivOp_tangentialMultCLM hm]

/-- Smoothness up to `t = 0`, uniform derivative bounds on `HalfSpaceOpen n` and `HalfSpace n`,
and commutation of `tangentialBessel s` with iterated half-space derivatives on `C_c^∞(ℍ)`. -/
theorem tangentialBessel_smooth {n : ℕ} (s : ℝ) :
  ∀ f : C87.ChartSpace n → ℂ,
    SmoothOnHalfSpaceW9 Set.univ f →
    (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
    SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s f) ∧
    (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ HalfSpaceOpen n, ‖iteratedFDeriv ℝ k (tangentialBessel s f) y‖ ≤ B) ∧
    (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ HalfSpace n,
        ‖(partialNormalH)^[a]
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)) y‖ ≤ B) ∧
    (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ),
      Set.EqOn
        ((partialNormalH)^[a]
          ((List.finRange (2 * n - 1)).foldr
            (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)))
        (tangentialBessel s
          ((partialNormalH)^[a]
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[β i] h) f)))
        (HalfSpace n)) := by
  intro f hf hK
  obtain ⟨G, hG_eq⟩ := exists_schwartz_eqOn_halfSpace hf hK
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  let U : 𝓢(C87.ChartSpace n, ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM (besselSymbol s) G
  have hΛ_eq : Set.EqOn (tangentialBessel s f) (U : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    tangentialBessel_eqOn_tangentialMultCLM s hG_eq
  refine ⟨smoothOnHalfSpaceW9_of_eqOn_schwartz hΛ_eq,
    iteratedFDeriv_bound_of_eqOn_schwartz hΛ_eq, ?_, ?_⟩
  · intro a β
    have hD_eq := eqOn_diffOp_schwartz a β hΛ_eq
    refine ⟨SchwartzMap.seminorm ℝ 0 0 (schwartzDiffOp a β U), apply_nonneg _ _, fun y hy => ?_⟩
    rw [hD_eq hy]
    simpa using SchwartzMap.norm_le_seminorm ℝ (schwartzDiffOp a β U) y
  · intro a β y hy
    have hL := eqOn_diffOp_schwartz a β hΛ_eq hy
    have hR := tangentialBessel_eqOn_tangentialMultCLM s (eqOn_diffOp_schwartz a β hG_eq) hy
    rw [hL, hR]
    change (schwartzDiffOp a β U : C87.ChartSpace n → ℂ) y = _
    dsimp only [U]
    rw [schwartzDiffOp_tangentialMultCLM hm]

end Catlin.Standard.FourierSobolev.W9FourierBasicSmooth
