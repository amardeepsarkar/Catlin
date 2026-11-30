import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.AmpConsequences
import Catlin.C83.W9c.Commutator
import Catlin.C83.W9c.MultFixed
import Catlin.C83.W9c.Ptestforms
import Catlin.C83.W9c.FourierBasic
import Catlin.C83.W9a.DomAdjoint
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal BigOperators LineDeriv SchwartzMap Topology

namespace Catlin.C83.W9

section Helpers

private noncomputable def genChartD {n p q q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (S_mat : Matrix (FormIdx n p q') (FormIdx n p q) ℂ)
    (D_tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ)
    (D_0 : C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ)
    (f : ChartVec n p q) : ChartVec n p q' :=
  fun a y =>
    (sys.aFn y : ℂ) * S_mat.mulVec (fun b => partialNormalH (f b) y) a +
      (∑ i : Fin (2 * n - 1), (D_tan i y).mulVec (fun b => partialTangentialH i (f b) y) a) +
      (D_0 y).mulVec (fun b => f b y) a

private noncomputable def genCommSymbol {n p q q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (S_mat : Matrix (FormIdx n p q') (FormIdx n p q) ℂ)
    (D_tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ)
    (φ : C87.ChartSpace n → ℝ) :
    C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ :=
  fun y =>
    ((sys.aFn y * C87.partialNormal φ y : ℝ) : ℂ) • S_mat +
      ∑ i : Fin (2 * n - 1), ((C87.partialTangential i φ y : ℝ) : ℂ) • D_tan i y

private structure ChartOpSpec {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) (σ c_s : ℝ) (k : ℕ)
    (ao : ampObjects ac σ) (GammaStar betaStar : ℝ) (q' : ℕ) where
  S_mat : Matrix (FormIdx n p q') (FormIdx n p q) ℂ
  D_tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ
  D_0 : C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ
  card_le : Fintype.card (FormIdx n p q') ≤ ac.dpq
  smooth_D_tan :
    ∀ i a b, ContDiffOn ℝ ∞ (fun y => D_tan i y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
  smooth_D_0 :
    ∀ a b, ContDiffOn ℝ ∞ (fun y => D_0 y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
  beta_Nchi_le :
    ac.betaBracketMatrix c_s (genCommSymbol fs.st.stdSys S_mat D_tan ac.chi) ≤ betaStar
  commSymbol_tildeZeta_mem :
    ∀ N : ℕ, (fun y => (σ : ℂ) • genCommSymbol fs.st.stdSys S_mat D_tan (ao.tildeZetaFn k) y) ∈
      sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  gamma_D0_le : ac.gammaBracketMatrix c_s 0 D_0 ≤ GammaStar
  gamma_Dtan_le : ∀ i, ac.gammaBracketMatrix c_s 0 (D_tan i) ≤ GammaStar
  gamma_aS_le :
    ac.gammaBracketMatrix c_s 0 (fun y => (fs.st.stdSys.aFn y : ℂ) • S_mat) ≤ GammaStar

/-! ### Half-space Schwartz extensions and `Λ^s` linearity/regularity helpers -/

private lemma ac_smoothHalfSpace_of_smoothOnHalfSpaceW9 {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
      Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
    ext y; simp [C87.halfSpaceClosed]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hopen]
  · rwa [← hclosed]
  · intro m hm1 hmk
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, ?_, ?_⟩
    · rwa [← hclosed]
    · intro y hy; exact hDm_eq y (hopen ▸ hy)

private lemma ac_exists_schwartz_eqOn_halfSpace {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f)
    (hK : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ G : 𝓢(C87.ChartSpace n, ℂ), Set.EqOn f (G : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F₀, hF₀_cd, hF₀_eq⟩ :=
    Catlin.Standard.FourierSobolev.seeley_prod (ac_smoothHalfSpace_of_smoothOnHalfSpaceW9 hf)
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
  · rw [hF₀y, hKvan y hy hyK, mul_zero]

private lemma ac_hasTemperateGrowth_besselSymbol {d : ℕ} (s : ℝ) :
    (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth := by
  have h :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow
      (H := C87.TangentialSpace d) s
  have heq : (besselSymbol s : C87.TangentialSpace d → ℂ) =
      fun ξ => ((Catlin.Standard.FourierSobolev.TangentialMultiplier.japaneseBracket' ξ ^ s :
        ℝ) : ℂ) := by
    funext ξ; exact besselSymbol_eq_japaneseBracket s ξ
  rwa [heq]

private lemma ac_fourierIntegralRd_eq_unitary {d : ℕ}
    (g : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd g ξ =
      Catlin.Standard.FourierSobolev.unitaryFourierIntegral g ξ := by
  unfold C87.fourierIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private lemma ac_fourierInvIntegralRd_eq_unitary {d : ℕ}
    (h : C87.TangentialSpace d → ℂ) (x : C87.TangentialSpace d) :
    C87.fourierInvIntegralRd h x =
      Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral h x := by
  unfold C87.fourierInvIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private lemma ac_sliceBessel_eq_unitaryFourierMultCLM {d : ℕ} (s : ℝ)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) :
    sliceBessel s (gS : C87.TangentialSpace d → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM
        (besselSymbol s) gS : C87.TangentialSpace d → ℂ) := by
  classical
  have hg2 : MeasureTheory.MemLp (gS : C87.TangentialSpace d → ℂ) 2 MeasureTheory.volume :=
    gS.memLp 2
  have hg1 : MeasureTheory.Integrable (gS : C87.TangentialSpace d → ℂ) MeasureTheory.volume :=
    gS.integrable
  have hm : (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth :=
    ac_hasTemperateGrowth_besselSymbol s
  let hS : 𝓢(C87.TangentialSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (C87.fourierSchwartz d gS)
  have hSeq : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      (hS : C87.TangentialSpace d → ℂ) := by
    funext ξ
    change besselSymbol s ξ * C87.fourierIntegralRd (fun x => gS x) ξ = hS ξ
    rw [← C87.fourierSchwartz_apply_eq_integral gS ξ]
    simp [hS, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hh1 : MeasureTheory.Integrable
      (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ)
      MeasureTheory.volume := by
    rw [hSeq]; exact hS.integrable
  funext x'
  unfold sliceBessel
  simp only [hg2, ↓reduceDIte, hg1, hh1, and_self, ↓reduceIte]
  rw [ac_fourierInvIntegralRd_eq_unitary]
  have h1 : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      fun ξ => besselSymbol s ξ *
        Catlin.Standard.FourierSobolev.unitaryFourierIntegral (gS : _ → ℂ) ξ := by
    funext ξ; rw [ac_fourierIntegralRd_eq_unitary]
  rw [h1]
  exact Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultFn_schwartz hm gS x'

private lemma ac_tangentialBessel_schwartz {n : ℕ} (s : ℝ)
    (G : 𝓢(C87.ChartSpace n, ℂ)) :
    tangentialBessel s (G : C87.ChartSpace n → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) G : C87.ChartSpace n → ℂ) := by
  funext ⟨x', t⟩
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    ac_hasTemperateGrowth_besselSymbol s
  let gt : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
      (C87.TangentialSpace (2 * n - 1)) t G
  have hgt : (gt : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x => G (x, t) := rfl
  change sliceBessel s (fun x => G (x, t)) x' =
    (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
      (besselSymbol s) G : C87.ChartSpace n → ℂ) (x', t)
  rw [← hgt, ac_sliceBessel_eq_unitaryFourierMultCLM s gt,
    ← Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM hm G t]
  rfl

private lemma ac_tangentialBessel_eqOn_tangentialMultCLM {n : ℕ} (s : ℝ)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (tangentialBessel s h)
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) H : C87.ChartSpace n → ℂ)
      (HalfSpace n) :=
  (eqOn_tangentialBessel_halfSpace s heq).trans fun _ _ => by
    rw [ac_tangentialBessel_schwartz]

private lemma ac_smoothOnHalfSpaceW9_of_eqOn_schwartz {n : ℕ}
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
    exact ((hU.of_le (by simp)).contDiffOn).congr fun _ hy =>
      heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hy)
  · rw [hclosed]
    exact hU.continuous.continuousOn.congr fun _ hy => heq hy
  · intro m _ _
    refine ⟨iteratedFDeriv ℝ m (U : C87.ChartSpace n → ℂ), ?_, fun y hy => ?_⟩
    · exact (hU.continuous_iteratedFDeriv (by simp)).continuousOn
    · rw [hopen] at hy
      have hev : (U : C87.ChartSpace n → ℂ) =ᶠ[𝓝 y] h :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨HalfSpaceOpen n, (C87.isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy,
            fun _ hz => (heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hz)).symm⟩
      exact (hev.iteratedFDeriv ℝ m).eq_of_nhds

private lemma ac_memLp_of_eqOn_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {U : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (U : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have h1 : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))) :=
    inferInstance
  have h2 : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := inferInstance
  have h3 : (MeasureTheory.volume.prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :
        MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    @MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _ _ _
      h1 h2 inferInstance inferInstance inferInstance inferInstance
  have h4 : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure := by
    simpa [MeasureTheory.volume] using h3
  let _ := h4
  have hU : MeasureTheory.MemLp (U : C87.ChartSpace n → ℂ) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    (U.memLp 2).restrict (HalfSpace n)
  refine hU.ae_eq ?_
  filter_upwards [MeasureTheory.ae_restrict_mem
    (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet] with y hy
  exact (heq hy).symm

private lemma ac_memLp_chi_mul {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {h : C87.ChartSpace n → ℂ}
    (hm : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    MeasureTheory.MemLp (fun y => (ac.chi y : ℂ) * h y) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
  refine hm.norm.mono' ((Complex.ofRealCLM.continuous.comp
    ac.smooth_chi.continuous).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ac.chi_nonneg y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ac.chi_le_one y)

private lemma ac_eqOn_fderivHalfSpace_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n))
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    fderivHalfSpace h y = fderiv ℝ (H : C87.ChartSpace n → ℂ) y :=
  fderivHalfSpace_eq_of_ext isOpen_univ (H.smooth 1).contDiffOn
    (fun _ hz => (heq hz.2).symm) (Set.mem_univ y) hy

private lemma ac_eqOn_partialTangentialH_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) (i : Fin (2 * n - 1)) :
    Set.EqOn (partialTangentialH i h)
      ((∂_{C87.tangentialUnit i} H : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
  intro y hy
  simp only [partialTangentialH, ac_eqOn_fderivHalfSpace_schwartz heq hy]
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (C87.tangentialUnit i) H y).symm

private lemma ac_eqOn_partialNormalH_schwartz {n : ℕ}
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (partialNormalH h)
      ((∂_{((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ))} H :
        𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
  intro y hy
  simp only [partialNormalH, ac_eqOn_fderivHalfSpace_schwartz heq hy]
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv
    ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)) H y).symm

private lemma ac_eqOn_mul_schwartz {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb_cd : ContDiff ℝ ∞ b) (hb_cs : HasCompactSupport b)
    {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (fun y => b y * h y)
      ((Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hb_cd hb_cs H : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
  intro y hy
  change b y * h y =
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_cs H y
  rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, heq hy]

private lemma ac_tangentialBessel_sum_eqOn_schwartz {n : ℕ} {ι : Type*} (s : ℝ)
    (t : Finset ι) (f : ι → C87.ChartSpace n → ℂ) (G : ι → 𝓢(C87.ChartSpace n, ℂ))
    (heq : ∀ i ∈ t, Set.EqOn (f i) (G i : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (tangentialBessel s (fun w => ∑ i ∈ t, f i w))
      (fun y => ∑ i ∈ t, tangentialBessel s (f i) y) (HalfSpace n) := by
  let Gsum : 𝓢(C87.ChartSpace n, ℂ) := ∑ i ∈ t, G i
  have hsum_eq : Set.EqOn (fun w => ∑ i ∈ t, f i w) (Gsum : C87.ChartSpace n → ℂ)
      (HalfSpace n) := by
    intro w hw
    change (∑ i ∈ t, f i w) = (∑ i ∈ t, G i) w
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i hi => heq i hi hw
  have hL := ac_tangentialBessel_eqOn_tangentialMultCLM s hsum_eq
  have hR : ∀ i ∈ t, Set.EqOn (tangentialBessel s (f i))
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) (G i) : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun i hi => ac_tangentialBessel_eqOn_tangentialMultCLM s (heq i hi)
  intro y hy
  rw [hL hy]
  have hmap :
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) Gsum : C87.ChartSpace n → ℂ) y =
      ∑ i ∈ t, (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) (G i) : C87.ChartSpace n → ℂ) y := by
    dsimp only [Gsum]
    rw [map_sum, sum_apply]
  rw [hmap]
  exact Finset.sum_congr rfl fun i hi => (hR i hi hy).symm

private lemma ac_tangentialBessel_add_eqOn_schwartz {n : ℕ} (s : ℝ)
    {f₁ f₂ : C87.ChartSpace n → ℂ} {G₁ G₂ : 𝓢(C87.ChartSpace n, ℂ)}
    (heq₁ : Set.EqOn f₁ (G₁ : C87.ChartSpace n → ℂ) (HalfSpace n))
    (heq₂ : Set.EqOn f₂ (G₂ : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (tangentialBessel s (fun w => f₁ w + f₂ w))
      (fun y => tangentialBessel s f₁ y + tangentialBessel s f₂ y) (HalfSpace n) := by
  have hsum := ac_tangentialBessel_sum_eqOn_schwartz s (Finset.univ : Finset Bool)
    (fun b => if b then f₁ else f₂) (fun b => if b then G₁ else G₂)
    (fun b _ => by cases b <;> assumption)
  intro y hy
  have h := hsum hy
  simpa [Fintype.sum_bool] using h

private lemma ac_tangentialBessel_sub_eqOn_schwartz {n : ℕ} (s : ℝ)
    {f₁ f₂ : C87.ChartSpace n → ℂ} {G₁ G₂ : 𝓢(C87.ChartSpace n, ℂ)}
    (heq₁ : Set.EqOn f₁ (G₁ : C87.ChartSpace n → ℂ) (HalfSpace n))
    (heq₂ : Set.EqOn f₂ (G₂ : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    Set.EqOn (tangentialBessel s (fun w => f₁ w - f₂ w))
      (fun y => tangentialBessel s f₁ y - tangentialBessel s f₂ y) (HalfSpace n) := by
  have hneg : Set.EqOn (fun w => -f₂ w) ((-G₂ : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := fun w hw => by
    change -f₂ w = (-G₂) w
    rw [neg_apply, heq₂ hw]
  have hsub_eq : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) :=
    funext fun _ => sub_eq_add_neg _ _
  have hadd := ac_tangentialBessel_add_eqOn_schwartz s heq₁ hneg
  have hneg_R : Set.EqOn (tangentialBessel s (fun w => -f₂ w)) (fun y => -tangentialBessel s f₂ y)
      (HalfSpace n) := by
    have h1 := ac_tangentialBessel_eqOn_tangentialMultCLM s hneg
    have h2 := ac_tangentialBessel_eqOn_tangentialMultCLM s heq₂
    intro y hy
    dsimp only
    rw [h1 hy, map_neg, neg_apply, h2 hy]
  intro y hy
  have hadd_y := hadd hy
  dsimp only at hadd_y
  rw [hsub_eq, hadd_y, hneg_R hy, ← sub_eq_add_neg]

private lemma ac_tangentialBessel_zero_halfSpace {n : ℕ} (s : ℝ) :
    Set.EqOn (tangentialBessel s (0 : C87.ChartSpace n → ℂ)) 0 (HalfSpace n) := by
  have h0 : Set.EqOn (0 : C87.ChartSpace n → ℂ) ((0 : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ)
      (HalfSpace n) := fun _ _ => rfl
  have hL := ac_tangentialBessel_eqOn_tangentialMultCLM s h0
  intro y hy
  rw [hL hy, map_zero]
  rfl

private lemma ac_commBessel_eqOn_schwartz {n : ℕ} (s : ℝ)
    {b : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_cs : HasCompactSupport b)
    {f : C87.ChartSpace n → ℂ} {G : 𝓢(C87.ChartSpace n, ℂ)}
    (heq : Set.EqOn f (G : C87.ChartSpace n → ℂ) (HalfSpace n)) :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (commBessel s b f) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  let clm : 𝓢(C87.ChartSpace n, ℂ) →L[ℂ] 𝓢(C87.ChartSpace n, ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
      (besselSymbol (d := 2 * n - 1) s)
  let U : 𝓢(C87.ChartSpace n, ℂ) :=
    clm (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_cs G) -
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_cs (clm G)
  refine ⟨U, fun y hy => ?_⟩
  have h1 := ac_tangentialBessel_eqOn_tangentialMultCLM s (ac_eqOn_mul_schwartz hb_cd hb_cs heq) hy
  have h2 := ac_tangentialBessel_eqOn_tangentialMultCLM s heq hy
  change tangentialBessel s (fun w => b w * f w) y - b y * tangentialBessel s f y = U y
  rw [h1, h2]
  simp only [U, sub_apply, clm,
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]

private lemma ac_commBesselMatrix_eqOn_schwartz {n p₁ q₁ p₂ q₂ : ℕ} (s : ℝ)
    {B : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ}
    (hB_cd : ∀ a b, ContDiff ℝ ∞ (fun y => B y a b))
    (hB_cs : ∀ a b, HasCompactSupport (fun y => B y a b))
    {f : ChartVec n p₂ q₂} (G : FormIdx n p₂ q₂ → 𝓢(C87.ChartSpace n, ℂ))
    (heq : ∀ b, Set.EqOn (f b) (G b : C87.ChartSpace n → ℂ) (HalfSpace n))
    (a : FormIdx n p₁ q₁) :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (commBesselMatrix s B f a) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  classical
  have hex : ∀ b, ∃ Ub : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (commBessel s (fun w => B w a b) (f b)) (Ub : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => ac_commBessel_eqOn_schwartz s (hB_cd a b) (hB_cs a b) (heq b)
  choose Ub hUb using hex
  refine ⟨∑ b, Ub b, fun y hy => ?_⟩
  change (∑ b, commBessel s (fun w => B w a b) (f b) y) = (∑ b, Ub b) y
  rw [sum_apply]
  exact Finset.sum_congr rfl fun b _ => hUb b hy

/-! ### Norm inequalities (`0 ≤ χ ≤ 1`, `s = 0` triangle inequality, Bessel shift, `L²_g` bridge) -/

private lemma ac_vecTangentialNorm_congr_halfSpace {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ : ChartVec n p' q'} (heq : ∀ a, Set.EqOn (f₁ a) (f₂ a) (HalfSpace n)) :
    vecTangentialNorm s f₁ = vecTangentialNorm s f₂ := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  exact Finset.sum_congr rfl fun a _ => scalarTangentialNormSq_congr_halfSpace s (heq a)

private lemma ac_vecTangentialNorm_mono {n p' q' : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (f : ChartVec n p' q') :
    vecTangentialNorm s₁ f ≤ vecTangentialNorm s₂ f := by
  unfold vecTangentialNorm vecTangentialNormSq
  exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => scalarTangentialNormSq_mono hs (f a))
    (by positivity)

private lemma ac_vecTangentialNorm_chi_mul_le {n p q m p' q' : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) (h : ChartVec n p' q')
    (hm : ∀ a, MeasureTheory.MemLp (h a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    vecTangentialNorm 0 (fun a y => (ac.chi y : ℂ) * h a y) ≤ vecTangentialNorm 0 h := by
  have hm_chi : ∀ a, MeasureTheory.MemLp (fun y => (ac.chi y : ℂ) * h a y) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    fun a => ac_memLp_chi_mul ac (hm a)
  unfold vecTangentialNorm vecTangentialNormSq
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [← ((fourierBasic (n := n) 0 0 0).1 _ (hm_chi a)).2.2.2,
    ← ((fourierBasic (n := n) 0 0 0).1 _ (hm a)).2.2.2]
  unfold C87.flatNormSqENN
  refine MeasureTheory.lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖(ac.chi y : ℂ) * h a y‖ ≤ ‖h a y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ac.chi_nonneg y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ac.chi_le_one y)
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma ac_vecTangentialNorm_zero_neg {n p' q' : ℕ} (f : ChartVec n p' q')
    (hm : ∀ a, MeasureTheory.MemLp (f a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    vecTangentialNorm 0 (-f) = vecTangentialNorm 0 f := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hneg : MeasureTheory.MemLp (fun y => -f a y) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := (hm a).neg
  change scalarTangentialNormSq 0 (fun y => -f a y) = scalarTangentialNormSq 0 (f a)
  rw [← ((fourierBasic (n := n) 0 0 0).1 _ hneg).2.2.2,
    ← ((fourierBasic (n := n) 0 0 0).1 _ (hm a)).2.2.2]
  unfold C87.flatNormSqENN
  congr 1
  funext y
  change ENNReal.ofReal (‖-f a y‖ ^ 2) = ENNReal.ofReal (‖f a y‖ ^ 2)
  rw [norm_neg]

private lemma ac_flatNormSqENN_eq_eLpNorm_sq {n : ℕ} {g : C87.ChartSpace n → ℂ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    C87.flatNormSqENN g =
      MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (HalfSpace n)) ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  unfold C87.flatNormSqENN
  change ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂(MeasureTheory.volume.restrict (HalfSpace n)) = _
  rw [h1, MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    MeasureTheory.eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    ← ENNReal.rpow_natCast]
  norm_num

private lemma ac_vecTangentialNorm_zero_add_le {n p' q' : ℕ}
    {f₁ f₂ : ChartVec n p' q'}
    (hm₁ : ∀ a, MeasureTheory.MemLp (f₁ a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hm₂ : ∀ a, MeasureTheory.MemLp (f₂ a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    vecTangentialNorm 0 (f₁ + f₂) ≤ vecTangentialNorm 0 f₁ + vecTangentialNorm 0 f₂ := by
  let μ := MeasureTheory.volume.restrict (HalfSpace n)
  let x : FormIdx n p' q' → ℝ := fun a => (MeasureTheory.eLpNorm (f₁ a) 2 μ).toReal
  let y : FormIdx n p' q' → ℝ := fun a => (MeasureTheory.eLpNorm (f₂ a) 2 μ).toReal
  have hx_lt : ∀ a, MeasureTheory.eLpNorm (f₁ a) 2 μ < ⊤ := fun a => (hm₁ a).eLpNorm_lt_top
  have hy_lt : ∀ a, MeasureTheory.eLpNorm (f₂ a) 2 μ < ⊤ := fun a => (hm₂ a).eLpNorm_lt_top
  have hx_nn : ∀ a, 0 ≤ x a := fun _ => ENNReal.toReal_nonneg
  have hy_nn : ∀ a, 0 ≤ y a := fun _ => ENNReal.toReal_nonneg
  let A : ℝ := ∑ a, x a ^ 2
  let B : ℝ := ∑ a, y a ^ 2
  let C : ℝ := ∑ a, x a * y a
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun a _ => mul_nonneg (hx_nn a) (hy_nn a)
  have hcs : C ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
    calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC_nn).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B
  have hsum_sq : ∑ a, (x a + y a) ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hexp : ∑ a, (x a + y a) ^ 2 = A + 2 * C + B := by
      calc ∑ a, (x a + y a) ^ 2
          = ∑ a, (x a ^ 2 + 2 * (x a * y a) + y a ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
        _ = A + 2 * C + B := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C]
    have hrhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
      ring_nf; rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    rw [hexp, hrhs]
    linarith
  have hx_eq : ∀ a, MeasureTheory.eLpNorm (f₁ a) 2 μ = ENNReal.ofReal (x a) :=
    fun a => (ENNReal.ofReal_toReal (hx_lt a).ne).symm
  have hy_eq : ∀ a, MeasureTheory.eLpNorm (f₂ a) 2 μ = ENNReal.ofReal (y a) :=
    fun a => (ENNReal.ofReal_toReal (hy_lt a).ne).symm
  have hfb1 : ∀ a, scalarTangentialNormSq 0 (f₁ a) = C87.flatNormSqENN (f₁ a) := fun a =>
    ((fourierBasic (n := n) 0 0 0).1 _ (hm₁ a)).2.2.2.symm
  have hfb2 : ∀ a, scalarTangentialNormSq 0 (f₂ a) = C87.flatNormSqENN (f₂ a) := fun a =>
    ((fourierBasic (n := n) 0 0 0).1 _ (hm₂ a)).2.2.2.symm
  have hsq1 : vecTangentialNormSq 0 f₁ = ENNReal.ofReal A := by
    have he1 : ∀ a, scalarTangentialNormSq 0 (f₁ a) = ENNReal.ofReal (x a ^ 2) := fun a => by
      rw [hfb1 a, ac_flatNormSqENN_eq_eLpNorm_sq (hm₁ a)]
      change MeasureTheory.eLpNorm (f₁ a) 2 μ ^ 2 = _
      rw [hx_eq a, ← ENNReal.ofReal_pow (hx_nn a)]
    unfold vecTangentialNormSq
    simp_rw [he1, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (x a))]
    rfl
  have hsq2 : vecTangentialNormSq 0 f₂ = ENNReal.ofReal B := by
    have he2 : ∀ a, scalarTangentialNormSq 0 (f₂ a) = ENNReal.ofReal (y a ^ 2) := fun a => by
      rw [hfb2 a, ac_flatNormSqENN_eq_eLpNorm_sq (hm₂ a)]
      change MeasureTheory.eLpNorm (f₂ a) 2 μ ^ 2 = _
      rw [hy_eq a, ← ENNReal.ofReal_pow (hy_nn a)]
    unfold vecTangentialNormSq
    simp_rw [he2, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (y a))]
    rfl
  have hsq_sum : vecTangentialNormSq 0 (f₁ + f₂) ≤
      ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
    have hxy_sq : ∀ a,
        (MeasureTheory.eLpNorm (f₁ a) 2 μ + MeasureTheory.eLpNorm (f₂ a) 2 μ) ^ 2 =
          ENNReal.ofReal ((x a + y a) ^ 2) := fun a => by
      rw [hx_eq a, hy_eq a, ← ENNReal.ofReal_add (hx_nn a) (hy_nn a),
        ← ENNReal.ofReal_pow (add_nonneg (hx_nn a) (hy_nn a))]
    unfold vecTangentialNormSq
    calc ∑ a, scalarTangentialNormSq 0 ((f₁ + f₂) a)
        = ∑ a, MeasureTheory.eLpNorm (f₁ a + f₂ a) 2 μ ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hm12 : MeasureTheory.MemLp (f₁ a + f₂ a) 2 μ := (hm₁ a).add (hm₂ a)
            change scalarTangentialNormSq 0 (f₁ a + f₂ a) = _
            rw [← ((fourierBasic (n := n) 0 0 0).1 _ hm12).2.2.2,
              ac_flatNormSqENN_eq_eLpNorm_sq hm12]
      _ ≤ ∑ a, (MeasureTheory.eLpNorm (f₁ a) 2 μ + MeasureTheory.eLpNorm (f₂ a) 2 μ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => pow_le_pow_left' ?_ 2
            exact MeasureTheory.eLpNorm_add_le one_le_two
      _ = ENNReal.ofReal (∑ a, (x a + y a) ^ 2) := by
            simp_rw [hxy_sq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      _ ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := ENNReal.ofReal_le_ofReal hsum_sq
  have h1_eq : vecTangentialNorm 0 f₁ = ENNReal.ofReal (Real.sqrt A) := by
    unfold vecTangentialNorm
    rw [hsq1, ENNReal.ofReal_rpow_of_nonneg hA_nn (by norm_num), ← Real.sqrt_eq_rpow]
  have h2_eq : vecTangentialNorm 0 f₂ = ENNReal.ofReal (Real.sqrt B) := by
    unfold vecTangentialNorm
    rw [hsq2, ENNReal.ofReal_rpow_of_nonneg hB_nn (by norm_num), ← Real.sqrt_eq_rpow]
  calc vecTangentialNorm 0 (f₁ + f₂)
      = (vecTangentialNormSq 0 (f₁ + f₂)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_sum (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt A + Real.sqrt B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ = vecTangentialNorm 0 f₁ + vecTangentialNorm 0 f₂ := by
        rw [h1_eq, h2_eq, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

private lemma ac_vecTangentialNorm_zero_sum_le {n p' q' : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → ChartVec n p' q')
    (hm : ∀ i ∈ s, ∀ a, MeasureTheory.MemLp (F i a) 2
      (MeasureTheory.volume.restrict (HalfSpace n))) :
    vecTangentialNorm 0 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, vecTangentialNorm 0 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hm_s : ∀ j ∈ s, ∀ a, MeasureTheory.MemLp (F j a) 2
          (MeasureTheory.volume.restrict (HalfSpace n)) :=
        fun j hj => hm j (Finset.mem_insert_of_mem hj)
      have hm_sum : ∀ a, MeasureTheory.MemLp ((∑ j ∈ s, F j) a) 2
          (MeasureTheory.volume.restrict (HalfSpace n)) := by
        intro a
        have heq : (∑ j ∈ s, F j) a = fun y => ∑ j ∈ s, F j a y := by
          funext y; simp [Finset.sum_apply]
        rw [heq]
        exact MeasureTheory.memLp_finsetSum s fun j hj => hm_s j hj a
      exact (ac_vecTangentialNorm_zero_add_le (hm i (Finset.mem_insert_self i s)) hm_sum).trans
        (add_le_add le_rfl (ih hm_s))

private lemma ac_vecTangentialNorm_bessel_zero_eq {n p' q' : ℕ} (s : ℝ)
    (h : ChartVec n p' q')
    (hm : ∀ a, MeasureTheory.MemLp (h a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hfin : ∀ a, scalarTangentialNorm s (h a) < ⊤) :
    vecTangentialNorm 0 (fun a y => tangentialBessel s (h a) y) = vecTangentialNorm s h := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs := ((fourierBasic (n := n) 0 0 s).1 (h a) (hm a)).1 (hfin a)
  rw [zero_add] at hs
  rw [← sq_scalarTangentialNorm 0 _, ← sq_scalarTangentialNorm s _, hs]

private lemma ac_vecTangentialNorm_partialTangentialH_le {n p' q' : ℕ} (r : ℝ)
    (i : Fin (2 * n - 1)) (h : ChartVec n p' q')
    (hsm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (h a))
    (hsupp : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → h a y = 0) :
    vecTangentialNorm (r - 1) (fun a => partialTangentialH i (h a)) ≤ vecTangentialNorm r h := by
  unfold vecTangentialNorm vecTangentialNormSq
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [← sq_scalarTangentialNorm (r - 1) _, ← sq_scalarTangentialNorm r _]
  exact pow_le_pow_left'
    (((fourierBasic (n := n) 0 r 0).2.1 (h a) (hsm a) (hsupp a)).1 i).1 2

/-! ### Shell cutoff support, `tildeChi` neighborhood, product rules, and `L²_g` bridge -/

private lemma ac_tsupport_tildeZeta_sub {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' tsupport (ao.zeta k) := by
  let K : Set (Cn n) := tsupport (ao.zeta k)
  have hK_Uc : K ⊆ fs.st.stdSys.Uc := (ao.tsupport_zeta_sub k hk).trans ao.hσ.shellS_subset_Uc
  have hcomp : IsCompact (fs.st.stdSys.Ψ '' K) :=
    (ao.compactSupport_zeta k hk).isCompact.image_of_continuousOn
      (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_Uc)
  have hsupp : Function.support (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' K := by
    classical
    intro y hy
    rw [Function.mem_support] at hy
    by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    · have hne : ao.zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by
        simpa [ampObjects.tildeZetaFn, tildeZeta, hyUc] using hy
      exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport _ (Function.mem_support.mpr hne),
        fs.st.stdSys.right_inv hyUc⟩
    · exact absurd (by simp [ampObjects.tildeZetaFn, tildeZeta, hyUc]) hy
  exact closure_minimal hsupp hcomp.isClosed

private lemma ac_compact_tsupport_tildeZeta {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    IsCompact (tsupport (ao.tildeZetaFn k)) := by
  have hK_Uc : tsupport (ao.zeta k) ⊆ fs.st.stdSys.Uc :=
    (ao.tsupport_zeta_sub k hk).trans ao.hσ.shellS_subset_Uc
  have himg : IsCompact (fs.st.stdSys.Ψ '' tsupport (ao.zeta k)) :=
    (ao.compactSupport_zeta k hk).isCompact.image_of_continuousOn
      (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_Uc)
  exact himg.of_isClosed_subset (isClosed_tsupport _) (ac_tsupport_tildeZeta_sub ao hk)

private lemma ac_tildeChi_eq_one_nhds_tsupport_tildeZeta {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    ∃ U_chi : Set (C87.ChartSpace n),
      IsOpen U_chi ∧
      tsupport (ao.tildeZetaFn k) ⊆ U_chi ∧
      U_chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc ∧
      ∀ y ∈ U_chi, ac.tildeChi y = 1 := by
  have hball_sub_Uc : Metric.ball (0 : Cn n) (fs.st.R1 / 2) ⊆ fs.st.stdSys.Uc :=
    (Metric.ball_subset_ball (by linarith [fs.st.R1_pos])).trans (ball_two_R1_subset_Uc fs.st)
  refine ⟨fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 2),
    isOpen_stdSys_image_of_subset fs.st Metric.isOpen_ball hball_sub_Uc,
    (ao.tsupport_tildeZeta_sub_quarter_R1 hk).trans
      (Set.image_mono (Metric.ball_subset_ball (by linarith [fs.st.R1_pos]))),
    Set.image_mono hball_sub_Uc,
    fun y hy => ?_⟩
  have hy_cl : y ∈ fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (fs.st.R1 / 2) :=
    Set.image_mono Metric.ball_subset_closedBall hy
  have hθ : ac.theta y = 1 := ac.theta_eq_one y hy_cl
  have hyθ : y ∈ tsupport ac.theta :=
    subset_tsupport ac.theta (Function.mem_support.mpr (by rw [hθ]; exact one_ne_zero))
  have hχ : ac.chi y = 1 := ac.chi_eq_one y hyθ
  have hyχ : y ∈ tsupport ac.chi :=
    subset_tsupport ac.chi (Function.mem_support.mpr (by rw [hχ]; exact one_ne_zero))
  exact ac.tildeChi_eq_one y hyχ

private lemma ac_partialNormalH_mul_contDiff {n : ℕ} {φ : C87.ChartSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {h : C87.ChartSpace n → ℂ} (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => (φ w : ℂ) * h w) y =
      ((C87.partialNormal φ y : ℝ) : ℂ) * h y + (φ y : ℂ) * partialNormalH h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod
    (ac_smoothHalfSpace_of_smoothOnHalfSpaceW9 hh)
  have hG_eq' : Set.EqOn G h (HalfSpace n) := fun w hw => hG_eq ⟨Set.mem_univ _, hw⟩
  have hφc : ContDiff ℝ ∞ (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hprod_cd : ContDiff ℝ ∞ (fun w => (φ w : ℂ) * G w) := hφc.mul hG_cd
  have hprod_eq : Set.EqOn (fun w => (φ w : ℂ) * G w) (fun w => (φ w : ℂ) * h w)
      (Set.univ ∩ HalfSpace n) := fun w hw => by simp only [hG_eq' hw.2]
  have hf1 : fderivHalfSpace (fun w => (φ w : ℂ) * h w) y =
      fderiv ℝ (fun w => (φ w : ℂ) * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hprod_cd.of_le (by simp)).contDiffOn hprod_eq
      (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun w hw => hG_eq' hw.2) (Set.mem_univ y) hy
  have hdφ : DifferentiableAt ℝ (fun w => (φ w : ℂ)) y := hφc.differentiable (by simp) y
  have hdG : DifferentiableAt ℝ G y := hG_cd.differentiable (by simp) y
  have hmul_deriv : fderiv ℝ (fun w => (φ w : ℂ) * G w) y =
      (φ y : ℂ) • fderiv ℝ G y + G y • fderiv ℝ (fun w => (φ w : ℂ)) y :=
    fderiv_mul hdφ hdG
  have hφ_real_deriv :
      fderiv ℝ (fun w => (φ w : ℂ)) y (0, 1) = ((C87.partialNormal φ y : ℝ) : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (0, 1) = _
    rw [hcomp]
    rfl
  simp only [partialNormalH, hf1, hf2, hmul_deriv, add_apply,
    smul_apply, smul_eq_mul, hφ_real_deriv, hG_eq' hy]
  ring

private lemma ac_partialTangentialH_mul_contDiff {n : ℕ} (i : Fin (2 * n - 1))
    {φ : C87.ChartSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {h : C87.ChartSpace n → ℂ} (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialTangentialH i (fun w => (φ w : ℂ) * h w) y =
      ((C87.partialTangential i φ y : ℝ) : ℂ) * h y + (φ y : ℂ) * partialTangentialH i h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod
    (ac_smoothHalfSpace_of_smoothOnHalfSpaceW9 hh)
  have hG_eq' : Set.EqOn G h (HalfSpace n) := fun w hw => hG_eq ⟨Set.mem_univ _, hw⟩
  have hφc : ContDiff ℝ ∞ (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hprod_cd : ContDiff ℝ ∞ (fun w => (φ w : ℂ) * G w) := hφc.mul hG_cd
  have hprod_eq : Set.EqOn (fun w => (φ w : ℂ) * G w) (fun w => (φ w : ℂ) * h w)
      (Set.univ ∩ HalfSpace n) := fun w hw => by simp only [hG_eq' hw.2]
  have hf1 : fderivHalfSpace (fun w => (φ w : ℂ) * h w) y =
      fderiv ℝ (fun w => (φ w : ℂ) * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hprod_cd.of_le (by simp)).contDiffOn hprod_eq
      (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun w hw => hG_eq' hw.2) (Set.mem_univ y) hy
  have hdφ : DifferentiableAt ℝ (fun w => (φ w : ℂ)) y := hφc.differentiable (by simp) y
  have hdG : DifferentiableAt ℝ G y := hG_cd.differentiable (by simp) y
  have hmul_deriv : fderiv ℝ (fun w => (φ w : ℂ) * G w) y =
      (φ y : ℂ) • fderiv ℝ G y + G y • fderiv ℝ (fun w => (φ w : ℂ)) y :=
    fderiv_mul hdφ hdG
  have hφ_real_deriv :
      fderiv ℝ (fun w => (φ w : ℂ)) y (C87.tangentialUnit i) =
        ((C87.partialTangential i φ y : ℝ) : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (C87.tangentialUnit i) = _
    rw [hcomp]
    rfl
  simp only [partialTangentialH, hf1, hf2, hmul_deriv, add_apply,
    smul_apply, smul_eq_mul, hφ_real_deriv, hG_eq' hy]
  ring

private lemma ac_partialNormal_contDiff {n : ℕ} {φ : C87.ChartSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (C87.partialNormal φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma ac_foldr_zero_partialTangentialH {n : ℕ} (f : C87.ChartSpace n → ℂ) :
    (List.finRange (2 * n - 1)).foldr
      (fun j h => (partialTangentialH j)^[(0 : Fin (2 * n - 1) → ℕ) j] h) f = f := by
  have hstep : ∀ l : List (Fin (2 * n - 1)),
      l.foldr (fun j h => (partialTangentialH j)^[(0 : Fin (2 * n - 1) → ℕ) j] h) f = f := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih => simp [List.foldr_cons]
  exact hstep (List.finRange (2 * n - 1))

private lemma ac_foldr_single_one_partialTangentialH {n : ℕ} (i : Fin (2 * n - 1))
    (f : C87.ChartSpace n → ℂ) :
    (List.finRange (2 * n - 1)).foldr
      (fun j h => (partialTangentialH j)^[(Pi.single i 1 : Fin (2 * n - 1) → ℕ) j] h) f =
      partialTangentialH i f := by
  have hstep : ∀ (l : List (Fin (2 * n - 1))), l.Nodup →
      l.foldr (fun j h => (partialTangentialH j)^[(Pi.single i 1 : Fin (2 * n - 1) → ℕ) j] h) f =
        if i ∈ l then partialTangentialH i f else f := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
        rw [List.nodup_cons] at hl
        simp only [List.foldr_cons, ih hl.2, List.mem_cons]
        by_cases hji : j = i
        · subst hji; simp [hl.1]
        · simp [Ne.symm hji, hji]
  have hfin := hstep (List.finRange (2 * n - 1)) (List.nodup_finRange (2 * n - 1))
  simpa [List.mem_finRange] using hfin

private lemma ac_zetaForm_succ_eq {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {p' q' : ℕ} (u : PQForm n p' q') :
    ao.zetaForm k u = W9.zetaForm (ao.zeta k) (ao.zetaForm (k - 1) u) := by
  obtain ⟨U, _, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
  funext z
  by_cases hz : z ∈ tsupport (ao.zeta k)
  · simp [ampObjects.zetaForm, W9.zetaForm, hU_one z (hU_sub hz)]
  · simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]

private lemma ac_tildeVec_zetaForm_succ_eq {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {p' q' : ℕ} (u : PQForm n p' q')
    (a : FormIdx n p' q') (y : C87.ChartSpace n) :
    tildeVec fs.st.stdSys (ao.zetaForm k u) a y =
      (ao.tildeZetaFn k y : ℂ) * tildeVec fs.st.stdSys (ao.zetaForm (k - 1) u) a y := by
  rw [ac_zetaForm_succ_eq ao hk1 hkm u]
  exact tildeVec_zetaForm fs.st.stdSys (ao.zeta k) (ao.zetaForm (k - 1) u) a y

private lemma ac_fderivHalfSpace_zero_of_notMem_tsupport {n : ℕ}
    {φ : C87.ChartSpace n → ℝ} {h : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (hy : y ∉ tsupport φ) :
    fderivHalfSpace (fun w => (φ w : ℂ) * h w) y = 0 := by
  have hev : (fun w => (φ w : ℂ) * h w) =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℂ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]
  classical
  by_cases hyH : y ∈ HalfSpace n
  · exact fderivHalfSpace_eq_of_ext (isClosed_tsupport φ).isOpen_compl
      (contDiffOn_const (c := (0 : ℂ)))
      (fun w hw => by simp [image_eq_zero_of_notMem_tsupport hw.1]) hy hyH |>.trans (by simp)
  · have hnot : ¬ HasHalfSpaceFDerivLimit (fun w => (φ w : ℂ) * h w) y := fun hlim => hyH hlim.1
    simp [fderivHalfSpace, hnot, hev.fderiv_eq]

private lemma ac_tildeVec_sub {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (u₁ u₂ : PQForm n p' q') :
    tildeVec sys (u₁ - u₂) = tildeVec sys u₁ - tildeVec sys u₂ := by
  classical
  funext ⟨I, J⟩ y
  change tildeCoeff sys (u₁ - u₂) I J y = tildeCoeff sys u₁ I J y - tildeCoeff sys u₂ I J y
  unfold tildeCoeff
  split_ifs with hy
  · simp only [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
    change FormFiber.coeff (C87.frameCoeff _ (u₁ _ - u₂ _)) I J =
      FormFiber.coeff (C87.frameCoeff _ (u₁ _)) I J - FormFiber.coeff (C87.frameCoeff _ (u₂ _)) I J
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (u₂ _), C87.frameCoeff_add, C87.frameCoeff_smul,
      FormFiber.coeff_add, FormFiber.coeff_smul, neg_one_mul, ← sub_eq_add_neg]
  · simp

private lemma ac_tildeVec_untildifyForm_eqOn_halfSpace {n p q m p' q' : ℕ}
    {fs : familyStanding n p q} (ac : admissibleConstants fs m) (f : ChartVec n p' q')
    (hsupp : ∀ a, tsupport (f a) ⊆ tsupport ac.chi) (a : FormIdx n p' q') :
    Set.EqOn (tildeVec fs.st.stdSys (untildifyForm fs.st.stdSys f) a) (f a) (HalfSpace n) := by
  let sys := fs.st.stdSys
  have hchi_Uc : tsupport ac.chi ⊆ sys.Ψ '' sys.Uc :=
    ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
  intro y hyH
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · rcases a with ⟨I, J⟩
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    have hdef : tildeVec sys (untildifyForm sys f) (I, J) y =
        sys.coeffIJ (untildifyForm sys f) I J (sys.Ψinv y) := by
      unfold tildeVec tildeCoeff
      split_ifs with h
      · rfl
      · exact absurd ⟨hyUc, hyH⟩ h
    rw [hdef]
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        (untildifyForm sys f (sys.Ψinv y))) I J = f (I, J) y
    have hent : untildifyForm sys f (sys.Ψinv y) =
        sys.ofCoeff (PQForm.ofCoeff fun I' J' w => f (I', J') (sys.Ψ w)) (sys.Ψinv y) := by
      unfold untildifyForm; simp [hzUc]
    rw [hent]
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        (C87.ofFrameCoeff (fun b => sys.L b (sys.Ψinv y))
          (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) (sys.Ψinv y)))) I J = _
    rw [C87.frameCoeff_ofFrameCoeff (sys.orthonormal_L hzUc).det_frameMatrix_ne_zero]
    change f (I, J) (sys.Ψ (sys.Ψinv y)) = f (I, J) y
    rw [sys.right_inv hyUc]
  · have hnot : y ∉ tsupport (f a) := fun h => hyUc (hchi_Uc (hsupp a h))
    have h1 : tildeVec sys (untildifyForm sys f) a y = 0 := by
      rcases a with ⟨I, J⟩
      unfold tildeVec tildeCoeff
      split_ifs with h
      · exact absurd h.1 hyUc
      · rfl
    rw [h1, image_eq_zero_of_notMem_tsupport hnot]

private lemma ac_untildifyForm_vanish_outside_chi {n p q m p' q' : ℕ}
    {fs : familyStanding n p q} (ac : admissibleConstants fs m) (f : ChartVec n p' q')
    (hsupp : ∀ a, tsupport (f a) ⊆ tsupport ac.chi) :
    let K_chi := fs.st.stdSys.Ψinv '' tsupport ac.chi
    IsCompact K_chi ∧ K_chi ⊆ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) ∧
      ∀ z, z ∉ K_chi → untildifyForm fs.st.stdSys f z = 0 := by
  let sys := fs.st.stdSys
  let K_chi := sys.Ψinv '' tsupport ac.chi
  have hchi_2R1 : tsupport ac.chi ⊆ sys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1) :=
    ac.tsupport_chi_sub
  have hchi_Uc : tsupport ac.chi ⊆ sys.Ψ '' sys.Uc :=
    hchi_2R1.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
  have hK_comp : IsCompact K_chi :=
    ac.compactSupport_chi.isCompact.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hchi_Uc)
  have hK_sub : K_chi ⊆ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) := by
    rintro z ⟨y, hy, rfl⟩
    rcases hchi_2R1 hy with ⟨z₀, hz₀, rfl⟩
    have hz₀_Uc : z₀ ∈ sys.Uc := ball_two_R1_subset_Uc fs.st hz₀
    rw [sys.left_inv z₀ hz₀_Uc]
    exact Metric.ball_subset_closedBall
      ((fs.st.closedBall_two_R1_sub (Metric.ball_subset_closedBall hz₀)).2)
  refine ⟨hK_comp, hK_sub, fun z hzK => ?_⟩
  unfold untildifyForm
  split_ifs with hzUc
  · have hy_not : sys.Ψ z ∉ tsupport ac.chi := fun hy =>
      hzK ⟨sys.Ψ z, hy, sys.left_inv z hzUc⟩
    have hc0 : (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z = 0 := by
      apply FormFiber.ext
      intro I J
      change PQForm.coeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) I J z = 0
      rw [congrFun (PQForm.coeff_ofCoeff _ I J) z,
        image_eq_zero_of_notMem_tsupport fun h => hy_not (hsupp (I, J) h)]
    change C87.ofFrameCoeff (fun a => sys.L a z)
        ((PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z) = 0
    rw [hc0]
    apply FormFiber.ext
    intro I J
    simp [C87.ofFrameCoeff, C87.exteriorMap]
  · rfl

private lemma ac_untildifyForm_continuousOn_closure {n p q m p' q' : ℕ}
    {fs : familyStanding n p q} (ac : admissibleConstants fs m) (f : ChartVec n p' q')
    (hf_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (f a))
    (hsupp : ∀ a, tsupport (f a) ⊆ tsupport ac.chi) :
    ContinuousOn (untildifyForm fs.st.stdSys f) (closure fs.st.S.Ω) := by
  let sys := fs.st.stdSys
  obtain ⟨hK_comp, _, hK_van⟩ := ac_untildifyForm_vanish_outside_chi ac f hsupp
  have hcoframe_cont : ∀ a i : Fin n, ContinuousOn (fun z => sys.coframe a z i) sys.Uc :=
    fun a i => ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe a) i).continuousOn
  have hdet1 : ∀ I I' : MultiIdx n p',
      ContinuousOn (fun z =>
        ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) sys.Uc := by
    intro I I'
    have heq :
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p', sys.coframe (I'.toTuple (σ k)) z (I.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun k _ => hcoframe_cont _ _)
  have hdet2 : ∀ J J' : MultiIdx n q',
      ContinuousOn (fun z =>
        (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
          J'.toTuple J.toTuple).det) sys.Uc := by
    intro J J'
    have heq :
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
            J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin q', starRingEnd ℂ (sys.coframe (J'.toTuple (σ k)) z (J.toTuple k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun k _ =>
        Complex.conjCLE.continuous.comp_continuousOn (hcoframe_cont _ _))
  have hf_cont_Uc : ∀ a, ContinuousOn (fun z => f a (sys.Ψ z)) (sys.Uc ∩ closure fs.st.S.Ω) := by
    intro a
    have hcH : ContinuousOn (f a) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm a 0).2.1
    refine hcH.comp (sys.smooth_Ψ.continuousOn.mono Set.inter_subset_left) fun z hz => ?_
    change (sys.Ψ z).2 ≤ 0
    rw [sys.last_eq_r z hz.1]
    exact (fs.st.S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz.1)).mp hz.2
  have hUc_cont : ContinuousOn (untildifyForm sys f) (sys.Uc ∩ closure fs.st.S.Ω) := by
    have hcoeff : ∀ I J, ContinuousOn
        (fun z => FormFiber.coeff (untildifyForm sys f z) I J)
        (sys.Uc ∩ closure fs.st.S.Ω) := by
      intro I J
      have hsum : ContinuousOn (fun z => ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
          f (I', J') (sys.Ψ z) *
            ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det *
            (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
              J'.toTuple J.toTuple).det) (sys.Uc ∩ closure fs.st.S.Ω) :=
        continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ =>
          ((hf_cont_Uc (I', J')).mul ((hdet1 I I').mono Set.inter_subset_left)).mul
            ((hdet2 J J').mono Set.inter_subset_left)
      refine hsum.congr fun z hz => ?_
      have hdet_ne : (coframeMatrix (fun a => sys.coframe a z)).det ≠ 0 :=
        (sys.orthonormal_coframe z hz.1).det_coframeMatrix_ne_zero
      have hinv_eq : (C87.frameMatrix (fun a => sys.L a z))⁻¹ =
          coframeMatrix (fun a => sys.coframe a z) := by
        change (C87.frameMatrix (dualFrameAt (fun a => sys.coframe a z)))⁻¹ = _
        rw [frameMatrix_dualFrameAt, Matrix.nonsing_inv_nonsing_inv _ hdet_ne.isUnit]
      have hdef : untildifyForm sys f z =
          C87.ofFrameCoeff (fun a => sys.L a z)
            (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) z) := by
        unfold untildifyForm; simp [hz.1]; rfl
      rw [hdef]
      simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, hinv_eq]
      rfl
    have hv : untildifyForm sys f = fun z => WithLp.toLp 2
        (fun IJ : FormIdx n p' q' => FormFiber.coeff (untildifyForm sys f z) IJ.1 IJ.2) := by
      funext z; rfl
    rw [hv]
    exact (PiLp.continuous_toLp 2 (fun _ : FormIdx n p' q' => ℂ)).comp_continuousOn
      (continuousOn_pi.mpr fun IJ => hcoeff IJ.1 IJ.2)
  rw [ContinuousOn]
  intro z hzcl
  by_cases hzUc : z ∈ sys.Uc
  · exact (continuousWithinAt_inter (sys.isOpen_Uc.mem_nhds hzUc)).mp
      ((hUc_cont.mono (by rw [Set.inter_comm])).continuousWithinAt ⟨hzcl, hzUc⟩)
  · have hK_sub_Uc : sys.Ψinv '' tsupport ac.chi ⊆ sys.Uc := by
      rintro w ⟨y, hy, rfl⟩
      exact sys.mapsTo_Ψinv ((ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))) hy)
    have hznotK : z ∉ sys.Ψinv '' tsupport ac.chi := fun h => hzUc (hK_sub_Uc h)
    have hKc_open : IsOpen (sys.Ψinv '' tsupport ac.chi)ᶜ := hK_comp.isClosed.isOpen_compl
    have hc_out : ContinuousOn (untildifyForm sys f)
        (closure fs.st.S.Ω ∩ (sys.Ψinv '' tsupport ac.chi)ᶜ) :=
      (continuousOn_const (c := (0 : FormFiber n p' q'))).congr fun w hw => hK_van w hw.2
    exact (continuousWithinAt_inter (hKc_open.mem_nhds hznotK)).mp
      (hc_out.continuousWithinAt ⟨hzcl, hznotK⟩)

private lemma ac_dbar_zero_of_eq_zero_open {n p' q' : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u : PQForm n p' q'} (hu : ∀ w ∈ O, u w = 0)
    {z : Cn n} (hzO : z ∈ O) (hzcl : z ∈ closure S.Ω) :
    S.dbar u z = 0 := by
  apply FormFiber.ext
  intro I J
  rw [FormFiber.coeff_zero]
  simp only [FormFiber.coeff, Setting.dbar, PQForm.ofCoeff]
  have hsum : (∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have heq : Set.EqOn (0 : Cn n → ℂ) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2))
        (O ∩ closure S.Ω) := fun w hw => by
      simp [PQForm.coeff, hu w hw.1]
    have hfd := fderivLim_eq_of_ext S.isOpen_Ω hO contDiffOn_const heq hzO hzcl
    simp [dzbarLim, hfd]
  rw [hsum, mul_zero]

private lemma ac_vartheta_zero_of_eq_zero_open {n p' q' : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u : PQForm n p' q'} (hu : ∀ w ∈ O, u w = 0)
    {z : Cn n} (hzO : z ∈ O) (hzcl : z ∈ closure S.Ω) :
    S.vartheta u z = 0 := by
  cases q' with
  | zero => rw [S.vartheta_zero_deg]; rfl
  | succ r =>
    let tildeH : PQForm n p' (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    have hdz0 : ∀ I K k, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z = 0 := by
      intro I K k
      have heq : Set.EqOn (0 : Cn n → ℂ) (PQForm.prependBar tildeH I k K) (O ∩ closure S.Ω) := by
        intro w hw
        have htH0 : tildeH w = 0 := by simp [tildeH, hu w hw.1, metricSharp_zero]
        by_cases hk : k ∈ K.1
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0, hk]
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0,
            formCoeffExt_of_notMem _ hk]
      have hfd := fderivLim_eq_of_ext S.isOpen_Ω hO contDiffOn_const heq hzO hzcl
      simp [dzLim, hfd]
    unfold Setting.vartheta
    have hinner0 : (FormFiber.ofCoeff fun I K =>
        -koszulSign p' * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) =
        (0 : FormFiber n p' r) := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      have hsum : (∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) = 0 :=
        Finset.sum_eq_zero fun k _ => hdz0 I K k
      rw [hsum, mul_zero]
    change ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) _ = 0
    rw [hinner0, metricFlat_zero, smul_zero]

private lemma ac_l2Norm_le_sqrt_kappaPlus_of_tangential {n p q p' q' : ℕ}
    {fs : familyStanding n p q} {u : PQForm n p' q'} {R : ℝ} (hR : 0 ≤ R)
    (hu_l2 : MemL2Form fs.st.S u)
    (hu_van : ∀ z ∈ closure fs.st.S.Ω, z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → u z = 0)
    (htan : vecTangentialNorm 0 (tildeVec fs.st.stdSys u) ≤ ENNReal.ofReal R) :
    fs.st.S.l2Norm u ≤ Real.sqrt fs.st.kappaPlus * R := by
  have hequiv := (fs.st.l2_equiv p' q' u hu_l2 hu_van).2
  have hsq_tan : tangentialNormSq fs.st.stdSys 0 u ≤ ENNReal.ofReal (R ^ 2) := by
    rw [← vecTangentialNormSq_tildeVec, ← sq_rpow_half_ennreal (vecTangentialNormSq 0 (tildeVec fs.st.stdSys u))]
    change vecTangentialNorm 0 (tildeVec fs.st.stdSys u) ^ 2 ≤ ENNReal.ofReal (R ^ 2)
    rw [ENNReal.ofReal_pow hR]
    exact pow_le_pow_left' htan 2
  have hsq_l2 : ENNReal.ofReal (fs.st.S.l2NormSq u) ≤ ENNReal.ofReal (fs.st.kappaPlus * R ^ 2) := by
    calc ENNReal.ofReal (fs.st.S.l2NormSq u)
        ≤ ENNReal.ofReal fs.st.kappaPlus * tangentialNormSq fs.st.stdSys 0 u := hequiv
      _ ≤ ENNReal.ofReal fs.st.kappaPlus * ENNReal.ofReal (R ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_tan zero_le
      _ = ENNReal.ofReal (fs.st.kappaPlus * R ^ 2) :=
          (ENNReal.ofReal_mul fs.st.kappaPlus_pos.le).symm
  have hl2_sq : fs.st.S.l2NormSq u ≤ fs.st.kappaPlus * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg fs.st.kappaPlus_pos.le (sq_nonneg R))).mp hsq_l2
  unfold Setting.l2Norm
  calc Real.sqrt (fs.st.S.l2NormSq u)
      ≤ Real.sqrt (fs.st.kappaPlus * R ^ 2) := Real.sqrt_le_sqrt hl2_sq
    _ = Real.sqrt fs.st.kappaPlus * Real.sqrt (R ^ 2) :=
        Real.sqrt_mul fs.st.kappaPlus_pos.le (R ^ 2)
    _ = Real.sqrt fs.st.kappaPlus * R := by rw [Real.sqrt_sq hR]

private structure AmpCommSetup {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ) where
  g : ChartVec n p q
  f_prev : ChartVec n p q
  g_def : g = tildeVec fs.st.stdSys (ao.zetaForm k ao.W)
  f_prev_def : f_prev = tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)
  Gg : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ)
  hGg_eq : ∀ b, Set.EqOn (g b) (Gg b : C87.ChartSpace n → ℂ) (HalfSpace n)
  Gfp : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ)
  hGfp_eq : ∀ b, Set.EqOn (f_prev b) (Gfp b : C87.ChartSpace n → ℂ) (HalfSpace n)
  hg_eq : ∀ b w, g b w = (ao.tildeZetaFn k w : ℂ) * ao.tildeW b w
  hg_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (g b)
  hg_cs : ∀ b, HasCompactSupport (g b)
  hf_prev_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (f_prev b)
  hf_prev_cs : ∀ b, HasCompactSupport (f_prev b)
  hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k)
  htz_comp : IsCompact (tsupport (ao.tildeZetaFn k))
  U_chi : Set (C87.ChartSpace n)
  hU_chi_open : IsOpen U_chi
  htsupp_U : tsupport (ao.tildeZetaFn k) ⊆ U_chi
  hU_chi_Uc : U_chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
  htildeChi_one : ∀ y ∈ U_chi, ac.tildeChi y = 1
  ha_cd : ContDiff ℝ ∞ (tildeChiMul ac.tildeChi (fun y => (fs.st.stdSys.aFn y : ℂ)))
  ha_cs : HasCompactSupport (tildeChiMul ac.tildeChi (fun y => (fs.st.stdSys.aFn y : ℂ)))
  hg_van_tz : ∀ b w, w ∉ tsupport (ao.tildeZetaFn k) → g b w = 0
  hpn_g_van : ∀ b w, w ∉ tsupport (ao.tildeZetaFn k) → partialNormalH (g b) w = 0
  hpt_g_van : ∀ i b w, w ∉ tsupport (ao.tildeZetaFn k) → partialTangentialH i (g b) w = 0
  Gpn : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ)
  hpn_g_eqS : ∀ b, Set.EqOn (partialNormalH (g b)) (Gpn b : C87.ChartSpace n → ℂ) (HalfSpace n)
  Gpt : Fin (2 * n - 1) → FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ)
  hpt_g_eqS : ∀ i b, Set.EqOn (partialTangentialH i (g b)) (Gpt i b : C87.ChartSpace n → ℂ) (HalfSpace n)
  hpn_g_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (partialNormalH (g b))
  hpt_g_sm : ∀ i b, SmoothOnHalfSpaceW9 Set.univ (partialTangentialH i (g b))
  hpn_g_supp : ∀ b, ∃ K : Set (C87.ChartSpace n),
    IsCompact K ∧ K ⊆ HalfSpace n ∧ ∀ y ∈ HalfSpace n, y ∉ K → partialNormalH (g b) y = 0
  hpt_g_supp : ∀ i b, ∃ K : Set (C87.ChartSpace n),
    IsCompact K ∧ K ⊆ HalfSpace n ∧ ∀ y ∈ HalfSpace n, y ∉ K → partialTangentialH i (g b) y = 0
  hg_supp_half : ∀ b, ∃ K : Set (C87.ChartSpace n),
    IsCompact K ∧ K ⊆ HalfSpace n ∧ ∀ y ∈ HalfSpace n, y ∉ K → g b y = 0
  ULg : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ)
  hLg_eqS : ∀ b, Set.EqOn (tangentialBessel c.s (g b)) (ULg b : C87.ChartSpace n → ℂ) (HalfSpace n)
  hLg_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (tangentialBessel c.s (g b))
  hLg_memLp : ∀ b, MeasureTheory.MemLp (tangentialBessel c.s (g b)) 2
    (MeasureTheory.volume.restrict (HalfSpace n))
  hg_memLp : ∀ b, MeasureTheory.MemLp (g b) 2 (MeasureTheory.volume.restrict (HalfSpace n))
  hg_bound : vecTangentialNorm c.s g ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)
  hLg_norm0 : vecTangentialNorm 0 (fun b y => tangentialBessel c.s (g b) y) ≤
    ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)
  hpn_bound : vecTangentialNorm (c.s - 1) (fun a => partialNormalH (g a)) ≤
    ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW)
  hAc_T : ∀ {q' : ℕ}, Fintype.card (FormIdx n p q') ≤ ac.dpq →
    ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ},
      (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
      vecTangentialNorm c.s (fun a y => ((σ⁻¹ : ℝ) : ℂ) * (Ψ y).mulVec (fun b => f_prev b y) a) ≤
        ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)
  hv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)
  hv_cs : ∀ a, HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)
  hPW_Dpq : ao.PW c.s k ∈ DpqW9 fs.st.S fs.st.V p q

private noncomputable def mkAmpCommSetup {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev) :
    AmpCommSetup c ao := by
  classical
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hk_prev : k - 1 ≤ m := Nat.le_trans (Nat.sub_le k 1) hkm
  have hs_pos : 0 < c.s := c.s_pos
  have hPt := Ptestforms ao
  have hAc := ampConsequences c ao hIH
  let sys := fs.st.stdSys
  let g : ChartVec n p q := tildeVec sys (ao.zetaForm k ao.W)
  let f_prev : ChartVec n p q := tildeVec sys (ao.zetaForm (k - 1) ao.W)
  have hg_eq : ∀ b w, g b w = (ao.tildeZetaFn k w : ℂ) * ao.tildeW b w := fun b w =>
    tildeVec_zetaForm sys (ao.zeta k) ao.W b w
  have hg_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (g b) :=
    fun b => ((hPt.1 hs_pos.le hk1 hkm).1 b).1
  have hg_cs : ∀ b, HasCompactSupport (g b) :=
    fun b => ((hPt.1 hs_pos.le hk1 hkm).1 b).2
  have hf_prev_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (f_prev b) := by
    intro b
    by_cases hk_eq : k - 1 = 0
    · rw [show f_prev b = tildeVec sys (ao.zetaForm 0 ao.W) b by simp [f_prev, hk_eq]]
      exact (hPt.2.1 b).1
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      exact ((hPt.1 hs_pos.le hk1' hk_prev).1 b).1
  have hf_prev_cs : ∀ b, HasCompactSupport (f_prev b) := by
    intro b
    by_cases hk_eq : k - 1 = 0
    · rw [show f_prev b = tildeVec sys (ao.zetaForm 0 ao.W) b by simp [f_prev, hk_eq]]
      exact (hPt.2.1 b).2
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      exact ((hPt.1 hs_pos.le hk1' hk_prev).1 b).2
  have hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.1
  have htz_comp : IsCompact (tsupport (ao.tildeZetaFn k)) :=
    ac_compact_tsupport_tildeZeta ao hkm
  have hex_U := ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hkm
  let U_chi := hex_U.choose
  have hU_chi_spec := hex_U.choose_spec
  have ha_cd : ContDiff ℝ ∞ (tildeChiMul ac.tildeChi (fun y => (sys.aFn y : ℂ))) :=
    ac.contDiff_tildeChiMul_of_Uc (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have ha_cs : HasCompactSupport (tildeChiMul ac.tildeChi (fun y => (sys.aFn y : ℂ))) :=
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have hg_S_ex : ∀ b, ∃ G : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (g b) (G : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => ac_exists_schwartz_eqOn_halfSpace (hg_sm b)
      ⟨tsupport (g b), (hg_cs b).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
  let Gg : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ) := fun b => (hg_S_ex b).choose
  have hGg_eq : ∀ b, Set.EqOn (g b) (Gg b : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => (hg_S_ex b).choose_spec
  have hfp_S_ex : ∀ b, ∃ G : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (f_prev b) (G : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => ac_exists_schwartz_eqOn_halfSpace (hf_prev_sm b)
      ⟨tsupport (f_prev b), (hf_prev_cs b).isCompact,
        fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
  let Gfp : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ) := fun b => (hfp_S_ex b).choose
  have hGfp_eq : ∀ b, Set.EqOn (f_prev b) (Gfp b : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => (hfp_S_ex b).choose_spec
  have hg_van_tz : ∀ b w, w ∉ tsupport (ao.tildeZetaFn k) → g b w = 0 := fun b w hw => by
    rw [hg_eq b w, image_eq_zero_of_notMem_tsupport hw]; simp
  have hpn_g_van : ∀ b w, w ∉ tsupport (ao.tildeZetaFn k) → partialNormalH (g b) w = 0 := by
    intro b w hw
    have hg_fn : g b = fun z => (ao.tildeZetaFn k z : ℂ) * ao.tildeW b z := funext (hg_eq b)
    rw [hg_fn]
    simp [partialNormalH, ac_fderivHalfSpace_zero_of_notMem_tsupport hw]
  have hpt_g_van : ∀ i b w, w ∉ tsupport (ao.tildeZetaFn k) →
      partialTangentialH i (g b) w = 0 := by
    intro i b w hw
    have hg_fn : g b = fun z => (ao.tildeZetaFn k z : ℂ) * ao.tildeW b z := funext (hg_eq b)
    rw [hg_fn]
    simp [partialTangentialH, ac_fderivHalfSpace_zero_of_notMem_tsupport hw]
  let Gpn : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ) :=
    fun b => ∂_{((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ))} (Gg b)
  have hpn_g_eqS : ∀ b, Set.EqOn (partialNormalH (g b)) (Gpn b : C87.ChartSpace n → ℂ)
      (HalfSpace n) := fun b => ac_eqOn_partialNormalH_schwartz (hGg_eq b)
  let Gpt : Fin (2 * n - 1) → FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ) :=
    fun i b => ∂_{C87.tangentialUnit i} (Gg b)
  have hpt_g_eqS : ∀ i b, Set.EqOn (partialTangentialH i (g b))
      (Gpt i b : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun i b => ac_eqOn_partialTangentialH_schwartz (hGg_eq b) i
  have hLg_eq_ex : ∀ b, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (tangentialBessel c.s (g b)) (U : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun b => ⟨_, ac_tangentialBessel_eqOn_tangentialMultCLM c.s (hGg_eq b)⟩
  let ULg : FormIdx n p q → 𝓢(C87.ChartSpace n, ℂ) := fun b => (hLg_eq_ex b).choose
  have hLg_eqS : ∀ b, Set.EqOn (tangentialBessel c.s (g b))
      (ULg b : C87.ChartSpace n → ℂ) (HalfSpace n) := fun b => (hLg_eq_ex b).choose_spec
  have hg_memLp : ∀ b, MeasureTheory.MemLp (g b) 2 (MeasureTheory.volume.restrict (HalfSpace n)) :=
    fun b => ac_memLp_of_eqOn_schwartz (hGg_eq b)
  have hg_bound : vecTangentialNorm c.s g ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    have hC1 : ∀ a b, ContDiffOn ℝ ∞
        (fun y => (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ) a b)
        (sys.Ψ '' sys.Uc) := fun _ _ => contDiffOn_const
    have hmul : g = fun a y =>
        (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ).mulVec (fun b => g b y) a := by
      funext a y; simp [Matrix.one_mulVec]
    rw [hmul]
    exact hAc.2.2.1 ac.card_formIdx_curr_le_dpq (fun _ => 1) hC1
      (le_ampConstBetaStar_id_pq ac c.s)
  have hLg_norm0 : vecTangentialNorm 0 (fun b y => tangentialBessel c.s (g b) y) ≤
      ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    have hfin : ∀ b, scalarTangentialNorm c.s (g b) < ⊤ := fun b =>
      ((fourierBasic (n := n) c.s 0 0).2.2.2 (g b) (hg_sm b)
        ⟨tsupport (g b), (hg_cs b).isCompact,
          fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩).2.2.2.2.1 c.s
    rw [ac_vecTangentialNorm_bessel_zero_eq c.s g hg_memLp hfin]
    exact hg_bound
  exact
    { g := g
      f_prev := f_prev
      g_def := rfl
      f_prev_def := rfl
      Gg := Gg
      hGg_eq := hGg_eq
      Gfp := Gfp
      hGfp_eq := hGfp_eq
      hg_eq := hg_eq
      hg_sm := hg_sm
      hg_cs := hg_cs
      hf_prev_sm := hf_prev_sm
      hf_prev_cs := hf_prev_cs
      hζ_cd := hζ_cd
      htz_comp := htz_comp
      U_chi := U_chi
      hU_chi_open := hU_chi_spec.1
      htsupp_U := hU_chi_spec.2.1
      hU_chi_Uc := hU_chi_spec.2.2.1
      htildeChi_one := hU_chi_spec.2.2.2
      ha_cd := ha_cd
      ha_cs := ha_cs
      hg_van_tz := hg_van_tz
      hpn_g_van := hpn_g_van
      hpt_g_van := hpt_g_van
      Gpn := Gpn
      hpn_g_eqS := hpn_g_eqS
      Gpt := Gpt
      hpt_g_eqS := hpt_g_eqS
      hpn_g_sm := fun b => ac_smoothOnHalfSpaceW9_of_eqOn_schwartz (hpn_g_eqS b)
      hpt_g_sm := fun i b => ac_smoothOnHalfSpaceW9_of_eqOn_schwartz (hpt_g_eqS i b)
      hpn_g_supp := fun b => ⟨tsupport (ao.tildeZetaFn k) ∩ HalfSpace n,
        htz_comp.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)), Set.inter_subset_right,
        fun y hy hyK => hpn_g_van b y fun hy_ts => hyK ⟨hy_ts, hy⟩⟩
      hpt_g_supp := fun i b => ⟨tsupport (ao.tildeZetaFn k) ∩ HalfSpace n,
        htz_comp.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)), Set.inter_subset_right,
        fun y hy hyK => hpt_g_van i b y fun hy_ts => hyK ⟨hy_ts, hy⟩⟩
      hg_supp_half := fun b => ⟨tsupport (ao.tildeZetaFn k) ∩ HalfSpace n,
        htz_comp.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)), Set.inter_subset_right,
        fun y hy hyK => hg_van_tz b y fun hy_ts => hyK ⟨hy_ts, hy⟩⟩
      ULg := ULg
      hLg_eqS := hLg_eqS
      hLg_sm := fun b => ac_smoothOnHalfSpaceW9_of_eqOn_schwartz (hLg_eqS b)
      hLg_memLp := fun b => ac_memLp_of_eqOn_schwartz (hLg_eqS b)
      hg_memLp := hg_memLp
      hg_bound := hg_bound
      hLg_norm0 := hLg_norm0
      hpn_bound := hAc.2.2.2.2.1
      hAc_T := fun {q'} hcard {Ψ} hΨ => (hAc.1 hcard hΨ).2 le_rfl
      hv_sm := fun a => ((hPt.1 hs_pos.le hk1 hkm).2.1 a).1
      hv_cs := fun a => ((hPt.1 hs_pos.le hk1 hkm).2.1 a).2
      hPW_Dpq := (hPt.1 hs_pos.le hk1 hkm).2.2.1 }

private lemma ac_commSymbol_chi_props {n p q m k q' : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q') :
    let Nchi := genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan ac.chi
    let B := tildeChiMulMatrix ac.tildeChi Nchi
    (∀ a b, ContDiff ℝ ∞ (fun y => B y a b)) ∧
    (∀ a b, HasCompactSupport (fun y => B y a b)) ∧
    Nchi = B := by
  let sys := fs.st.stdSys
  let Nchi := genCommSymbol sys sp.S_mat sp.D_tan ac.chi
  let B := tildeChiMulMatrix ac.tildeChi Nchi
  have hNchi_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => Nchi y a b) (sys.Ψ '' sys.Uc) := by
    intro a b
    have heq : (fun y => Nchi y a b) = fun y =>
        ((sys.aFn y * C87.partialNormal ac.chi y : ℝ) : ℂ) * sp.S_mat a b +
          ∑ i : Fin (2 * n - 1), ((C87.partialTangential i ac.chi y : ℝ) : ℂ) * sp.D_tan i y a b :=
      funext fun y => by
        simp only [Nchi, genCommSymbol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.sum_apply]
    rw [heq]
    have ha_fn : ContDiffOn ℝ ∞ (fun y => ((sys.aFn y * C87.partialNormal ac.chi y : ℝ) : ℂ) *
        sp.S_mat a b) (sys.Ψ '' sys.Uc) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (sys.contDiffOn_aFn.mul ((ac_partialNormal_contDiff ac.smooth_chi).contDiffOn))).mul
        contDiffOn_const
    have hsum_fn : ContDiffOn ℝ ∞ (fun y => ∑ i : Fin (2 * n - 1),
        ((C87.partialTangential i ac.chi y : ℝ) : ℂ) * sp.D_tan i y a b) (sys.Ψ '' sys.Uc) :=
      ContDiffOn.sum fun i _ =>
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiff_partialTangential i ac.smooth_chi).contDiffOn)).mul
          (sp.smooth_D_tan i a b)
    exact ha_fn.add hsum_fn
  refine ⟨fun a b => ac.contDiff_tildeChiMul_of_Uc (hNchi_sm a b),
    fun a b => hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _, ?_⟩
  funext y a b
  change Nchi y a b = B y a b
  by_cases hy : y ∈ tsupport ac.chi
  · simp [B, tildeChiMulMatrix, ac.tildeChi_eq_one y hy]
  · have hev : ac.chi =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
      filter_upwards [(isClosed_tsupport ac.chi).isOpen_compl.mem_nhds hy] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hpn : C87.partialNormal ac.chi y = 0 := by simp [C87.partialNormal, hev.fderiv_eq]
    have hpt : ∀ i, C87.partialTangential i ac.chi y = 0 := fun i => by
      simp [C87.partialTangential, hev.fderiv_eq]
    have h0 : Nchi y a b = 0 := by simp [Nchi, genCommSymbol, hpn, hpt]
    dsimp only [B, tildeChiMulMatrix]
    rw [h0, mul_zero]

private lemma ac_commZeta_schwartz {n p q m k q' : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao)
    (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q') (a : FormIdx n p q') :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (fun w =>
        (genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
          (fun b => d.f_prev b w) a)
        (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  classical
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  let Ψsym : C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ :=
    fun w => (σ : ℂ) • genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w
  have hΨ0 := sp.commSymbol_tildeZeta_mem 0
  have hpiece : ∀ b, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (fun w => ((σ⁻¹ : ℝ) : ℂ) * Ψsym w a b * d.f_prev b w)
        (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro b
    have hΨab := hΨ0.2.2.2.2 a b
    have hcd : ContDiff ℝ ∞ (fun w => ((σ⁻¹ : ℝ) : ℂ) * Ψsym w a b) :=
      contDiff_const.mul hΨab.2.2.2.2.1
    have hcs : HasCompactSupport (fun w => ((σ⁻¹ : ℝ) : ℂ) * Ψsym w a b) :=
      hΨab.2.2.2.2.2.1.mul_left
    refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      hcd hcs (d.Gfp b), fun w hw => ?_⟩
    change ((σ⁻¹ : ℝ) : ℂ) * Ψsym w a b * d.f_prev b w =
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hcd hcs (d.Gfp b) w
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← d.hGfp_eq b hw]
  choose U hU using hpiece
  refine ⟨∑ b, U b, fun w hw => ?_⟩
  simp only [Matrix.mulVec, dotProduct, sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hU b hw]
  simp only [Ψsym, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]

private lemma ac_step12 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    ∀ {q' : ℕ} (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q'),
      let termNChi : ChartVec n p q' := fun a y =>
        (genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan ac.chi y).mulVec
          (fun b => tangentialBessel c.s (d.g b) y) a
      let termCommLambda : ChartVec n p q' := fun a y =>
        -((ac.chi y : ℂ) *
          (commBesselMatrix c.s sp.D_0 d.g a y +
            (∑ i : Fin (2 * n - 1),
              commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) +
            commBesselMatrix c.s (fun w => (fs.st.stdSys.aFn w : ℂ) • sp.S_mat)
              (fun b => partialNormalH (d.g b)) a y))
      let termCommZeta : ChartVec n p q' := fun a y =>
        (ac.chi y : ℂ) * tangentialBessel c.s
          (fun w =>
            (genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
              (fun b => d.f_prev b w) a) y
      ∀ a : FormIdx n p q',
        Set.EqOn
          ((genChartD fs.st.stdSys sp.S_mat sp.D_tan sp.D_0 (ao.opP c.s k ao.tildeW) -
            ao.opP c.s k (genChartD fs.st.stdSys sp.S_mat sp.D_tan sp.D_0 ao.tildeW)) a)
          (fun y => termNChi a y + termCommLambda a y + termCommZeta a y)
          (HalfSpace n) := by
  intro q' sp termNChi termCommLambda termCommZeta a
  let sys := fs.st.stdSys
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  -- Sub-identity A: `ζ̃_k(w) * (D W̃)(a, w) = (D g)(a, w) - ([D, ζ̃_k] f_prev)(a, w)` on `HalfSpace n`.
  have hD_prod : Set.EqOn
      (fun w => (ao.tildeZetaFn k w : ℂ) *
        genChartD sys sp.S_mat sp.D_tan sp.D_0 ao.tildeW a w)
      (fun w => genChartD sys sp.S_mat sp.D_tan sp.D_0 d.g a w -
        (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
          (fun b => d.f_prev b w) a)
      (HalfSpace n) := by
    intro w hw
    by_cases hw_supp : w ∈ tsupport (ao.tildeZetaFn k)
    · obtain ⟨U, hU_open, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
      let O' : Set (Cn n) := U ∩ fs.shellS σ
      have hO'_open : IsOpen O' :=
        hU_open.inter (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
      have hO'_sub : O' ⊆ sys.Uc := Set.inter_subset_right.trans ao.hσ.shellS_subset_Uc
      let U' : Set (C87.ChartSpace n) := sys.Ψ '' O'
      have hU'_open : IsOpen U' := isOpen_stdSys_image_of_subset fs.st hO'_open hO'_sub
      have hw_ts_z : w ∈ sys.Ψ '' tsupport (ao.zeta k) :=
        ac_tsupport_tildeZeta_sub ao hkm hw_supp
      have hwU' : w ∈ U' := by
        rcases hw_ts_z with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hU_sub hz, ao.tsupport_zeta_sub k hkm hz⟩, rfl⟩
      have heq_W : ∀ b, Set.EqOn (d.f_prev b) (ao.tildeW b) (U' ∩ HalfSpace n) := by
        intro b z hz
        rcases hz.1 with ⟨z₀, hz₀O', rfl⟩
        have hz₀Uc : z₀ ∈ sys.Uc := hO'_sub hz₀O'
        have hz_im : sys.Ψ z₀ ∈ sys.Ψ '' sys.Uc := ⟨z₀, hz₀Uc, rfl⟩
        have hz₀_inv : sys.Ψinv (sys.Ψ z₀) = z₀ := sys.left_inv z₀ hz₀Uc
        rw [d.f_prev_def, ampObjects.zetaForm, tildeVec_zetaForm]
        have htz : tildeZeta sys (ao.zeta (k - 1)) (sys.Ψ z₀) = 1 := by
          simp [tildeZeta, hz_im, hz₀_inv, hU_one z₀ hz₀O'.1]
        rw [htz, Complex.ofReal_one, one_mul]
        rfl
      have hprev_deriv_eq_W : ∀ b,
          fderivHalfSpace (d.f_prev b) w = fderivHalfSpace (ao.tildeW b) w := by
        intro b
        have h1 := ac_eqOn_fderivHalfSpace_schwartz (d.hGfp_eq b) hw
        have h2 := fderivHalfSpace_eq_of_ext hU'_open
          (((d.Gfp b).smooth 1).contDiffOn.mono (Set.subset_univ _))
          (fun z hz => (d.hGfp_eq b hz.2).symm.trans (heq_W b hz)) hwU' hw
        rw [h1, h2]
      have hg_succ : ∀ b z, d.g b z = (ao.tildeZetaFn k z : ℂ) * d.f_prev b z := fun b z => by
        rw [d.g_def, d.f_prev_def, ac_tildeVec_zetaForm_succ_eq ao hk1 hkm ao.W b z]
      have hnorm_prod : ∀ b,
          (ao.tildeZetaFn k w : ℂ) * partialNormalH (ao.tildeW b) w =
            partialNormalH (d.g b) w -
              ((C87.partialNormal (ao.tildeZetaFn k) w : ℝ) : ℂ) * d.f_prev b w := by
        intro b
        have hfn : d.g b = fun z => (ao.tildeZetaFn k z : ℂ) * d.f_prev b z := funext (hg_succ b)
        have hp := ac_partialNormalH_mul_contDiff d.hζ_cd (d.hf_prev_sm b) hw
        rw [← hfn] at hp
        have hd : partialNormalH (d.f_prev b) w = partialNormalH (ao.tildeW b) w := by
          simp only [partialNormalH, hprev_deriv_eq_W b]
        rw [hd] at hp
        linear_combination -hp
      have htan_prod : ∀ i b,
          (ao.tildeZetaFn k w : ℂ) * partialTangentialH i (ao.tildeW b) w =
            partialTangentialH i (d.g b) w -
              ((C87.partialTangential i (ao.tildeZetaFn k) w : ℝ) : ℂ) * d.f_prev b w := by
        intro i b
        have hfn : d.g b = fun z => (ao.tildeZetaFn k z : ℂ) * d.f_prev b z := funext (hg_succ b)
        have hp := ac_partialTangentialH_mul_contDiff i d.hζ_cd (d.hf_prev_sm b) hw
        rw [← hfn] at hp
        have hd : partialTangentialH i (d.f_prev b) w = partialTangentialH i (ao.tildeW b) w := by
          simp only [partialTangentialH, hprev_deriv_eq_W b]
        rw [hd] at hp
        linear_combination -hp
      dsimp only [genChartD, genCommSymbol]
      have hS_eq : (ao.tildeZetaFn k w : ℂ) * ((sys.aFn w : ℂ) *
            sp.S_mat.mulVec (fun b => partialNormalH (ao.tildeW b) w) a) =
          (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a -
            (((sys.aFn w * C87.partialNormal (ao.tildeZetaFn k) w : ℝ) : ℂ) •
              sp.S_mat).mulVec (fun b => d.f_prev b w) a := by
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        conv_lhs => rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_left_comm (ao.tildeZetaFn k w : ℂ) (sp.S_mat a b), hnorm_prod b]
        push_cast; ring
      have htan_eq : (ao.tildeZetaFn k w : ℂ) *
            (∑ i : Fin (2 * n - 1),
              (sp.D_tan i w).mulVec (fun b => partialTangentialH i (ao.tildeW b) w) a) =
          (∑ i : Fin (2 * n - 1),
            (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) -
            (∑ i : Fin (2 * n - 1),
              (((C87.partialTangential i (ao.tildeZetaFn k) w : ℝ) : ℂ) • sp.D_tan i w)).mulVec
                (fun b => d.f_prev b w) a := by
        rw [Finset.mul_sum, Matrix.sum_mulVec, Finset.sum_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_left_comm (ao.tildeZetaFn k w : ℂ) (sp.D_tan i w a b), htan_prod i b]
        ring
      have hD0_eq : (ao.tildeZetaFn k w : ℂ) * (sp.D_0 w).mulVec (fun b => ao.tildeW b w) a =
          (sp.D_0 w).mulVec (fun b => d.g b w) a := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [d.hg_eq b w]; ring
      rw [mul_add, mul_add, hS_eq, htan_eq, hD0_eq, Matrix.add_mulVec, Pi.add_apply]
      ring
    · have hopen_c : IsOpen (tsupport (ao.tildeZetaFn k))ᶜ := d.htz_comp.isClosed.isOpen_compl
      have hζ_ev0 : ao.tildeZetaFn k =ᶠ[𝓝 w] (0 : C87.ChartSpace n → ℝ) := by
        filter_upwards [hopen_c.mem_nhds hw_supp] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hζ_0 : ao.tildeZetaFn k w = 0 := hζ_ev0.eq_of_nhds
      have hpn_ζ0 : C87.partialNormal (ao.tildeZetaFn k) w = 0 := by
        simp [C87.partialNormal, hζ_ev0.fderiv_eq]
      have hpt_ζ0 : ∀ i, C87.partialTangential i (ao.tildeZetaFn k) w = 0 := fun i => by
        simp [C87.partialTangential, hζ_ev0.fderiv_eq]
      have hg0 : (fun b => d.g b w) = 0 := funext fun b => d.hg_van_tz b w hw_supp
      have hpn0 : (fun b => partialNormalH (d.g b) w) = 0 :=
        funext fun b => d.hpn_g_van b w hw_supp
      have hpt0 : ∀ i, (fun b => partialTangentialH i (d.g b) w) = 0 :=
        fun i => funext fun b => d.hpt_g_van i b w hw_supp
      dsimp only [genChartD, genCommSymbol]
      rw [hζ_0, hpn_ζ0, hg0, hpn0]
      simp_rw [hpt_ζ0, hpt0]
      simp [Matrix.mulVec_zero]
  -- Sub-identity B: Schwartz extensions for `D g a` and `([D, ζ̃_k] f_prev) a` on `HalfSpace n`.
  let tD0 := tildeChiMulMatrix ac.tildeChi sp.D_0
  let tDtan := fun i => tildeChiMulMatrix ac.tildeChi (sp.D_tan i)
  have htD0_cd : ∀ a' b, ContDiff ℝ ∞ (fun y => tD0 y a' b) := fun a' b =>
    ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_0 a' b)
  have htD0_cs : ∀ a' b, HasCompactSupport (fun y => tD0 y a' b) := fun a' b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htDtan_cd : ∀ i a' b, ContDiff ℝ ∞ (fun y => tDtan i y a' b) := fun i a' b =>
    ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_tan i a' b)
  have htDtan_cs : ∀ i a' b, HasCompactSupport (fun y => tDtan i y a' b) := fun i a' b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htA_eq : ∀ w ∈ tsupport (ao.tildeZetaFn k),
      tildeChiMul ac.tildeChi (fun y => (sys.aFn y : ℂ)) w = (sys.aFn w : ℂ) := fun w hw => by
    simp [tildeChiMul, d.htildeChi_one w (d.htsupp_U hw)]
  have htD0_eq : ∀ a' b w, w ∈ tsupport (ao.tildeZetaFn k) → tD0 w a' b = sp.D_0 w a' b :=
    fun a' b w hw => by simp [tD0, tildeChiMulMatrix, d.htildeChi_one w (d.htsupp_U hw)]
  have htDtan_eq : ∀ i a' b w, w ∈ tsupport (ao.tildeZetaFn k) →
      tDtan i w a' b = sp.D_tan i w a' b :=
    fun i a' b w hw => by simp [tDtan, tildeChiMulMatrix, d.htildeChi_one w (d.htsupp_U hw)]
  have hS_piece_eqS : ∀ b, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (fun w => (sys.aFn w : ℂ) * sp.S_mat a b * partialNormalH (d.g b) w)
        (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro b
    have hcd : ContDiff ℝ ∞
        (fun w => tildeChiMul ac.tildeChi (fun y => (sys.aFn y : ℂ)) w * sp.S_mat a b) :=
      d.ha_cd.mul contDiff_const
    have hcs : HasCompactSupport
        (fun w => tildeChiMul ac.tildeChi (fun y => (sys.aFn y : ℂ)) w * sp.S_mat a b) :=
      d.ha_cs.mul_right
    refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      hcd hcs (d.Gpn b), fun w hw => ?_⟩
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← d.hpn_g_eqS b hw]
    by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
    · rw [htA_eq w hw_tz]
    · simp [d.hpn_g_van b w hw_tz]
  choose US hUS_eq using hS_piece_eqS
  have htan_piece_eqS : ∀ i b, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (fun w => sp.D_tan i w a b * partialTangentialH i (d.g b) w)
        (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro i b
    refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      (htDtan_cd i a b) (htDtan_cs i a b) (d.Gpt i b), fun w hw => ?_⟩
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← d.hpt_g_eqS i b hw]
    by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
    · rw [htDtan_eq i a b w hw_tz]
    · simp [d.hpt_g_van i b w hw_tz]
  choose Utan hUtan_eq using htan_piece_eqS
  have hD0_piece_eqS : ∀ b, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (fun w => sp.D_0 w a b * d.g b w) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro b
    refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      (htD0_cd a b) (htD0_cs a b) (d.Gg b), fun w hw => ?_⟩
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, ← d.hGg_eq b hw]
    by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
    · rw [htD0_eq a b w hw_tz]
    · simp [d.hg_van_tz b w hw_tz]
  choose UD0 hUD0_eq using hD0_piece_eqS
  let U_Ssum : 𝓢(C87.ChartSpace n, ℂ) := ∑ b, US b
  let U_tanSum : 𝓢(C87.ChartSpace n, ℂ) := ∑ i, ∑ b, Utan i b
  let U_D0sum : 𝓢(C87.ChartSpace n, ℂ) := ∑ b, UD0 b
  let U_Dg : 𝓢(C87.ChartSpace n, ℂ) := U_Ssum + U_tanSum + U_D0sum
  have hS_eqOn : Set.EqOn
      (fun w => (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a)
      (U_Ssum : C87.ChartSpace n → ℂ) (HalfSpace n) := fun w hw => by
    simp only [U_Ssum, Matrix.mulVec, dotProduct, sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← hUS_eq b hw]; ring
  have htan_eqOn : Set.EqOn
      (fun w => ∑ i : Fin (2 * n - 1),
        (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a)
      (U_tanSum : C87.ChartSpace n → ℂ) (HalfSpace n) := fun w hw => by
    simp only [U_tanSum, Matrix.mulVec, dotProduct, sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => hUtan_eq i b hw
  have hD0_eqOn : Set.EqOn
      (fun w => (sp.D_0 w).mulVec (fun b => d.g b w) a)
      (U_D0sum : C87.ChartSpace n → ℂ) (HalfSpace n) := fun w hw => by
    simp only [U_D0sum, Matrix.mulVec, dotProduct, sum_apply]
    exact Finset.sum_congr rfl fun b _ => hUD0_eq b hw
  have hS_pt : ∀ w ∈ HalfSpace n,
      (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a = U_Ssum w :=
    fun w hw => hS_eqOn hw
  have htan_pt : ∀ w ∈ HalfSpace n,
      (∑ i : Fin (2 * n - 1),
        (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) = U_tanSum w :=
    fun w hw => htan_eqOn hw
  have hD0_pt : ∀ w ∈ HalfSpace n,
      (sp.D_0 w).mulVec (fun b => d.g b w) a = U_D0sum w :=
    fun w hw => hD0_eqOn hw
  have hDg_eqS : Set.EqOn (fun w => genChartD sys sp.S_mat sp.D_tan sp.D_0 d.g a w)
      (U_Dg : C87.ChartSpace n → ℂ) (HalfSpace n) := fun w hw => by
    change (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a +
        (∑ i, (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) +
        (sp.D_0 w).mulVec (fun b => d.g b w) a =
      (U_Ssum + U_tanSum + U_D0sum) w
    simp only [add_apply]
    rw [hS_pt w hw, htan_pt w hw, hD0_pt w hw]
  obtain ⟨U_cZ, hU_cZ_eq⟩ := ac_commZeta_schwartz d sp a
  intro y hy
  have hP_W_fn : ∀ b : FormIdx n p q,
      ao.opP c.s k ao.tildeW b = fun w => (ac.chi w : ℂ) * tangentialBessel c.s (d.g b) w := by
    intro b; funext w
    simp only [ampObjects.opP, chartOpP]
    congr 2; funext z
    exact (d.hg_eq b z).symm
  have hpn_PW : ∀ b, partialNormalH (ao.opP c.s k ao.tildeW b) y =
      ((C87.partialNormal ac.chi y : ℝ) : ℂ) * tangentialBessel c.s (d.g b) y +
        (ac.chi y : ℂ) * tangentialBessel c.s (partialNormalH (d.g b)) y := by
    intro b
    rw [hP_W_fn b, ac_partialNormalH_mul_contDiff ac.smooth_chi (d.hLg_sm b) hy]
    have hcomm := ((fourierBasic (n := n) c.s 0 0).2.2.2 (d.g b) (d.hg_sm b)
      ⟨tsupport (d.g b), (d.hg_cs b).isCompact,
        fun w _ hw => image_eq_zero_of_notMem_tsupport hw⟩).2.2.2.1 1 0 hy
    simp only [Function.iterate_one, ac_foldr_zero_partialTangentialH] at hcomm
    rw [hcomm]
  have hpt_PW : ∀ i b, partialTangentialH i (ao.opP c.s k ao.tildeW b) y =
      ((C87.partialTangential i ac.chi y : ℝ) : ℂ) * tangentialBessel c.s (d.g b) y +
        (ac.chi y : ℂ) * tangentialBessel c.s (partialTangentialH i (d.g b)) y := by
    intro i b
    rw [hP_W_fn b, ac_partialTangentialH_mul_contDiff i ac.smooth_chi (d.hLg_sm b) hy]
    have hcomm := ((fourierBasic (n := n) c.s 0 0).2.2.2 (d.g b) (d.hg_sm b)
      ⟨tsupport (d.g b), (d.hg_cs b).isCompact,
        fun w _ hw => image_eq_zero_of_notMem_tsupport hw⟩).2.2.2.1 0 (Pi.single i 1) hy
    simp only [Function.iterate_zero, id_eq, ac_foldr_single_one_partialTangentialH] at hcomm
    rw [hcomm]
  have hPDW : ao.opP c.s k (genChartD sys sp.S_mat sp.D_tan sp.D_0 ao.tildeW) a y =
      (ac.chi y : ℂ) * (tangentialBessel c.s (fun w => genChartD sys sp.S_mat sp.D_tan sp.D_0 d.g a w) y -
        tangentialBessel c.s (fun w =>
          (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
            (fun b => d.f_prev b w) a) y) := by
    change (ac.chi y : ℂ) * tangentialBessel c.s
        (fun w => (ao.tildeZetaFn k w : ℂ) *
          genChartD sys sp.S_mat sp.D_tan sp.D_0 ao.tildeW a w) y = _
    rw [eqOn_tangentialBessel_halfSpace c.s hD_prod hy,
      ac_tangentialBessel_sub_eqOn_schwartz c.s hDg_eqS hU_cZ_eq hy]
  have hLDg : tangentialBessel c.s (fun w => genChartD sys sp.S_mat sp.D_tan sp.D_0 d.g a w) y =
      (∑ b, tangentialBessel c.s (fun w => (sys.aFn w : ℂ) * sp.S_mat a b * partialNormalH (d.g b) w) y) +
      (∑ i, ∑ b, tangentialBessel c.s (fun w => sp.D_tan i w a b * partialTangentialH i (d.g b) w) y) +
      (∑ b, tangentialBessel c.s (fun w => sp.D_0 w a b * d.g b w) y) := by
    have hadd12 : tangentialBessel c.s (fun w => genChartD sys sp.S_mat sp.D_tan sp.D_0 d.g a w) y =
        tangentialBessel c.s (fun w =>
          (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a +
            ∑ i, (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) y +
        tangentialBessel c.s (fun w => (sp.D_0 w).mulVec (fun b => d.g b w) a) y :=
      ac_tangentialBessel_add_eqOn_schwartz c.s (G₁ := U_Ssum + U_tanSum) (G₂ := U_D0sum)
        (fun w hw => by rw [add_apply, hS_pt w hw, htan_pt w hw]) hD0_eqOn hy
    have hadd1 : tangentialBessel c.s (fun w =>
          (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a +
            ∑ i, (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) y =
        tangentialBessel c.s (fun w =>
          (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a) y +
        tangentialBessel c.s (fun w =>
          ∑ i, (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) y :=
      ac_tangentialBessel_add_eqOn_schwartz c.s hS_eqOn htan_eqOn hy
    have hS_sum : tangentialBessel c.s (fun w =>
          (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a) y =
        ∑ b, tangentialBessel c.s (fun w =>
          (sys.aFn w : ℂ) * sp.S_mat a b * partialNormalH (d.g b) w) y := by
      have heq_f : (fun w => (sys.aFn w : ℂ) * sp.S_mat.mulVec (fun b => partialNormalH (d.g b) w) a) =
          fun w => ∑ b, (sys.aFn w : ℂ) * sp.S_mat a b * partialNormalH (d.g b) w := by
        funext w
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [heq_f]
      exact ac_tangentialBessel_sum_eqOn_schwartz c.s Finset.univ _ US (fun b _ => hUS_eq b) hy
    have htan_sum : tangentialBessel c.s (fun w =>
          ∑ i, (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a) y =
        ∑ i, ∑ b, tangentialBessel c.s (fun w =>
          sp.D_tan i w a b * partialTangentialH i (d.g b) w) y := by
      have h1 := ac_tangentialBessel_sum_eqOn_schwartz c.s Finset.univ
        (fun i w => (sp.D_tan i w).mulVec (fun b => partialTangentialH i (d.g b) w) a)
        (fun i => ∑ b, Utan i b)
        (fun i _ w hw => by
          simp only [Matrix.mulVec, dotProduct, sum_apply]
          exact Finset.sum_congr rfl fun b _ => hUtan_eq i b hw)
        hy
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ac_tangentialBessel_sum_eqOn_schwartz c.s Finset.univ _ (Utan i)
        (fun b _ => hUtan_eq i b) hy
    have hD0_sum : tangentialBessel c.s (fun w => (sp.D_0 w).mulVec (fun b => d.g b w) a) y =
        ∑ b, tangentialBessel c.s (fun w => sp.D_0 w a b * d.g b w) y := by
      have heq_f : (fun w => (sp.D_0 w).mulVec (fun b => d.g b w) a) =
          fun w => ∑ b, sp.D_0 w a b * d.g b w := by
        funext w; simp only [Matrix.mulVec, dotProduct]
      rw [heq_f]
      exact ac_tangentialBessel_sum_eqOn_schwartz c.s Finset.univ _ UD0 (fun b _ => hUD0_eq b) hy
    rw [hadd12, hadd1, hS_sum, htan_sum, hD0_sum]
  have hDPW : genChartD sys sp.S_mat sp.D_tan sp.D_0 (ao.opP c.s k ao.tildeW) a y =
      (genCommSymbol sys sp.S_mat sp.D_tan ac.chi y).mulVec
        (fun b => tangentialBessel c.s (d.g b) y) a +
      (ac.chi y : ℂ) *
        ((∑ b, (sys.aFn y : ℂ) * sp.S_mat a b * tangentialBessel c.s (partialNormalH (d.g b)) y) +
         (∑ i, ∑ b, sp.D_tan i y a b * tangentialBessel c.s (partialTangentialH i (d.g b)) y) +
         (∑ b, sp.D_0 y a b * tangentialBessel c.s (d.g b) y)) := by
    dsimp only [genChartD, genCommSymbol]
    have hS_split : (sys.aFn y : ℂ) * sp.S_mat.mulVec
          (fun b => partialNormalH (ao.opP c.s k ao.tildeW b) y) a =
        (((sys.aFn y * C87.partialNormal ac.chi y : ℝ) : ℂ) • sp.S_mat).mulVec
          (fun b => tangentialBessel c.s (d.g b) y) a +
        (ac.chi y : ℂ) *
          (∑ b, (sys.aFn y : ℂ) * sp.S_mat a b * tangentialBessel c.s (partialNormalH (d.g b)) y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      simp_rw [hpn_PW]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
    have htan_split : (∑ i : Fin (2 * n - 1),
          (sp.D_tan i y).mulVec (fun b => partialTangentialH i (ao.opP c.s k ao.tildeW b) y) a) =
        (∑ i : Fin (2 * n - 1),
          (((C87.partialTangential i ac.chi y : ℝ) : ℂ) • sp.D_tan i y)).mulVec
            (fun b => tangentialBessel c.s (d.g b) y) a +
        (ac.chi y : ℂ) *
          (∑ i, ∑ b, sp.D_tan i y a b * tangentialBessel c.s (partialTangentialH i (d.g b)) y) := by
      rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      simp_rw [hpt_PW]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hD0_eq : (sp.D_0 y).mulVec (fun b => ao.opP c.s k ao.tildeW b y) a =
        (ac.chi y : ℂ) * (∑ b, sp.D_0 y a b * tangentialBessel c.s (d.g b) y) := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [hP_W_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hS_split, htan_split, hD0_eq, Matrix.add_mulVec, Pi.add_apply]
    ring
  change genChartD sys sp.S_mat sp.D_tan sp.D_0 (ao.opP c.s k ao.tildeW) a y -
      ao.opP c.s k (genChartD sys sp.S_mat sp.D_tan sp.D_0 ao.tildeW) a y =
    termNChi a y + termCommLambda a y + termCommZeta a y
  rw [hDPW, hPDW, hLDg]
  have hcomm_D0 : commBesselMatrix c.s sp.D_0 d.g a y =
      (∑ b, tangentialBessel c.s (fun w => sp.D_0 w a b * d.g b w) y) -
        (∑ b, sp.D_0 y a b * tangentialBessel c.s (d.g b) y) := by
    simp [commBesselMatrix, commBessel, Finset.sum_sub_distrib]
  have hcomm_Dtan : (∑ i, commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) =
      (∑ i, ∑ b, tangentialBessel c.s (fun w => sp.D_tan i w a b * partialTangentialH i (d.g b) w) y) -
        (∑ i, ∑ b, sp.D_tan i y a b * tangentialBessel c.s (partialTangentialH i (d.g b)) y) := by
    simp [commBesselMatrix, commBessel, Finset.sum_sub_distrib]
  have hcomm_aS : commBesselMatrix c.s (fun w => (sys.aFn w : ℂ) • sp.S_mat)
        (fun b => partialNormalH (d.g b)) a y =
      (∑ b, tangentialBessel c.s (fun w => (sys.aFn w : ℂ) * sp.S_mat a b * partialNormalH (d.g b) w) y) -
        (∑ b, (sys.aFn y : ℂ) * sp.S_mat a b * tangentialBessel c.s (partialNormalH (d.g b)) y) := by
    simp [commBesselMatrix, commBessel, Finset.sum_sub_distrib]
  dsimp only [termNChi, termCommLambda, termCommZeta]
  rw [hcomm_D0, hcomm_Dtan, hcomm_aS]
  ring

private lemma ac_step3 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    ∀ {q' : ℕ} (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q'),
      vecTangentialNorm 0 (fun a y =>
        (genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan ac.chi y).mulVec
          (fun b => tangentialBessel c.s (d.g b) y) a) ≤
        ENNReal.ofReal (c.betaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
  intro q' sp
  let sys := fs.st.stdSys
  let Nchi := genCommSymbol sys sp.S_mat sp.D_tan ac.chi
  let B := tildeChiMulMatrix ac.tildeChi Nchi
  obtain ⟨hB_cd, hB_cs, hNchi_eq_B⟩ := ac_commSymbol_chi_props sp
  have hmf_0 := ((multFixed fs.st.S.hn 0).2 sp.card_le ac.card_formIdx_curr_le_dpq B
    hB_cd hB_cs).2 (fun b y => tangentialBessel c.s (d.g b) y) d.hLg_memLp
  have hmf_s := (multFixed fs.st.S.hn c.s).2 sp.card_le ac.card_formIdx_curr_le_dpq B hB_cd hB_cs
  have hbeta_mono : ac.betaBracketMatrix 0 Nchi ≤ ac.betaBracketMatrix c.s Nchi := by
    have habs : |(0 : ℝ)| ≤ |c.s| := by
      rw [abs_zero]
      exact abs_nonneg c.s
    have hpow2 : (2 : ℝ) ^ (|(0 : ℝ)| / 2 : ℝ) ≤ (2 : ℝ) ^ (|c.s| / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [abs_zero, zero_div]
        exact div_nonneg (abs_nonneg c.s) (by norm_num))
    have hm_le : multBetaMatrix 0 B ≤ multBetaMatrix c.s B := by
      unfold multBetaMatrix
      refine finsetFoldMax_le (multBetaMatrix_nonneg _ _) fun ab _ => ?_
      exact (multBeta_mono_abs habs (hmf_s.1 ab.1 ab.2).ne).trans
        (le_multBetaMatrix _ _ ab.1 ab.2)
    unfold admissibleConstants.betaBracketMatrix
    have h1 : 0 ≤ (ac.dpq : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (2 : ℝ) ^ (|(0 : ℝ)| / 2 : ℝ) := by positivity
    have h3 : 0 ≤ multBetaMatrix 0 B := multBetaMatrix_nonneg _ _
    gcongr
  have hbeta_eq : (dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|(0 : ℝ)| / 2 : ℝ) * multBetaMatrix 0 B =
      ac.betaBracketMatrix 0 Nchi := rfl
  have hmf_0' :
      vecTangentialNorm 0 (fun a y => (B y).mulVec (fun b => tangentialBessel c.s (d.g b) y) a) ≤
        ENNReal.ofReal (ac.betaBracketMatrix 0 Nchi) *
          vecTangentialNorm 0 (fun b y => tangentialBessel c.s (d.g b) y) := by
    rw [← hbeta_eq]
    exact hmf_0
  have hbeta_nn : 0 ≤ c.betaStar := ampConstBetaStar_nonneg ac c.s
  rw [show (fun a y => (genCommSymbol sys sp.S_mat sp.D_tan ac.chi y).mulVec
      (fun b => tangentialBessel c.s (d.g b) y) a) =
    fun a y => (B y).mulVec (fun b => tangentialBessel c.s (d.g b) y) a from
      funext fun a => funext fun y => by
        have hNB : genCommSymbol sys sp.S_mat sp.D_tan ac.chi y = B y := congrFun hNchi_eq_B y
        rw [hNB]]
  calc vecTangentialNorm 0 (fun a y => (B y).mulVec (fun b => tangentialBessel c.s (d.g b) y) a)
      ≤ ENNReal.ofReal (ac.betaBracketMatrix 0 Nchi) *
          vecTangentialNorm 0 (fun b y => tangentialBessel c.s (d.g b) y) := hmf_0'
    _ ≤ ENNReal.ofReal c.betaStar * ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (hbeta_mono.trans sp.beta_Nchi_le))
            d.hLg_norm0 zero_le zero_le
    _ = ENNReal.ofReal (c.betaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hbeta_nn]
          congr 1; ring

private lemma ac_step4 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    ∀ {q' : ℕ} (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q'),
      vecTangentialNorm 0 (fun a y =>
        (ac.chi y : ℂ) * tangentialBessel c.s
          (fun w =>
            (genCommSymbol fs.st.stdSys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
              (fun b => d.f_prev b w) a) y) ≤
        ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  intro q' sp
  let sys := fs.st.stdSys
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  let Ψsym : C87.ChartSpace n → Matrix (FormIdx n p q') (FormIdx n p q) ℂ :=
    fun w => (σ : ℂ) • genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w
  let T : ChartVec n p q' := fun a w =>
    ((σ⁻¹ : ℝ) : ℂ) * (Ψsym w).mulVec (fun b => d.f_prev b w) a
  have hT_eq : ∀ a w,
      (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
        (fun b => d.f_prev b w) a = T a w := by
    intro a w
    dsimp only [T]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Ψsym]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'),
      one_mul]
  have hT_eqS : ∀ a, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (T a) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := fun a => by
    obtain ⟨U, hU⟩ := ac_commZeta_schwartz d sp a
    exact ⟨U, fun w hw => by rw [← hT_eq a w]; exact hU hw⟩
  choose UT hUT_eq using hT_eqS
  have hT_memLp : ∀ a, MeasureTheory.MemLp (T a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    fun a => ac_memLp_of_eqOn_schwartz (hUT_eq a)
  have hLT_eqS : ∀ a, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (tangentialBessel c.s (T a)) (U : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun a => ⟨_, ac_tangentialBessel_eqOn_tangentialMultCLM c.s (hUT_eq a)⟩
  have hLT_memLp : ∀ a, MeasureTheory.MemLp (tangentialBessel c.s (T a)) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    fun a => ac_memLp_of_eqOn_schwartz (hLT_eqS a).choose_spec
  have hT_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (T a) :=
    fun a => ac_smoothOnHalfSpaceW9_of_eqOn_schwartz (hUT_eq a)
  have hT_supp : ∀ a, ∃ K : Set (C87.ChartSpace n),
      IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → T a y = 0 := by
    intro a
    refine ⟨tsupport (ao.tildeZetaFn k), d.htz_comp, fun y _ hy => ?_⟩
    have hopen_c : IsOpen (tsupport (ao.tildeZetaFn k))ᶜ := d.htz_comp.isClosed.isOpen_compl
    have hev0 : ao.tildeZetaFn k =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
      filter_upwards [hopen_c.mem_nhds hy] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hpn : C87.partialNormal (ao.tildeZetaFn k) y = 0 := by
      simp [C87.partialNormal, hev0.fderiv_eq]
    have hpt : ∀ i, C87.partialTangential i (ao.tildeZetaFn k) y = 0 := fun i => by
      simp [C87.partialTangential, hev0.fderiv_eq]
    have hsym0 : genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) y = 0 := by
      ext a' b'; simp [genCommSymbol, hpn, hpt]
    have hΨy0 : Ψsym y = 0 := by simp [Ψsym, hsym0]
    simp [T, hΨy0]
  have hT_fin : ∀ a, scalarTangentialNorm c.s (T a) < ⊤ := fun a =>
    ((fourierBasic (n := n) c.s 0 0).2.2.2 (T a) (hT_sm a) (hT_supp a)).2.2.2.2.1 c.s
  have hT_bd : vecTangentialNorm c.s T ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
    d.hAc_T sp.card_le sp.commSymbol_tildeZeta_mem
  have heq_chi : ∀ a,
      (fun y => (ac.chi y : ℂ) * tangentialBessel c.s
        (fun w => (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
          (fun b => d.f_prev b w) a) y) =
      fun y => (ac.chi y : ℂ) * tangentialBessel c.s (T a) y := by
    intro a; funext y; simp_rw [hT_eq a]
  rw [show (fun a y => (ac.chi y : ℂ) * tangentialBessel c.s
      (fun w => (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
        (fun b => d.f_prev b w) a) y) =
    fun a y => (ac.chi y : ℂ) * tangentialBessel c.s (T a) y from funext heq_chi]
  calc vecTangentialNorm 0 (fun a y => (ac.chi y : ℂ) * tangentialBessel c.s (T a) y)
      ≤ vecTangentialNorm 0 (fun a y => tangentialBessel c.s (T a) y) :=
          ac_vecTangentialNorm_chi_mul_le ac _ hLT_memLp
    _ = vecTangentialNorm c.s T := ac_vecTangentialNorm_bessel_zero_eq c.s T hT_memLp hT_fin
    _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := hT_bd

private lemma ac_step56_parts {n p q m k q' : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao)
    (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q') :
    let tD0 := tildeChiMulMatrix ac.tildeChi sp.D_0
    let tDtan := fun i => tildeChiMulMatrix ac.tildeChi (sp.D_tan i)
    let taS := tildeChiMulMatrix ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ) • sp.S_mat)
    let C0 : ChartVec n p q' := commBesselMatrix c.s tD0 d.g
    let Ci : Fin (2 * n - 1) → ChartVec n p q' :=
      fun i => commBesselMatrix c.s (tDtan i) (fun b => partialTangentialH i (d.g b))
    let CaS : ChartVec n p q' := commBesselMatrix c.s taS (fun b => partialNormalH (d.g b))
    let χC0 : ChartVec n p q' := fun a y => (ac.chi y : ℂ) * C0 a y
    let χCi : Fin (2 * n - 1) → ChartVec n p q' := fun i a y => (ac.chi y : ℂ) * Ci i a y
    let χCaS : ChartVec n p q' := fun a y => (ac.chi y : ℂ) * CaS a y
    (∀ a, MeasureTheory.MemLp (χC0 a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) ∧
    (∀ i a, MeasureTheory.MemLp (χCi i a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) ∧
    (∀ a, MeasureTheory.MemLp (χCaS a) 2 (MeasureTheory.volume.restrict (HalfSpace n))) ∧
    ((fun a y => -((ac.chi y : ℂ) *
      (commBesselMatrix c.s sp.D_0 d.g a y +
        (∑ i : Fin (2 * n - 1),
          commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) +
        commBesselMatrix c.s (fun w => (fs.st.stdSys.aFn w : ℂ) • sp.S_mat)
          (fun b => partialNormalH (d.g b)) a y))) = -(χC0 + (∑ i, χCi i) + χCaS)) ∧
    vecTangentialNorm 0 C0 ≤ ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) ∧
    (∀ i, vecTangentialNorm 0 (Ci i) ≤
      ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)) ∧
    vecTangentialNorm 0 CaS ≤ ENNReal.ofReal (c.GammaStar * c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  let sys := fs.st.stdSys
  let tD0 := tildeChiMulMatrix ac.tildeChi sp.D_0
  let tDtan := fun i => tildeChiMulMatrix ac.tildeChi (sp.D_tan i)
  let taS := tildeChiMulMatrix ac.tildeChi (fun w => (sys.aFn w : ℂ) • sp.S_mat)
  have htD0_cd : ∀ a b, ContDiff ℝ ∞ (fun y => tD0 y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_0 a b)
  have htD0_cs : ∀ a b, HasCompactSupport (fun y => tD0 y a b) := fun a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htDtan_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => tDtan i y a b) := fun i a b =>
    ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_tan i a b)
  have htDtan_cs : ∀ i a b, HasCompactSupport (fun y => tDtan i y a b) := fun i a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htaS_cd : ∀ a b, ContDiff ℝ ∞ (fun y => taS y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mul contDiffOn_const)
  have htaS_cs : ∀ a b, HasCompactSupport (fun y => taS y a b) := fun a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have hloc_D0 : ∀ a y, (ac.chi y : ℂ) * commBesselMatrix c.s sp.D_0 d.g a y =
      (ac.chi y : ℂ) * commBesselMatrix c.s tD0 d.g a y := by
    intro a y
    simp only [commBesselMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hh : ∀ w, ac.tildeChi w ≠ 1 → d.g b w = 0 := fun w hw =>
      d.hg_van_tz b w fun hmem => hw (d.htildeChi_one w (d.htsupp_U hmem))
    exact congrFun (ac.chi_commBessel_tildeChiMul_eq c.s (fun w => sp.D_0 w a b) (d.g b) hh) y
  have hloc_Dtan : ∀ i a y,
      (ac.chi y : ℂ) * commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y =
      (ac.chi y : ℂ) * commBesselMatrix c.s (tDtan i) (fun b => partialTangentialH i (d.g b)) a y := by
    intro i a y
    simp only [commBesselMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hh : ∀ w, ac.tildeChi w ≠ 1 → partialTangentialH i (d.g b) w = 0 := fun w hw =>
      d.hpt_g_van i b w fun hmem => hw (d.htildeChi_one w (d.htsupp_U hmem))
    exact congrFun (ac.chi_commBessel_tildeChiMul_eq c.s
      (fun w => sp.D_tan i w a b) (partialTangentialH i (d.g b)) hh) y
  have hloc_aS : ∀ a y,
      (ac.chi y : ℂ) * commBesselMatrix c.s (fun w => (sys.aFn w : ℂ) • sp.S_mat)
        (fun b => partialNormalH (d.g b)) a y =
      (ac.chi y : ℂ) * commBesselMatrix c.s taS (fun b => partialNormalH (d.g b)) a y := by
    intro a y
    simp only [commBesselMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hh : ∀ w, ac.tildeChi w ≠ 1 → partialNormalH (d.g b) w = 0 := fun w hw =>
      d.hpn_g_van b w fun hmem => hw (d.htildeChi_one w (d.htsupp_U hmem))
    exact congrFun (ac.chi_commBessel_tildeChiMul_eq c.s
      (fun w => ((sys.aFn w : ℂ) • sp.S_mat) a b) (partialNormalH (d.g b)) hh) y
  let C0 : ChartVec n p q' := commBesselMatrix c.s tD0 d.g
  let Ci : Fin (2 * n - 1) → ChartVec n p q' :=
    fun i => commBesselMatrix c.s (tDtan i) (fun b => partialTangentialH i (d.g b))
  let CaS : ChartVec n p q' := commBesselMatrix c.s taS (fun b => partialNormalH (d.g b))
  have hC0_memLp : ∀ a, MeasureTheory.MemLp (C0 a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s htD0_cd htD0_cs d.Gg d.hGg_eq a).choose_spec
  have hCi_memLp : ∀ i a, MeasureTheory.MemLp (Ci i a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun i a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s (htDtan_cd i) (htDtan_cs i)
        (d.Gpt i) (d.hpt_g_eqS i) a).choose_spec
  have hCaS_memLp : ∀ a, MeasureTheory.MemLp (CaS a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s htaS_cd htaS_cs
        d.Gpn d.hpn_g_eqS a).choose_spec
  have heq_neg : (fun a y => -((ac.chi y : ℂ) *
      (commBesselMatrix c.s sp.D_0 d.g a y +
        (∑ i : Fin (2 * n - 1),
          commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) +
        commBesselMatrix c.s (fun w => (sys.aFn w : ℂ) • sp.S_mat)
          (fun b => partialNormalH (d.g b)) a y))) =
      -((fun a y => (ac.chi y : ℂ) * C0 a y) +
        (∑ i, fun a y => (ac.chi y : ℂ) * Ci i a y) +
        (fun a y => (ac.chi y : ℂ) * CaS a y)) := by
    funext a y
    simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
    rw [mul_add, mul_add, Finset.mul_sum, hloc_D0, hloc_aS]
    have hts : (∑ i : Fin (2 * n - 1), (ac.chi y : ℂ) *
          commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) =
        ∑ i : Fin (2 * n - 1), (ac.chi y : ℂ) * Ci i a y :=
      Finset.sum_congr rfl fun i _ => hloc_Dtan i a y
    rw [hts]
  have hGamma_nn : 0 ≤ c.GammaStar := ampConstGammaStar_nonneg ac k c.s
  have hcomm_D0_bd : vecTangentialNorm 0 C0 ≤
      ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    have hcm := ((commutator fs.st.S.hn c.s 0).2 sp.card_le ac.card_formIdx_curr_le_dpq
      tD0 htD0_cd htD0_cs).2 d.g d.hg_sm d.hg_supp_half
    have hgamma_eq : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |(0 : ℝ)|) / 2 : ℝ) *
        commGammaMatrix c.s 0 tD0 = ac.gammaBracketMatrix c.s 0 sp.D_0 := rfl
    rw [hgamma_eq] at hcm
    have hg_sub : vecTangentialNorm (c.s + 0 - 1) d.g ≤
        ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
      (ac_vecTangentialNorm_mono (by linarith) d.g).trans d.hg_bound
    calc vecTangentialNorm 0 C0
        ≤ ENNReal.ofReal (ac.gammaBracketMatrix c.s 0 sp.D_0) *
            vecTangentialNorm (c.s + 0 - 1) d.g := hcm
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal sp.gamma_D0_le) hg_sub zero_le zero_le
      _ = ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hGamma_nn]; congr 1; ring
  have hcomm_Dtan_bd : ∀ i : Fin (2 * n - 1), vecTangentialNorm 0 (Ci i) ≤
      ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro i
    have hcm := ((commutator fs.st.S.hn c.s 0).2 sp.card_le ac.card_formIdx_curr_le_dpq
      (tDtan i) (htDtan_cd i) (htDtan_cs i)).2
      (fun b => partialTangentialH i (d.g b)) (d.hpt_g_sm i) (d.hpt_g_supp i)
    have hgamma_eq : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |(0 : ℝ)|) / 2 : ℝ) *
        commGammaMatrix c.s 0 (tDtan i) = ac.gammaBracketMatrix c.s 0 (sp.D_tan i) := rfl
    rw [hgamma_eq] at hcm
    have hpt_bd : vecTangentialNorm (c.s + 0 - 1) (fun b => partialTangentialH i (d.g b)) ≤
        ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
      rw [add_zero]
      exact (ac_vecTangentialNorm_partialTangentialH_le c.s i d.g d.hg_sm
        (fun b => ⟨tsupport (d.g b), (d.hg_cs b).isCompact,
          fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩)).trans d.hg_bound
    calc vecTangentialNorm 0 (Ci i)
        ≤ ENNReal.ofReal (ac.gammaBracketMatrix c.s 0 (sp.D_tan i)) *
            vecTangentialNorm (c.s + 0 - 1) (fun b => partialTangentialH i (d.g b)) := hcm
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (sp.gamma_Dtan_le i)) hpt_bd zero_le zero_le
      _ = ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hGamma_nn]; congr 1; ring
  have hcomm_aS_bd : vecTangentialNorm 0 CaS ≤
      ENNReal.ofReal (c.GammaStar * c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    have hcm := ((commutator fs.st.S.hn c.s 0).2 sp.card_le ac.card_formIdx_curr_le_dpq
      taS htaS_cd htaS_cs).2 (fun b => partialNormalH (d.g b)) d.hpn_g_sm d.hpn_g_supp
    have hgamma_eq : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |(0 : ℝ)|) / 2 : ℝ) *
        commGammaMatrix c.s 0 taS =
        ac.gammaBracketMatrix c.s 0 (fun w => (sys.aFn w : ℂ) • sp.S_mat) := rfl
    rw [hgamma_eq] at hcm
    have hpn_bd : vecTangentialNorm (c.s + 0 - 1) (fun b => partialNormalH (d.g b)) ≤
        ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
      rw [add_zero]; exact d.hpn_bound
    calc vecTangentialNorm 0 CaS
        ≤ ENNReal.ofReal (ac.gammaBracketMatrix c.s 0 (fun w => (sys.aFn w : ℂ) • sp.S_mat)) *
            vecTangentialNorm (c.s + 0 - 1) (fun b => partialNormalH (d.g b)) := hcm
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal sp.gamma_aS_le) hpn_bd zero_le zero_le
      _ = ENNReal.ofReal (c.GammaStar * c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hGamma_nn]; congr 1; ring
  exact ⟨fun a => ac_memLp_chi_mul ac (hC0_memLp a),
    fun i a => ac_memLp_chi_mul ac (hCi_memLp i a),
    fun a => ac_memLp_chi_mul ac (hCaS_memLp a),
    heq_neg, hcomm_D0_bd, hcomm_Dtan_bd, hcomm_aS_bd⟩

private lemma ac_step56 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    ∀ {q' : ℕ} (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q'),
      vecTangentialNorm 0 (fun a y =>
        -((ac.chi y : ℂ) *
          (commBesselMatrix c.s sp.D_0 d.g a y +
            (∑ i : Fin (2 * n - 1),
              commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) +
            commBesselMatrix c.s (fun w => (fs.st.stdSys.aFn w : ℂ) • sp.S_mat)
              (fun b => partialNormalH (d.g b)) a y))) ≤
        ENNReal.ofReal (c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  intro q' sp
  let sys := fs.st.stdSys
  let tD0 := tildeChiMulMatrix ac.tildeChi sp.D_0
  let tDtan := fun i => tildeChiMulMatrix ac.tildeChi (sp.D_tan i)
  let taS := tildeChiMulMatrix ac.tildeChi (fun w => (sys.aFn w : ℂ) • sp.S_mat)
  let C0 : ChartVec n p q' := commBesselMatrix c.s tD0 d.g
  let Ci : Fin (2 * n - 1) → ChartVec n p q' :=
    fun i => commBesselMatrix c.s (tDtan i) (fun b => partialTangentialH i (d.g b))
  let CaS : ChartVec n p q' := commBesselMatrix c.s taS (fun b => partialNormalH (d.g b))
  let χC0 : ChartVec n p q' := fun a y => (ac.chi y : ℂ) * C0 a y
  let χCi : Fin (2 * n - 1) → ChartVec n p q' := fun i a y => (ac.chi y : ℂ) * Ci i a y
  let χCaS : ChartVec n p q' := fun a y => (ac.chi y : ℂ) * CaS a y
  obtain ⟨hχC0_memLp, hχCi_memLp, hχCaS_memLp, heq_neg,
    hcomm_D0_bd, hcomm_Dtan_bd, hcomm_aS_bd⟩ := ac_step56_parts d sp
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hχCi_sum_memLp : ∀ a, MeasureTheory.MemLp ((∑ i, χCi i) a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro a
    have heq : (∑ i, χCi i) a = fun y => ∑ i, χCi i a y := by
      funext y; simp [Finset.sum_apply]
    rw [heq]
    exact MeasureTheory.memLp_finsetSum Finset.univ fun i _ => hχCi_memLp i a
  have hsum_memLp : ∀ a, MeasureTheory.MemLp ((χC0 + (∑ i, χCi i) + χCaS) a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ((hχC0_memLp a).add (hχCi_sum_memLp a)).add (hχCaS_memLp a)
  have htri : vecTangentialNorm 0 (-(χC0 + (∑ i, χCi i) + χCaS)) ≤
      vecTangentialNorm 0 χC0 + (∑ i : Fin (2 * n - 1), vecTangentialNorm 0 (χCi i)) +
        vecTangentialNorm 0 χCaS := by
    rw [ac_vecTangentialNorm_zero_neg _ hsum_memLp]
    exact (ac_vecTangentialNorm_zero_add_le
        (fun a => (hχC0_memLp a).add (hχCi_sum_memLp a)) hχCaS_memLp).trans
      (add_le_add
        ((ac_vecTangentialNorm_zero_add_le hχC0_memLp hχCi_sum_memLp).trans
          (add_le_add le_rfl (ac_vecTangentialNorm_zero_sum_le Finset.univ χCi
            fun i _ => hχCi_memLp i)))
        le_rfl)
  have hC0_memLp_inner : ∀ a, MeasureTheory.MemLp (C0 a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s (fun a' b => ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_0 a' b))
        (fun _ _ => hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _) d.Gg d.hGg_eq a).choose_spec
  have hCi_memLp_inner : ∀ i a, MeasureTheory.MemLp (Ci i a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun i a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s
        (fun a' b => ac.contDiff_tildeChiMul_of_Uc (sp.smooth_D_tan i a' b))
        (fun _ _ => hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _)
        (d.Gpt i) (d.hpt_g_eqS i) a).choose_spec
  have hCaS_memLp_inner : ∀ a, MeasureTheory.MemLp (CaS a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ac_memLp_of_eqOn_schwartz
      (ac_commBesselMatrix_eqOn_schwartz c.s
        (fun _ _ => ac.contDiff_tildeChiMul_of_Uc
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mul contDiffOn_const))
        (fun _ _ => hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _)
        d.Gpn d.hpn_g_eqS a).choose_spec
  have hχC0_bd := (ac_vecTangentialNorm_chi_mul_le ac C0 hC0_memLp_inner).trans hcomm_D0_bd
  have hχCi_bd : ∀ i, vecTangentialNorm 0 (χCi i) ≤
      ENNReal.ofReal (c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := fun i =>
    (ac_vecTangentialNorm_chi_mul_le ac (Ci i) (hCi_memLp_inner i)).trans (hcomm_Dtan_bd i)
  have hχCaS_bd := (ac_vecTangentialNorm_chi_mul_le ac CaS hCaS_memLp_inner).trans hcomm_aS_bd
  have hGamma_nn : 0 ≤ c.GammaStar := ampConstGammaStar_nonneg ac k c.s
  have hCk3_nn : 0 ≤ c.Ck3 := c.Ck3_nonneg
  have hCk4_nn : 0 ≤ c.Ck4 := c.Ck4_pos.le
  have hpow_le : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hσ_pos (k + 1)) (pow_le_pow_of_le_one hσ_pos.le hσ_le (Nat.le_succ k))
  have hn1 : (1 : ℝ) + ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) := by
    have hn : 1 + (2 * n - 1) = 2 * n := by have := fs.st.S.hn; omega
    exact_mod_cast hn
  let R1 : ℝ := c.GammaStar * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW
  let R2 : ℝ := c.GammaStar * c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW
  have hR1_nn : 0 ≤ R1 :=
    mul_nonneg (mul_nonneg (mul_nonneg hGamma_nn hCk3_nn) (inv_nonneg.mpr (pow_nonneg hσ_pos.le _)))
      hnu_nn
  have hR2_nn : 0 ≤ R2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hGamma_nn hCk4_nn) (inv_nonneg.mpr (pow_nonneg hσ_pos.le _)))
      hnu_nn
  have hR1_le : c.GammaStar * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW ≤ R1 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hGamma_nn hCk3_nn)) hnu_nn
  have hsum_R1 :
      (∑ _i : Fin (2 * n - 1), ENNReal.ofReal R1) =
        ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * R1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have htot_eq :
      R1 + ((2 * n - 1 : ℕ) : ℝ) * R1 + R2 =
        c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW := by
    calc R1 + ((2 * n - 1 : ℕ) : ℝ) * R1 + R2
        = (1 + ((2 * n - 1 : ℕ) : ℝ)) * R1 + R2 := by ring
      _ = 2 * (n : ℝ) * R1 + R2 := by rw [hn1]
      _ = c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW := by
          dsimp only [R1, R2]; ring
  rw [heq_neg]
  calc vecTangentialNorm 0 (-(χC0 + (∑ i, χCi i) + χCaS))
      ≤ vecTangentialNorm 0 χC0 + (∑ i : Fin (2 * n - 1), vecTangentialNorm 0 (χCi i)) +
          vecTangentialNorm 0 χCaS := htri
    _ ≤ ENNReal.ofReal R1 + (∑ _i : Fin (2 * n - 1), ENNReal.ofReal R1) + ENNReal.ofReal R2 :=
          add_le_add
            (add_le_add (hχC0_bd.trans (ENNReal.ofReal_le_ofReal hR1_le))
              (Finset.sum_le_sum fun i _ => (hχCi_bd i).trans (ENNReal.ofReal_le_ofReal hR1_le)))
            hχCaS_bd
    _ = ENNReal.ofReal R1 + ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * R1) + ENNReal.ofReal R2 := by
          rw [hsum_R1]
    _ = ENNReal.ofReal (R1 + ((2 * n - 1 : ℕ) : ℝ) * R1 + R2) := by
          rw [← ENNReal.ofReal_add hR1_nn (mul_nonneg (Nat.cast_nonneg _) hR1_nn),
            ← ENNReal.ofReal_add (add_nonneg hR1_nn (mul_nonneg (Nat.cast_nonneg _) hR1_nn)) hR2_nn]
    _ = ENNReal.ofReal (c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
          rw [htot_eq]

private lemma ac_step7 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    ∀ {q' : ℕ} (sp : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar q'),
      vecTangentialNorm 0
          (genChartD fs.st.stdSys sp.S_mat sp.D_tan sp.D_0 (ao.opP c.s k ao.tildeW) -
            ao.opP c.s k (genChartD fs.st.stdSys sp.S_mat sp.D_tan sp.D_0 ao.tildeW)) ≤
        ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  intro q' sp
  let sys := fs.st.stdSys
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  let termNChi : ChartVec n p q' := fun a y =>
    (genCommSymbol sys sp.S_mat sp.D_tan ac.chi y).mulVec
      (fun b => tangentialBessel c.s (d.g b) y) a
  let termCommLambda : ChartVec n p q' := fun a y =>
    -((ac.chi y : ℂ) *
      (commBesselMatrix c.s sp.D_0 d.g a y +
        (∑ i : Fin (2 * n - 1),
          commBesselMatrix c.s (sp.D_tan i) (fun b => partialTangentialH i (d.g b)) a y) +
        commBesselMatrix c.s (fun w => (sys.aFn w : ℂ) • sp.S_mat)
          (fun b => partialNormalH (d.g b)) a y))
  let termCommZeta : ChartVec n p q' := fun a y =>
    (ac.chi y : ℂ) * tangentialBessel c.s
      (fun w =>
        (genCommSymbol sys sp.S_mat sp.D_tan (ao.tildeZetaFn k) w).mulVec
          (fun b => d.f_prev b w) a) y
  have hNchi_memLp : ∀ a, MeasureTheory.MemLp (termNChi a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro a
    obtain ⟨hB_cd, hB_cs, hNchi_eq_B⟩ := ac_commSymbol_chi_props sp
    let Ua : 𝓢(C87.ChartSpace n, ℂ) := ∑ b,
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        (hB_cd a b) (hB_cs a b) (d.ULg b)
    refine ac_memLp_of_eqOn_schwartz (U := Ua) fun y hy => ?_
    change (∑ b, genCommSymbol sys sp.S_mat sp.D_tan ac.chi y a b * tangentialBessel c.s (d.g b) y) = Ua y
    simp only [Ua, sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hNB : genCommSymbol sys sp.S_mat sp.D_tan ac.chi y a b =
        tildeChiMulMatrix ac.tildeChi (genCommSymbol sys sp.S_mat sp.D_tan ac.chi) y a b := by
      have := congrFun (congrFun (congrFun hNchi_eq_B y) a) b
      exact this
    rw [hNB, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← d.hLg_eqS b hy]
  have hcommLambda_memLp : ∀ a, MeasureTheory.MemLp (termCommLambda a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro a
    obtain ⟨hχC0_memLp, hχCi_memLp, hχCaS_memLp, heq_neg, _, _, _⟩ := ac_step56_parts d sp
    have hχCi_sum_memLp : MeasureTheory.MemLp
        ((∑ i, fun a' y => (ac.chi y : ℂ) *
          commBesselMatrix c.s (tildeChiMulMatrix ac.tildeChi (sp.D_tan i))
            (fun b => partialTangentialH i (d.g b)) a' y) a) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) := by
      have heq : (∑ i : Fin (2 * n - 1), fun a' y => (ac.chi y : ℂ) *
            commBesselMatrix c.s (tildeChiMulMatrix ac.tildeChi (sp.D_tan i))
              (fun b => partialTangentialH i (d.g b)) a' y) a =
          fun y => ∑ i, (ac.chi y : ℂ) *
            commBesselMatrix c.s (tildeChiMulMatrix ac.tildeChi (sp.D_tan i))
              (fun b => partialTangentialH i (d.g b)) a y := by
        funext y; simp [Finset.sum_apply]
      rw [heq]
      exact MeasureTheory.memLp_finsetSum Finset.univ fun i _ => hχCi_memLp i a
    have htot := (((hχC0_memLp a).add hχCi_sum_memLp).add (hχCaS_memLp a)).neg
    have hfun : termCommLambda a =
        (-( (fun a' y => (ac.chi y : ℂ) * commBesselMatrix c.s
              (tildeChiMulMatrix ac.tildeChi sp.D_0) d.g a' y) +
            (∑ i, fun a' y => (ac.chi y : ℂ) * commBesselMatrix c.s
              (tildeChiMulMatrix ac.tildeChi (sp.D_tan i)) (fun b => partialTangentialH i (d.g b)) a' y) +
            (fun a' y => (ac.chi y : ℂ) * commBesselMatrix c.s
              (tildeChiMulMatrix ac.tildeChi (fun w => (sys.aFn w : ℂ) • sp.S_mat))
              (fun b => partialNormalH (d.g b)) a' y) )) a :=
      congrFun heq_neg a
    rwa [hfun]
  have hcommZeta_memLp : ∀ a, MeasureTheory.MemLp (termCommZeta a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro a
    obtain ⟨U, hU⟩ := ac_commZeta_schwartz d sp a
    exact ac_memLp_chi_mul ac (ac_memLp_of_eqOn_schwartz (ac_tangentialBessel_eqOn_tangentialMultCLM c.s hU))
  have htri12 : vecTangentialNorm 0 (termNChi + termCommLambda + termCommZeta) ≤
      vecTangentialNorm 0 termNChi + vecTangentialNorm 0 termCommLambda +
        vecTangentialNorm 0 termCommZeta :=
    (ac_vecTangentialNorm_zero_add_le
        (fun a => (hNchi_memLp a).add (hcommLambda_memLp a)) hcommZeta_memLp).trans
      (add_le_add (ac_vecTangentialNorm_zero_add_le hNchi_memLp hcommLambda_memLp) le_rfl)
  have hpow_le : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hσ_pos (k + 1)) (pow_le_pow_of_le_one hσ_pos.le hσ_le (Nat.le_succ k))
  have hb1 : vecTangentialNorm 0 termNChi ≤
      ENNReal.ofReal (c.betaStar * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    refine (ac_step3 d sp).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (ampConstBetaStar_nonneg ac c.s) c.Ck3_nonneg)) hnu_nn
  have hb2 : vecTangentialNorm 0 termCommLambda ≤
      ENNReal.ofReal (c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
    ac_step56 d sp
  have hb3 : vecTangentialNorm 0 termCommZeta ≤
      ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
    ac_step4 d sp
  have hR1_nn : 0 ≤ c.betaStar * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg (mul_nonneg (ampConstBetaStar_nonneg ac c.s) c.Ck3_nonneg)
      (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  have hR2_nn : 0 ≤ c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg (mul_nonneg (ampConstGammaStar_nonneg ac k c.s)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) c.Ck3_nonneg)
        c.Ck4_pos.le))
      (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  have hR3_nn : 0 ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg c.Ck2_pos.le (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  have hCk6_eq : c.Ck6 = c.betaStar * c.Ck3 + c.Ck2 +
      c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) := rfl
  rw [ac_vecTangentialNorm_congr_halfSpace 0 (ac_step12 d sp)]
  calc vecTangentialNorm 0 (termNChi + termCommLambda + termCommZeta)
      ≤ vecTangentialNorm 0 termNChi + vecTangentialNorm 0 termCommLambda +
          vecTangentialNorm 0 termCommZeta := htri12
    _ ≤ ENNReal.ofReal (c.betaStar * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          ENNReal.ofReal (c.GammaStar * (2 * (n : ℝ) * c.Ck3 + c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          add_le_add (add_le_add hb1 hb2) hb3
    _ = ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_add hR1_nn hR2_nn, ← ENNReal.ofReal_add (add_nonneg hR1_nn hR2_nn) hR3_nn,
            hCk6_eq]
          congr 1; ring

private lemma ac_halfSpace_tsupport_mem_shell {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ) (hkm : k ≤ m)
    {w : C87.ChartSpace n} (hwH : w ∈ HalfSpace n) (hw_tz : w ∈ tsupport (ao.tildeZetaFn k)) :
    w ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω) := by
  let sys := fs.st.stdSys
  obtain ⟨z, hz_tz, rfl⟩ := ac_tsupport_tildeZeta_sub ao hkm hw_tz
  have hz_shell : z ∈ fs.shellS σ := ao.tsupport_zeta_sub k hkm hz_tz
  have hz_Uc : z ∈ sys.Uc := ao.hσ.shellS_subset_Uc hz_shell
  have hz_cl : z ∈ closure fs.st.S.Ω := by
    refine (fs.st.S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz_Uc)).mpr ?_
    rw [← sys.last_eq_r z hz_Uc]
    exact hwH
  exact ⟨z, ⟨hz_shell, hz_cl⟩, rfl⟩

private lemma ac_halfSpace_im_Uc_mem_closure {n p q : ℕ} (fs : familyStanding n p q)
    {y : C87.ChartSpace n} (hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
    (hyH : y ∈ HalfSpace n) :
    y ∈ fs.st.stdSys.Ψ '' (fs.st.stdSys.Uc ∩ closure fs.st.S.Ω) := by
  let sys := fs.st.stdSys
  have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
  have hzcl : sys.Ψinv y ∈ closure fs.st.S.Ω := by
    refine (fs.st.S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
    rw [← sys.last_eq_r (sys.Ψinv y) hzUc, sys.right_inv hyUc]
    exact hyH
  exact ⟨sys.Ψinv y, ⟨hzUc, hzcl⟩, sys.right_inv hyUc⟩

private lemma ac_opP_W_props {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    (∀ a, tsupport (ao.opP c.s k ao.tildeW a) ⊆ tsupport ac.chi) ∧
    (∀ a, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (ao.opP c.s k ao.tildeW a) (U : C87.ChartSpace n → ℂ) (HalfSpace n)) ∧
    (∀ z ∈ (fs.st.stdSys.Ψinv '' tsupport ac.chi)ᶜ, ao.PW c.s k z = 0) ∧
    (∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.PW c.s k z = 0) := by
  let sys := fs.st.stdSys
  have hchi_cs_C : HasCompactSupport (fun y => (ac.chi y : ℂ)) :=
    ac.compactSupport_chi.comp_left Complex.ofReal_zero
  have hchi_cd_C : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  have hPW_supp : ∀ a, tsupport (ao.opP c.s k ao.tildeW a) ⊆ tsupport ac.chi := by
    intro a
    refine closure_mono fun y hy => ?_
    contrapose! hy
    simp only [Function.mem_support, ne_eq, not_not] at hy ⊢
    simp [ampObjects.opP, chartOpP, hy]
  have hPW_eqS : ∀ a, ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (ao.opP c.s k ao.tildeW a) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro a
    refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      hchi_cd_C hchi_cs_C (d.ULg a), fun y hy => ?_⟩
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← d.hLg_eqS a hy]
    simp only [ampObjects.opP, chartOpP]
    congr 2; funext z
    exact (d.hg_eq a z).symm
  have hPW_eq : ao.PW c.s k = untildifyForm sys (ao.opP c.s k ao.tildeW) := rfl
  obtain ⟨_, hK_chi_sub, hPW_van⟩ :=
    ac_untildifyForm_vanish_outside_chi ac (ao.opP c.s k ao.tildeW) hPW_supp
  have hPW_eq_zero_compl : ∀ z ∈ (sys.Ψinv '' tsupport ac.chi)ᶜ, ao.PW c.s k z = 0 := by
    intro z hz
    rw [hPW_eq]
    exact hPW_van z hz
  have hPW_van_R0 : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.PW c.s k z = 0 :=
    fun z _ hz => hPW_eq_zero_compl z fun hmem => hz (hK_chi_sub hmem)
  exact ⟨hPW_supp, hPW_eqS, hPW_eq_zero_compl, hPW_van_R0⟩

private lemma ac_step8 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao)
    (hcomm1 : vecTangentialNorm 0
      (chartD1 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
        ao.opP c.s k (chartD1 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW)) :
    fs.st.S.l2Norm (fs.st.S.dbar (ao.PW c.s k)) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  let sys := fs.st.stdSys
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  obtain ⟨hPW_supp, hPW_eqS, hPW_eq_zero_compl, _⟩ := ac_opP_W_props d
  obtain ⟨hK_chi_comp, hK_chi_sub, _⟩ :=
    ac_untildifyForm_vanish_outside_chi ac (ao.opP c.s k ao.tildeW) hPW_supp
  have hK_chi_open_compl : IsOpen (sys.Ψinv '' tsupport ac.chi)ᶜ :=
    hK_chi_comp.isClosed.isOpen_compl
  have hda := domAdjoint fs.st.S sys (bidegreeParameter.of_validBidegree fs.st.validBidegree)
  obtain ⟨_, _, _, _, _, _, _, hV_Uc, _⟩ := fs.st.subelliptic_V
  have hdbar_l2 : MemL2Form fs.st.S (fs.st.S.dbar (ao.PW c.s k)) :=
    (hda.2.2 hV_Uc (ao.PW c.s k) d.hPW_Dpq).2.1.2.1
  have hdbar_van : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → fs.st.S.dbar (ao.PW c.s k) z = 0 :=
    fun z hzcl hz => ac_dbar_zero_of_eq_zero_open fs.st.S hK_chi_open_compl hPW_eq_zero_compl
      (fun hmem => hz (hK_chi_sub hmem)) hzcl
  have heq_tan : ∀ a,
      Set.EqOn (tildeVec sys (fs.st.S.dbar (ao.PW c.s k)) a)
        ((chartD1 sys ac.ops (ao.opP c.s k ao.tildeW) -
          ao.opP c.s k (chartD1 sys ac.ops ao.tildeW)) a) (HalfSpace n) := by
    intro a y hyH
    have hP_W_deriv : ∀ b, fderivHalfSpace (tildeVec sys (ao.PW c.s k) b) y =
        fderivHalfSpace (ao.opP c.s k ao.tildeW b) y := by
      intro b
      obtain ⟨Ub, hUb⟩ := hPW_eqS b
      have h1 := fderivHalfSpace_eq_of_ext isOpen_univ ((Ub.smooth 1).contDiffOn)
        (fun w hw => (hUb hw.2).symm.trans (ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPW_supp b hw.2).symm)
        (Set.mem_univ y) hyH
      have h2 := fderivHalfSpace_eq_of_ext isOpen_univ ((Ub.smooth 1).contDiffOn)
        (fun w hw => (hUb hw.2).symm) (Set.mem_univ y) hyH
      change fderivHalfSpace (tildeVec sys (untildifyForm sys (ao.opP c.s k ao.tildeW)) b) y =
        fderivHalfSpace (ao.opP c.s k ao.tildeW b) y
      rw [h1, h2]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hy_cl := ac_halfSpace_im_Uc_mem_closure fs hyUc hyH
      have hPW_sm_Uc : SmoothUpToBoundaryW9 fs.st.S.Ω sys.Uc (ao.PW c.s k) :=
        d.hPW_Dpq.2.2.1.mono_open (Set.subset_univ sys.Uc)
      have hd1 : tildeVec sys (fs.st.S.dbar (ao.PW c.s k)) a y =
          chartD1 sys ac.ops (tildeVec sys (ao.PW c.s k)) a y :=
        ao.normal_algebra.dbar_eq_chartD1 sys.Uc sys.isOpen_Uc Set.Subset.rfl
          (ao.PW c.s k) hPW_sm_Uc y hy_cl a
      have hd2 : chartD1 sys ac.ops (tildeVec sys (ao.PW c.s k)) a y =
          chartD1 sys ac.ops (ao.opP c.s k ao.tildeW) a y := by
        simp only [chartD1, partialNormalH, partialTangentialH]
        congr 1
        · congr 1
          · simp_rw [hP_W_deriv]
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [hP_W_deriv]
        · have hfun : (fun b => tildeVec sys (ao.PW c.s k) b y) =
              fun b => ao.opP c.s k ao.tildeW b y := funext fun b =>
            ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPW_supp b hyH
          rw [hfun]
      have hP_D1_0 : ao.opP c.s k (chartD1 sys ac.ops ao.tildeW) a y = 0 := by
        have harg0 : Set.EqOn
            (fun w => (ao.tildeZetaFn k w : ℂ) * chartD1 sys ac.ops ao.tildeW a w) 0
            (HalfSpace n) := by
          intro w hw
          by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
          · have hsh := ac_halfSpace_tsupport_mem_shell ao c.k_le_m hw hw_tz
            change (ao.tildeZetaFn k w : ℂ) * chartD1 fs.st.stdSys ac.ops ao.tildeW a w = 0
            rw [ao.chartD1_tildeW hsh a, mul_zero]
          · simp [image_eq_zero_of_notMem_tsupport hw_tz]
        change (ac.chi y : ℂ) * tangentialBessel c.s
            (fun w => (ao.tildeZetaFn k w : ℂ) * chartD1 sys ac.ops ao.tildeW a w) y = 0
        rw [eqOn_tangentialBessel_halfSpace c.s harg0 hyH,
          ac_tangentialBessel_zero_halfSpace c.s hyH, Pi.zero_apply, mul_zero]
      change tildeVec sys (fs.st.S.dbar (ao.PW c.s k)) a y =
        chartD1 sys ac.ops (ao.opP c.s k ao.tildeW) a y -
          ao.opP c.s k (chartD1 sys ac.ops ao.tildeW) a y
      rw [hd1, hd2, hP_D1_0, sub_zero]
    · have hL0 : tildeVec sys (fs.st.S.dbar (ao.PW c.s k)) a y = 0 := by
        rcases a with ⟨I, J⟩
        unfold tildeVec tildeCoeff
        split_ifs with h
        · exact absurd h.1 hyUc
        · rfl
      have hchi_Uc : tsupport ac.chi ⊆ sys.Ψ '' sys.Uc :=
        ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
      have hnot_chi : y ∉ tsupport ac.chi := fun h => hyUc (hchi_Uc h)
      have hchi_y : ac.chi y = 0 := image_eq_zero_of_notMem_tsupport hnot_chi
      have hPW_val0 : ∀ b, ao.opP c.s k ao.tildeW b y = 0 := fun b => by
        simp [ampObjects.opP, chartOpP, hchi_y]
      have hPW_fd0 : ∀ b, fderivHalfSpace (ao.opP c.s k ao.tildeW b) y = 0 := fun b =>
        ac_fderivHalfSpace_zero_of_notMem_tsupport hnot_chi
      have hD1_0 : chartD1 sys ac.ops (ao.opP c.s k ao.tildeW) a y = 0 := by
        simp only [chartD1, partialNormalH, partialTangentialH, hPW_fd0, hPW_val0]
        simp only [Matrix.mulVec, dotProduct, zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have hP_D1_0 : ao.opP c.s k (chartD1 sys ac.ops ao.tildeW) a y = 0 := by
        simp [ampObjects.opP, chartOpP, hchi_y]
      change tildeVec sys (fs.st.S.dbar (ao.PW c.s k)) a y =
        chartD1 sys ac.ops (ao.opP c.s k ao.tildeW) a y -
          ao.opP c.s k (chartD1 sys ac.ops ao.tildeW) a y
      rw [hL0, hD1_0, hP_D1_0, sub_zero]
  have htan_dbar : vecTangentialNorm 0 (tildeVec sys (fs.st.S.dbar (ao.PW c.s k))) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    rw [ac_vecTangentialNorm_congr_halfSpace 0 heq_tan]
    exact hcomm1
  have hR_nn : 0 ≤ c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg c.Ck6_pos.le (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  simpa only [mul_assoc] using
    ac_l2Norm_le_sqrt_kappaPlus_of_tangential hR_nn hdbar_l2 hdbar_van htan_dbar

private lemma ac_step9 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao) :
    fs.st.S.l2Norm (ao.PW c.s k) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW := by
  let sys := fs.st.stdSys
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  obtain ⟨hPW_supp, _, _, hPW_van_R0⟩ := ac_opP_W_props d
  have hPW_l2 : MemL2Form fs.st.S (ao.PW c.s k) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      d.hPW_Dpq.2.2.1.continuousOn
  have htan_PW : vecTangentialNorm 0 (tildeVec sys (ao.PW c.s k)) ≤
      ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    have heq_tan : ∀ a,
        Set.EqOn (tildeVec sys (ao.PW c.s k) a) (ao.opP c.s k ao.tildeW a) (HalfSpace n) :=
      fun a => ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPW_supp a
    rw [ac_vecTangentialNorm_congr_halfSpace 0 heq_tan]
    have hP_W_fn : ao.opP c.s k ao.tildeW =
        fun a y => (ac.chi y : ℂ) * tangentialBessel c.s (d.g a) y := by
      funext a y
      simp only [ampObjects.opP, chartOpP]
      congr 2; funext z
      exact (d.hg_eq a z).symm
    rw [hP_W_fn]
    exact (ac_vecTangentialNorm_chi_mul_le ac _ d.hLg_memLp).trans d.hLg_norm0
  have hR_nn : 0 ≤ c.Ck3 * (σ ^ k)⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg c.Ck3_nonneg (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  simpa only [mul_assoc] using
    ac_l2Norm_le_sqrt_kappaPlus_of_tangential hR_nn hPW_l2 hPW_van_R0 htan_PW

private lemma ac_step10 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    {c : ampConstants ac k Cprev} {ao : ampObjects ac σ}
    (d : AmpCommSetup c ao)
    (hcomm2 : vecTangentialNorm 0
      (chartD2 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
        ao.opP c.s k (chartD2 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW)) :
    formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) c.s (fs.st.S.vartheta ao.W) = ao.Pv c.s k ∧
    fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  let sys := fs.st.stdSys
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hPv_eq_PWv :
      formOpP sys ac.chi (ao.tildeZetaFn k) c.s (fs.st.S.vartheta ao.W) = ao.Pv c.s k := by
    have harg_eq : ∀ a : FormIdx n p (q - 1),
        (fun w => (ao.tildeZetaFn k w : ℂ) * tildeVec sys (fs.st.S.vartheta ao.W) a w) =
        (fun w => (ao.tildeZetaFn k w : ℂ) * tildeVec sys ao.v a w) := by
      intro a
      funext w
      by_cases hw_in : w ∈ sys.Ψ '' sys.Uc ∧ w.2 ≤ 0
      · by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
        · have hwH : w ∈ HalfSpace n := by simpa [HalfSpace, C87.halfSpaceClosed] using hw_in.2
          obtain ⟨z, hz_shcl, hzw⟩ := ac_halfSpace_tsupport_mem_shell ao c.k_le_m hwH hw_tz
          have hzUc : z ∈ sys.Uc := ao.hσ.shellS_subset_Uc hz_shcl.1
          have hinv : sys.Ψinv w = z := by rw [← hzw, sys.left_inv z hzUc]
          rcases a with ⟨I, J⟩
          have hvartheta : fs.st.S.vartheta ao.W z = ao.v z := ao.vartheta_W_shell z hz_shcl
          change (ao.tildeZetaFn k w : ℂ) * tildeCoeff sys (fs.st.S.vartheta ao.W) I J w =
            (ao.tildeZetaFn k w : ℂ) * tildeCoeff sys ao.v I J w
          unfold tildeCoeff
          split_ifs
          rw [hinv]
          change (ao.tildeZetaFn k w : ℂ) *
              FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z) (fs.st.S.vartheta ao.W z)) I J =
            (ao.tildeZetaFn k w : ℂ) *
              FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z) (ao.v z)) I J
          rw [hvartheta]
        · simp [image_eq_zero_of_notMem_tsupport hw_tz]
      · rcases a with ⟨I, J⟩
        change (ao.tildeZetaFn k w : ℂ) * tildeCoeff sys (fs.st.S.vartheta ao.W) I J w =
          (ao.tildeZetaFn k w : ℂ) * tildeCoeff sys ao.v I J w
        unfold tildeCoeff
        split_ifs
        rfl
    change untildifyForm sys (chartOpP ac.chi (ao.tildeZetaFn k) c.s
        (tildeVec sys (fs.st.S.vartheta ao.W))) =
      untildifyForm sys (chartOpP ac.chi (ao.tildeZetaFn k) c.s (tildeVec sys ao.v))
    exact congrArg (untildifyForm sys)
      (funext fun a => funext fun y => by simp only [chartOpP, harg_eq a])
  refine ⟨hPv_eq_PWv, ?_⟩
  obtain ⟨hPW_supp, hPW_eqS, hPW_eq_zero_compl, _⟩ := ac_opP_W_props d
  obtain ⟨hK_chi_comp, hK_chi_sub, _⟩ :=
    ac_untildifyForm_vanish_outside_chi ac (ao.opP c.s k ao.tildeW) hPW_supp
  have hK_chi_open_compl : IsOpen (sys.Ψinv '' tsupport ac.chi)ᶜ :=
    hK_chi_comp.isClosed.isOpen_compl
  have hda := domAdjoint fs.st.S sys (bidegreeParameter.of_validBidegree fs.st.validBidegree)
  obtain ⟨_, _, _, _, _, _, _, hV_Uc, _⟩ := fs.st.subelliptic_V
  have hvartheta_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k)) := by
    have hds := (hda.2.2 hV_Uc (ao.PW c.s k) d.hPW_Dpq).2.2.1.2.2
    split_ifs at hds
    exact hds.1
  have hchi_cs_C : HasCompactSupport (fun y => (ac.chi y : ℂ)) :=
    ac.compactSupport_chi.comp_left Complex.ofReal_zero
  have hchi_cd_C : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  have hPv_f_supp : ∀ a, tsupport (ao.opP c.s k ao.tildev a) ⊆ tsupport ac.chi := by
    intro a
    refine closure_mono fun y hy => ?_
    contrapose! hy
    simp only [Function.mem_support, ne_eq, not_not] at hy ⊢
    simp [ampObjects.opP, chartOpP, hy]
  have hPv_f_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (ao.opP c.s k ao.tildev a) := by
    intro a
    obtain ⟨Gv, hGv⟩ := ac_exists_schwartz_eqOn_halfSpace (d.hv_sm a)
      ⟨tsupport (tildeVec sys (ao.zetaForm k ao.v) a), (d.hv_cs a).isCompact,
        fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hLv := ac_tangentialBessel_eqOn_tangentialMultCLM c.s hGv
    refine ac_smoothOnHalfSpaceW9_of_eqOn_schwartz
      (U := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hchi_cd_C hchi_cs_C
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
          (besselSymbol (d := 2 * n - 1) c.s) Gv)) fun y hy => ?_
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, ← hLv hy]
    simp only [ampObjects.opP, chartOpP, ampObjects.zetaForm]
    congr 2
    funext w
    exact (tildeVec_zetaForm sys (ao.zeta k) ao.v a w).symm
  have hPv_eq : ao.Pv c.s k = untildifyForm sys (ao.opP c.s k ao.tildev) := rfl
  obtain ⟨_, _, hPv_van⟩ := ac_untildifyForm_vanish_outside_chi ac (ao.opP c.s k ao.tildev) hPv_f_supp
  have hPv_eq_zero_compl : ∀ z ∈ (sys.Ψinv '' tsupport ac.chi)ᶜ, ao.Pv c.s k z = 0 := by
    intro z hz
    rw [hPv_eq]
    exact hPv_van z hz
  have hPv_cont : ContinuousOn (ao.Pv c.s k) (closure fs.st.S.Ω) := by
    rw [hPv_eq]
    exact ac_untildifyForm_continuousOn_closure ac _ hPv_f_sm hPv_f_supp
  have hPv_l2 : MemL2Form fs.st.S (ao.Pv c.s k) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure hPv_cont
  have hdiff_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hvartheta_l2 hPv_l2
  have hdiff_van : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) →
      (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) z = 0 := by
    intro z hzcl hz
    have hnotK : z ∈ (sys.Ψinv '' tsupport ac.chi)ᶜ := fun hmem => hz (hK_chi_sub hmem)
    have h1 : fs.st.S.vartheta (ao.PW c.s k) z = 0 :=
      ac_vartheta_zero_of_eq_zero_open fs.st.S hK_chi_open_compl hPW_eq_zero_compl hnotK hzcl
    have h2 : ao.Pv c.s k z = 0 := hPv_eq_zero_compl z hnotK
    change fs.st.S.vartheta (ao.PW c.s k) z - ao.Pv c.s k z = 0
    rw [h1, h2, sub_zero]
  have heq_tan : ∀ a,
      Set.EqOn (tildeVec sys (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) a)
        ((chartD2 sys ac.ops (ao.opP c.s k ao.tildeW) -
          ao.opP c.s k (chartD2 sys ac.ops ao.tildeW)) a) (HalfSpace n) := by
    intro a y hyH
    rw [ac_tildeVec_sub sys]
    change tildeVec sys (fs.st.S.vartheta (ao.PW c.s k)) a y -
        tildeVec sys (ao.Pv c.s k) a y =
      chartD2 sys ac.ops (ao.opP c.s k ao.tildeW) a y -
        ao.opP c.s k (chartD2 sys ac.ops ao.tildeW) a y
    have hP_W_deriv : ∀ b, fderivHalfSpace (tildeVec sys (ao.PW c.s k) b) y =
        fderivHalfSpace (ao.opP c.s k ao.tildeW b) y := by
      intro b
      obtain ⟨Ub, hUb⟩ := hPW_eqS b
      have h1 := fderivHalfSpace_eq_of_ext isOpen_univ ((Ub.smooth 1).contDiffOn)
        (fun w hw => (hUb hw.2).symm.trans (ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPW_supp b hw.2).symm)
        (Set.mem_univ y) hyH
      have h2 := fderivHalfSpace_eq_of_ext isOpen_univ ((Ub.smooth 1).contDiffOn)
        (fun w hw => (hUb hw.2).symm) (Set.mem_univ y) hyH
      change fderivHalfSpace (tildeVec sys (untildifyForm sys (ao.opP c.s k ao.tildeW)) b) y =
        fderivHalfSpace (ao.opP c.s k ao.tildeW b) y
      rw [h1, h2]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hy_cl := ac_halfSpace_im_Uc_mem_closure fs hyUc hyH
      have hPW_sm_Uc : SmoothUpToBoundaryW9 fs.st.S.Ω sys.Uc (ao.PW c.s k) :=
        d.hPW_Dpq.2.2.1.mono_open (Set.subset_univ sys.Uc)
      have hv1 : tildeVec sys (fs.st.S.vartheta (ao.PW c.s k)) a y =
          chartD2 sys ac.ops (tildeVec sys (ao.PW c.s k)) a y :=
        ao.normal_algebra.vartheta_eq_chartD2 sys.Uc sys.isOpen_Uc Set.Subset.rfl
          (ao.PW c.s k) hPW_sm_Uc y hy_cl a
      have hv2 : chartD2 sys ac.ops (tildeVec sys (ao.PW c.s k)) a y =
          chartD2 sys ac.ops (ao.opP c.s k ao.tildeW) a y := by
        simp only [chartD2, partialNormalH, partialTangentialH]
        congr 1
        · congr 1
          · simp_rw [hP_W_deriv]
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [hP_W_deriv]
        · have hfun : (fun b => tildeVec sys (ao.PW c.s k) b y) =
              fun b => ao.opP c.s k ao.tildeW b y := funext fun b =>
            ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPW_supp b hyH
          rw [hfun]
      have hPv1 : tildeVec sys (ao.Pv c.s k) a y = ao.opP c.s k ao.tildev a y := by
        rw [hPv_eq]
        exact ac_tildeVec_untildifyForm_eqOn_halfSpace ac _ hPv_f_supp a hyH
      have hPv2 : ao.opP c.s k (chartD2 sys ac.ops ao.tildeW) a y = ao.opP c.s k ao.tildev a y := by
        have harg_eq : Set.EqOn
            (fun w => (ao.tildeZetaFn k w : ℂ) * chartD2 sys ac.ops ao.tildeW a w)
            (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev a w) (HalfSpace n) := by
          intro w hw
          by_cases hw_tz : w ∈ tsupport (ao.tildeZetaFn k)
          · change (ao.tildeZetaFn k w : ℂ) * chartD2 fs.st.stdSys ac.ops ao.tildeW a w =
              (ao.tildeZetaFn k w : ℂ) * ao.tildev a w
            rw [ao.chartD2_tildeW (ac_halfSpace_tsupport_mem_shell ao c.k_le_m hw hw_tz) a]
          · simp [image_eq_zero_of_notMem_tsupport hw_tz]
        change (ac.chi y : ℂ) * tangentialBessel c.s
            (fun w => (ao.tildeZetaFn k w : ℂ) * chartD2 sys ac.ops ao.tildeW a w) y =
          (ac.chi y : ℂ) * tangentialBessel c.s
            (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev a w) y
        rw [eqOn_tangentialBessel_halfSpace c.s harg_eq hyH]
      rw [hv1, hv2, hPv1, hPv2]
    · have hL1 : tildeVec sys (fs.st.S.vartheta (ao.PW c.s k)) a y = 0 := by
        rcases a with ⟨I, J⟩
        unfold tildeVec tildeCoeff
        split_ifs with h
        · exact absurd h.1 hyUc
        · rfl
      have hL2 : tildeVec sys (ao.Pv c.s k) a y = 0 := by
        rcases a with ⟨I, J⟩
        unfold tildeVec tildeCoeff
        split_ifs with h
        · exact absurd h.1 hyUc
        · rfl
      have hchi_Uc : tsupport ac.chi ⊆ sys.Ψ '' sys.Uc :=
        ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
      have hnot_chi : y ∉ tsupport ac.chi := fun h => hyUc (hchi_Uc h)
      have hchi_y : ac.chi y = 0 := image_eq_zero_of_notMem_tsupport hnot_chi
      have hPW_val0 : ∀ b, ao.opP c.s k ao.tildeW b y = 0 := fun b => by
        simp [ampObjects.opP, chartOpP, hchi_y]
      have hPW_fd0 : ∀ b, fderivHalfSpace (ao.opP c.s k ao.tildeW b) y = 0 := fun b =>
        ac_fderivHalfSpace_zero_of_notMem_tsupport hnot_chi
      have hD2_0 : chartD2 sys ac.ops (ao.opP c.s k ao.tildeW) a y = 0 := by
        simp only [chartD2, partialNormalH, partialTangentialH, hPW_fd0, hPW_val0]
        simp only [Matrix.mulVec, dotProduct, zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have hP_D2_0 : ao.opP c.s k (chartD2 sys ac.ops ao.tildeW) a y = 0 := by
        simp [ampObjects.opP, chartOpP, hchi_y]
      rw [hL1, hL2, hD2_0, hP_D2_0]
  have htan_diff :
      vecTangentialNorm 0 (tildeVec sys (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)) ≤
        ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    rw [ac_vecTangentialNorm_congr_halfSpace 0 heq_tan]
    exact hcomm2
  have hR_nn : 0 ≤ c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_nonneg (mul_nonneg c.Ck6_pos.le (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hnu_nn
  simpa only [mul_assoc] using
    ac_l2Norm_le_sqrt_kappaPlus_of_tangential hR_nn hdiff_l2 hdiff_van htan_diff

end Helpers

/-- [c83:aux:W9-amp-commutators] Under `IH(k - 1, C_{k-1})` for `1 ≤ k ≤ m`, `|||[𝒟_l, P] W̃|||_0 ≤ C_{k,6} σ^{-(k+1)} ν_W` (`l = 1, 2`), `‖∂̄ P W‖_g ≤ κ_+^{1/2} C_{k,6} σ^{-(k+1)} ν_W`, `‖P W‖_g ≤ κ_+^{1/2} C_{k,3} σ^{-k} ν_W`, and `ϑ P W = P v + [ϑ, P] W` with `‖[ϑ, P] W‖_g ≤ κ_+^{1/2} C_{k,6} σ^{-(k+1)} ν_W`. -/
theorem ampCommutators {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev) :
    vecTangentialNorm 0
        (chartD1 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
          ao.opP c.s k (chartD1 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) ∧
    vecTangentialNorm 0
        (chartD2 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
          ao.opP c.s k (chartD2 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) ∧
    fs.st.S.l2Norm (fs.st.S.dbar (ao.PW c.s k)) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW ∧
    fs.st.S.l2Norm (ao.PW c.s k) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW ∧
    formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) c.s (fs.st.S.vartheta ao.W) = ao.Pv c.s k ∧
    fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ≤
      Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  let d := mkAmpCommSetup c ao hIH
  let spec1 : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar (q + 1) :=
    { S_mat := normalMatrixS1 n p q
      D_tan := ac.ops.D1
      D_0 := ac.ops.D1_0
      card_le := ac.card_formIdx_succ_le_dpq
      smooth_D_tan := ac.smooth_ops.1
      smooth_D_0 := ac.smooth_ops.2.1
      beta_Nchi_le := le_ampConstBetaStar_NChi1 ac c.s
      commSymbol_tildeZeta_mem := ao.commSymbol1_tildeZeta_mem_sigmaClass k c.k_le_m
      gamma_D0_le :=
        (le_ampConstGammaAt_D1_0 ac c.s 0).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl))
      gamma_Dtan_le := fun i =>
        (le_ampConstGammaAt_D1 ac c.s 0 i).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl))
      gamma_aS_le :=
        (le_ampConstGammaAt_aS1 ac c.s 0).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl)) }
  let spec2 : ChartOpSpec ac σ c.s k ao c.GammaStar c.betaStar (q - 1) :=
    { S_mat := normalMatrixS2 n p q
      D_tan := ac.ops.D2
      D_0 := ac.ops.D2_0
      card_le := ac.card_formIdx_pred_le_dpq
      smooth_D_tan := ac.smooth_ops.2.2.1
      smooth_D_0 := ac.smooth_ops.2.2.2.1
      beta_Nchi_le := le_ampConstBetaStar_NChi2 ac c.s
      commSymbol_tildeZeta_mem := ao.commSymbol2_tildeZeta_mem_sigmaClass k c.k_le_m
      gamma_D0_le :=
        (le_ampConstGammaAt_D2_0 ac c.s 0).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl))
      gamma_Dtan_le := fun i =>
        (le_ampConstGammaAt_D2 ac c.s 0 i).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl))
      gamma_aS_le :=
        (le_ampConstGammaAt_aS2 ac c.s 0).trans
          (ampConstGammaAt_le_GammaStar ac k c.s (Or.inl rfl)) }
  have step7 := @ac_step7 _ _ _ _ _ _ _ _ _ c ao d
  have hcomm1 : vecTangentialNorm 0
      (chartD1 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
        ao.opP c.s k (chartD1 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    rw [show chartD1 fs.st.stdSys ac.ops = genChartD fs.st.stdSys spec1.S_mat spec1.D_tan spec1.D_0 from
      funext fun f => funext fun a => funext fun y => by
        dsimp only [chartD1, genChartD, spec1]]
    exact step7 spec1
  have hcomm2 : vecTangentialNorm 0
      (chartD2 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) -
        ao.opP c.s k (chartD2 fs.st.stdSys ac.ops ao.tildeW)) ≤
      ENNReal.ofReal (c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    rw [show chartD2 fs.st.stdSys ac.ops = genChartD fs.st.stdSys spec2.S_mat spec2.D_tan spec2.D_0 from
      funext fun f => funext fun a => funext fun y => by
        dsimp only [chartD2, genChartD, spec2]]
    exact step7 spec2
  have step8 := ac_step8 d hcomm1
  have step9 := ac_step9 d
  have step10 := ac_step10 d hcomm2
  exact ⟨hcomm1, hcomm2, step8, step9, step10.1, step10.2⟩

end Catlin.C83.W9
