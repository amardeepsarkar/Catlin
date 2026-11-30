import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.FourierSobolev.W9SobolevEmbedding

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicFinite

All tangential Sobolev norms of a function that is `C^∞` up to the boundary on the closed half-space
`ℍ = ℝ^{2n-1} × (-∞, 0]` and vanishes on `ℍ` outside a compact set are finite
(blueprint Lemma 21.1, step (3), `c83:aux:W9-fourier-basic`).

## Main declarations

* `exists_fourier_decay_bound`: `(1 + |ξ|)^k |𝓕 G(ξ)| ≤ C · max_{i ∈ S} p_i(G)` for Schwartz `G`,
  with finitely many Schwartz seminorms `p_i` (continuity of `𝓕` on `𝓢`).
* `sliceTangentialNormSq_schwartz_eq`: the slice norm of a Schwartz function via Mathlib's `𝓕`.
* `exists_sliceTangentialNormSq_bound`: the slice `H^s` norm is controlled by finitely many seminorms.
* `norm_iteratedFDeriv_slice_le`: derivatives of a slice `x ↦ f (x, t)`, `t < 0`, are bounded by
  those of `f`.
* `tangentialNorm_finite_of_smooth`: `|||f|||_{m'} < ∞` for every `m' ∈ ℝ`.
-/

set_option autoImplicit false

open Catlin Catlin.C83.W9
open MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.W9FourierBasicFinite

section Slice

variable {d : ℕ}

/-- Polynomial decay of the Fourier transform of a Schwartz function, controlled by finitely many
Schwartz seminorms of the function. -/
theorem exists_fourier_decay_bound (k : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : 𝓢(C87.TangentialSpace d, ℂ)) (η : C87.TangentialSpace d),
        (1 + ‖η‖) ^ k * ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) G := by
  have hp := schwartz_withSeminorms ℂ (C87.TangentialSpace d) ℂ
  let e := FourierTransform.fourierCLE ℂ 𝓢(C87.TangentialSpace d, ℂ)
  let q : Seminorm ℂ 𝓢(C87.TangentialSpace d, ℂ) :=
    (SchwartzMap.seminorm ℂ 0 0 + SchwartzMap.seminorm ℂ k 0).comp
      ((e : 𝓢(C87.TangentialSpace d, ℂ) →L[ℂ] 𝓢(C87.TangentialSpace d, ℂ)) :
        𝓢(C87.TangentialSpace d, ℂ) →ₗ[ℂ] 𝓢(C87.TangentialSpace d, ℂ))
  have hq : Continuous q := by
    have h1 : Continuous (fun G : 𝓢(C87.TangentialSpace d, ℂ) =>
        SchwartzMap.seminorm ℂ 0 0 G + SchwartzMap.seminorm ℂ k 0 G) :=
      (hp.continuous_seminorm (0, 0)).add (hp.continuous_seminorm (k, 0))
    exact h1.comp e.continuous
  obtain ⟨S, C, -, hle⟩ := Seminorm.bound_of_continuous hp q hq
  refine ⟨S, 2 ^ k * (C : ℝ), by positivity, fun G η => ?_⟩
  have hG := hle G
  simp only [q, Seminorm.comp_apply, add_apply, smul_apply,
    NNReal.smul_def, smul_eq_mul] at hG
  have h0 := SchwartzMap.le_seminorm ℂ 0 0 (e G) η
  have hk := SchwartzMap.le_seminorm ℂ k 0 (e G) η
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0 hk
  have heq : (e G : C87.TangentialSpace d → ℂ) η = 𝓕 (G : C87.TangentialSpace d → ℂ) η := rfl
  have hGe : ((e : 𝓢(C87.TangentialSpace d, ℂ) →L[ℂ] 𝓢(C87.TangentialSpace d, ℂ)) :
      𝓢(C87.TangentialSpace d, ℂ) →ₗ[ℂ] 𝓢(C87.TangentialSpace d, ℂ)) G = e G := rfl
  rw [hGe] at hG
  rw [heq] at h0 hk
  have hpow : (1 + ‖η‖) ^ k ≤ 2 ^ k * (1 + ‖η‖ ^ k) := by
    have h1 : 1 + ‖η‖ ≤ 2 * max 1 ‖η‖ := by
      have := le_max_left 1 ‖η‖
      have := le_max_right 1 ‖η‖
      linarith
    calc (1 + ‖η‖) ^ k ≤ (2 * max 1 ‖η‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = 2 ^ k * (max 1 ‖η‖) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + ‖η‖ ^ k) := by
        gcongr
        rcases le_total 1 ‖η‖ with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h, one_pow]
          linarith [pow_nonneg (norm_nonneg η) k]
  have hF := norm_nonneg (𝓕 (G : C87.TangentialSpace d → ℂ) η)
  calc (1 + ‖η‖) ^ k * ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖
      ≤ 2 ^ k * (1 + ‖η‖ ^ k) * ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ :=
        mul_le_mul_of_nonneg_right hpow hF
    _ = 2 ^ k * (‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ +
          ‖η‖ ^ k * ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖) := by ring
    _ ≤ 2 ^ k * ((C : ℝ) * (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) G) := by
        gcongr
        linarith
    _ = 2 ^ k * (C : ℝ) * (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) G := by
        ring

/-- Slice norm of a Schwartz function, expressed through Mathlib's Fourier transform. -/
theorem sliceTangentialNormSq_schwartz_eq (s : ℝ) (G : 𝓢(C87.TangentialSpace d, ℂ)) :
    sliceTangentialNormSq s (G : C87.TangentialSpace d → ℂ) =
      ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
          ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2 := by
  classical
  have hG : MemLp (G : C87.TangentialSpace d → ℂ) 2 volume := G.memLp 2 volume
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn, C87.sobolevNormSqFn]
  simp only [hG, ↓reduceDIte]
  rw [sobolevNormSqL2_c87_eq_scaled]
  have hlp : hG.toLp (G : C87.TangentialSpace d → ℂ) = G.toLp 2 volume := rfl
  rw [hlp, SchwartzMap.toLp_fourier_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [(𝓕 G).coeFn_toLp 2 volume] with η hη
  rw [hη]
  rfl

/-- The slice `H^s` norm of a Schwartz function is controlled by finitely many Schwartz seminorms. -/
theorem exists_sliceTangentialNormSq_bound (s : ℝ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ I : ℝ≥0∞, I < ⊤ ∧
      ∀ G : 𝓢(C87.TangentialSpace d, ℂ),
        sliceTangentialNormSq s (G : C87.TangentialSpace d → ℂ) ≤
          ENNReal.ofReal ((C * (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) G) ^ 2)
            * I := by
  obtain ⟨S, C, hC, hbound⟩ := exists_fourier_decay_bound (d := d) (⌈s⌉₊ + d + 1)
  set σ : ℕ := ⌈s⌉₊ with hσ
  have ha : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  let ρ : C87.TangentialSpace d → ℝ := fun η => (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))
  have hint : Integrable ρ volume := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  refine ⟨S, C, hC, ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ σ) * ∫⁻ η, ENNReal.ofReal (ρ η), ?_,
    fun G => ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.lintegral_lt_top
  set A : ℝ := C * (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) G with hA
  rw [sliceTangentialNormSq_schwartz_eq]
  have hpt : ∀ η : C87.TangentialSpace d,
      ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
          ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2 ≤
        ENNReal.ofReal (A ^ 2) *
          (ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ σ) * ENNReal.ofReal (ρ η)) := by
    intro η
    set a : ℝ := (2 * Real.pi) ^ 2 with ha_def
    set u : ℝ := 1 + ‖η‖ with hu
    set F : ℝ := ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ with hF
    have hu1 : 1 ≤ u := by simp only [hu]; linarith [norm_nonneg η]
    have hu0 : 0 < u := by linarith
    have hF0 : 0 ≤ F := norm_nonneg _
    have hw0 : 0 ≤ (1 + a * ‖η‖ ^ 2) ^ s := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hw0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ : ρ η = (u ^ (d + 1))⁻¹ := by
      simp only [ρ, hu]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hw : (1 + a * ‖η‖ ^ 2) ^ s ≤ a ^ σ * u ^ (2 * σ) := by
      have h1 : 1 ≤ 1 + a * ‖η‖ ^ 2 := by nlinarith [sq_nonneg ‖η‖]
      have h2 : 1 + a * ‖η‖ ^ 2 ≤ a * u ^ 2 := by
        simp only [hu]
        nlinarith [norm_nonneg η]
      calc (1 + a * ‖η‖ ^ 2) ^ s ≤ (1 + a * ‖η‖ ^ 2) ^ (σ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil s)
        _ = (1 + a * ‖η‖ ^ 2) ^ σ := Real.rpow_natCast _ _
        _ ≤ (a * u ^ 2) ^ σ := pow_le_pow_left₀ (by positivity) h2 σ
        _ = a ^ σ * u ^ (2 * σ) := by rw [mul_pow, pow_mul]
    have hdec : F * u ^ (σ + d + 1) ≤ A := by
      have := hbound G η
      rw [mul_comm] at this
      simpa [hA, hF, hu] using this
    have hdec0 : 0 ≤ F * u ^ (σ + d + 1) := by positivity
    have hupow : u ^ (d + 1) ≤ u ^ (2 * (d + 1)) := pow_le_pow_right₀ hu1 (by omega)
    have hinv0 : 0 ≤ (u ^ (d + 1))⁻¹ := by positivity
    have hud : u ^ (d + 1) ≠ 0 := by positivity
    calc (1 + a * ‖η‖ ^ 2) ^ s * F ^ 2
        = (1 + a * ‖η‖ ^ 2) ^ s * F ^ 2 * u ^ (d + 1) * (u ^ (d + 1))⁻¹ := by
          field_simp
      _ ≤ (a ^ σ * u ^ (2 * σ)) * F ^ 2 * u ^ (2 * (d + 1)) * (u ^ (d + 1))⁻¹ := by
          gcongr
      _ = a ^ σ * (F * u ^ (σ + d + 1)) ^ 2 * (u ^ (d + 1))⁻¹ := by ring
      _ ≤ a ^ σ * A ^ 2 * (u ^ (d + 1))⁻¹ := by gcongr
      _ = A ^ 2 * (a ^ σ * ρ η) := by rw [hρ]; ring
  calc ∫⁻ η, ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
          ‖𝓕 (G : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
      ≤ ∫⁻ η, ENNReal.ofReal (A ^ 2) *
          (ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ σ) * ENNReal.ofReal (ρ η)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (A ^ 2) *
          (ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ σ) * ∫⁻ η, ENNReal.ofReal (ρ η)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Slice

section HalfSpace

variable {n : ℕ}

/-- Derivatives of a slice `x ↦ f (x, t)` with `t < 0` are bounded by the derivatives of `f`, for
`f` of class `C^m` on the open lower half-space. -/
theorem norm_iteratedFDeriv_slice_le {f : C87.ChartSpace n → ℂ} {m : ℕ}
    (hf : ContDiffOn ℝ m f (C87.halfSpaceOpen (2 * n - 1))) {t : ℝ} (ht : t < 0)
    (x : C87.TangentialSpace (2 * n - 1)) :
    ‖iteratedFDeriv ℝ m (fun x' => f (x', t)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x, t)‖ := by
  set c : C87.ChartSpace n := (0, t) with hc
  set L : C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.ChartSpace n :=
    ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ with hL
  let ft : C87.ChartSpace n → ℂ := fun z => f (z + c)
  let U : Set (C87.ChartSpace n) := (fun z => z + c) ⁻¹' C87.halfSpaceOpen (2 * n - 1)
  have hU : IsOpen U :=
    (C87.isOpen_halfSpaceOpen (2 * n - 1)).preimage (continuous_id.add continuous_const)
  have hft : ContDiffOn ℝ m ft U :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hfun : (fun x' => f (x', t)) = ft ∘ L := by
    funext x'
    simp [ft, L, c]
  have hLx : ∀ x' : C87.TangentialSpace (2 * n - 1), L x' ∈ U := by
    intro x'
    show (L x' + c).2 < 0
    simp [L, c, ht]
  have hpre : L ⁻¹' U = Set.univ := Set.eq_univ_of_forall hLx
  have key := L.iteratedFDerivWithin_comp_right hft hU.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) (hLx x) (i := m) le_rfl
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen m hU (hLx x)] at key
  have hshift : iteratedFDeriv ℝ m ft (L x) = iteratedFDeriv ℝ m f (x, t) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m c (L x)
    rw [this]
    congr 1
    simp [L, c]
  rw [hfun, key, hshift]
  calc ‖(iteratedFDeriv ℝ m f (x, t)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ m f (x, t)‖ * ∏ _i : Fin m, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ m f (x, t)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _)
    _ = ‖iteratedFDeriv ℝ m f (x, t)‖ := mul_one _

/-- All tangential Sobolev norms of a function that is `C^∞` up to the boundary on `ℍ` and vanishes on
`ℍ` outside a compact set are finite (blueprint Lemma 21.1, step (3)). -/
theorem tangentialNorm_finite_of_smooth {n : ℕ} :
    ∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      ∀ m' : ℝ, scalarTangentialNorm m' f < ⊤ := by
  intro f hf hKex m'
  obtain ⟨K, hKc, hK⟩ := hKex
  set P : Set (C87.ChartSpace n) := C87.halfSpaceOpen (2 * n - 1) with hP
  have hPopen : IsOpen P := C87.isOpen_halfSpaceOpen (2 * n - 1)
  have hclP : closure P = HalfSpace n := closure_halfSpaceOpen_eq_closed (2 * n - 1)
  have hPsub : ∀ y : C87.ChartSpace n, y.2 < 0 → y ∈ P := fun y hy => hy
  -- Smoothness on the open half-space.
  have hsm : ∀ k : ℕ, ContDiffOn ℝ k f P := fun k => by
    have := (hf k).1
    simpa using this
  -- Vanishing of all derivatives off `K` in the open half-space.
  have hvan : ∀ (m : ℕ) (y : C87.ChartSpace n), y.2 < 0 → y ∉ K →
      iteratedFDeriv ℝ m f y = 0 := by
    intro m y hy hyK
    have hev : f =ᶠ[nhds y] fun _ => (0 : ℂ) := by
      have hopen : IsOpen (P ∩ Kᶜ) := hPopen.inter hKc.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨hPsub y hy, hyK⟩] with z hz
      exact hK z (show z.2 ≤ 0 from le_of_lt hz.1) hz.2
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  -- Uniform bounds of all derivatives on the open half-space.
  have hKH : IsCompact (K ∩ HalfSpace n) :=
    hKc.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hKHsub : K ∩ HalfSpace n ⊆ Set.univ ∩ closure P := by
    intro y hy
    exact ⟨Set.mem_univ _, by rw [hclP]; exact hy.2⟩
  have hbd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : C87.ChartSpace n, y.2 < 0 →
      ‖iteratedFDeriv ℝ m f y‖ ≤ B := by
    intro m
    have hin : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : C87.ChartSpace n, y.2 < 0 → y ∈ K →
        ‖iteratedFDeriv ℝ m f y‖ ≤ B := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        obtain ⟨B, hB⟩ := hKH.exists_bound_of_continuousOn ((hf 0).2.1.mono hKHsub)
        refine ⟨max B 0, le_max_right _ _, fun y hy hyK => ?_⟩
        rw [norm_iteratedFDeriv_zero]
        exact (hB y ⟨hyK, le_of_lt hy⟩).trans (le_max_left _ _)
      · obtain ⟨Dm, hDc, hDeq⟩ := (hf m).2.2 m hm le_rfl
        obtain ⟨B, hB⟩ := hKH.exists_bound_of_continuousOn (hDc.mono hKHsub)
        refine ⟨max B 0, le_max_right _ _, fun y hy hyK => ?_⟩
        rw [← hDeq y ⟨Set.mem_univ _, hPsub y hy⟩]
        exact (hB y ⟨hyK, le_of_lt hy⟩).trans (le_max_left _ _)
    obtain ⟨B, hB0, hB⟩ := hin
    refine ⟨B, hB0, fun y hy => ?_⟩
    by_cases hyK : y ∈ K
    · exact hB y hy hyK
    · rw [hvan m y hy hyK, norm_zero]
      exact hB0
  choose B hB0 hB using hbd
  -- Radius of `K`.
  obtain ⟨R₀, hR₀⟩ := hKc.exists_bound_of_continuousOn continuous_id.continuousOn
  set R : ℝ := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hKR : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => (hR₀ y hy).trans (le_max_left _ _)
  -- Slice bound.
  obtain ⟨S, C, hC, I, hI, hslice⟩ :=
    exists_sliceTangentialNormSq_bound (d := 2 * n - 1) m'
  set Btot : ℝ := ∑ i ∈ S, R ^ i.1 * B i.2 with hBtot
  have hBtot0 : 0 ≤ Btot := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hR0 _) (hB0 _)
  set M : ℝ≥0∞ := ENNReal.ofReal ((C * Btot) ^ 2) * I with hM
  have hMtop : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  have hsliceM : ∀ t : ℝ, t < 0 →
      sliceTangentialNormSq m' (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) ≤
        Set.indicator (Set.Icc (-R) 0) (fun _ => M) t := by
    intro t ht
    by_cases htR : t < -R
    · have hzero : (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) = 0 := by
        funext x'
        refine hK (x', t) (show t ≤ 0 from le_of_lt ht) fun hmem => ?_
        have h1 := hKR _ hmem
        have h2 : ‖t‖ ≤ ‖((x', t) : C87.ChartSpace n)‖ := by
          simp
        rw [Real.norm_eq_abs] at h2
        have := neg_abs_le t
        linarith
      rw [hzero, sliceTangentialNormSq_eq_sobolevNormSqFn, C87.sobolevNormSqFn_zero]
      exact zero_le
    · have htmem : t ∈ Set.Icc (-R) 0 := ⟨le_of_not_gt htR, le_of_lt ht⟩
      rw [Set.indicator_of_mem htmem]
      -- the slice is a compactly supported smooth function
      have hsmooth : ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) := by
        rw [contDiff_infty]
        intro k
        have hcomp := (hsm k).comp_contDiff
          (f := fun x' : C87.TangentialSpace (2 * n - 1) => ((x', t) : C87.ChartSpace n))
          (contDiff_id.prodMk contDiff_const) (fun x' => hPsub _ ht)
        exact hcomp
      have hsupp : HasCompactSupport
          (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) := by
        refine HasCompactSupport.intro (hKc.image continuous_fst) fun x' hx' => ?_
        refine hK (x', t) (show t ≤ 0 from le_of_lt ht) fun hmem => hx' ?_
        exact ⟨(x', t), hmem, rfl⟩
      set G : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) := hsupp.toSchwartzMap hsmooth with hG
      have hGcoe : (G : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x' => f (x', t) := rfl
      have hsemi : ∀ i ∈ S, schwartzSeminormFamily ℂ (C87.TangentialSpace (2 * n - 1)) ℂ i G ≤
          Btot := by
        intro i hi
        have hle : schwartzSeminormFamily ℂ (C87.TangentialSpace (2 * n - 1)) ℂ i G ≤
            R ^ i.1 * B i.2 := by
          refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 G
            (mul_nonneg (pow_nonneg hR0 _) (hB0 _)) fun x' => ?_
          rw [hGcoe]
          have hder := norm_iteratedFDeriv_slice_le (hsm i.2) ht x' (f := f)
          by_cases hmem : ((x', t) : C87.ChartSpace n) ∈ K
          · have hx : ‖x'‖ ≤ R := (norm_fst_le ((x', t) : C87.ChartSpace n)).trans (hKR _ hmem)
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
              (hder.trans (hB i.2 _ ht)) (norm_nonneg _) (pow_nonneg hR0 _)
          · rw [hvan i.2 _ ht hmem, norm_zero] at hder
            have h0 : ‖iteratedFDeriv ℝ i.2 (fun x'' => f (x'', t)) x'‖ = 0 :=
              le_antisymm hder (norm_nonneg _)
            rw [h0, mul_zero]
            exact mul_nonneg (pow_nonneg hR0 _) (hB0 _)
        exact hle.trans (Finset.single_le_sum
          (f := fun i : ℕ × ℕ => R ^ i.1 * B i.2)
          (fun j _ => mul_nonneg (pow_nonneg hR0 _) (hB0 _)) hi)
      have hsup : (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace (2 * n - 1)) ℂ)) G ≤
          Btot := Seminorm.finset_sup_apply_le hBtot0 hsemi
      have hsup0 : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace (2 * n - 1)) ℂ)) G :=
        apply_nonneg _ _
      calc sliceTangentialNormSq m' (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t))
          = sliceTangentialNormSq m' (G : C87.TangentialSpace (2 * n - 1) → ℂ) := by rw [hGcoe]
        _ ≤ ENNReal.ofReal ((C * (S.sup (schwartzSeminormFamily ℂ
              (C87.TangentialSpace (2 * n - 1)) ℂ)) G) ^ 2) * I := hslice G
        _ ≤ M := by
            rw [hM]
            gcongr
  -- Integrate over `t`.
  have hSq : scalarTangentialNormSq m' f < ⊤ := by
    unfold scalarTangentialNormSq
    rw [← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ)))]
    calc ∫⁻ t in Set.Iio (0 : ℝ),
          sliceTangentialNormSq m' (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t))
        ≤ ∫⁻ t in Set.Iio (0 : ℝ), Set.indicator (Set.Icc (-R) 0) (fun _ => M) t := by
          refine lintegral_mono_ae ?_
          exact (ae_restrict_iff' measurableSet_Iio).mpr
            (Filter.Eventually.of_forall fun t ht => hsliceM t ht)
      _ ≤ ∫⁻ t, Set.indicator (Set.Icc (-R) 0) (fun _ => M) t := setLIntegral_le_lintegral _ _
      _ = M * volume (Set.Icc (-R) 0) := lintegral_indicator_const measurableSet_Icc M
      _ < ⊤ := by
          rw [Real.volume_Icc]
          exact ENNReal.mul_lt_top hMtop ENNReal.ofReal_lt_top
  unfold scalarTangentialNorm
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hSq.ne

end HalfSpace

end Catlin.Standard.FourierSobolev.W9FourierBasicFinite
