import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.RegularValue

Reusable smooth inverse function theorem on open sets and regular level set / slice chart /
tangent-space characterizations on finite-dimensional real normed spaces.

Used by `Catlin.Cited.regularValue` (blueprint `found:regular-value`) and available for downstream
inverse-function and submanifold leaves (`found:inverse-function-theorem`, `found:W9-ift`,
`found:tangent-derivative`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus

section InverseFunction

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- The set of continuous linear equivalences inside `E →L[𝕂] F` is open. -/
theorem isOpen_range_continuousLinearEquiv :
    IsOpen (Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[𝕂] F) → (E →L[𝕂] F))) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨e, he⟩ => he ▸ e.nhds

/-- `C^r` (including `C^∞`) inverse function theorem on open sets: if `Φ : E → F` is `C^r` (`1 ≤ r`)
on an open set `U` and `HasFDerivAt Φ e₀ z₀` at `z₀ ∈ U` for a continuous linear equivalence `e₀`,
then there are open neighbourhoods `W ⊆ U` of `z₀` and `W'` of `Φ z₀` and a map `Ψ : F → E` such
that `Φ` and `Ψ` are `C^r` mutually inverse diffeomorphisms between `W` and `W'` with
`HasFDerivAt Ψ e₀.symm (Φ z₀)`. -/
theorem contDiffOn_localInverse_of_isOpen {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {U : Set E} (hU : IsOpen U) {Φ : E → F} (hΦ : ContDiffOn 𝕂 r Φ U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (e₀ : E ≃L[𝕂] F)
    (he₀ : HasFDerivAt Φ (e₀ : E →L[𝕂] F) z₀) :
    ∃ (W : Set E) (W' : Set F) (Ψ : F → E),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧
      ContDiffOn 𝕂 r Φ W ∧ ContDiffOn 𝕂 r Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      HasFDerivAt Ψ (e₀.symm : F →L[𝕂] E) (Φ z₀) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hcont_fderiv : ContinuousOn (fderiv 𝕂 Φ) U :=
    hΦ.continuousOn_fderiv_of_isOpen hU hr
  let S : Set (E →L[𝕂] F) :=
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (E ≃L[𝕂] F) → (E →L[𝕂] F))
  have hS_open : IsOpen S := isOpen_range_continuousLinearEquiv
  let U₁ : Set E := U ∩ (fderiv 𝕂 Φ) ⁻¹' S
  have hU₁_open : IsOpen U₁ := hcont_fderiv.isOpen_inter_preimage hU hS_open
  have hz₀_U₁ : z₀ ∈ U₁ := ⟨hz₀, ⟨e₀, he₀.fderiv.symm⟩⟩
  have hΦ_at₀ : ContDiffAt 𝕂 r Φ z₀ := hΦ.contDiffAt (hU.mem_nhds hz₀)
  let φ : OpenPartialHomeomorph E F := hΦ_at₀.toOpenPartialHomeomorph Φ he₀ hr0
  have hφ_coe : (φ : E → F) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe hΦ_at₀ he₀ hr0
  have hz₀_src : z₀ ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_at₀ he₀ hr0
  have hΦz₀_tgt : Φ z₀ ∈ φ.target :=
    ContDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_at₀ he₀ hr0
  let W : Set E := φ.source ∩ U₁
  let W' : Set F := φ.target ∩ φ.symm ⁻¹' U₁
  have hW_open : IsOpen W := φ.open_source.inter hU₁_open
  have hW'_open : IsOpen W' := φ.isOpen_inter_preimage_symm hU₁_open
  have hWU : W ⊆ U := fun _ hw => hw.2.1
  have hz₀_W : z₀ ∈ W := ⟨hz₀_src, hz₀_U₁⟩
  have hΦz₀_W' : Φ z₀ ∈ W' := by
    refine ⟨hΦz₀_tgt, ?_⟩
    have hsymm₀ : φ.symm (Φ z₀) = z₀ := by
      rw [← hφ_coe]
      exact φ.left_inv hz₀_src
    simpa [hsymm₀] using hz₀_U₁
  have hMapsΦ : Set.MapsTo Φ W W' := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [← hφ_coe]
      exact φ.map_source hw.1
    · change φ.symm (Φ w) ∈ U₁
      rw [← hφ_coe, φ.left_inv hw.1]
      exact hw.2
  have hMapsΨ : Set.MapsTo φ.symm W' W := by
    intro y hy
    exact ⟨φ.map_target hy.1, hy.2⟩
  have hLeft : ∀ w ∈ W, φ.symm (Φ w) = w := by
    intro w hw
    rw [← hφ_coe]
    exact φ.left_inv hw.1
  have hRight : ∀ y ∈ W', Φ (φ.symm y) = y := by
    intro y hy
    rw [← hφ_coe]
    exact φ.right_inv hy.1
  have hΨ_smooth : ContDiffOn 𝕂 r φ.symm W' := by
    intro y hy
    obtain ⟨hwU, e, he⟩ := hy.2
    have hΦ_w : ContDiffAt 𝕂 r Φ (φ.symm y) := hΦ.contDiffAt (hU.mem_nhds hwU)
    have hdiff_w : DifferentiableAt 𝕂 Φ (φ.symm y) :=
      (hΦ_w.of_le hr).differentiableAt one_ne_zero
    have hfderiv_w : HasFDerivAt (φ : E → F) (e : E →L[𝕂] F) (φ.symm y) := by
      rw [hφ_coe, he]
      exact hdiff_w.hasFDerivAt
    have hΦ_w' : ContDiffAt 𝕂 r (φ : E → F) (φ.symm y) := by
      rwa [hφ_coe]
    exact (φ.contDiffAt_symm hy.1 hfderiv_w hΦ_w').contDiffWithinAt
  have hΨ_deriv : HasFDerivAt φ.symm (e₀.symm : F →L[𝕂] E) (Φ z₀) := by
    apply φ.hasFDerivAt_symm hΦz₀_tgt
    rw [hφ_coe, hLeft z₀ hz₀_W]
    exact he₀
  exact ⟨W, W', φ.symm, hW_open, hz₀_W, hWU, hW'_open, hΦz₀_W',
    hΦ.mono hWU, hΨ_smooth, hMapsΦ, hMapsΨ, hLeft, hRight, hΨ_deriv⟩

end InverseFunction

section Covectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundle `m` continuous real linear functionals `α : Fin m → (E →L[ℝ] ℝ)` into a single
continuous linear map `E →L[ℝ] EuclideanSpace ℝ (Fin m)`. -/
noncomputable def covectorTupleCLM {m : ℕ} (α : Fin m → (E →L[ℝ] ℝ)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi α)

@[simp]
theorem covectorTupleCLM_apply {m : ℕ} (α : Fin m → (E →L[ℝ] ℝ)) (v : E) (i : Fin m) :
    covectorTupleCLM α v i = α i v :=
  rfl

theorem ker_covectorTupleCLM {m : ℕ} (α : Fin m → (E →L[ℝ] ℝ)) :
    LinearMap.ker (covectorTupleCLM α).toLinearMap =
      ⨅ i : Fin m, LinearMap.ker (α i).toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
  constructor
  · intro hv i
    have := congr_arg (fun y : EuclideanSpace ℝ (Fin m) => y i) hv
    simpa using this
  · intro hv
    ext i
    simpa using hv i

/-- If `α : Fin m → (E →L[ℝ] ℝ)` is `ℝ`-linearly independent, then `covectorTupleCLM α` is
surjective onto `EuclideanSpace ℝ (Fin m)`. -/
theorem surjective_covectorTupleCLM {m : ℕ} {α : Fin m → (E →L[ℝ] ℝ)}
    (hα : LinearIndependent ℝ α) :
    Function.Surjective (covectorTupleCLM α) := by
  change Function.Surjective (covectorTupleCLM α).toLinearMap
  rw [← LinearMap.range_eq_top]
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro c hc
  have hsum : ∑ i : Fin m, c i • α i = 0 := by
    ext v
    have hinner : inner ℝ c (covectorTupleCLM α v) = 0 :=
      (Submodule.mem_orthogonal' _ c).mp hc _ ⟨v, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial, dotProduct, covectorTupleCLM_apply,
      sum_apply, smul_apply, smul_eq_mul, zero_apply] at hinner ⊢
    simpa [mul_comm] using hinner
  have hc0 : ∀ i : Fin m, c i = 0 := Fintype.linearIndependent_iff.mp hα c hsum
  ext i
  exact hc0 i

end Covectors

section RegularLevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rank-nullity for `m` linearly independent continuous real linear functionals on `E`. -/
theorem finrank_ker_covectors_add {m : ℕ} {α : Fin m → (E →L[ℝ] ℝ)}
    (hα : LinearIndependent ℝ α) :
    m ≤ Module.finrank ℝ E ∧
      Module.finrank ℝ (⨅ i : Fin m, LinearMap.ker (α i).toLinearMap : Submodule ℝ E) + m =
        Module.finrank ℝ E := by
  have hsurj : Function.Surjective (covectorTupleCLM α).toLinearMap :=
    surjective_covectorTupleCLM hα
  have hrange : LinearMap.range (covectorTupleCLM α).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (covectorTupleCLM α).toLinearMap
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, ker_covectorTupleCLM, add_comm] at hrn
  exact ⟨by omega, hrn⟩

/-- Codimension of a regular level set: at every `z ∈ U`, `m ≤ finrank ℝ E` and the common kernel
of `fderiv ℝ (f i) z` has real dimension `finrank ℝ E - m`. -/
theorem regularLevelSet_codim {m : ℕ} {U : Set E} {f : Fin m → E → ℝ}
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : E} (hz : z ∈ U) :
    m ≤ Module.finrank ℝ E ∧
      Module.finrank ℝ
          (⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap : Submodule ℝ E) + m =
        Module.finrank ℝ E :=
  finrank_ker_covectors_add (hlin z hz)

/-- Core slice-chart and tangent-projection theorem for a regular zero set
`M = {z ∈ U | ∀ i, f i z = 0}` around any `z₀ ∈ M`, parameterized with `d = finrank ℝ E - m`. -/
theorem regularLevelSet_sliceChart_full {m d : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : E} (hz₀U : z₀ ∈ U) (hz₀0 : ∀ i : Fin m, f i z₀ = 0)
    (hd : Module.finrank ℝ E - m = d) :
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
    ∃ (W : Set E)
      (W' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))
      (Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
      (Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → E)
      (π : E →L[ℝ] K)
      (eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ u : K, π u = u) ∧
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ (0, 0) ∈ W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      Φ z₀ = (0, 0) ∧
      (∀ w : E, (Φ w).1 = eK (π (w - z₀))) ∧
      (∀ w : E, ∀ i : Fin m, (Φ w).2 i = f i w) ∧
      ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0}) ∧
      (∀ u : K, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) 0 ∧
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) (eK u) = (u : E)) := by
  intro K
  obtain ⟨hm_le, hK_add⟩ := regularLevelSet_codim hlin hz₀U
  have hK_dim : Module.finrank ℝ K = d := by
    have hK_add' : Module.finrank ℝ K + m = Module.finrank ℝ E := hK_add
    omega
  have hK_eq_euc : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hK_dim, finrank_euclideanSpace_fin]
  let eK_lin : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq K _ hK_eq_euc
  let eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin d) := eK_lin.toContinuousLinearEquiv
  obtain ⟨C, hKC⟩ := K.exists_isCompl
  let π_lin : E →ₗ[ℝ] K :=
    (LinearMap.fst ℝ K C).comp (Submodule.prodEquivOfIsCompl K C hKC).symm.toLinearMap
  have hπ_lin : ∀ u : K, π_lin u = u := by
    intro u
    have hprod : Submodule.prodEquivOfIsCompl K C hKC (u, 0) = (u : E) := by
      change (K.subtype.coprod C.subtype) (u, 0) = (u : E)
      simp
    calc
      π_lin (u : E) = ((Submodule.prodEquivOfIsCompl K C hKC).symm
          (Submodule.prodEquivOfIsCompl K C hKC (u, 0))).1 := by
        rw [hprod]; rfl
      _ = u := by simp
  let π : E →L[ℝ] K := π_lin.toContinuousLinearMap
  have hπ : ∀ u : K, π u = u := hπ_lin
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin d) := eK.toContinuousLinearMap.comp π
  let L₀ : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    covectorTupleCLM (fun i : Fin m => fderiv ℝ (f i) z₀)
  let F : E → EuclideanSpace ℝ (Fin m) := fun w => WithLp.toLp 2 (fun i : Fin m => f i w)
  let Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    fun w => (P (w - z₀), F w)
  have hΦ_z₀ : Φ z₀ = (0, 0) := by
    ext i
    · simp [Φ]
    · simp [Φ, F, hz₀0]
  have hF_smooth : ContDiffOn ℝ ∞ F U := (contDiffOn_piLp (𝕜 := ℝ) 2).mpr hf
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContDiffOn ℝ ∞ (fun w : E => P (w - z₀)) U :=
      (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    exact h1.prodMk hF_smooth
  have hF_deriv : HasFDerivAt F L₀ z₀ := by
    have hpi : HasFDerivAt (fun w (i : Fin m) => f i w)
        (ContinuousLinearMap.pi fun i : Fin m => fderiv ℝ (f i) z₀) z₀ :=
      hasFDerivAt_pi.mpr fun i =>
        (((hf i).contDiffAt (hU.mem_nhds hz₀U)).differentiableAt (by simp)).hasFDerivAt
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
      z₀ hpi
  have hP_deriv : HasFDerivAt (fun w : E => P (w - z₀)) P z₀ := by
    have heq : (fun w : E => P (w - z₀)) = (fun w : E => P w - P z₀) :=
      funext fun w => map_sub P w z₀
    rw [heq]
    exact P.hasFDerivAt.sub_const (P z₀)
  let A₀ : E →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) := P.prod L₀
  have hΦ_deriv : HasFDerivAt Φ A₀ z₀ := hP_deriv.prodMk hF_deriv
  have hA₀_inj : Function.Injective A₀.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : P v = 0 ∧ L₀ v = 0 := by
      have hv0 : A₀ v = (0, 0) := hv
      simpa [A₀] using Prod.ext_iff.mp hv0
    have hvK : v ∈ K := by
      change v ∈ ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
      rw [← ker_covectorTupleCLM]
      exact hv'.2
    have heK0 : eK ⟨v, hvK⟩ = 0 := by
      have : P v = eK ⟨v, hvK⟩ := by
        simp [P, hπ ⟨v, hvK⟩]
      rw [← this, hv'.1]
    have hvsub : (⟨v, hvK⟩ : K) = 0 := eK.injective (by simpa using heK0)
    exact congr_arg Subtype.val hvsub
  have hdim_eq :
      Module.finrank ℝ E =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  have hA₀_bij : Function.Bijective A₀.toLinearMap :=
    ⟨hA₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hA₀_inj⟩
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  let e₀_lin : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.ofBijective A₀.toLinearMap hA₀_bij
  let e₀ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    e₀_lin.toContinuousLinearEquiv
  have he₀_apply : ∀ v : E, e₀ v = A₀ v := fun _ => rfl
  have he₀_coe : (e₀ : E →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) = A₀ := by
    ext v <;> simp [he₀_apply]
  have hΦ_deriv' : HasFDerivAt Φ (e₀ : E →L[ℝ] _) z₀ := by
    rwa [he₀_coe]
  obtain ⟨W, W', Ψ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
      hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΨ_deriv⟩ :=
    contDiffOn_localInverse_of_isOpen (by simp : (1 : WithTop ℕ∞) ≤ ∞) hU hΦ_smooth hz₀U e₀ hΦ_deriv'
  rw [hΦ_z₀] at h0_W' hΨ_deriv
  have hslice : {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0} := by
    ext w
    constructor
    · rintro ⟨⟨_, hfw⟩, hwW⟩
      refine ⟨hwW, ?_⟩
      ext i
      exact hfw i
    · rintro ⟨hwW, hΦw⟩
      refine ⟨⟨hWU hwW, fun i => ?_⟩, hwW⟩
      exact congr_arg (fun y : EuclideanSpace ℝ (Fin m) => y i) hΦw
  have he₀_on_K : ∀ u : K, e₀ (u : E) = (eK u, 0) := by
    intro u
    have hu_ker : L₀ (u : E) = 0 := by
      have : (u : E) ∈ LinearMap.ker L₀.toLinearMap := by
        rw [ker_covectorTupleCLM]
        exact u.2
      exact this
    rw [he₀_apply]
    simp [A₀, P, hπ u, hu_ker]
  have he₀_symm :
      (e₀.symm : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) =
        (K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap := by
    ext x
    let u : K := eK.symm x
    have hx : x = eK u := (eK.apply_symm_apply x).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.subtypeL_apply]
    rw [hx, ← he₀_on_K u, e₀.symm_apply_apply, eK.symm_apply_apply]
  have hΨ_slice_deriv :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) 0 := by
    have hinl : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) => (x, (0 : EuclideanSpace ℝ (Fin m))))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) 0 :=
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).hasFDerivAt
    have hcomp := hΨ_deriv.comp (0 : EuclideanSpace ℝ (Fin d)) hinl
    rwa [he₀_symm] at hcomp
  refine ⟨W, W', Φ, Ψ, π, eK, hπ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
    hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀,
    fun w => rfl, fun w i => rfl, hslice, fun u => ⟨hΨ_slice_deriv, by simp⟩⟩

/-- Smooth slice chart around `z₀ ∈ M` for a regular zero set `M = {z ∈ U | ∀ i, f i z = 0}`. -/
theorem regularLevelSet_sliceChart {m d : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : E} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0})
    (hd : Module.finrank ℝ E - m = d) :
    ∃ (W : Set E)
      (W' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))
      (Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
      (Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → E),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ (0, 0) ∈ W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      Φ z₀ = (0, 0) ∧
      (∀ w ∈ W, ∀ i : Fin m, (Φ w).2 i = f i w) ∧
      {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0} := by
  obtain ⟨W, W', Φ, Ψ, _, _, _, hW_open, hz₀_W, hWU, hW'_open, h0_W',
      hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀, _, hΦ2, hslice, _⟩ :=
    regularLevelSet_sliceChart_full hU hf hlin hz₀.1 hz₀.2 hd
  exact ⟨W, W', Φ, Ψ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
    hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀,
    fun w _ i => hΦ2 w i, hslice⟩

/-- Smooth tangent-space parameterization around `z₀ ∈ M` over the kernel
`K = ⨅ i, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap`. -/
theorem regularLevelSet_tangentGraph {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : E} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) :
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
    ∃ (W : Set E) (V : Set K) (ψ : K → E) (π : E →L[ℝ] K),
      (∀ u : K, π u = u) ∧
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen V ∧ (0 : K) ∈ V ∧
      ContDiffOn ℝ ∞ ψ V ∧
      ψ 0 = z₀ ∧
      HasFDerivAt ψ K.subtypeL 0 ∧
      Set.MapsTo ψ V ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) ∧
      Set.MapsTo (fun w => π (w - z₀)) ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) V ∧
      (∀ u ∈ V, π (ψ u - z₀) = u) ∧
      (∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, ψ (π (w - z₀)) = w) := by
  intro K
  obtain ⟨W, W', Φ, Ψ, π, eK, hπ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
      _, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀, hΦ1, _, hslice, hslice_deriv⟩ :=
    regularLevelSet_sliceChart_full hU hf hlin hz₀.1 hz₀.2 rfl
  let emb : K → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - m)) × EuclideanSpace ℝ (Fin m) :=
    fun u => (eK u, 0)
  have hemb_smooth : ContDiff ℝ ∞ emb :=
    eK.toContinuousLinearMap.contDiff.prodMk contDiff_const
  let V : Set K := emb ⁻¹' W'
  have hV_open : IsOpen V := hW'_open.preimage hemb_smooth.continuous
  have h0_V : (0 : K) ∈ V := by
    change (eK 0, 0) ∈ W'
    simpa using h0_W'
  let ψ : K → E := fun u => Ψ (emb u)
  have hψ_smooth : ContDiffOn ℝ ∞ ψ V :=
    hΨ_W'.comp hemb_smooth.contDiffOn fun _ hu => hu
  have hψ0 : ψ 0 = z₀ := by
    have : Ψ (Φ z₀) = z₀ := hLeft z₀ hz₀_W
    rw [hΦ_z₀] at this
    simpa [ψ, emb] using this
  have hψ_deriv : HasFDerivAt ψ K.subtypeL 0 := by
    have h1 : HasFDerivAt (fun x => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) (eK 0) := by
      simpa using (hslice_deriv 0).1
    have hcomp := h1.comp (0 : K) eK.toContinuousLinearMap.hasFDerivAt
    have heq : ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap).comp
        eK.toContinuousLinearMap = K.subtypeL := by
      ext u
      simp
    simpa [ψ, emb, Function.comp_def, heq] using hcomp
  have hMaps_ψ : Set.MapsTo ψ V ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) := by
    intro u hu
    rw [hslice]
    have hψW : ψ u ∈ W := hMapsΨ hu
    refine ⟨hψW, ?_⟩
    have hΦψ : Φ (ψ u) = (eK u, 0) := hRight (emb u) hu
    exact congr_arg Prod.snd hΦψ
  have hMaps_π : Set.MapsTo (fun w => π (w - z₀)) ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) V := by
    intro w hw
    rw [hslice] at hw
    change (eK (π (w - z₀)), 0) ∈ W'
    have hΦw : Φ w = (eK (π (w - z₀)), 0) := Prod.ext (hΦ1 w) hw.2
    rw [← hΦw]
    exact hMapsΦ hw.1
  have hLeft_ψ : ∀ u ∈ V, π (ψ u - z₀) = u := by
    intro u hu
    have hΦψ : Φ (ψ u) = (eK u, 0) := hRight (emb u) hu
    have h1 : eK (π (ψ u - z₀)) = eK u := by
      rw [← hΦ1 (ψ u), hΦψ]
    exact eK.injective h1
  have hRight_ψ : ∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, ψ (π (w - z₀)) = w := by
    intro w hw
    rw [hslice] at hw
    have hΦw : Φ w = (eK (π (w - z₀)), 0) := Prod.ext (hΦ1 w) hw.2
    change Ψ (eK (π (w - z₀)), 0) = w
    rw [← hΦw]
    exact hLeft w hw.1
  exact ⟨W, V, ψ, π, hπ, hW_open, hz₀_W, hWU, hV_open, h0_V,
    hψ_smooth, hψ0, hψ_deriv, hMaps_ψ, hMaps_π, hLeft_ψ, hRight_ψ⟩

/-- Every vector in the common kernel `⋂_i ker df_i(z)` at `z ∈ M` is the velocity at `0` of a
smooth curve through `z` lying locally in `M`, and conversely. -/
theorem regularLevelSet_mem_ker_iff_curve {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : E} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) (v : E) :
    (∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
      ∃ γ : ℝ → E, Catlin.SmoothNear γ 0 ∧ γ 0 = z ∧
        (∀ᶠ t in nhds 0, γ t ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) ∧ HasDerivAt γ v 0 := by
  constructor
  · intro hv
    obtain ⟨W, V, ψ, _, _, _, _, _, hV_open, h0_V, hψ_smooth, hψ0, hψ_deriv, hMaps_ψ, _, _, _⟩ :=
      regularLevelSet_tangentGraph hU hf hlin hz
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap
    have hvK : v ∈ K := Submodule.mem_iInf (fun i : Fin m =>
      LinearMap.ker (fderiv ℝ (f i) z).toLinearMap) |>.mpr hv
    let u : K := ⟨v, hvK⟩
    let line : ℝ → K := fun t => t • u
    have hline_smooth : ContDiff ℝ ∞ line := contDiff_id.smul contDiff_const
    let I : Set ℝ := line ⁻¹' V
    have hI_open : IsOpen I := hV_open.preimage hline_smooth.continuous
    have h0_I : (0 : ℝ) ∈ I := by
      change (0 : ℝ) • u ∈ V
      simpa using h0_V
    let γ : ℝ → E := ψ ∘ line
    have hγ_near : Catlin.SmoothNear γ 0 :=
      ⟨I, hI_open, h0_I, hψ_smooth.comp hline_smooth.contDiffOn fun _ ht => ht⟩
    have hγ0 : γ 0 = z := by
      simpa [γ, line] using hψ0
    have hγ_mem : ∀ᶠ t in nhds 0, γ t ∈ {w ∈ U | ∀ i : Fin m, f i w = 0} := by
      filter_upwards [hI_open.mem_nhds h0_I] with t ht
      exact (hMaps_ψ ht).1
    have hγ_deriv : HasDerivAt γ v 0 := by
      have hline_deriv : HasDerivAt line u 0 := by
        simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const u
      have hψ_at0 : HasFDerivAt ψ K.subtypeL (line 0) := by
        simpa [line] using hψ_deriv
      have hcomp := hψ_at0.comp_hasDerivAt (0 : ℝ) hline_deriv
      simpa [γ, u] using hcomp
    exact ⟨γ, hγ_near, hγ0, hγ_mem, hγ_deriv⟩
  · rintro ⟨γ, _, hγ0, hγ_mem, hγ_deriv⟩ i
    have hfi_diff : DifferentiableAt ℝ (f i) (γ 0) := by
      rw [hγ0]
      exact ((hf i).contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    have hcomp : HasDerivAt ((f i) ∘ γ) (fderiv ℝ (f i) z v) 0 := by
      have h1 := hfi_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
      simpa [hγ0] using h1
    have hzero : ((f i) ∘ γ) =ᶠ[nhds 0] 0 := by
      filter_upwards [hγ_mem] with t ht
      exact ht.2 i
    have hderiv0 : HasDerivAt ((f i) ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
    exact hcomp.unique hderiv0

/-- Any map `φ : E → G` differentiable at `z ∈ M` and vanishing on `M` in a neighbourhood of `z`
has `fderiv ℝ φ z v = 0` for every `v ∈ ⋂_i ker df_i(z)`. -/
theorem regularLevelSet_fderiv_eq_zero_of_vanishing
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : E} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0})
    {v : E} (hv : ∀ i : Fin m, fderiv ℝ (f i) z v = 0)
    {φ : E → G} (hφ_diff : DifferentiableAt ℝ φ z)
    (hφ_van : ∀ᶠ w in nhdsWithin z {w ∈ U | ∀ i : Fin m, f i w = 0}, φ w = 0) :
    fderiv ℝ φ z v = 0 := by
  obtain ⟨γ, _, hγ0, hγ_mem, hγ_deriv⟩ :=
    (regularLevelSet_mem_ker_iff_curve hU hf hlin hz v).mp hv
  obtain ⟨W₀, hW₀_nhds, hW₀_zero⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hφ_van
  have hγ_W₀ : ∀ᶠ t in nhds 0, γ t ∈ W₀ := by
    apply hγ_deriv.continuousAt.eventually
    rwa [hγ0]
  have hcomp_zero : (φ ∘ γ) =ᶠ[nhds 0] 0 := by
    filter_upwards [hγ_W₀, hγ_mem] with t htW htM
    exact hW₀_zero ⟨htW, htM⟩
  have hcomp_deriv : HasDerivAt (φ ∘ γ) (fderiv ℝ φ z v) 0 := by
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ z) (γ 0) := by
      rw [hγ0]
      exact hφ_diff.hasFDerivAt
    exact hφ_at.comp_hasDerivAt 0 hγ_deriv
  have hderiv0 : HasDerivAt (φ ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq hcomp_zero
  exact hcomp_deriv.unique hderiv0

/-- Equivalence between `v ∈ ⋂_i ker df_i(z)` and annihilation of all smooth real functions
vanishing on `M` in an open neighbourhood of `z ∈ M`. -/
theorem regularLevelSet_mem_ker_iff_vanishing {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : E} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) (v : E) :
    (∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
      ∀ φ : E → ℝ,
        (∃ W : Set E, IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧
          ∀ w ∈ {w ∈ U | ∀ i : Fin m, f i w = 0} ∩ W, φ w = 0) →
        fderiv ℝ φ z v = 0 := by
  constructor
  · intro hv φ ⟨W, hW_open, hzW, hφW, hφ_zero⟩
    have hφ_diff : DifferentiableAt ℝ φ z :=
      (hφW.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt (by simp)
    have hφ_van : ∀ᶠ w in nhdsWithin z {w ∈ U | ∀ i : Fin m, f i w = 0}, φ w = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hW_open.mem_nhds hzW] with w hwW hwM
      exact hφ_zero w ⟨hwM, hwW⟩
    exact regularLevelSet_fderiv_eq_zero_of_vanishing hU hf hlin hz hv hφ_diff hφ_van
  · intro h i
    exact h (f i) ⟨U, hU, hz.1, hf i, fun w hw => hw.1.2 i⟩

end RegularLevelSet

end Catlin.Standard.Calculus
