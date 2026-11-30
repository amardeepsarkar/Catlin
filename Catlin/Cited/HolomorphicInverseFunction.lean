import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Cited.HolomorphicInverseFunction

Foundational result `found:holomorphic-inverse-function` (Chapter W8): the global-on-injective
holomorphic inverse function theorem on open subsets of `ℂⁿ`.

If `U ⊆ ℂⁿ` is open and `ψ : U → ℂⁿ` is holomorphic and injective on `U` with `det Dψ ≠ 0` on `U`,
then `ψ(U)` is open and `ψ⁻¹ : ψ(U) → U` (`Function.invFunOn ψ U`) is holomorphic with
`D(ψ⁻¹)(ψ w) = (Dψ(w))⁻¹` (both as a continuous `ℂ`-linear map via `clmInv (fderiv ℂ ψ w)` and as
an `n × n` complex Jacobian matrix via `(holJacMatrix ψ w)⁻¹`).

Proved from Mathlib (`ContDiffAt.toOpenPartialHomeomorph` and `OpenPartialHomeomorph.contDiffAt_symm`
over `ℂ`) via `Catlin.Standard.Holomorphic.InverseFunction`. Also provides convenience projections,
real/complex derivative and open-subset bridges for `c87:aux:W8-ball`, and local biholomorphism
corollaries for `c84:aux:W4-main-4`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:holomorphic-inverse-function] Holomorphic inverse function theorem.
Let `U ⊆ ℂⁿ` be open and `ψ : ℂⁿ → ℂⁿ` be holomorphic (`DifferentiableOn ℂ ψ U`) and injective
(`Set.InjOn ψ U`) on `U` with `det Dψ(w) ≠ 0` (`(holJacMatrix ψ w).det ≠ 0`) for every `w ∈ U`.
Then `ψ '' U` is open, `ψ` restricts to a biholomorphism `IsBiholomorphOn ψ U (ψ '' U)`, and the
inverse `Function.invFunOn ψ U` maps `ψ '' U` into `U`, is holomorphic on `ψ '' U`, satisfies the
two-sided inverse identities on `U` and `ψ '' U`, and has derivative
`D(ψ⁻¹)(ψ w) = (Dψ(w))⁻¹` at every `w ∈ U` both as a continuous `ℂ`-linear map
(`fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w)`) and as a complex Jacobian matrix
(`holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹`).
Reference: Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
Ch. I, Thm. 1.6. -/
theorem holomorphicInverseFunction {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) :
    IsOpen (ψ '' U) ∧
    IsBiholomorphOn ψ U (ψ '' U) ∧
    DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) ∧
    Set.MapsTo (Function.invFunOn ψ U) (ψ '' U) U ∧
    (∀ w ∈ U, Function.invFunOn ψ U (ψ w) = w) ∧
    (∀ z ∈ ψ '' U, ψ (Function.invFunOn ψ U z) = z) ∧
    (∀ w ∈ U, fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w) ∧
      holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹) :=
  holomorphic_injOn_inverse_function hU hψ hInj hdet

/-! ### Alternate invertibility hypotheses for global injective holomorphic maps -/

/-- Variant of `holomorphicInverseFunction` phrased with `Function.Bijective (fderiv ℂ ψ w)` for
all `w ∈ U`. -/
theorem holomorphicInverseFunction_bijective {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hBij : ∀ w ∈ U, Function.Bijective (fderiv ℂ ψ w)) :
    IsOpen (ψ '' U) ∧
    IsBiholomorphOn ψ U (ψ '' U) ∧
    DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) ∧
    Set.MapsTo (Function.invFunOn ψ U) (ψ '' U) U ∧
    (∀ w ∈ U, Function.invFunOn ψ U (ψ w) = w) ∧
    (∀ z ∈ ψ '' U, ψ (Function.invFunOn ψ U z) = z) ∧
    (∀ w ∈ U, fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w) ∧
      holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹) :=
  holomorphicInverseFunction hU hψ hInj fun w hw =>
    (bijective_fderiv_complex_iff_det_ne_zero (hψ.differentiableAt (hU.mem_nhds hw))).mp (hBij w hw)

/-- Variant of `holomorphicInverseFunction` phrased with `IsUnit (holJacMatrix ψ w)` for all
`w ∈ U`. -/
theorem holomorphicInverseFunction_isUnit {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hUnit : ∀ w ∈ U, IsUnit (holJacMatrix ψ w)) :
    IsOpen (ψ '' U) ∧
    IsBiholomorphOn ψ U (ψ '' U) ∧
    DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) ∧
    Set.MapsTo (Function.invFunOn ψ U) (ψ '' U) U ∧
    (∀ w ∈ U, Function.invFunOn ψ U (ψ w) = w) ∧
    (∀ z ∈ ψ '' U, ψ (Function.invFunOn ψ U z) = z) ∧
    (∀ w ∈ U, fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w) ∧
      holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹) :=
  holomorphicInverseFunction hU hψ hInj fun w hw =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hUnit w hw))

/-- Variant of `holomorphicInverseFunction` phrased with
`LinearMap.det (fderiv ℂ ψ w).toLinearMap ≠ 0` for all `w ∈ U`. -/
theorem holomorphicInverseFunction_linearMap_det {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, LinearMap.det (fderiv ℂ ψ w).toLinearMap ≠ 0) :
    IsOpen (ψ '' U) ∧
    IsBiholomorphOn ψ U (ψ '' U) ∧
    DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) ∧
    Set.MapsTo (Function.invFunOn ψ U) (ψ '' U) U ∧
    (∀ w ∈ U, Function.invFunOn ψ U (ψ w) = w) ∧
    (∀ z ∈ ψ '' U, ψ (Function.invFunOn ψ U z) = z) ∧
    (∀ w ∈ U, fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w) ∧
      holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹) :=
  holomorphicInverseFunction hU hψ hInj fun w hw => by
    rw [← linearMap_det_fderiv_eq_holJacMatrix_det (hψ.differentiableAt (hU.mem_nhds hw))]
    exact hdet w hw

/-! ### Complex/real smoothness, Jacobian-matrix bridges, and open-subset restrictions -/

/-- Reconstruct `fderiv ℂ ψ w` from its complex Jacobian matrix `holJacMatrix ψ w`. -/
theorem matrixToCLM_holJacMatrix {m n : ℕ} {ψ : Cn m → Cn n} {w : Cn m}
    (hψw : DifferentiableAt ℂ ψ w) :
    matrixToCLM (holJacMatrix ψ w) = fderiv ℂ ψ w := by
  rw [← clmMatrix_fderiv_eq_holJacMatrix hψw, matrixToCLM_clmMatrix]

/-- Reconstruct `clmInv (fderiv ℂ ψ w)` from the inverse complex Jacobian matrix
`(holJacMatrix ψ w)⁻¹` when `(holJacMatrix ψ w).det ≠ 0`. -/
theorem matrixToCLM_holJacMatrix_inv {n : ℕ} {ψ : Cn n → Cn n} {w : Cn n}
    (hψw : DifferentiableAt ℂ ψ w) (hdet : (holJacMatrix ψ w).det ≠ 0) :
    matrixToCLM (holJacMatrix ψ w)⁻¹ = clmInv (fderiv ℂ ψ w) := by
  have hBij : Function.Bijective (fderiv ℂ ψ w) :=
    (bijective_fderiv_complex_iff_det_ne_zero hψw).mpr hdet
  rw [← clmMatrix_fderiv_eq_holJacMatrix hψw, ← clmMatrix_clmInv hBij, matrixToCLM_clmMatrix]

/-- Under the hypotheses of `holomorphicInverseFunction`, the inverse `Function.invFunOn ψ U` is
both `ContDiffOn ℂ ∞` and `ContDiffOn ℝ ∞` on the open image `ψ '' U`. -/
theorem holomorphicInverseFunction_contDiffOn {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) :
    ContDiffOn ℂ ∞ (Function.invFunOn ψ U) (ψ '' U) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn ψ U) (ψ '' U) := by
  obtain ⟨hImgOpen, _, hInvHol, _, _, _, _⟩ := holomorphicInverseFunction hU hψ hInj hdet
  exact ⟨hInvHol.contDiffOn_complex hImgOpen le_rfl, hInvHol.contDiffOn_real hImgOpen le_rfl⟩

/-- Pointwise complex and real Fréchet-derivative and Jacobian-matrix formulas for
`Function.invFunOn ψ U` at any image point `z ∈ ψ '' U` (suited for curve differentiation and mean
value bounds in `c87:aux:W8-ball`). -/
theorem holomorphicInverseFunction_fderiv_at_image {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) {z : Cn n} (hz : z ∈ ψ '' U) :
    let w : Cn n := Function.invFunOn ψ U z
    w ∈ U ∧
    ψ w = z ∧
    DifferentiableAt ℂ (Function.invFunOn ψ U) z ∧
    HasFDerivAt (Function.invFunOn ψ U) (clmInv (fderiv ℂ ψ w)) z ∧
    HasFDerivAt (Function.invFunOn ψ U) ((clmInv (fderiv ℂ ψ w)).restrictScalars ℝ) z ∧
    fderiv ℂ (Function.invFunOn ψ U) z = clmInv (fderiv ℂ ψ w) ∧
    fderiv ℝ (Function.invFunOn ψ U) z = (clmInv (fderiv ℂ ψ w)).restrictScalars ℝ ∧
    holJacMatrix (Function.invFunOn ψ U) z = (holJacMatrix ψ w)⁻¹ ∧
    fderiv ℂ (Function.invFunOn ψ U) z = matrixToCLM (holJacMatrix ψ w)⁻¹ := by
  obtain ⟨hImgOpen, _, hInvHol, hMapsInv, _, hRight, hInvAt⟩ :=
    holomorphicInverseFunction hU hψ hInj hdet
  intro w
  have hw : w ∈ U := hMapsInv hz
  have hψw_eq : ψ w = z := hRight z hz
  have hDiffAt : DifferentiableAt ℂ (Function.invFunOn ψ U) z :=
    hInvHol.differentiableAt (hImgOpen.mem_nhds hz)
  have hfderivC : fderiv ℂ (Function.invFunOn ψ U) z = clmInv (fderiv ℂ ψ w) := by
    simpa only [hψw_eq] using (hInvAt w hw).1
  have hJac : holJacMatrix (Function.invFunOn ψ U) z = (holJacMatrix ψ w)⁻¹ := by
    simpa only [hψw_eq] using (hInvAt w hw).2
  have hHasC : HasFDerivAt (Function.invFunOn ψ U) (clmInv (fderiv ℂ ψ w)) z := by
    rw [← hfderivC]
    exact hDiffAt.hasFDerivAt
  have hHasR : HasFDerivAt (Function.invFunOn ψ U)
      ((clmInv (fderiv ℂ ψ w)).restrictScalars ℝ) z :=
    hHasC.restrictScalars ℝ
  have hMat : fderiv ℂ (Function.invFunOn ψ U) z = matrixToCLM (holJacMatrix ψ w)⁻¹ := by
    rw [hfderivC, matrixToCLM_holJacMatrix_inv (hψ.differentiableAt (hU.mem_nhds hw)) (hdet w hw)]
  exact ⟨hw, hψw_eq, hDiffAt, hHasC, hHasR, hfderivC, hHasR.fderiv, hJac, hMat⟩

/-- Operator-norm bound on both `fderiv ℂ (Function.invFunOn ψ U) z` and
`fderiv ℝ (Function.invFunOn ψ U) z` at `z ∈ ψ '' U` from a pointwise vector bound on
`J := clmInv (fderiv ℂ ψ (Function.invFunOn ψ U z))` (matching Step 9 of `c87:aux:W8-ball`). -/
theorem holomorphicInverseFunction_norm_fderiv_le {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) {z : Cn n} (hz : z ∈ ψ '' U)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ s : Cn n, ‖clmInv (fderiv ℂ ψ (Function.invFunOn ψ U z)) s‖ ≤ K * ‖s‖) :
    ‖fderiv ℂ (Function.invFunOn ψ U) z‖ ≤ K ∧
    ‖fderiv ℝ (Function.invFunOn ψ U) z‖ ≤ K := by
  obtain ⟨_, _, _, _, _, hfC, hfR, _, _⟩ :=
    holomorphicInverseFunction_fderiv_at_image hU hψ hInj hdet hz
  refine ⟨?_, ?_⟩
  · rw [hfC]
    exact ContinuousLinearMap.opNorm_le_bound _ hK hBound
  · rw [hfR]
    exact ContinuousLinearMap.opNorm_le_bound _ hK fun s => hBound s

/-- Open-subset restriction of `holomorphicInverseFunction` (for sub-domains such as
`WeightE_η ⊆ WeightDisc^n` in `c87:aux:W8-ball`): for any open `W ⊆ U`, `ψ '' W` is open, `ψ`
restricts to a biholomorphism `W → ψ '' W`, `ψ '' W = (ψ '' U) ∩ (Function.invFunOn ψ U) ⁻¹' W`,
and `Function.invFunOn ψ W` agrees with `Function.invFunOn ψ U` on `ψ '' W`. -/
theorem holomorphicInverseFunction_open_subset {n : ℕ} {U W : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) (hW : IsOpen W) (hWU : W ⊆ U) :
    IsOpen (ψ '' W) ∧
    ψ '' W ⊆ ψ '' U ∧
    IsBiholomorphOn ψ W (ψ '' W) ∧
    ψ '' W = (ψ '' U) ∩ (Function.invFunOn ψ U) ⁻¹' W ∧
    (∀ z ∈ ψ '' W, Function.invFunOn ψ W z = Function.invFunOn ψ U z) := by
  obtain ⟨_, hBiU, _, _, hLeftU, hRightU, _⟩ := holomorphicInverseFunction hU hψ hInj hdet
  obtain ⟨hOpenW, hSubW, hBiW⟩ := hBiU.restr_source hW hWU
  obtain ⟨_, _, _, _, hLeftW, _, _⟩ :=
    holomorphicInverseFunction hW (hψ.mono hWU) (hInj.mono hWU) fun w hw => hdet w (hWU hw)
  have hPreEq : ψ '' W = (ψ '' U) ∩ (Function.invFunOn ψ U) ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨w, hwW, rfl⟩
      exact ⟨⟨w, hWU hwW, rfl⟩, by simpa only [Set.mem_preimage, hLeftU w (hWU hwW)] using hwW⟩
    · rintro ⟨hzU, hzW⟩
      exact ⟨Function.invFunOn ψ U z, hzW, hRightU z hzU⟩
  refine ⟨hOpenW, hSubW, hBiW, hPreEq, ?_⟩
  rintro _ ⟨w, hwW, rfl⟩
  rw [hLeftW w hwW, hLeftU w (hWU hwW)]

/-! ### Local holomorphic inverse function corollaries (for `c84:aux:W4-main-4`) -/

/-- Local holomorphic inverse function theorem near `a ∈ U` from `Function.Bijective (fderiv ℂ G a)`
(used when `c84:aux:W4-main-4` cites `found:holomorphic-inverse-function` for a holomorphic map `G`
near `0` with `DG(0)` invertible). -/
theorem holomorphicInverseFunction_local_bijective {n : ℕ} {U : Set (Cn n)} {G : Cn n → Cn n}
    {a : Cn n} (hU : IsOpen U) (ha : a ∈ U) (hG : DifferentiableOn ℂ G U)
    (hBij : Function.Bijective (fderiv ℂ G a)) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ G a ∈ V' ∧ V' = G '' V ∧
      Set.InjOn G V ∧
      IsBiholomorphOn G V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo G V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (G w) = w) ∧ (∀ z ∈ V', G (Ψ z) = z) ∧
      (∀ z ∈ V', Ψ z = Function.invFunOn G V z) ∧
      (∀ w ∈ V, (holJacMatrix G w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ G w) ∧
        fderiv ℂ Ψ (G w) = clmInv (fderiv ℂ G w) ∧
        holJacMatrix Ψ (G w) = (holJacMatrix G w)⁻¹) := by
  obtain ⟨V, V', Ψ, hV, haV, hVU, hV', hGaV', hV'eq, hBiG, hBiΨ, hΨ, hMG, hMΨ,
    hLeft, hRight, hInv⟩ :=
    holomorphic_inverse_function_of_bijective hU ha hG hBij
  have hInjV : Set.InjOn G V := fun w₁ hw₁ w₂ hw₂ hEq => by
    rw [← hLeft w₁ hw₁, ← hLeft w₂ hw₂, hEq]
  have hLeftInvFun : ∀ w ∈ V, Function.invFunOn G V (G w) = w :=
    fun w hw => hInjV.bijOn_image.invOn_invFunOn.1 hw
  have hΨ_eq : ∀ z ∈ V', Ψ z = Function.invFunOn G V z := by
    intro z hz
    rw [hV'eq] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [hLeft w hw, hLeftInvFun w hw]
  exact ⟨V, V', Ψ, hV, haV, hVU, hV', hGaV', hV'eq, hInjV, hBiG, hBiΨ, hΨ, hMG, hMΨ,
    hLeft, hRight, hΨ_eq, hInv⟩

/-- Local holomorphic inverse function theorem near `a ∈ U` from `(holJacMatrix G a).det ≠ 0`. -/
theorem holomorphicInverseFunction_local {n : ℕ} {U : Set (Cn n)} {G : Cn n → Cn n}
    {a : Cn n} (hU : IsOpen U) (ha : a ∈ U) (hG : DifferentiableOn ℂ G U)
    (hdet : (holJacMatrix G a).det ≠ 0) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ G a ∈ V' ∧ V' = G '' V ∧
      Set.InjOn G V ∧
      IsBiholomorphOn G V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo G V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (G w) = w) ∧ (∀ z ∈ V', G (Ψ z) = z) ∧
      (∀ z ∈ V', Ψ z = Function.invFunOn G V z) ∧
      (∀ w ∈ V, (holJacMatrix G w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ G w) ∧
        fderiv ℂ Ψ (G w) = clmInv (fderiv ℂ G w) ∧
        holJacMatrix Ψ (G w) = (holJacMatrix G w)⁻¹) :=
  holomorphicInverseFunction_local_bijective hU ha hG
    ((bijective_fderiv_complex_iff_det_ne_zero (hG.differentiableAt (hU.mem_nhds ha))).mpr hdet)

/-- Germ-near-`a` local holomorphic inverse function theorem from `Function.Bijective (fderiv ℂ G a)`. -/
theorem holomorphicInverseFunction_local_near {n : ℕ} {G : Cn n → Cn n} {a : Cn n}
    (hNear : ∃ U : Set (Cn n), IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ G U)
    (hBij : Function.Bijective (fderiv ℂ G a)) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧
      IsOpen V' ∧ G a ∈ V' ∧ V' = G '' V ∧
      Set.InjOn G V ∧
      IsBiholomorphOn G V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo G V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (G w) = w) ∧ (∀ z ∈ V', G (Ψ z) = z) ∧
      (∀ z ∈ V', Ψ z = Function.invFunOn G V z) ∧
      (∀ w ∈ V, (holJacMatrix G w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ G w) ∧
        fderiv ℂ Ψ (G w) = clmInv (fderiv ℂ G w) ∧
        holJacMatrix Ψ (G w) = (holJacMatrix G w)⁻¹) := by
  obtain ⟨U, hU, ha, hG⟩ := hNear
  obtain ⟨V, V', Ψ, hV, haV, _, hV', hGaV', hV'eq, hInjV, hBiG, hBiΨ, hΨ, hMG, hMΨ,
    hLeft, hRight, hΨ_eq, hInv⟩ :=
    holomorphicInverseFunction_local_bijective hU ha hG hBij
  exact ⟨V, V', Ψ, hV, haV, hV', hGaV', hV'eq, hInjV, hBiG, hBiΨ, hΨ, hMG, hMΨ,
    hLeft, hRight, hΨ_eq, hInv⟩

/-- Germ-near-`a` local holomorphic inverse function theorem from `(holJacMatrix G a).det ≠ 0`. -/
theorem holomorphicInverseFunction_local_near_det {n : ℕ} {G : Cn n → Cn n} {a : Cn n}
    (hNear : ∃ U : Set (Cn n), IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ G U)
    (hdet : (holJacMatrix G a).det ≠ 0) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧
      IsOpen V' ∧ G a ∈ V' ∧ V' = G '' V ∧
      Set.InjOn G V ∧
      IsBiholomorphOn G V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo G V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (G w) = w) ∧ (∀ z ∈ V', G (Ψ z) = z) ∧
      (∀ z ∈ V', Ψ z = Function.invFunOn G V z) ∧
      (∀ w ∈ V, (holJacMatrix G w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ G w) ∧
        fderiv ℂ Ψ (G w) = clmInv (fderiv ℂ G w) ∧
        holJacMatrix Ψ (G w) = (holJacMatrix G w)⁻¹) := by
  obtain ⟨U, hU, ha, hG⟩ := hNear
  exact holomorphicInverseFunction_local_near ⟨U, hU, ha, hG⟩
    ((bijective_fderiv_complex_iff_det_ne_zero (hG.differentiableAt (hU.mem_nhds ha))).mpr hdet)

end Catlin.Cited
