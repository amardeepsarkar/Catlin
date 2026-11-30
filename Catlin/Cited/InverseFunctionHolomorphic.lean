import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Cited.InverseFunctionHolomorphic

Foundational result `found:inverse-function-holomorphic` (Chapter W1): the holomorphic inverse
function theorem on `ℂⁿ`, together with its specialization to quadratic shears
`ζ = u + q(u) e₁` near `0` with `u = ζ + O(|ζ|²)`.

Proved from Mathlib (`ContDiffAt.toOpenPartialHomeomorph` and `OpenPartialHomeomorph.contDiffAt_symm`
over `ℂ`) via `Catlin.Standard.Holomorphic.InverseFunction`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Asymptotics

namespace Catlin.Cited

/-- [found:inverse-function-holomorphic] Holomorphic inverse function theorem.
(1) If `F : ℂⁿ → ℂⁿ` is holomorphic on an open neighbourhood `U` of `a ∈ ℂⁿ` with
`det F'(a) ≠ 0` (`(holJacMatrix F a).det ≠ 0`), then there exist open sets `V ⊆ U` (`a ∈ V`) and
`V'` (`F a ∈ V'`) such that `F : V → V'` is a biholomorphism (`IsBiholomorphOn F V V'`), witnessed
by a holomorphic two-sided inverse `Ψ` with `dΨ(F w) = (dF(w))⁻¹` and
`holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹` on `V`.
(2) In particular, for `0 < n` (`e₁ = Cn.e ⟨0, hn⟩`) and any holomorphic homogeneous quadratic
polynomial `q : Poly (Fin n)` (`q.IsHolomorphic`, `q.IsHomog (fun _ => 1) 2`), the map
`u ↦ u + q(u) e₁` restricts to a biholomorphism between open neighbourhoods `V, V'` of `0`, and
its holomorphic inverse `Ψ` satisfies `Ψ 0 = 0`, `Ψ ζ - ζ = -q(Ψ ζ) e₁` on `V'`,
`(fun ζ => Ψ ζ - ζ) =O[nhds 0] (fun ζ => ‖ζ‖ ^ 2)`, and `‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2` on `V'`.
Reference: Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
Ch. I, Thm. 1.21. -/
theorem inverseFunctionHolomorphic {n : ℕ} :
    (∀ ⦃U : Set (Cn n)⦄ ⦃F : Cn n → Cn n⦄ ⦃a : Cn n⦄,
      IsOpen U → a ∈ U → DifferentiableOn ℂ F U →
      (holJacMatrix F a).det ≠ 0 →
      ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
        IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
        IsOpen V' ∧ F a ∈ V' ∧
        IsBiholomorphOn F V V' ∧
        DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
        (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
        (∀ w ∈ V, (holJacMatrix F w).det ≠ 0 ∧
          fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
          holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹)) ∧
    (∀ (hn : 0 < n) ⦃q : Poly (Fin n)⦄,
      q.IsHolomorphic → q.IsHomog (fun _ => 1) 2 →
      ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
        IsOpen V ∧ (0 : Cn n) ∈ V ∧
        IsOpen V' ∧ (0 : Cn n) ∈ V' ∧
        IsBiholomorphOn (fun u => u + q.toFn u • Cn.e ⟨0, hn⟩) V V' ∧
        DifferentiableOn ℂ Ψ V' ∧
        Set.MapsTo (fun u => u + q.toFn u • Cn.e ⟨0, hn⟩) V V' ∧
        Set.MapsTo Ψ V' V ∧
        Ψ 0 = 0 ∧
        (∀ u ∈ V, Ψ (u + q.toFn u • Cn.e ⟨0, hn⟩) = u) ∧
        (∀ ζ ∈ V', Ψ ζ + q.toFn (Ψ ζ) • Cn.e ⟨0, hn⟩ = ζ) ∧
        (∀ ζ ∈ V', Ψ ζ - ζ = -(q.toFn (Ψ ζ)) • Cn.e ⟨0, hn⟩) ∧
        (∀ ζ ∈ V', ∀ j : Fin n, j ≠ ⟨0, hn⟩ → Ψ ζ j = ζ j) ∧
        ((fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2) ∧
        ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro U F a hU ha hF hdet
    obtain ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', _, hBi, _, hΨ, hMF, hMΨ, hL, hR, hInv⟩ :=
      holomorphic_inverse_function_on hU ha hF hdet
    exact ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hBi, hΨ, hMF, hMΨ, hL, hR,
      fun w hw => ⟨(hInv w hw).1, (hInv w hw).2.2.1, (hInv w hw).2.2.2⟩⟩
  · intro hn q hq_hol hq_hom
    obtain ⟨V, V', Ψ, hV, h0V, _, hV', h0V', hBi, hΨ, hMF, hMΨ, hΨ0, _,
      hL, hR, hDiff, hCoord, hBigO, C, hC, hBound⟩ :=
      holomorphic_quadratic_shear_biholomorph (⟨0, hn⟩ : Fin n)
        isOpen_univ (Set.mem_univ 0) hq_hol hq_hom
    exact ⟨V, V', Ψ, hV, h0V, hV', h0V', hBi, hΨ, hMF, hMΨ, hΨ0,
      hL, hR, hDiff, hCoord, hBigO, C, hC, hBound⟩

/-- Part (1) of `Catlin.Cited.inverseFunctionHolomorphic`: local holomorphic inverse function
theorem on an open neighbourhood `U ∋ a` with `(holJacMatrix F a).det ≠ 0`. -/
theorem inverseFunctionHolomorphic_on {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n} {a : Cn n}
    (hU : IsOpen U) (ha : a ∈ U) (hF : DifferentiableOn ℂ F U)
    (hdet : (holJacMatrix F a).det ≠ 0) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ F a ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
      (∀ w ∈ V, (holJacMatrix F w).det ≠ 0 ∧
        fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
        holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹) :=
  inverseFunctionHolomorphic.1 hU ha hF hdet

/-- Variant of `inverseFunctionHolomorphic_on` taking `IsUnit (holJacMatrix F a)`. -/
theorem inverseFunctionHolomorphic_isUnit {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n} {a : Cn n}
    (hU : IsOpen U) (ha : a ∈ U) (hF : DifferentiableOn ℂ F U)
    (hunit : IsUnit (holJacMatrix F a)) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ F a ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
      (∀ w ∈ V, IsUnit (holJacMatrix F w) ∧
        fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
        holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹) := by
  have hdet : (holJacMatrix F a).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  obtain ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hBi, hΨ, hMF, hMΨ, hL, hR, hInv⟩ :=
    inverseFunctionHolomorphic_on hU ha hF hdet
  refine ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hBi, hΨ, hMF, hMΨ, hL, hR, fun w hw => ?_⟩
  obtain ⟨hdw, hfdw, hjw⟩ := hInv w hw
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdw), hfdw, hjw⟩

/-- Variant of `inverseFunctionHolomorphic_on` taking `Function.Bijective (fderiv ℂ F a)`. -/
theorem inverseFunctionHolomorphic_bijective {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n} {a : Cn n}
    (hU : IsOpen U) (ha : a ∈ U) (hF : DifferentiableOn ℂ F U)
    (hBij : Function.Bijective (fderiv ℂ F a)) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ F a ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
      (∀ w ∈ V, Function.Bijective (fderiv ℂ F w) ∧
        fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
        holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹) := by
  have hFa : DifferentiableAt ℂ F a := hF.differentiableAt (hU.mem_nhds ha)
  obtain ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hBi, hΨ, hMF, hMΨ, hL, hR, hInv⟩ :=
    inverseFunctionHolomorphic_on hU ha hF ((bijective_fderiv_complex_iff_det_ne_zero hFa).mp hBij)
  refine ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hBi, hΨ, hMF, hMΨ, hL, hR, fun w hw => ?_⟩
  have hFw : DifferentiableAt ℂ F w := (hF.mono hVU).differentiableAt (hV.mem_nhds hw)
  obtain ⟨hdw, hfdw, hjw⟩ := hInv w hw
  exact ⟨(bijective_fderiv_complex_iff_det_ne_zero hFw).mpr hdw, hfdw, hjw⟩

/-- Direct quadratic-form shear corollary for Step 4 of `c84:aux:W1-low-multitype`: given any open
neighbourhood `U` of `0`, coordinate index `i₀ : Fin n` (e.g. `⟨0, hn⟩`), and coefficients
`c : Fin n → Fin n → ℂ` defining `q u = ∑ j, ∑ k, c j k * u j * u k`, the shear
`u ↦ u + q u • Cn.e i₀` restricts to a biholomorphism `V → V'` with `0 ∈ V ⊆ U`, `0 ∈ V'`, and
holomorphic inverse `Ψ` satisfying `Ψ ζ = ζ + O(‖ζ‖²)` (`‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2` on `V'`). -/
theorem inverseFunctionHolomorphic_quadForm_shear {n : ℕ} (i₀ : Fin n)
    {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    (c : Fin n → Fin n → ℂ) :
    let q : Cn n → ℂ := fun u => ∑ j : Fin n, ∑ k : Fin n, c j k * u j * u k
    let F : Cn n → Cn n := fun u => u + q u • Cn.e i₀
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ (0 : Cn n) ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ (0 : Cn n) ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      Ψ 0 = 0 ∧ fderiv ℂ Ψ 0 = ContinuousLinearMap.id ℂ (Cn n) ∧
      (∀ u ∈ V, Ψ (F u) = u) ∧ (∀ ζ ∈ V', F (Ψ ζ) = ζ) ∧
      (∀ ζ ∈ V', Ψ ζ - ζ = -(q (Ψ ζ)) • Cn.e i₀) ∧
      (∀ ζ ∈ V', ∀ j : Fin n, j ≠ i₀ → Ψ ζ j = ζ j) ∧
      ((fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2) ∧
      ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 :=
  holomorphic_quadForm_shear_biholomorph i₀ hU h0U c

end Catlin.Cited
