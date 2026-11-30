import Catlin.Standard.FourierSobolev.W9Seeley

/-!
# Catlin.Cited.W9Seeley

Half-space Seeley `C^∞` extension theorem (`found:W9-seeley`) for R. T. Seeley (Proc. AMS 15
(1964), 625–626). All proofs are delegated to `Catlin.Standard.FourierSobolev.W9Seeley` with zero
axioms and zero `sorry`.
-/

set_option autoImplicit false

open scoped ContDiff
open Set

namespace Catlin.Cited

private theorem prod_univ_Iio_eq {E : Type*} :
    (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) = {y : E × ℝ | y.2 < 0} := by
  ext ⟨x, t⟩; simp

private theorem prod_univ_Iic_eq {E : Type*} :
    (Set.univ ×ˢ Set.Iic (0 : ℝ) : Set (E × ℝ)) = {y : E × ℝ | y.2 ≤ 0} := by
  ext ⟨x, t⟩; simp

/-- [found:W9-seeley] Seeley's half-space extension theorem (Seeley 1964) on
`EuclideanSpace ℝ (Fin d) × ℝ` (`≃ ℝ^{d+1}`): if `f` is `C^∞` on the open lower half-space
`{y | y.2 < 0}` and `f` together with all Fréchet derivatives `iteratedFDeriv ℝ m f` extends
continuously to `{y | y.2 ≤ 0}`, then `f` is the restriction of a global `C^∞` function `G`
on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem w9Seeley (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    (hf_smooth : ContDiffOn ℝ ∞ f {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 < 0})
    (hf_cont : ContinuousOn f {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0})
    (hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : EuclideanSpace ℝ (Fin d) × ℝ →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d) × ℝ) F,
        ContinuousOn Dm {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0} ∧
        ∀ y : EuclideanSpace ℝ (Fin d) × ℝ, y.2 < 0 → Dm y = iteratedFDeriv ℝ m f y) :
    ∃ G : EuclideanSpace ℝ (Fin d) × ℝ → F,
      ContDiff ℝ ∞ G ∧ Set.EqOn G f {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0} := by
  rw [← prod_univ_Iic_eq]
  refine Catlin.Standard.FourierSobolev.seeley_prod (E := EuclideanSpace ℝ (Fin d)) (f := f) ?_
  intro k
  refine ⟨?_, ?_, ?_⟩
  · rw [prod_univ_Iio_eq]
    exact hf_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  · rw [prod_univ_Iic_eq]
    exact hf_cont
  · intro m hm1 _
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf_derivs m hm1
    refine ⟨Dm, ?_, fun y hy => hDm_eq y (Set.mem_Iio.mp hy.2)⟩
    rw [prod_univ_Iic_eq]
    exact hDm_cont

/-- Open-half-space variant of `found:W9-seeley` on `EuclideanSpace ℝ (Fin d) × ℝ`, taking
continuous extensions `D₀` and `Dm` of `f` and its derivatives to `{y | y.2 ≤ 0}`. -/
theorem w9Seeley_open (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f D₀ : EuclideanSpace ℝ (Fin d) × ℝ → F}
    (hf_smooth : ContDiffOn ℝ ∞ f {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 < 0})
    (hD₀_cont : ContinuousOn D₀ {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0})
    (hD₀_eq : ∀ y : EuclideanSpace ℝ (Fin d) × ℝ, y.2 < 0 → D₀ y = f y)
    (hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : EuclideanSpace ℝ (Fin d) × ℝ →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d) × ℝ) F,
        ContinuousOn Dm {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0} ∧
        ∀ y : EuclideanSpace ℝ (Fin d) × ℝ, y.2 < 0 → Dm y = iteratedFDeriv ℝ m f y) :
    ∃ G : EuclideanSpace ℝ (Fin d) × ℝ → F,
      ContDiff ℝ ∞ G ∧
      Set.EqOn G f {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 < 0} ∧
      Set.EqOn G D₀ {y : EuclideanSpace ℝ (Fin d) × ℝ | y.2 ≤ 0} := by
  rw [← prod_univ_Iio_eq] at hf_smooth
  rw [← prod_univ_Iic_eq] at hD₀_cont
  have hD₀_eq' : ∀ y ∈ (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ)),
      D₀ y = f y := fun y hy => hD₀_eq y (Set.mem_Iio.mp hy.2)
  have hf_derivs' : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : EuclideanSpace ℝ (Fin d) × ℝ →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d) × ℝ) F,
        ContinuousOn Dm (Set.univ ×ˢ Set.Iic 0) ∧
        ∀ y ∈ Set.univ ×ˢ Set.Iio 0, Dm y = iteratedFDeriv ℝ m f y := by
    intro m hm1
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf_derivs m hm1
    refine ⟨Dm, ?_, fun y hy => hDm_eq y (Set.mem_Iio.mp hy.2)⟩
    rw [prod_univ_Iic_eq]
    exact hDm_cont
  simpa only [prod_univ_Iio_eq, prod_univ_Iic_eq] using
    Catlin.Standard.FourierSobolev.seeley_prod_open hf_smooth hD₀_cont hD₀_eq' hf_derivs'

/-- Euclidean coordinate variant of `found:W9-seeley` on `EuclideanSpace ℝ (Fin N)` (`1 ≤ N`). -/
theorem w9Seeley_euclidean {N : ℕ} (hN : 1 ≤ N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin N) → F}
    (hf_smooth : ContDiffOn ℝ ∞ f {x | x ⟨N - 1, by omega⟩ < 0})
    (hf_cont : ContinuousOn f {x | x ⟨N - 1, by omega⟩ ≤ 0})
    (hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : EuclideanSpace ℝ (Fin N) →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin N)) F,
        ContinuousOn Dm {x | x ⟨N - 1, by omega⟩ ≤ 0} ∧
        ∀ x : EuclideanSpace ℝ (Fin N), x ⟨N - 1, by omega⟩ < 0 → Dm x = iteratedFDeriv ℝ m f x) :
    ∃ G : EuclideanSpace ℝ (Fin N) → F,
      ContDiff ℝ ∞ G ∧ Set.EqOn G f {x | x ⟨N - 1, by omega⟩ ≤ 0} :=
  Catlin.Standard.FourierSobolev.seeley_euclidean hN hf_smooth hf_cont hf_derivs

/-- General finite-dimensional product variant `E × ℝ → F` of `found:W9-seeley`. -/
theorem w9Seeley_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F}
    (hf : Catlin.Standard.FourierSobolev.SmoothHalfSpace f) :
    ∃ G : E × ℝ → F, ContDiff ℝ ∞ G ∧ Set.EqOn G f (Set.univ ×ˢ Set.Iic 0) :=
  Catlin.Standard.FourierSobolev.seeley_prod hf

/-- General finite-dimensional product variant `E × ℝ → F` using basis partial derivatives. -/
theorem w9Seeley_of_basisPartials {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Module.Basis ι ℝ (E × ℝ)) {f : E × ℝ → F}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.univ ×ˢ Set.Iio 0))
    (hf_cont : ContinuousOn f (Set.univ ×ˢ Set.Iic 0))
    (hf_part : ∀ (m : ℕ) (α : Fin m → ι), 1 ≤ m →
      ∃ g : E × ℝ → F, ContinuousOn g (Set.univ ×ˢ Set.Iic 0) ∧
        ∀ y ∈ Set.univ ×ˢ Set.Iio 0, g y = iteratedFDeriv ℝ m f y (fun r => b (α r))) :
    ∃ G : E × ℝ → F, ContDiff ℝ ∞ G ∧ Set.EqOn G f (Set.univ ×ˢ Set.Iic 0) :=
  Catlin.Standard.FourierSobolev.seeley_prod_of_basisPartials b hf_smooth hf_cont hf_part

end Catlin.Cited
