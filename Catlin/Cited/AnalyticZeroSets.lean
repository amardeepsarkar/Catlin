import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Cited.AnalyticZeroSets

Foundational result `found:analytic-zero-sets` (Chapter W6 Foundations):
zero sets of nonzero real-analytic and holomorphic functions, and connectedness of complements of
locally holomorphic zero sets.

Proved from Mathlib (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`,
`DifferentiableOn.analyticOnNhd`, `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`, and
`IsPreconnected`) via `Catlin.Standard.Holomorphic.AnalyticZeroSets`, together with
multivariable `DifferentiableOn ℂ → AnalyticOnNhd ℂ`, real-analyticity of conjugates/norm-squared,
parametric `iteratedDeriv` holomorphy, and `MvPolynomial` adapters for `c87:aux:W6-good-generic`
and `c87:aux:W6-chart-min`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal NNReal Topology

namespace Catlin.Cited

/-- [found:analytic-zero-sets] Zero sets of nonzero analytic functions.
Let `D ⊂ ℝ^m` (resp. `D ⊂ ℂ^N`) be connected and open.
(a) If `u : D → ℝ` is real-analytic (`AnalyticOnNhd ℝ u D`) and not identically zero on `D`,
then `{x ∈ D | u x = 0}` is closed and nowhere dense in `D` (`IsClosed Z_sub ∧ IsNowhereDense Z_sub`
in the subtype topology of `D`).
(b) If `Z ⊂ D` (`D ⊂ ℂ^N`) is closed in `D` and locally contained in the zero set of a
holomorphic function not identically zero (on a connected open neighborhood in `D`), then `D \ Z`
is open, dense in `D` (`D ⊆ closure (D \ Z)`), and connected (`IsConnected (D \ Z)`).

Reference: Gunning–Rossi, *Analytic Functions of Several Complex Variables*, Ch. I, Sect. C. -/
theorem analyticZeroSets :
    (∀ {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}, IsOpen D → IsConnected D →
      ∀ {u : EuclideanSpace ℝ (Fin m) → ℝ}, AnalyticOnNhd ℝ u D → (∃ x ∈ D, u x ≠ 0) →
        let Z_sub : Set D := {x : D | u x.1 = 0}
        IsClosed Z_sub ∧ IsNowhereDense Z_sub) ∧
    (∀ {N : ℕ} {D : Set (Cn N)}, IsOpen D → IsConnected D →
      ∀ {u : Cn N → ℝ}, AnalyticOnNhd ℝ u D → (∃ x ∈ D, u x ≠ 0) →
        let Z_sub : Set D := {x : D | u x.1 = 0}
        IsClosed Z_sub ∧ IsNowhereDense Z_sub) ∧
    (∀ {N : ℕ} {D Z : Set (Cn N)}, IsOpen D → IsConnected D →
      Z ⊆ D → IsClosed ({x : D | x.1 ∈ Z} : Set D) →
      (∀ z ∈ Z, ∃ U : Set (Cn N), IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ D ∧
        ∃ g : Cn N → ℂ, DifferentiableOn ℂ g U ∧ (∃ w ∈ U, g w ≠ 0) ∧
          Z ∩ U ⊆ {w ∈ U | g w = 0}) →
      IsOpen (D \ Z) ∧ D ⊆ closure (D \ Z) ∧ IsConnected (D \ Z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m D hDo hDc u hu hne
    exact Standard.Holomorphic.analyticOnNhd_zero_set_closed_nowhereDense
      hDo hDc.isPreconnected hu hne
  · intro N D hDo hDc u hu hne
    exact Standard.Holomorphic.analyticOnNhd_zero_set_closed_nowhereDense
      hDo hDc.isPreconnected hu hne
  · intro N D Z hDo hDc hZD hZcl hloc
    exact Standard.Holomorphic.locally_holomorphic_zero_set_compl_open_dense_connected
      hDo hDc hZD hZcl hloc

/-! ### 1. Part (a) projections and real-analytic / smooth-chart helpers -/

/-- Part (a) of `Catlin.Cited.analyticZeroSets` on `ℝ^m` (`EuclideanSpace ℝ (Fin m)`). -/
theorem analyticZeroSets_real_euclidean {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hDo : IsOpen D) (hDc : IsConnected D) {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    let Z_sub : Set D := {x : D | u x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub :=
  analyticZeroSets.1 hDo hDc hu hne

/-- Part (a) of `Catlin.Cited.analyticZeroSets` on `ℂ^N` (`Cn N`). -/
theorem analyticZeroSets_real_cn {N : ℕ} {D : Set (Cn N)}
    (hDo : IsOpen D) (hDc : IsConnected D) {u : Cn N → ℝ}
    (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    let Z_sub : Set D := {x : D | u x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub :=
  analyticZeroSets.2.1 hDo hDc hu hne

/-- General normed-space Part (a): for any open preconnected `D ⊆ E` and real-analytic `u : E → F`
not identically zero on `D`, `{x : D | u x.1 = 0}` is closed and nowhere dense in `D`. -/
theorem analyticZeroSets_real_general {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    let Z_sub : Set D := {x : D | u x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub :=
  Standard.Holomorphic.analyticOnNhd_zero_set_closed_nowhereDense hDo hDc hu hne

/-- Open and dense-in-`D` nonvanishing locus `D \ {x ∈ D | u x = 0}` for a non-identically-zero
real-analytic function on open preconnected `D`. -/
theorem analyticZeroSets_real_open_dense_compl {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    IsOpen (D \ {x ∈ D | u x = 0}) ∧ D ⊆ closure (D \ {x ∈ D | u x = 0}) :=
  Standard.Holomorphic.analyticOnNhd_compl_zero_set_open_dense hDo hDc hu hne

/-- Finite-union helper tailored to `c87:aux:W6-chart-min` (c): if `Y_sub k : Set D` are closed
and nowhere dense in open `D` for all `k : ι` (`Finite ι`), then `D \ ⋃ k, Y k` is open and dense
in `D`. -/
theorem analyticZeroSets_finite_union_compl_open_dense {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {D : Set E} (hDo : IsOpen D) (Y : ι → Set E)
    (hY_closed : ∀ k : ι, IsClosed ({x : D | x.1 ∈ Y k} : Set D))
    (hY_nd : ∀ k : ι, IsNowhereDense ({x : D | x.1 ∈ Y k} : Set D)) :
    let O : Set E := D \ ⋃ k : ι, Y k
    IsOpen O ∧ D ⊆ closure O := by
  have hU_closed : IsClosed (⋃ k : ι, ({x : D | x.1 ∈ Y k} : Set D)) :=
    isClosed_iUnion_of_finite hY_closed
  have hU_nd : IsNowhereDense (⋃ k : ι, ({x : D | x.1 ∈ Y k} : Set D)) :=
    IsNowhereDense.iUnion hY_nd
  obtain ⟨hcompOpen, hcompDense⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨hU_closed, hU_nd⟩
  have himg : Subtype.val '' (⋃ k : ι, ({x : D | x.1 ∈ Y k} : Set D))ᶜ = D \ ⋃ k : ι, Y k := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Subtype.exists, exists_and_right, exists_eq_right, Set.mem_sdiff]
    tauto
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact hDo.isOpenMap_subtype_val _ hcompOpen
  · intro z hzD
    have hcl_sub : (⟨z, hzD⟩ : D) ∈ closure (⋃ k : ι, ({x : D | x.1 ∈ Y k} : Set D))ᶜ :=
      hcompDense ⟨z, hzD⟩
    rw [← himg]
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨z, hzD⟩, hcl_sub, rfl⟩

/-- Multivariable `DifferentiableOn ℂ → AnalyticOnNhd ℂ` on finite-dimensional complex normed
spaces (including `Cn N` and `ℂ × Cn N`), for `c87:aux:W6-chart-min`. -/
theorem analyticZeroSets_differentiableOn_analyticOnNhd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} (hUo : IsOpen U) {g : E → F} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℂ g U :=
  Standard.Holomorphic.differentiableOn_analyticOnNhd_finDim hUo hg

/-- Multivariable `DifferentiableOn ℂ → AnalyticOnNhd ℝ` on finite-dimensional complex normed
spaces. -/
theorem analyticZeroSets_differentiableOn_analyticOnNhd_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} (hUo : IsOpen U) {g : E → F} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℝ g U :=
  Standard.Holomorphic.differentiableOn_analyticOnNhd_real hUo hg

/-- Complex conjugation preserves `AnalyticOnNhd ℝ`. -/
theorem analyticZeroSets_conj_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => conj (g x)) U :=
  Standard.Holomorphic.analyticOnNhd_conj_real hg

/-- Squared norm `‖g ·‖^2` of a real-analytic complex function is real-analytic. -/
theorem analyticZeroSets_norm_sq_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => ‖g x‖ ^ 2) U :=
  Standard.Holomorphic.analyticOnNhd_norm_sq_real hg

/-- Parameter-slice holomorphy of `ζ`-derivatives at `ζ₀ ∈ D` (for `c87:aux:W6-chart-min` Step 1). -/
theorem analyticZeroSets_iteratedDeriv_param {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {D : Set ℂ} (hDo : IsOpen D) {U : Set E} (hUo : IsOpen U)
    {F : ℂ × E → G} (hF : DifferentiableOn ℂ F (D ×ˢ U))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ D) (m : ℕ) :
    DifferentiableOn ℂ (fun a : E => iteratedDeriv m (fun ζ : ℂ => F (ζ, a)) ζ₀) U :=
  Standard.Holomorphic.differentiableOn_iteratedDeriv_param hDo hUo hF hζ₀ m

/-- Zero set of a non-identically-zero holomorphic function on open connected `D` is closed and
nowhere dense in `D`. -/
theorem analyticZeroSets_holomorphic_zero_set {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {g : E → F} (hg : DifferentiableOn ℂ g D) (hne : ∃ x ∈ D, g x ≠ 0) :
    let Z_sub : Set D := {x : D | g x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub :=
  Standard.Holomorphic.differentiableOn_zero_set_closed_nowhereDense hDo hDc hg hne

/-! ### 2. Part (b) projections and polynomial / `goodSetGeneric` adapters -/

/-- Part (b) of `Catlin.Cited.analyticZeroSets` on `ℂ^N` (`Cn N`). -/
theorem analyticZeroSets_compl_connected {N : ℕ} {D Z : Set (Cn N)}
    (hDo : IsOpen D) (hDc : IsConnected D) (hZD : Z ⊆ D)
    (hZcl : IsClosed ({x : D | x.1 ∈ Z} : Set D))
    (hloc : ∀ z ∈ Z, ∃ U : Set (Cn N), IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ D ∧
      ∃ g : Cn N → ℂ, DifferentiableOn ℂ g U ∧ (∃ w ∈ U, g w ≠ 0) ∧
        Z ∩ U ⊆ {w ∈ U | g w = 0}) :
    IsOpen (D \ Z) ∧ D ⊆ closure (D \ Z) ∧ IsConnected (D \ Z) :=
  analyticZeroSets.2.2 hDo hDc hZD hZcl hloc

/-- General complex normed space version of Part (b). -/
theorem analyticZeroSets_compl_connected_general {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D Z : Set E} (hDo : IsOpen D) (hDc : IsConnected D) (hZD : Z ⊆ D)
    (hZcl : IsClosed ({x : D | x.1 ∈ Z} : Set D))
    (hloc : ∀ z ∈ Z, ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ D ∧
      ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ (∃ w ∈ U, g w ≠ 0) ∧
        Z ∩ U ⊆ {w ∈ U | g w = 0}) :
    IsOpen (D \ Z) ∧ D ⊆ closure (D \ Z) ∧ IsConnected (D \ Z) :=
  Standard.Holomorphic.locally_holomorphic_zero_set_compl_open_dense_connected
    hDo hDc hZD hZcl hloc

/-- Complement of the zero set of a single non-identically-zero holomorphic function `g` on an open
connected set `D` is open, dense in `D`, and connected. -/
theorem analyticZeroSets_holomorphic_compl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hDo : IsOpen D) (hDc : IsConnected D)
    {g : E → ℂ} (hg : DifferentiableOn ℂ g D) (hgne : ∃ w ∈ D, g w ≠ 0) :
    let A : Set E := {z ∈ D | g z ≠ 0}
    IsOpen A ∧ D ⊆ closure A ∧ IsConnected A :=
  Standard.Holomorphic.holomorphic_zero_set_compl_open_dense_connected hDo hDc hg hgne

/-- Nonvanishing locus `{a ∈ D | P(a) ≠ 0}` of a nonzero complex multivariate polynomial `P` on an
open connected set `D ⊆ ℂ^N` is open, dense in `D`, and connected. -/
theorem analyticZeroSets_mvPolynomial {N : ℕ} {D : Set (Cn N)}
    (hDo : IsOpen D) (hDc : IsConnected D) {P : MvPolynomial (Fin N) ℂ} (hP : P ≠ 0) :
    let A : Set (Cn N) := {a ∈ D | MvPolynomial.eval (fun k => a k) P ≠ 0}
    IsOpen A ∧ D ⊆ closure A ∧ IsConnected A :=
  Standard.Holomorphic.mvPolynomial_zero_set_compl_open_dense_connected hDo hDc hP

/-- Global specialization on `ℂ^N` tailored directly to `Catlin.C87.W6.goodSetGeneric`
(`c87:aux:W6-good-generic`): for any nonzero `P_V : MvPolynomial (Fin N) ℂ`,
`A_V := {a : Cn N | MvPolynomial.eval (fun k => a k) P_V ≠ 0}` is open, dense in `ℂ^N`, and
connected. -/
theorem analyticZeroSets_mvPolynomial_univ {N : ℕ}
    {P_V : MvPolynomial (Fin N) ℂ} (hP : P_V ≠ 0) :
    let A_V : Set (Cn N) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
    IsOpen A_V ∧ Dense A_V ∧ IsConnected A_V :=
  Standard.Holomorphic.mvPolynomial_compl_univ_open_dense_connected hP

end Catlin.Cited
