import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Algebra.Hermitian

/-!
# Hermitian forms: rank, kernel and positivity (`found:hermitian`)

Canonical merged statement of the foundational properties of Hermitian forms and matrices
(`Catlin.Cited.hermitian`, merging W1 parts (a)–(e) and W7b parts (f)–(h)), together with
projection corollaries `hermitian_a` through `hermitian_h` for direct downstream use.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-- [found:hermitian] Hermitian forms: rank, kernel and positivity (canonical merged statement).
Let `h` be a Hermitian form (`W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ`, `∀ x y, h y x = conj (h x y)`) on a
finite-dimensional complex vector space `W`, with `ker h = LinearMap.ker h` and
`rank h = Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)`.
(a) If `ξ₁, …, ξₘ ∈ W` and the Gram matrix `(h (ξ i) (ξ j))` is invertible, then `rank h ≥ m` and
`W = span {ξᵢ} ⊕ {η : ∀ i, h η (ξ i) = 0}`.
(b) If `h` is positive semidefinite (`∀ x, 0 ≤ (h x x).re`) and `h ξ ξ = 0`, then `ξ ∈ ker h`.
(c) If `W = W₁ ⊕ W₂` and the matrix of `h` in an adapted basis is `fromBlocks H 0 0 0`, then
`rank h = H.rank`.
(d) There is a basis of `W` in which the matrix of `h` is `fromBlocks H 0 0 0` with `H` invertible
of size `rank h`, and the last `dim ker h` basis vectors span `ker h`.
(e) Congruent Hermitian forms (`h' ξ η = h (A ξ) (A η)`, `A` invertible) have equal rank.
(f) If `A ∈ Mₘ(ℂ)` is Hermitian positive semidefinite, then `‖Ax‖² ≤ ‖A‖ (x* A x).re` for `x ∈ ℂᵐ`.
(g) If `A ∈ Mₘ(ℂ)` is Hermitian and `x* A x = 0` for all `x ∈ ℂᵐ`, then `A = 0` (polarization).
(h) A Hermitian form `∑_{s,t} q_{st} w_s conj(w_t)` vanishing on the unit sphere `‖θ‖ = 1` in `ℂᵐ`
is identically zero (`q = 0` and `∑_{s,t} q_{st} w_s conj(w_t) = 0` for all `w ∈ ℂᵐ`).
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), §4.1, §7.2 and Thm. 7.7.7. -/
theorem hermitian :
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ), (∀ x y : W, h y x = conj (h x y)) →
        ∀ {m : ℕ} (ξ : Fin m → W),
          IsUnit (Matrix.of fun i j : Fin m => h (ξ i) (ξ j)) →
          m ≤ Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) ∧
            IsCompl (Submodule.span ℂ (Set.range ξ)) (⨅ i : Fin m, LinearMap.ker (h.flip (ξ i)))) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ), (∀ x y : W, h y x = conj (h x y)) →
        (∀ x : W, 0 ≤ (h x x).re) →
        ∀ {ξ : W}, h ξ ξ = 0 → ξ ∈ LinearMap.ker h) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ), (∀ x y : W, h y x = conj (h x y)) →
        ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
          (b : Module.Basis (ι₁ ⊕ ι₂) ℂ W) (H : Matrix ι₁ ι₁ ℂ),
          Matrix.of (fun i j : ι₁ ⊕ ι₂ => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0 →
          Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) = H.rank) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ), (∀ x y : W, h y x = conj (h x y)) →
        ∃ (b : Module.Basis
            (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)) ⊕
              Fin (Module.finrank ℂ (LinearMap.ker h))) ℂ W)
          (H : Matrix (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)))
            (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h))) ℂ),
          IsUnit H ∧
            Matrix.of (fun i j => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0 ∧
            Submodule.span ℂ (Set.range (b ∘ Sum.inr)) = LinearMap.ker h) ∧
    (∀ {W W' : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
        (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (h' : W' →ₗ[ℂ] W' →ₗ⋆[ℂ] ℂ),
        (∀ x y : W, h y x = conj (h x y)) →
        ∀ (A : W' ≃ₗ[ℂ] W), (∀ ξ η : W', h' ξ η = h (A ξ) (A η)) →
          Module.finrank ℂ W' - Module.finrank ℂ (LinearMap.ker h') =
            Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)) ∧
    (∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}, A.PosSemidef →
        ∀ x : Cn m,
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * (dotProduct (star x.ofLp) (A.mulVec x.ofLp)).re) ∧
    (∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}, A.IsHermitian →
        (∀ x : Cn m, dotProduct (star x.ofLp) (A.mulVec x.ofLp) = 0) → A = 0) ∧
    (∀ {m : ℕ} {q : Matrix (Fin m) (Fin m) ℂ}, q.IsHermitian →
        (∀ θ : Cn m, ‖θ‖ = 1 → ∑ s : Fin m, ∑ t : Fin m, q s t * θ s * conj (θ t) = 0) →
        q = 0 ∧ ∀ w : Cn m, ∑ s : Fin m, ∑ t : Fin m, q s t * w s * conj (w t) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ _ h _ m ξ hG
    simpa [Fintype.card_fin] using Standard.Algebra.gram_isUnit_rank_and_isCompl h ξ hG
  · intro W _ _ _ h hh hpos ξ hξ
    exact Standard.Algebra.mem_ker_of_psd_diag_eq_zero h hh hpos hξ
  · intro W _ _ _ h _ ι₁ ι₂ _ _ b H hb
    exact Standard.Algebra.rank_of_fromBlocks_zero h b H hb
  · intro W _ _ _ h hh
    exact Standard.Algebra.exists_block_basis h hh
  · intro W W' _ _ _ _ _ _ h h' _ A hcongr
    exact Standard.Algebra.rank_eq_of_congruent h h' A hcongr
  · intro m A hA x
    exact Standard.Algebra.norm_sq_toEuclideanCLM_le hA x
  · intro m A _ hzero
    exact Standard.Algebra.eq_zero_of_dotProduct_mulVec_zero fun x => hzero (Cn.mk x)
  · intro m q _ hS
    exact Standard.Algebra.eq_zero_of_sphere_zero hS

/-! ### Projection lemmas and ergonomic corollaries -/

/-- Part (a) of `Catlin.Cited.hermitian`: invertible Gram matrix implies `m ≤ rank h` and
`W = span {ξᵢ} ⊕ {η : ∀ i, h η (ξ i) = 0}`. -/
theorem hermitian_a {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {m : ℕ} (ξ : Fin m → W)
    (hG : IsUnit (Matrix.of fun i j : Fin m => h (ξ i) (ξ j))) :
    m ≤ Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) ∧
      IsCompl (Submodule.span ℂ (Set.range ξ)) (⨅ i : Fin m, LinearMap.ker (h.flip (ξ i))) := by
  simpa [Fintype.card_fin] using Standard.Algebra.gram_isUnit_rank_and_isCompl h ξ hG

/-- Part (b) of `Catlin.Cited.hermitian`: if `h` is Hermitian positive semidefinite and `h ξ ξ = 0`,
then `ξ ∈ LinearMap.ker h`. -/
theorem hermitian_b {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (hh : ∀ x y : W, h y x = conj (h x y))
    (hpos : ∀ x : W, 0 ≤ (h x x).re) {ξ : W} (hξ : h ξ ξ = 0) :
    ξ ∈ LinearMap.ker h :=
  Standard.Algebra.mem_ker_of_psd_diag_eq_zero h hh hpos hξ

/-- Part (c) of `Catlin.Cited.hermitian`: if the matrix of `h` in a basis indexed by `ι₁ ⊕ ι₂` is
`fromBlocks H 0 0 0`, then `rank h = H.rank`. -/
theorem hermitian_c {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : Module.Basis (ι₁ ⊕ ι₂) ℂ W) (H : Matrix ι₁ ι₁ ℂ)
    (hb : Matrix.of (fun i j : ι₁ ⊕ ι₂ => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0) :
    Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) = H.rank :=
  Standard.Algebra.rank_of_fromBlocks_zero h b H hb

/-- Explicit `IsCompl W₁ W₂` variant of part (c) of `Catlin.Cited.hermitian`. -/
theorem hermitian_c_isCompl {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {W₁ W₂ : Submodule ℂ W} (hW : IsCompl W₁ W₂)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℂ W₁) (b₂ : Module.Basis ι₂ ℂ W₂) (H : Matrix ι₁ ι₁ ℂ)
    (h₁₁ : ∀ i j : ι₁, h (b₁ i) (b₁ j) = H i j)
    (h₁₂ : ∀ (i : ι₁) (j : ι₂), h (b₁ i) (b₂ j) = 0)
    (h₂₁ : ∀ (i : ι₂) (j : ι₁), h (b₂ i) (b₁ j) = 0)
    (h₂₂ : ∀ i j : ι₂, h (b₂ i) (b₂ j) = 0) :
    Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) = H.rank := by
  let b : Module.Basis (ι₁ ⊕ ι₂) ℂ W :=
    (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl W₁ W₂ hW)
  refine hermitian_c h b H ?_
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simpa [b] using h₁₁ i j
    | inr j => simpa [b] using h₁₂ i j
  | inr i =>
    cases y with
    | inl j => simpa [b] using h₂₁ i j
    | inr j => simpa [b] using h₂₂ i j

/-- Part (d) of `Catlin.Cited.hermitian`: existence of a basis indexed by
`Fin (rank h) ⊕ Fin (dim ker h)` in which the matrix of `h` is `fromBlocks H 0 0 0` with `H`
invertible and the last `dim ker h` vectors spanning `ker h`. -/
theorem hermitian_d {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (hh : ∀ x y : W, h y x = conj (h x y)) :
    ∃ (b : Module.Basis
        (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)) ⊕
          Fin (Module.finrank ℂ (LinearMap.ker h))) ℂ W)
      (H : Matrix (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)))
        (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h))) ℂ),
      IsUnit H ∧
        Matrix.of (fun i j => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0 ∧
        Submodule.span ℂ (Set.range (b ∘ Sum.inr)) = LinearMap.ker h :=
  Standard.Algebra.exists_block_basis h hh

/-- Part (e) of `Catlin.Cited.hermitian`: congruent forms have equal rank. -/
theorem hermitian_e {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (h' : W' →ₗ[ℂ] W' →ₗ⋆[ℂ] ℂ)
    (A : W' ≃ₗ[ℂ] W) (hcongr : ∀ ξ η : W', h' ξ η = h (A ξ) (A η)) :
    Module.finrank ℂ W' - Module.finrank ℂ (LinearMap.ker h') =
      Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) :=
  Standard.Algebra.rank_eq_of_congruent h h' A hcongr

/-- Part (f) of `Catlin.Cited.hermitian`: `‖Ax‖² ≤ ‖A‖ (x* A x).re` for Hermitian PSD `A ∈ Mₘ(ℂ)`. -/
theorem hermitian_f {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (x : Cn m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * (dotProduct (star x.ofLp) (A.mulVec x.ofLp)).re :=
  Standard.Algebra.norm_sq_toEuclideanCLM_le hA x

/-- Arbitrary finite index set version of part (f) of `Catlin.Cited.hermitian`. -/
theorem hermitian_f_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * (dotProduct (star x.ofLp) (A.mulVec x.ofLp)).re :=
  Standard.Algebra.norm_sq_toEuclideanCLM_le hA x

/-- Part (g) of `Catlin.Cited.hermitian`: polarization (`x* A x = 0` for all `x ∈ ℂᵐ` implies
`A = 0`). -/
theorem hermitian_g {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (_hA : A.IsHermitian)
    (hzero : ∀ x : Cn m, dotProduct (star x.ofLp) (A.mulVec x.ofLp) = 0) :
    A = 0 :=
  Standard.Algebra.eq_zero_of_dotProduct_mulVec_zero fun x => hzero (Cn.mk x)

/-- Arbitrary finite index set version of part (g) of `Catlin.Cited.hermitian`. -/
theorem hermitian_g_fintype {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hzero : ∀ x : ι → ℂ, dotProduct (star x) (A.mulVec x) = 0) :
    A = 0 :=
  Standard.Algebra.eq_zero_of_dotProduct_mulVec_zero hzero

/-- Part (h) of `Catlin.Cited.hermitian`: vanishing on the Euclidean unit sphere implies `q = 0`
and identical vanishing of `∑_{s,t} q_{st} w_s conj(w_t)`. -/
theorem hermitian_h {m : ℕ} {q : Matrix (Fin m) (Fin m) ℂ} (_hq : q.IsHermitian)
    (hS : ∀ θ : Cn m, ‖θ‖ = 1 → ∑ s : Fin m, ∑ t : Fin m, q s t * θ s * conj (θ t) = 0) :
    q = 0 ∧ ∀ w : Cn m, ∑ s : Fin m, ∑ t : Fin m, q s t * w s * conj (w t) = 0 :=
  Standard.Algebra.eq_zero_of_sphere_zero hS

/-- Arbitrary finite index set version of part (h) of `Catlin.Cited.hermitian`. -/
theorem hermitian_h_fintype {ι : Type*} [Fintype ι] {q : Matrix ι ι ℂ}
    (hS : ∀ θ : EuclideanSpace ℂ ι, ‖θ‖ = 1 →
      ∑ s : ι, ∑ t : ι, q s t * θ s * conj (θ t) = 0) :
    q = 0 ∧ ∀ w : EuclideanSpace ℂ ι, ∑ s : ι, ∑ t : ι, q s t * w s * conj (w t) = 0 :=
  Standard.Algebra.eq_zero_of_sphere_zero hS

end Catlin.Cited
