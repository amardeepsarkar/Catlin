import Catlin.Standard.Algebra.HermitianExterior

/-!
# Induced Hermitian structure on `Λ^{p,q}` (`found:hermitian-exterior`)

Foundational result `found:hermitian-exterior` (Chapter W5): for an `n`-dimensional complex vector
space (`ℂⁿ`, and abstractly any `E` with `Module.Basis (Fin n) ℂ E`) equipped with a positive
definite Hermitian inner product `g` (`G.PosDef`, `ℂ`-linear in slot 1 and conjugate-linear in
slot 2) and dual space `E^*` with the dual inner product (`(G⁻¹)ᵀ`), there is a unique Hermitian
inner product `exteriorInner G` on `Λ^{p,q} := Λ^p E^* ⊗ Λ^q Ē^*` (`FormFiber n p q`) such that
for some — equivalently, every — `g`-orthonormal basis `L_1, …, L_n` with dual basis
`ω_1, …, ω_n`, the wedge elements `ω_I ∧ ω̄_J` (`I : MultiIdx n p`, `J : MultiIdx n q`) form an
orthonormal basis; and if `g` depends smoothly (`C^k`, in particular `C^∞`) on a parameter, so do
the induced inner products and squared norms.

Proved in full (strictly standard Lean axioms, zero custom axioms) from
`Catlin.Standard.Algebra.HermitianExterior`,
with definitional (`rfl`) equality to `Catlin.C87.fiberMetricInner`, `fiberMetricNormSq`,
`fiberMetricNorm`, `frameMatrix`, `IsOrthonormalAt`, `exteriorMap`, `frameCoeff`, `ofFrameCoeff`,
and `orthoInner`, as well as `Catlin.C83.W9.covectorPair`, `covectorInnerAt`, `coframeMatrix`,
`dualCoframeAt`, `dualFrameAt`, and `IsOrthonormalCoframeAt`.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped ContDiff ComplexConjugate ComplexOrder BigOperators

namespace Catlin.Cited

export Catlin.Standard.Algebra
  (covectorPair covectorInner covectorNormSq covectorNorm
   frameMatrix coframeMatrix dualCoframeAt dualFrameAt
   IsOrthonormalAt IsOrthonormalCoframeAt IsDualCoframeAt
   exteriorMap frameCoeff ofFrameCoeff wedgeBasisElem wedgeBasis
   orthoInner exteriorInner exteriorNormSq exteriorNorm exteriorSesqForm
   IsSesquilinearForm IsHermitianInnerForm IsOrthonormalWedge
   permMatrix gramMatrixOfBasis)

/-- [found:hermitian-exterior] Induced Hermitian structure on `Λ^{p,q}`:
Let `E = ℂⁿ` (`Cn n`) carry a positive definite Hermitian inner product `g(X, Y) = hermInner G X Y`
(`G.PosDef`, linear in `X`, conjugate-linear in `Y`), and `E^* ≅ ℂⁿ` carry the dual Hermitian inner
product `g^*(α, β) = covectorInner G α β = hermInner (G⁻¹)ᵀ α β` under `covectorPair`.
(1) `(G⁻¹)ᵀ` is positive definite, `E` admits a `g`-orthonormal basis `L` with dual basis
`ω = dualCoframeAt L`, `exteriorInner G` is a Hermitian inner product on
`Λ^{p,q} = FormFiber n p q`, and for every `g`-orthonormal basis `L` with dual basis `ω`
(`IsDualCoframeAt L ω`), `ω` is `g^*`-orthonormal and `{ω_I ∧ ω̄_J}` (`wedgeBasisElem ω I J`)
forms an `exteriorInner G`-orthonormal `ℂ`-basis of `FormFiber n p q` with Parseval identity
`exteriorInner G f h = orthoInner (frameCoeff L f) (frameCoeff L h)` and expansion
`f = ∑_{I,J} ⟨f, ω_I ∧ ω̄_J⟩_g • (ω_I ∧ ω̄_J)`. Moreover, for any sesquilinear form `ip` on
`FormFiber n p q`, `{ω_I ∧ ω̄_J}` is `ip`-orthonormal for *some* `g`-orthonormal basis iff it is
`ip`-orthonormal for *every* `g`-orthonormal basis, iff `ip = exteriorInner G` (uniqueness).
(2) If `G` depends `C^k`-smoothly (`k : WithTop ℕ∞`, including `k = ∞`) on a parameter in any real
normed space `P` over `U ⊆ P` with `(G x).PosDef` on `U`, then `x ↦ exteriorInner (G x) f h` is
`C^k` on `U` for all `f, h`, and `x ↦ exteriorInner (G x) (u x) (v x)` and
`x ↦ exteriorNormSq (G x) (u x)` are `C^k` on `U` for any `C^k` form families `u, v`.
Reference: R. O. Wells, *Differential Analysis on Complex Manifolds*, Ch. V §1;
Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 0 §6. -/
theorem hermitianExterior (n p q : ℕ) :
    (∀ {G : Matrix (Fin n) (Fin n) ℂ}, G.PosDef →
      (G⁻¹).transpose.PosDef ∧
      (∃ L : Fin n → Cn n, IsOrthonormalAt G L ∧
        IsDualCoframeAt L (dualCoframeAt L) ∧
        IsOrthonormalCoframeAt G (dualCoframeAt L)) ∧
      IsHermitianInnerForm (exteriorInner (p := p) (q := q) G) ∧
      (∀ (L om : Fin n → Cn n), IsOrthonormalAt G L → IsDualCoframeAt L om →
        IsOrthonormalCoframeAt G om ∧
        (∃ b : Module.Basis (FormIdx n p q) ℂ (FormFiber n p q),
          ∀ IJ : FormIdx n p q, b IJ = wedgeBasisElem om IJ.1 IJ.2) ∧
        IsOrthonormalWedge (exteriorInner (p := p) (q := q) G) om ∧
        (∀ f h : FormFiber n p q,
          exteriorInner G f h = orthoInner (frameCoeff L f) (frameCoeff L h) ∧
          f = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            exteriorInner G f (wedgeBasisElem om I J) • wedgeBasisElem om I J)) ∧
      (∀ ip : FormFiber n p q → FormFiber n p q → ℂ, IsSesquilinearForm ip →
        ((∃ L om : Fin n → Cn n,
            IsOrthonormalAt G L ∧ IsDualCoframeAt L om ∧ IsOrthonormalWedge ip om) ↔
          (∀ L om : Fin n → Cn n,
            IsOrthonormalAt G L → IsDualCoframeAt L om → IsOrthonormalWedge ip om)) ∧
        ((∃ L om : Fin n → Cn n,
            IsOrthonormalAt G L ∧ IsDualCoframeAt L om ∧ IsOrthonormalWedge ip om) ↔
          ∀ f h : FormFiber n p q, ip f h = exteriorInner G f h))) ∧
    (∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
       {k : WithTop ℕ∞} {U : Set P} {G : P → Matrix (Fin n) (Fin n) ℂ},
       (∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U) →
       (∀ x ∈ U, (G x).PosDef) →
       (∀ f h : FormFiber n p q,
         ContDiffOn ℝ k (fun x => exteriorInner (G x) f h) U) ∧
       (∀ {u v : P → FormFiber n p q},
         ContDiffOn ℝ k u U → ContDiffOn ℝ k v U →
         ContDiffOn ℝ k (fun x => exteriorInner (G x) (u x) (v x)) U ∧
         ContDiffOn ℝ k (fun x => exteriorNormSq (G x) (u x)) U)) := by
  refine ⟨?_, ?_⟩
  · intro G hG
    refine ⟨posDef_inv_transpose hG, ?_, isHermitianInnerForm_exteriorInner hG, ?_, ?_⟩
    · obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
      exact ⟨L, hL, hL.isDualCoframeAt_dualCoframeAt, hL.isOrthonormalCoframeAt_dualCoframeAt⟩
    · intro L om hL hdual
      refine ⟨hL.isOrthonormalCoframeAt_of_dual hdual,
        ⟨wedgeBasis hdual.det_coframeMatrix_ne_zero, fun IJ => wedgeBasis_apply _ IJ⟩,
        isOrthonormalWedge_exteriorInner hL hdual,
        fun f h => ⟨exteriorInner_eq_orthoInner_frameCoeff hL f h,
          eq_sum_exteriorInner_wedgeBasisElem hL hdual f⟩⟩
    · intro ip hip
      exact orthonormalWedge_some_iff_every_and_unique hG hip
  · intro P _ _ k U G hG_smooth hG_pos
    exact ⟨fun f h => contDiffOn_exteriorInner_const hG_smooth hG_pos f h,
      fun hu hv => ⟨contDiffOn_exteriorInner hG_smooth hG_pos hu hv,
        contDiffOn_exteriorNormSq hG_smooth hG_pos hu⟩⟩

/-! ### Companion projections and downstream-caller wrappers -/

/-- Direct Hermitian inner-product projection for `exteriorInner G` (`G.PosDef`). -/
theorem hermitianExterior_isHermitianInner {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) :
    IsHermitianInnerForm (exteriorInner (p := p) (q := q) G) :=
  isHermitianInnerForm_exteriorInner hG

/-- Parseval identity in any `G`-orthonormal frame `L` (`pde:def:frame-coefficients`). -/
theorem hermitianExterior_parseval {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f h : FormFiber n p q) :
    exteriorInner G f h = orthoInner (frameCoeff L f) (frameCoeff L h) :=
  exteriorInner_eq_orthoInner_frameCoeff hL f h

/-- Metric norm equals Euclidean norm of frame coefficients in any `G`-orthonormal frame `L`
(`pde:lem:car` (3)). -/
theorem hermitianExterior_norm_eq_frameCoeff {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f : FormFiber n p q) :
    exteriorNorm G f = ‖frameCoeff L f‖ ∧ exteriorNormSq G f = ‖frameCoeff L f‖ ^ 2 :=
  ⟨exteriorNorm_eq_norm_frameCoeff hL f, exteriorNormSq_eq_norm_sq_frameCoeff hL f⟩

/-- Orthonormality of `{ω_I ∧ ω̄_J}` and inner-product coefficient identity
`⟨f, ω_I ∧ ω̄_J⟩_g = (frameCoeff L f)_{I,J}` (`pde:def:frame-coefficients`). -/
theorem hermitianExterior_wedge_orthonormal {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om) :
    IsOrthonormalWedge (exteriorInner (p := p) (q := q) G) om ∧
      ∀ (f : FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q),
        exteriorInner G f (wedgeBasisElem om I J) = FormFiber.coeff (frameCoeff L f) I J :=
  ⟨isOrthonormalWedge_exteriorInner hL hdual, exteriorInner_wedgeBasisElem_right hL hdual⟩

/-- Uniqueness from a single `G`-orthonormal frame (`c83:aux:W9-def-equiv` Step 5). -/
theorem hermitianExterior_unique {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {ip : FormFiber n p q → FormFiber n p q → ℂ} (hip : IsSesquilinearForm ip)
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om)
    (horth : IsOrthonormalWedge ip om) (f h : FormFiber n p q) :
    ip f h = exteriorInner G f h :=
  eq_exteriorInner_of_orthonormal_wedge hip hL hdual horth f h

/-- Equality of any two sesquilinear forms agreeing on the wedge basis `{ω_I ∧ ω̄_J}`
(`c83:aux:W9-def-equiv` Step 5). -/
theorem hermitianExterior_eq_of_eq_on_wedgeBasis {n p q : ℕ}
    {ip₁ ip₂ : FormFiber n p q → FormFiber n p q → ℂ}
    (hip₁ : IsSesquilinearForm ip₁) (hip₂ : IsSesquilinearForm ip₂)
    {L om : Fin n → Cn n} (hdual : IsDualCoframeAt L om)
    (heq : ∀ (I I' : MultiIdx n p) (J J' : MultiIdx n q),
      ip₁ (wedgeBasisElem om I J) (wedgeBasisElem om I' J') =
        ip₂ (wedgeBasisElem om I J) (wedgeBasisElem om I' J'))
    (f h : FormFiber n p q) :
    ip₁ f h = ip₂ f h :=
  sesquilinear_eq_of_eq_on_wedgeBasis hip₁ hip₂ hdual heq f h

/-- Coframe determinant-norm identity `det G = ‖det(coframeMatrix om)‖²`
(`c83:aux:W9-def-equiv` Step 5). -/
theorem hermitianExterior_det_coframe {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) {om : Fin n → Cn n} (hom : IsOrthonormalCoframeAt G om) :
    G.det = ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) ∧
      G.det.re = ‖(coframeMatrix om).det‖ ^ 2 :=
  det_eq_norm_sq_det_coframeMatrix hG hom

/-- General invertible congruence invariance of `exteriorInner` (`c83:aux:W9-pullback`,
`c87:aux:W8-permute`). -/
theorem hermitianExterior_congruence {n p q : ℕ} {G M : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) (hM : IsUnit M.det) (f h : FormFiber n p q) :
    exteriorInner (M.transpose * G * M.map conj)
      (exteriorMap M (M.map conj) f) (exteriorMap M (M.map conj) h) =
      exteriorInner G f h :=
  exteriorInner_congruence hG hM f h

/-- Unitary invariance of `orthoInner` and Euclidean `FormFiber` norm (`c83:aux:W9-pullback`,
`found:exterior-algebra-contraction` (a)). -/
theorem hermitianExterior_unitary {n p q : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c d : FormFiber n p q) :
    orthoInner (exteriorMap U (U.map conj) c) (exteriorMap U (U.map conj) d) = orthoInner c d ∧
      ‖exteriorMap U (U.map conj) c‖ = ‖c‖ :=
  ⟨orthoInner_exteriorMap_unitary hU c d, norm_exteriorMap_unitary hU c⟩

/-- Fibrewise isometry of coordinate-permutation pullback `FormFiber.pullbackPerm σ`
(`c87:aux:W8-permute` Step 8). -/
theorem hermitianExterior_pullbackPerm {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) (σ : Equiv.Perm (Fin n)) (f h : FormFiber n p q) :
    exteriorInner ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) (FormFiber.pullbackPerm σ h) =
      exteriorInner G f h ∧
    exteriorNormSq ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) = exteriorNormSq G f ∧
    exteriorNorm ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) = exteriorNorm G f :=
  ⟨exteriorInner_pullbackPerm hG σ f h,
   exteriorNormSq_pullbackPerm hG σ f,
   exteriorNorm_pullbackPerm hG σ f⟩

/-- Frame-coefficient invariance under coordinate-permutation pullback
(`c87:aux:W8-permute` Step 13). -/
theorem hermitianExterior_frameCoeff_pullbackPerm {n p q : ℕ} {L L' : Fin n → Cn n}
    (σ : Equiv.Perm (Fin n))
    (hL : ∀ j : Fin n, L j = Cn.mk ((permMatrix σ).mulVec (L' j).ofLp))
    (f : FormFiber n p q) :
    frameCoeff L' (FormFiber.pullbackPerm σ f) = frameCoeff L f :=
  frameCoeff_pullbackPerm σ hL f

/-- Universe-polymorphic `C^k` smooth parametric dependence of `exteriorInner` and
`exteriorNormSq`. -/
theorem hermitianExterior_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n p q : ℕ} {k : WithTop ℕ∞} {U : Set P} {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    {u v : P → FormFiber n p q} (hu : ContDiffOn ℝ k u U) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun x => exteriorInner (G x) (u x) (v x)) U ∧
      ContDiffOn ℝ k (fun x => exteriorNormSq (G x) (u x)) U :=
  ⟨contDiffOn_exteriorInner hG_smooth hG_pos hu hv,
   contDiffOn_exteriorNormSq hG_smooth hG_pos hu⟩

/-- Abstract `n`-dimensional complex vector space companion: for any `ℂ`-module `E` with basis
`b : Module.Basis (Fin n) ℂ E` and positive definite Hermitian form `g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ`,
the Gram matrix `G = gramMatrixOfBasis b g` is positive definite, represents `g` via `hermInner G`,
and induces a Hermitian inner product `exteriorInner G` on `FormFiber n p q` making `{ω_I ∧ ω̄_J}`
orthonormal for every `g`-orthonormal basis of `E`. -/
theorem hermitianExterior_abstract {n p q : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis (Fin n) ℂ E) (g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (hsymm : ∀ x y : E, g y x = conj (g x y))
    (hpos : ∀ x : E, x ≠ 0 → 0 < (g x x).re) :
    let G := gramMatrixOfBasis b g
    G.PosDef ∧
    (∀ x y : E, g x y = hermInner G (Cn.mk (b.equivFun x)) (Cn.mk (b.equivFun y))) ∧
    IsHermitianInnerForm (exteriorInner (p := p) (q := q) G) ∧
    (∀ b' : Module.Basis (Fin n) ℂ E,
      (∀ i j : Fin n, g (b' i) (b' j) = if i = j then 1 else 0) →
      let L : Fin n → Cn n := fun i => Cn.mk (b.equivFun (b' i))
      IsOrthonormalAt G L ∧
      IsOrthonormalWedge (exteriorInner (p := p) (q := q) G) (dualCoframeAt L)) := by
  intro G
  have hG : G.PosDef := posDef_gramMatrixOfBasis b g hsymm hpos
  refine ⟨hG, gramMatrixOfBasis_inner_eq b g, isHermitianInnerForm_exteriorInner hG, ?_⟩
  intro b' horth
  let L : Fin n → Cn n := fun i => Cn.mk (b.equivFun (b' i))
  have hL : IsOrthonormalAt G L := by
    intro i j
    rw [← gramMatrixOfBasis_inner_eq b g (b' i) (b' j), horth i j]
  exact ⟨hL, isOrthonormalWedge_exteriorInner hL hL.isDualCoframeAt_dualCoframeAt⟩

end Catlin.Cited
