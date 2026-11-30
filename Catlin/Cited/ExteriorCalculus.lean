import Catlin.Standard.Holomorphic.ExteriorCalculus
import Catlin.C87.W5a.Dbar
import Catlin.C87.W5a.FrameCoeff
import Catlin.C87.W5b.FrameOps

/-!
# Catlin.Cited.ExteriorCalculus

Foundational result `found:exterior-calculus` (Chapter W5 Foundations,
`blueprint/src/chapters/W5_foundations.tex:75`, Griffiths–Harris Ch. 0 §2, Huybrechts §1.3):
exterior calculus for `∂̄` on open subsets `U ⊆ ℂⁿ`:

* **(a)** For `f ∈ C¹(U)` and any `C^∞` `(1,0)`-frame `L₁, …, Lₙ` on `U` with dual `(1,0)`-coframe
  `ω₁, …, ωₙ`, `∂̄ f = ∑_{j=1}^n (L̄_j f) ω̄_j` (and likewise for `Catlin.C87.dbar` on `U` and on
  `U ∩ Ω̄`).
* **(b)** Leibniz rule `∂̄(f β) = ∂̄ f ∧ β + f ∂̄ β` for `f ∈ C¹(U)` and `C¹` (in particular
  `C^∞`) `(p,q)`-forms `β` on `U` (and for `Catlin.C87.dbar` on `U` and on `U ∩ Ω̄`).
* **(c)** Every real-linear alternating `k`-form splits uniquely into `(p,q)`-components
  (`p + q = k`), and `∂̄` of Definition `c87:def:W5-dbar` (`Catlin.C87.dbar`) is the `(p, q + 1)`-
  component of the exterior derivative `extDeriv`.

Proved completely (`0 sorry`, `0` custom axioms) from Mathlib via
`Catlin.Standard.Holomorphic.ExteriorCalculus`, together with direct clause projections and the
boundary-chart frame decomposition adapter `dbar_boundaryChart_decomp` tailored to
`pde:lem:dbar-frame` (`Catlin.C87.dbarFrame`).
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra Catlin.Standard.Holomorphic
open scoped ContDiff ComplexConjugate BigOperators

namespace Catlin.Cited

section CoreIdentities

variable {n p q : ℕ}

/-- Definitional agreement between `Catlin.Standard.Holomorphic.dbarCoord` and
`Catlin.C87.dbarCoord`. -/
theorem dbarCoord_eq_c87 (u : PQForm n p q) :
    dbarCoord u = C87.dbarCoord u := rfl

private noncomputable def smulRightCLM (φ : FormFiber n p q →L[ℂ] ℂ) :
    FormFiber n p (q + 1) →L[ℝ] (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => φ.smulRight v
      map_add' := fun v₁ v₂ => by
        ext c IJ
        simp [ContinuousLinearMap.smulRight_apply, smul_add]
      map_smul' := fun (r : ℝ) v => by
        ext c IJ
        simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
          PiLp.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
        ring }

@[simp] private theorem smulRightCLM_apply (φ : FormFiber n p q →L[ℂ] ℂ)
    (v : FormFiber n p (q + 1)) (c : FormFiber n p q) :
    smulRightCLM φ v c = φ c • v := rfl

private theorem createBarCoeff_eq_wedgeZeroOne (j : Fin n) (c : FormFiber n p q) :
    C87.createBarCoeff j c =
      wedgeZeroOne (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ)) c :=
  (wedgeZeroOne_basis_eq j c).symm

end CoreIdentities

section MainTheorem

/-- [found:exterior-calculus] Exterior calculus for `∂̄` on open subsets `U ⊆ ℂⁿ`:
* **(a)** For `f ∈ C¹(U)` and any `C^∞` `(1,0)`-frame `L₁, …, Lₙ` on `U` (`det(frameMatrix L) ≠ 0`
  on `U`), the dual `(1,0)`-coframe `ω_a(z) = dualCoframeAt (L · z) a` is `C^∞` on `U` and
  pointwise dual to `L`, and for *every* dual coframe `ω` at `z ∈ U`,
  `∂̄ f(z) = ∑ j, (L̄_j f)(z) ω̄_j(z)` (both for `dbarCoord` and for `C87.dbar S`).
* **(b)** For `p, q : ℕ`, `f ∈ C¹(U)`, and any `C¹` (in particular `C^∞`) `(p,q)`-form `β` on `U`,
  `∂̄(f β)(z) = ∂̄ f(z) ∧ β(z) + f(z) ∂̄ β(z)` at all `z ∈ U` (both for `dbarCoord` and for
  `C87.dbar S`).
* **(c)** Every alternating real-linear `k`-form decomposes uniquely into `(p,q)`-components
  (`sum_bidegreeInject_bidegreeProj`, `bidegreeProj_bidegreeInject`), and for any setting
  `S : C87.Setting n` (`c87:def:W5-dbar`):
  1. when `u ∈ C¹(U, Λ^{p,q})` and `z ∈ U`, `C87.dbar S u z` is the `(p, q + 1)`-component
     `altToFormFiber p (q + 1) (extDeriv (formFiberToAlt p q ∘ u) z)` (with `dHolCoord u z` as
     the `(p + 1, q)`-component and all other `(p', q')`-components equal to `0`);
  2. when `u ∈ C¹(U ∩ Ω̄, Λ^{p,q})` (`C87.FormCkUpToBoundary 1 S.Ω U u`), at every `z ∈ U ∩ Ω̄`
     and for every local `C¹` extension `g` of `u` near `z`, `C87.dbar S u z` is the
     `(p, q + 1)`-component `altToFormFiber p (q + 1) (extDeriv (formFiberToAlt p q ∘ g) z)`. -/
theorem exteriorCalculus {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) :
    (∀ {L : Fin n → VField n},
      (∀ a : Fin n, ContDiffOn ℝ ∞ (L a) U) →
      (∀ z ∈ U, (frameMatrix fun a => L a z).det ≠ 0) →
      (∀ a : Fin n, ContDiffOn ℝ ∞ (fun z => dualCoframeAt (fun b => L b z) a) U) ∧
      (∀ z ∈ U, IsDualCoframeAt (fun a => L a z) (fun a => dualCoframeAt (fun b => L b z) a)) ∧
      (∀ (f : Cn n → ℂ), ContDiffOn ℝ 1 f U →
        ∀ {om : Fin n → Cn n → Cn n}, ∀ z ∈ U,
          IsDualCoframeAt (fun a => L a z) (fun a => om a z) →
          dbarCoord (scalarForm f) z =
            ∑ j : Fin n, ((L j).applyBar f z) •
              wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j)) ∧
      (∀ (S : C87.Setting n) (f : Cn n → ℂ), ContDiffOn ℝ 1 f U →
        ∀ {om : Fin n → Cn n → Cn n}, ∀ z ∈ U,
          IsDualCoframeAt (fun a => L a z) (fun a => om a z) →
          C87.dbar S (scalarForm f) z =
            ∑ j : Fin n, ((L j).applyBar f z) •
              wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j))) ∧
    (∀ {p q : ℕ} {f : Cn n → ℂ} {β : PQForm n p q},
      ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 β U →
      ∀ z ∈ U,
        dbarCoord (fun w => f w • β w) z =
          wedgeZeroOne (dbarCoord (scalarForm f) z) (β z) + f z • dbarCoord β z ∧
        ∀ S : C87.Setting n,
          C87.dbar S (fun w => f w • β w) z =
            wedgeZeroOne (C87.dbar S (scalarForm f) z) (β z) + f z • C87.dbar S β z) ∧
    ((∀ (k : ℕ) (η : Cn n [⋀^Fin k]→L[ℝ] ℂ),
        (∑ p : Fin (k + 1),
          bidegreeInject (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
            (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η)) = η) ∧
     (∀ (S : C87.Setting n) {p q : ℕ} (u : PQForm n p q),
       (ContDiffOn ℝ 1 u U → ∀ z ∈ U,
         altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (u w)) z) =
           C87.dbar S u z ∧
         extDeriv (fun w => formFiberToAlt p q (u w)) z =
           bidegreeInject (p := p + 1) (q := q) (by omega) (dHolCoord u z) +
             formFiberToAlt p (q + 1) (C87.dbar S u z) ∧
         (∀ {p' q' : ℕ} (hpq : p' + q' = p + q + 1), p' ≠ p + 1 → p' ≠ p →
           bidegreeProj hpq (extDeriv (fun w => formFiberToAlt p q (u w)) z) = 0)) ∧
       (C87.FormCkUpToBoundary 1 S.Ω U u →
         ∀ z ∈ U ∩ closure S.Ω,
         ∀ {U' : Set (Cn n)} {g : PQForm n p q},
           IsOpen U' → z ∈ U' → ContDiffOn ℝ 1 g U' → Set.EqOn g u (U' ∩ closure S.Ω) →
           C87.dbar S u z =
             altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (g w)) z)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL hdet
    have hdualSmooth : ∀ a : Fin n,
        ContDiffOn ℝ ∞ (fun z => dualCoframeAt (fun b => L b z) a) U := by
      intro a
      rw [contDiffOn_piLp (𝕜 := ℝ) 2]
      exact fun i => contDiffOn_dualCoframeAt hL hdet a i
    have hdualAt : ∀ z ∈ U,
        IsDualCoframeAt (fun a => L a z) (fun a => dualCoframeAt (fun b => L b z) a) :=
      fun z hz => isDualCoframeAt_dualCoframeAt (hdet z hz)
    refine ⟨hdualSmooth, hdualAt, ?_, ?_⟩
    · intro f _ om z _ hdual
      exact dbarCoord_scalarForm_eq_frame f hdual
    · intro S f hf om z hz hdual
      have hsf : ContDiffOn ℝ 1 (scalarForm (n := n) f) U := by
        rw [show ContDiffOn ℝ 1 (scalarForm (n := n) f) U ↔
            ∀ IJ : FormIdx n 0 0, ContDiffOn ℝ 1 (PQForm.coeff (scalarForm (n := n) f) IJ.1 IJ.2) U from
          contDiffOn_piLp (𝕜 := ℝ) 2]
        intro _
        exact hf
      rw [C87.dbar_eq_dbarCoord_of_contDiffOn S hU hsf hz]
      exact dbarCoord_scalarForm_eq_frame f hdual
  · intro p q f β hf hβ z hz
    have hcoord := dbarCoord_smul_form_on hU hf hβ hz
    refine ⟨hcoord, fun S => ?_⟩
    have hsf : ContDiffOn ℝ 1 (scalarForm (n := n) f) U := by
      rw [show ContDiffOn ℝ 1 (scalarForm (n := n) f) U ↔
          ∀ IJ : FormIdx n 0 0, ContDiffOn ℝ 1 (PQForm.coeff (scalarForm (n := n) f) IJ.1 IJ.2) U from
        contDiffOn_piLp (𝕜 := ℝ) 2]
      intro _
      exact hf
    have hfβ : ContDiffOn ℝ 1 (fun w => f w • β w) U := hf.smul hβ
    rw [C87.dbar_eq_dbarCoord_of_contDiffOn S hU hfβ hz,
      C87.dbar_eq_dbarCoord_of_contDiffOn S hU hsf hz,
      C87.dbar_eq_dbarCoord_of_contDiffOn S hU hβ hz]
    exact hcoord
  · refine ⟨sum_bidegreeInject_bidegreeProj, fun S p q u => ⟨?_, ?_⟩⟩
    · intro hu z hz
      have hdiff : DifferentiableAt ℝ u z :=
        (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      have hd : C87.dbar S u z = dbarCoord u z :=
        C87.dbar_eq_dbarCoord_of_contDiffOn S hU hu hz
      rw [hd]
      refine ⟨altToFormFiber_extDeriv hdiff, extDeriv_formFiberToAlt hdiff, ?_⟩
      intro p' q' hpq h1 h2
      exact bidegreeProj_extDeriv_ne hpq h1 h2 hdiff
    · intro _ z hz U' g hU' hzU' hg heq
      have hdiff : DifferentiableAt ℝ g z :=
        (hg.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds hzU')
      have hd : C87.dbar S u z = dbarCoord g z :=
        C87.dbar_eq_dbarCoord_of_ext S hU' hg heq ⟨hzU', hz.2⟩
      rw [hd]
      exact (altToFormFiber_extDeriv hdiff).symm

end MainTheorem

section ClauseProjections

variable {n p q : ℕ}

/-- Clause `(a)` projection for `dbarCoord` at a point `z` with any dual coframe `(L, ω)`. -/
theorem exteriorCalculus_frame {L : Fin n → VField n} {om : Fin n → Cn n → Cn n}
    (f : Cn n → ℂ) {z : Cn n} (hdual : IsDualCoframeAt (fun a => L a z) (fun a => om a z)) :
    dbarCoord (scalarForm f) z =
      ∑ j : Fin n, ((L j).applyBar f z) •
        wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j) :=
  dbarCoord_scalarForm_eq_frame f hdual

/-- Clause `(a)` projection for `Catlin.C87.dbar S` on an open set `U`. -/
theorem exteriorCalculus_frame_open {S : C87.Setting n} {U : Set (Cn n)} (hU : IsOpen U)
    {L : Fin n → VField n} {om : Fin n → Cn n → Cn n} {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U)
    {z : Cn n} (hz : z ∈ U) (hdual : IsDualCoframeAt (fun a => L a z) (fun a => om a z)) :
    C87.dbar S (scalarForm f) z =
      ∑ j : Fin n, ((L j).applyBar f z) •
        wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j) := by
  have hsf : ContDiffOn ℝ 1 (scalarForm (n := n) f) U := by
    rw [show ContDiffOn ℝ 1 (scalarForm (n := n) f) U ↔
        ∀ IJ : FormIdx n 0 0, ContDiffOn ℝ 1 (PQForm.coeff (scalarForm (n := n) f) IJ.1 IJ.2) U from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro _
    exact hf
  rw [C87.dbar_eq_dbarCoord_of_contDiffOn S hU hsf hz]
  exact dbarCoord_scalarForm_eq_frame f hdual

/-- Clause `(a)` up to the boundary on `U ∩ closure S.Ω` for `f ∈ C^1(U ∩ Ω̄)` using
`vfieldApplyBarClosure S.Ω`. -/
theorem exteriorCalculus_frame_closure {S : C87.Setting n} {U : Set (Cn n)} (hU : IsOpen U)
    {L : Fin n → VField n} {om : Fin n → Cn n → Cn n} {f : Cn n → ℂ}
    (hf : C87.CkUpToBoundary 1 S.Ω U f) {z : Cn n} (hz : z ∈ U ∩ closure S.Ω)
    (hdual : IsDualCoframeAt (fun a => L a z) (fun a => om a z)) :
    C87.dbar S (scalarForm f) z =
      ∑ j : Fin n, (C87.vfieldApplyBarClosure S.Ω (L j) f z) •
        wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let W := U ∩ U'
  have hW : IsOpen W := hU.inter hU'
  have hzW : z ∈ W := ⟨hz.1, hsub hz⟩
  have hgW : ContDiffOn ℝ 1 g W := hg.mono Set.inter_subset_right
  have heqW : Set.EqOn g f (W ∩ closure S.Ω) := fun w hw => heq ⟨hw.1.1, hw.2⟩
  have hsfW : ContDiffOn ℝ 1 (scalarForm (n := n) g) W := by
    rw [show ContDiffOn ℝ 1 (scalarForm (n := n) g) W ↔
        ∀ IJ : FormIdx n 0 0, ContDiffOn ℝ 1 (PQForm.coeff (scalarForm (n := n) g) IJ.1 IJ.2) W from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro _
    exact hgW
  have heq_sf : Set.EqOn (scalarForm (n := n) g) (scalarForm (n := n) f) (W ∩ closure S.Ω) := by
    intro w hw
    apply FormFiber.ext
    intro _ _
    exact heqW hw
  rw [C87.dbar_eq_dbarCoord_of_ext S hW hsfW heq_sf ⟨hzW, hz.2⟩, ← dbarCoord_eq_c87,
    dbarCoord_scalarForm_eq_frame g hdual]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C87.vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hW (L j) hgW heqW hzW hz.2]

/-- Clause `(b)` projection for `dbarCoord` on an open set `U`. -/
theorem exteriorCalculus_leibniz {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ}
    {β : PQForm n p q} (hf : ContDiffOn ℝ 1 f U) (hβ : ContDiffOn ℝ 1 β U) {z : Cn n}
    (hz : z ∈ U) :
    dbarCoord (fun w => f w • β w) z =
      wedgeZeroOne (dbarCoord (scalarForm f) z) (β z) + f z • dbarCoord β z :=
  dbarCoord_smul_form_on hU hf hβ hz

/-- Clause `(b)` projection for `Catlin.C87.dbar S` on an open set `U`. -/
theorem exteriorCalculus_leibniz_open {S : C87.Setting n} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {β : PQForm n p q} (hf : ContDiffOn ℝ 1 f U) (hβ : ContDiffOn ℝ 1 β U)
    {z : Cn n} (hz : z ∈ U) :
    C87.dbar S (fun w => f w • β w) z =
      wedgeZeroOne (C87.dbar S (scalarForm f) z) (β z) + f z • C87.dbar S β z :=
  ((exteriorCalculus hU).2.1 hf hβ z hz).2 S

/-- Clause `(b)` up to the boundary on `U ∩ closure S.Ω` for `f ∈ C^1(U ∩ Ω̄)` and `β ∈ C^1(U ∩ Ω̄)`. -/
theorem exteriorCalculus_leibniz_closure {S : C87.Setting n} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {β : PQForm n p q} (hf : C87.CkUpToBoundary 1 S.Ω U f)
    (hβ : C87.FormCkUpToBoundary 1 S.Ω U β) {z : Cn n} (hz : z ∈ U ∩ closure S.Ω) :
    C87.dbar S (fun w => f w • β w) z =
      wedgeZeroOne (C87.dbar S (scalarForm f) z) (β z) + f z • C87.dbar S β z := by
  obtain ⟨U₁, g₁, hU₁, hsub₁, hg₁, heq₁⟩ := hf
  obtain ⟨U₂, g₂, hU₂, hsub₂, hg₂, heq₂⟩ := (C87.formCkUpToBoundary_iff 1 S.Ω U β).mp hβ
  let W := U ∩ (U₁ ∩ U₂)
  have hW : IsOpen W := hU.inter (hU₁.inter hU₂)
  have hzW : z ∈ W := ⟨hz.1, ⟨hsub₁ hz, hsub₂ hz⟩⟩
  have hg₁W : ContDiffOn ℝ 1 g₁ W := hg₁.mono (Set.inter_subset_right.trans Set.inter_subset_left)
  have hg₂W : ContDiffOn ℝ 1 g₂ W := hg₂.mono (Set.inter_subset_right.trans Set.inter_subset_right)
  have heq₁W : Set.EqOn g₁ f (W ∩ closure S.Ω) := fun w hw => heq₁ ⟨hw.1.1, hw.2⟩
  have heq₂W : Set.EqOn g₂ β (W ∩ closure S.Ω) := fun w hw => heq₂ ⟨hw.1.1, hw.2⟩
  have hprod_smul : ContDiffOn ℝ 1 (fun w => g₁ w • g₂ w) W := hg₁W.smul hg₂W
  have heq_prod : Set.EqOn (fun w => g₁ w • g₂ w) (fun w => f w • β w) (W ∩ closure S.Ω) := by
    intro w hw
    simp only [heq₁W hw, heq₂W hw]
  have hsfW : ContDiffOn ℝ 1 (scalarForm (n := n) g₁) W := by
    rw [show ContDiffOn ℝ 1 (scalarForm (n := n) g₁) W ↔
        ∀ IJ : FormIdx n 0 0, ContDiffOn ℝ 1 (PQForm.coeff (scalarForm (n := n) g₁) IJ.1 IJ.2) W from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro _
    exact hg₁W
  have heq_sf : Set.EqOn (scalarForm (n := n) g₁) (scalarForm (n := n) f) (W ∩ closure S.Ω) := by
    intro w hw
    apply FormFiber.ext
    intro _ _
    exact heq₁W hw
  rw [C87.dbar_eq_dbarCoord_of_ext S hW hprod_smul heq_prod ⟨hzW, hz.2⟩,
    C87.dbar_eq_dbarCoord_of_ext S hW hsfW heq_sf ⟨hzW, hz.2⟩,
    C87.dbar_eq_dbarCoord_of_ext S hW hg₂W heq₂W ⟨hzW, hz.2⟩,
    ← heq₁ hz, ← heq₂ hz]
  exact dbarCoord_smul_form_on hW hg₁W hg₂W hzW

/-- Clause `(c)` projection: `C87.dbar S u z` is the `(p, q + 1)`-component of `extDeriv` on `U`
when `u ∈ C¹(U)`. -/
theorem exteriorCalculus_extDeriv {S : C87.Setting n} {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} (hu : ContDiffOn ℝ 1 u U) {z : Cn n} (hz : z ∈ U) :
    altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (u w)) z) =
      C87.dbar S u z :=
  (((exteriorCalculus hU).2.2.2 S u).1 hu z hz).1

/-- Clause `(c)` projection up to the boundary: for `u ∈ C¹(U ∩ Ω̄)` and any local `C¹` extension `g`
of `u` near `z ∈ U ∩ Ω̄`, `C87.dbar S u z = altToFormFiber p (q + 1) (extDeriv (formFiberToAlt ∘ g) z)`. -/
theorem exteriorCalculus_extDeriv_closure {S : C87.Setting n} {U' : Set (Cn n)} (hU' : IsOpen U')
    {u g : PQForm n p q} (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g u (U' ∩ closure S.Ω))
    {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure S.Ω) :
    C87.dbar S u z =
      altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (g w)) z) := by
  have hdiff : DifferentiableAt ℝ g z :=
    (hg.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds hzU')
  rw [C87.dbar_eq_dbarCoord_of_ext S hU' hg heq ⟨hzU', hzcl⟩]
  exact (altToFormFiber_extDeriv hdiff).symm

/-- Clause `(c)` coordinate form: `dbarCoord u z` is the `(p, q + 1)`-component of `extDeriv`. -/
theorem exteriorCalculus_extDeriv_coord {u : PQForm n p q} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) :
    altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (u w)) z) = dbarCoord u z :=
  altToFormFiber_extDeriv hu

end ClauseProjections

section DbarFrameAdapters

variable {n p q : ℕ}

/-- Smooth zero-order error bundle map `T₀(z) : FormFiber n p q →L[ℂ] FormFiber n p (q + 1)` for a
`C^∞` invertible frame `L` on an open set `W ⊆ ℂⁿ`, representing
`c ↦ frameCoeff (L · z) (∑_{I,J} c_{I,J} • dbarCoord (ω_I ∧ ω̄_J) z)`. -/
noncomputable def frameDbarErrorBundle (L : Fin n → VField n) (z : Cn n) :
    FormFiber n p q →L[ℂ] FormFiber n p (q + 1) :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
    smulRightCLM (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ)
      (frameCoeff (fun a => L a z)
        (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z))

@[simp] theorem frameDbarErrorBundle_apply (L : Fin n → VField n) (z : Cn n)
    (c : FormFiber n p q) :
    frameDbarErrorBundle L z c =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        FormFiber.coeff c I J •
          frameCoeff (fun a => L a z)
            (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z) := by
  simp [frameDbarErrorBundle]

/-- Smoothness (`C^∞`) of `frameDbarErrorBundle L` on any open set `W` where `L` is `C^∞` and
pointwise invertible. -/
theorem contDiffOn_frameDbarErrorBundle {W : Set (Cn n)} (hW : IsOpen W)
    {L : Fin n → VField n} (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) W)
    (hdet : ∀ z ∈ W, (frameMatrix fun a => L a z).det ≠ 0) :
    ContDiffOn ℝ ∞ (frameDbarErrorBundle (p := p) (q := q) L) W := by
  refine ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ => ?_
  have hβ : ContDiffOn ℝ ∞ (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) W :=
    contDiffOn_wedgeBasisElem_dualCoframe hL hdet I J
  have hdβ : ContDiffOn ℝ ∞
      (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J)) W :=
    contDiffOn_dbarCoord_top hW hβ
  have hfc : ContDiffOn ℝ ∞
      (fun z => frameCoeff (fun a => L a z)
        (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z)) W :=
    C87.contDiffOn_formFrameCoeff hL hdβ
  exact (smulRightCLM (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ)).contDiff.comp_contDiffOn hfc

/-- General boundary-aware frame decomposition `∂̄ u = A u + T₀ u` on `W ∩ closure S.Ω` for any
smooth pointwise-invertible `(1,0)`-frame `L` on an open set `W ⊆ ℂⁿ` and `u ∈ C^1(W ∩ Ω̄, Λ^{p,q})`
(core of `pde:lem:dbar-frame`). -/
theorem dbar_frame_decomp (S : C87.Setting n) {W : Set (Cn n)} (hW : IsOpen W)
    {L : Fin n → VField n} (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) W)
    (hdet : ∀ z ∈ W, (frameMatrix fun a => L a z).det ≠ 0) :
    ∃ T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)),
      ContDiffOn ℝ ∞ T₀ W ∧
      ∀ u : PQForm n p q, C87.FormCkUpToBoundary 1 S.Ω W u →
        Set.EqOn (C87.dbar S u)
          (C87.frameOpA S L u +
            C87.ofFormFrameCoeff L (fun z => T₀ z (C87.formFrameCoeff L u z)))
          (W ∩ closure S.Ω) := by
  refine ⟨frameDbarErrorBundle L, contDiffOn_frameDbarErrorBundle hW hL hdet, fun u hu z hz => ?_⟩
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := (C87.formCkUpToBoundary_iff 1 S.Ω W u).mp hu
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hzU'' : z ∈ U'' := ⟨hz.1, hsub hz⟩
  have hgU'' : ContDiffOn ℝ 1 g U'' := hg.mono Set.inter_subset_right
  have heqU'' : Set.EqOn g u (U'' ∩ closure S.Ω) := fun w hw => heq ⟨hw.1.1, hw.2⟩
  have hLU'' : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) U'' := fun a =>
    (hL a).mono Set.inter_subset_left
  have hdetU'' : ∀ w ∈ U'', (frameMatrix fun a => L a w).det ≠ 0 := fun w hw => hdet w hw.1
  rw [C87.dbar_eq_dbarCoord_of_ext S hU'' hgU'' heqU'' ⟨hzU'', hz.2⟩]
  have hdecomp := dbarCoord_frame_decomp hU'' hLU'' hdetU'' hgU'' hzU''
  dsimp only at hdecomp
  rw [← dbarCoord_eq_c87, hdecomp]
  have hfc_smooth : ContDiffOn ℝ 1 (C87.formFrameCoeff L g) U'' :=
    C87.contDiffOn_formFrameCoeff (fun a => (hLU'' a).of_le (by simp)) hgU''
  have hfc_eq : Set.EqOn (C87.formFrameCoeff L g) (C87.formFrameCoeff L u) (U'' ∩ closure S.Ω) :=
    fun w hw => congrArg (C87.frameCoeff (fun a => L a w)) (heqU'' hw)
  have hleading :
      ofFrameCoeff (fun a => L a z)
        (∑ j : Fin n,
          wedgeZeroOne (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            (FormFiber.ofCoeff fun I J =>
              (L j).applyBar (fun w => FormFiber.coeff (frameCoeff (fun a => L a w) (g w)) I J) z)) =
      C87.frameOpA S L u z := by
    change C87.ofFrameCoeff (fun a => L a z) _ =
      C87.ofFrameCoeff (fun a => L a z)
        (∑ j : Fin n,
          C87.createBarCoeff j (C87.applyFormFrameCoeff S L (CVField.ofBar (L j)) u z))
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [createBarCoeff_eq_wedgeZeroOne]
    congr 1
    apply FormFiber.ext
    intro I J
    have hgIJ : ContDiffOn ℝ 1 (C87.formFrameCoeffIJ L g I J) U'' :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp hfc_smooth (I, J)
    have heqIJ : Set.EqOn (C87.formFrameCoeffIJ L g I J) (C87.formFrameCoeffIJ L u I J)
        (U'' ∩ closure S.Ω) :=
      fun w hw => congrArg (fun f : FormFiber n p q => f (I, J)) (hfc_eq hw)
    have hcl := C87.cvfieldApplyClosure_eq_of_ext S.isOpen_Ω hU'' (CVField.ofBar (L j))
      hgIJ heqIJ hzU'' hz.2
    have hbar : (CVField.ofBar (L j)).apply (C87.formFrameCoeffIJ L g I J) z =
        (L j).applyBar (C87.formFrameCoeffIJ L g I J) z := by
      simp [CVField.apply, CVField.ofBar, VField.apply_def]
    rw [hbar] at hcl
    have hfc_rfl : (fun w => FormFiber.coeff (frameCoeff (fun a => L a w) (g w)) I J) =
        C87.formFrameCoeffIJ L g I J := rfl
    change (L j).applyBar (fun w => FormFiber.coeff (frameCoeff (fun a => L a w) (g w)) I J) z =
      C87.cvfieldApplyClosure S.Ω (CVField.ofBar (L j)) (C87.formFrameCoeffIJ L u I J) z
    rw [hfc_rfl]
    exact hcl.symm
  have herr :
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        FormFiber.coeff (frameCoeff (fun a => L a z) (g z)) I J •
          dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z) =
      C87.ofFormFrameCoeff L (fun w => frameDbarErrorBundle L w (C87.formFrameCoeff L u w)) z := by
    change _ = ofFrameCoeff (fun a => L a z) (frameDbarErrorBundle L z (C87.formFrameCoeff L u z))
    rw [frameDbarErrorBundle_apply]
    simp only [ofFrameCoeff, exteriorMap_sum, exteriorMap_smul]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [heq hz]
    have hinv : ofFrameCoeff (fun a => L a z)
        (frameCoeff (fun a => L a z)
          (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z)) =
        dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z :=
      ofFrameCoeff_frameCoeff (hdet z hz.1) _
    change FormFiber.coeff (C87.formFrameCoeff L u z) I J •
        dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z =
      FormFiber.coeff (C87.formFrameCoeff L u z) I J •
        ofFrameCoeff (fun a => L a z)
          (frameCoeff (fun a => L a z)
            (dbarCoord (fun w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J) z))
    rw [hinv]
  change _ = C87.frameOpA S L u z +
    C87.ofFormFrameCoeff L (fun w => frameDbarErrorBundle L w (C87.formFrameCoeff L u w)) z
  rw [hleading, herr]

/-- Adapter tailored directly to `pde:lem:dbar-frame` (`Catlin.C87.dbarFrame`): in any
`BoundaryChart S z₀`, `∂̄ u = (frameOps S chart p q).A u + T₀ u` on `chart.W ∩ closure S.Ω` for
all `u ∈ C^1(chart.W ∩ Ω̄, Λ^{p,q})`, with `T₀ = frameDbarErrorBundle chart.L` weight-independent
and `C^∞` on `chart.W`. -/
theorem dbar_boundaryChart_decomp (S : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S z₀) :
    ∃ T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)),
      ContDiffOn ℝ ∞ T₀ chart.W ∧
      ∀ u : PQForm n p q, C87.FormCkUpToBoundary 1 S.Ω chart.W u →
        Set.EqOn (C87.dbar S u)
          ((C87.frameOps S chart p q).A u +
            C87.ofFormFrameCoeff chart.L (fun z => T₀ z (C87.formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω) :=
  dbar_frame_decomp S chart.isOpen_W chart.adapted.smooth_L
    (fun z hz => (chart.adapted.orthonormal z hz).det_frameMatrix_ne_zero)

end DbarFrameAdapters

end Catlin.Cited
