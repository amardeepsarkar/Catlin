import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
import Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination
import Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq

/-!
# Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

Incidence correspondence `Φ = {(S, y) ∈ Gr(m, n) × Y : y ∈ ℙ(S)}` for a projective algebraic set
`Y ⊆ ℙ(ℂⁿ)`, frame-vs-graphChart Zariski bridges between `ProjectiveGeneric.IsZariskiClosed` and
`Grassmannian.IsZariskiClosed`, dehomogenization dimension count in affine charts, closedness of
`pr₁(Φ)`, properness when `dim Y + (m - 1) < n - 1`, and generic upper bound on section dimension.

Supporting infrastructure for `pf-p10-proj-incidence`, `GenericDisjoint`, `GenericSectionDim`,
and `BertiniTransverse`.

## Main declarations

* `projIncidence`, `insertCoord`, `dehomogAlgHom`.
* `isZariskiClosed_grassmannian_of_proj`, `isProperZariskiClosed_of_chart_poly_ne_zero`,
  `liftChartPoly_frame`, `isProperZariskiClosed_union`, `isProperZariskiClosed_biUnion`.
* `dehomog_prime_dim`, `incidence_image_closed_proj`,
  `isProperZariskiClosed_inter_nonempty_of_dim_lt`.
* `incidence_dim_and_image_closed` (target of `pf-p10-proj-incidence`).
* `incidence_generic_fibre_dim_le`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.Calculus
open Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
open Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination
open Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq

namespace Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

/-! ### Core definitions -/

/-- The incidence correspondence `{(S, y) ∈ Gr(m, n) × ℙ(ℂⁿ) : y ∈ ℙ(S) ∩ Y}`. -/
def projIncidence (m n : ℕ) (Y : Set (ProjCn n)) : Set (Gr m n × ProjCn n) :=
  {p | p.2 ∈ projOfSet (p.1 : Set (Cn n)) ∩ Y}

/-- Embed `z' : ℂ^{n-1}` into the affine chart `{w_k = c} ⊆ ℂⁿ` by inserting `c` at coordinate
`k : Fin n`. -/
noncomputable def insertCoord {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) : Cn n :=
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  Cn.mk (fun j : Fin n =>
    Fin.insertNth (α := fun _ => ℂ) (e k) c (fun i : Fin (n - 1) => z' i) (e j))

/-- Dehomogenization `ℂ`-algebra homomorphism `ℂ[X₀, …, X_m] →ₐ[ℂ] ℂ[Z₁, …, Z_m]` setting
`X_k ↦ 1` and the remaining variables to `Z_i`. -/
noncomputable def dehomogAlgHom {m : ℕ} (k : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval (Fin.insertNth k (1 : MvPolynomial (Fin m) ℂ) (fun i => MvPolynomial.X i))

private noncomputable def renameAlgHom (R : Type*) {σ τ : Type*} [CommSemiring R] (f : σ → τ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  MvPolynomial.aeval fun i => MvPolynomial.X (f i)

@[simp]
private lemma renameAlgHom_apply (R : Type*) {σ τ : Type*} [CommSemiring R] (f : σ → τ)
    (p : MvPolynomial σ R) : renameAlgHom R f p = MvPolynomial.rename f p := by
  change (renameAlgHom R f) p = (MvPolynomial.rename f : MvPolynomial σ R →ₐ[R] _) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i; simp [renameAlgHom]

private noncomputable def cAlgHom (R A σ : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] :
    A →ₐ[R] MvPolynomial σ A where
  toRingHom := MvPolynomial.C
  commutes' r := by
    change MvPolynomial.C (algebraMap R A r) = algebraMap R (MvPolynomial σ A) r
    rw [IsScalarTower.algebraMap_apply R A (MvPolynomial σ A), MvPolynomial.algebraMap_eq]

/-! ### Private Helpers: Chart Coordinates and Projections -/

private noncomputable def chartHomEquiv {m n : ℕ} (_hmn : m ≤ n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (_hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace) :
    (P →L[ℂ] Q.subspace) ≃ₗ[ℂ] (Fin (m * (n - m)) → ℂ) where
  toFun A idx :=
    let p := finProdFinEquiv.symm idx
    bQ.repr (A (bP p.1)) p.2
  map_add' A₁ A₂ := by
    ext idx
    simp
  map_smul' c A := by
    ext idx
    simp
  invFun c :=
    (bP.constr ℂ fun j => ∑ r : Fin (n - m), c (finProdFinEquiv (j, r)) • bQ r).toContinuousLinearMap
  left_inv A := by
    apply ContinuousLinearMap.ext
    intro x
    change (bP.constr ℂ fun j => ∑ r : Fin (n - m),
      bQ.repr (A (bP (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1))
        (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2 • bQ r) x = A x
    have hlin : (bP.constr ℂ fun j => ∑ r : Fin (n - m),
        bQ.repr (A (bP (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1))
          (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2 • bQ r) = A.toLinearMap := by
      apply bP.ext
      intro j
      simp only [Module.Basis.constr_basis, Equiv.symm_apply_apply,
        ContinuousLinearMap.coe_coe]
      exact bQ.sum_repr (A (bP j))
    exact LinearMap.congr_fun hlin x
  right_inv c := by
    ext idx
    change bQ.repr ((bP.constr ℂ fun j => ∑ r : Fin (n - m),
      c (finProdFinEquiv (j, r)) • bQ r).toContinuousLinearMap
      (bP (finProdFinEquiv.symm idx).1)) (finProdFinEquiv.symm idx).2 = c idx
    rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_basis, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).2]
    · simp only [↓reduceIte, mul_one]
      exact congrArg c (finProdFinEquiv.apply_symm_apply idx)
    · intro r _ hr
      rw [ite_eq_right hr, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private noncomputable def chartHomBasis {m n : ℕ} (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace) :
    Module.Basis (Fin (m * (n - m))) ℂ (P →L[ℂ] Q.subspace) :=
  (Pi.basisFun ℂ (Fin (m * (n - m)))).map (chartHomEquiv hmn Q P hPQ bP bQ).symm

private lemma chartHomBasis_repr_apply {m n : ℕ} (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace)
    (A : P →L[ℂ] Q.subspace) (j : Fin m) (r : Fin (n - m)) :
    (chartHomBasis hmn Q P hPQ bP bQ).repr A (finProdFinEquiv (j, r)) =
      bQ.repr (A (bP j)) r := by
  dsimp only [chartHomBasis]
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
  change bQ.repr (A (bP (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1))
    (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2 = _
  rw [Equiv.symm_apply_apply]

private noncomputable def complProjP {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) :
    Cn n →ₗ[ℂ] P :=
  (LinearMap.fst ℂ P Q).comp (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toLinearMap

private noncomputable def complProjQ {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) :
    Cn n →ₗ[ℂ] Q :=
  (LinearMap.snd ℂ P Q).comp (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toLinearMap

private lemma complProj_add_eq {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) (z : Cn n) :
    (complProjP hPQ z : Cn n) + (complProjQ hPQ z : Cn n) = z := by
  have h := (Submodule.prodEquivOfIsCompl P Q hPQ).apply_symm_apply z
  have hcoe := Submodule.coe_prodEquivOfIsCompl' P Q hPQ
    ((Submodule.prodEquivOfIsCompl P Q hPQ).symm z)
  exact hcoe.symm.trans h

private lemma complProjP_add {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q)
    (p : P) (q : Q) : complProjP hPQ ((p : Cn n) + (q : Cn n)) = p := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change ((Submodule.prodEquivOfIsCompl P Q hPQ).symm ((p : Cn n) + (q : Cn n))).1 = p
  rw [hcoe]
  exact congrArg Prod.fst ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

private lemma complProjQ_add {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q)
    (p : P) (q : Q) : complProjQ hPQ ((p : Cn n) + (q : Cn n)) = q := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change ((Submodule.prodEquivOfIsCompl P Q hPQ).symm ((p : Cn n) + (q : Cn n))).2 = q
  rw [hcoe]
  exact congrArg Prod.snd ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

private lemma complProjP_eq_zero_of_mem_right {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) {z : Cn n} (hz : z ∈ Q) : complProjP hPQ z = 0 := by
  simpa using complProjP_add hPQ 0 ⟨z, hz⟩

/-! ### 1. Frame-vs-chart Zariski bridges -/

theorem isZariskiClosed_grassmannian_of_proj {m n : ℕ} (hmn : m ≤ n)
    {E : Set (Gr m n)} (hE : ProjectiveGeneric.IsZariskiClosed E) :
    Grassmannian.IsZariskiClosed hmn E := by
  obtain ⟨T, _, hT⟩ := hE
  intro Q P hPQ
  let bP : Module.Basis (Fin m) ℂ P :=
    Module.finBasisOfFinrankEq ℂ P (Grassmannian.finrank_of_isCompl hmn Q hPQ)
  let bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace :=
    Module.finBasisOfFinrankEq ℂ Q.subspace Q.finrank_eq
  let bV : Module.Basis (Fin (m * (n - m))) ℂ (P →L[ℂ] Q.subspace) :=
    chartHomBasis hmn Q P hPQ bP bQ
  let coordPoly : Fin m × Fin n → MvPolynomial (Fin (m * (n - m))) ℂ := fun p =>
    MvPolynomial.C ((bP p.1 : Cn n) p.2) +
      ∑ r : Fin (n - m),
        MvPolynomial.C ((bQ r : Cn n) p.2) * MvPolynomial.X (finProdFinEquiv (p.1, r))
  let toChartFn : MvPolynomial (Fin m × Fin n) ℂ → (P →L[ℂ] Q.subspace) → ℂ :=
    fun G A => MvPolynomial.eval (fun idx => bV.repr A idx) (MvPolynomial.bind₁ coordPoly G)
  refine ⟨toChartFn '' T, ?_, ?_⟩
  · rintro _ ⟨G, _, rfl⟩
    exact ⟨m * (n - m), bV, MvPolynomial.bind₁ coordPoly G, fun _ => rfl⟩
  · ext A
    let v : Fin m → Cn n := fun j => Grassmannian.graphMap P Q.subspace A (bP j)
    have hv_li : LinearIndependent ℂ v :=
      bP.linearIndependent.map' (Grassmannian.graphMap P Q.subspace A).toLinearMap
        (LinearMap.ker_eq_bot.mpr (Grassmannian.graphMap_injective hPQ.disjoint A))
    have hvS : ∀ j : Fin m, v j ∈ Grassmannian.graphChart hmn Q P hPQ A := fun j =>
      (Grassmannian.mem_graphChart_iff hmn Q P hPQ A (v j)).mpr ⟨bP j, rfl⟩
    have hv_coord : ∀ p : Fin m × Fin n,
        v p.1 p.2 = MvPolynomial.eval (fun idx => bV.repr A idx) (coordPoly p) := by
      intro ⟨j, k⟩
      have hA_eq : A (bP j) = ∑ r : Fin (n - m),
          bV.repr A (finProdFinEquiv (j, r)) • bQ r := by
        conv_lhs => rw [← bQ.sum_repr (A (bP j))]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [chartHomBasis_repr_apply]
      have hcoe : (A (bP j) : Cn n) k = ∑ r : Fin (n - m),
          bV.repr A (finProdFinEquiv (j, r)) * (bQ r : Cn n) k := by
        rw [hA_eq]
        simp
      simp only [v, Grassmannian.graphMap_apply, PiLp.add_apply, hcoe, coordPoly, map_add,
        MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
      congr 1
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hfe : ∀ G : MvPolynomial (Fin m × Fin n) ℂ, toChartFn G A = frameEval v G := by
      intro G
      dsimp only [toChartFn]
      rw [ProjectiveGeneric.eval_bind₁_eq]
      unfold frameEval
      exact congrArg (fun env => MvPolynomial.eval env G) (funext fun p => (hv_coord p).symm)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
    rw [hT (Grassmannian.graphChart hmn Q P hPQ A) v hv_li hvS]
    refine forall₂_congr fun G _ => ?_
    rw [hfe G]

theorem isProperZariskiClosed_of_chart_poly_ne_zero {m n : ℕ} (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    {Z : Set (Gr m n)} (hZ : ProjectiveGeneric.IsZariskiClosed Z)
    {f : (P →L[ℂ] Q.subspace) → ℂ} (hf_poly : Grassmannian.IsPolynomialFn f)
    (hf_ne : f ≠ 0)
    (hf_vanish : ∀ A : P →L[ℂ] Q.subspace,
      Grassmannian.graphChart hmn Q P hPQ A ∈ Z → f A = 0) :
    ProjectiveGeneric.IsProperZariskiClosed Z := by
  let _ := hmn
  let _ := hf_poly
  refine ⟨hZ, fun hUniv => hf_ne (funext fun A => ?_)⟩
  exact hf_vanish A (hUniv ▸ Set.mem_univ _)

theorem liftChartPoly_frame {m n : ℕ} (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    {b : (P →L[ℂ] Q.subspace) → ℂ} (hb_poly : Grassmannian.IsPolynomialFn b)
    (hb_ne : b ≠ 0) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      Z = (Set.range (Grassmannian.graphChart hmn Q P hPQ))ᶜ ∪
        Grassmannian.graphChart hmn Q P hPQ '' {A | b A = 0} := by
  classical
  obtain ⟨N, basisV, p, hbp⟩ := hb_poly
  let bP : Module.Basis (Fin m) ℂ P :=
    Module.finBasisOfFinrankEq ℂ P (Grassmannian.finrank_of_isCompl hmn Q hPQ)
  let bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace :=
    Module.finBasisOfFinrankEq ℂ Q.subspace Q.finrank_eq
  let πP : Cn n →ₗ[ℂ] P := complProjP hPQ
  let πQ : Cn n →ₗ[ℂ] Q.subspace := complProjQ hPQ
  let cP : Fin m → (Cn n →ₗ[ℂ] ℂ) := fun r => (bP.coord r).comp πP
  let cQ : Fin (n - m) → (Cn n →ₗ[ℂ] ℂ) := fun s => (bQ.coord s).comp πQ
  let MP_poly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin n) ℂ) :=
    Matrix.of fun r j => frameLinearPoly j (cP r)
  let MQ_poly : Matrix (Fin (n - m)) (Fin m) (MvPolynomial (Fin m × Fin n) ℂ) :=
    Matrix.of fun s j => frameLinearPoly j (cQ s)
  let Δ_poly : MvPolynomial (Fin m × Fin n) ℂ := MP_poly.det
  let E_op : Fin (n - m) → Fin m → (P →L[ℂ] Q.subspace) := fun s r =>
    ((bP.coord r).smulRight (bQ s : Q.subspace)).toContinuousLinearMap
  let L_poly : Fin N → MvPolynomial (Fin m × Fin n) ℂ := fun i =>
    ∑ s : Fin (n - m), ∑ r : Fin m,
      (MQ_poly * MP_poly.adjugate) s r * MvPolynomial.C (basisV.repr (E_op s r) i)
  let D : ℕ := p.totalDegree
  let H_poly : MvPolynomial (Fin m × Fin n) ℂ :=
    Δ_poly * ∑ α ∈ p.support,
      MvPolynomial.C (p.coeff α) * Δ_poly ^ (D - α.degree) *
        ∏ i ∈ α.support, (L_poly i) ^ α i
  let Z : Set (Gr m n) :=
    (Set.range (Grassmannian.graphChart hmn Q P hPQ))ᶜ ∪
      Grassmannian.graphChart hmn Q P hPQ '' {A | b A = 0}
  have hE_decomp : ∀ A : P →L[ℂ] Q.subspace,
      A = ∑ s : Fin (n - m), ∑ r : Fin m, (bQ.repr (A (bP r)) s) • E_op s r := by
    intro A
    apply ContinuousLinearMap.coe_inj.mp
    apply bP.ext
    intro j
    change A (bP j) = (∑ s : Fin (n - m), ∑ r : Fin m, (bQ.repr (A (bP r)) s) • E_op s r) (bP j)
    simp only [sum_apply, smul_apply, E_op,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_smul]
      exact (bQ.sum_repr (A (bP j))).symm
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))
  have hZ_closed : ProjectiveGeneric.IsZariskiClosed Z := by
    refine ⟨{H_poly}, Set.finite_singleton H_poly, fun S v hv hvS => ?_⟩
    simp only [Set.mem_singleton_iff, forall_eq]
    let evF : MvPolynomial (Fin m × Fin n) ℂ →+* ℂ :=
      MvPolynomial.eval (fun p : Fin m × Fin n => v p.1 p.2)
    have hC : ∀ c : ℂ, evF (MvPolynomial.C c) = c := fun c => by
      dsimp only [evF]
      simp
    let MP : Matrix (Fin m) (Fin m) ℂ := MP_poly.map evF
    let MQ : Matrix (Fin (n - m)) (Fin m) ℂ := MQ_poly.map evF
    have hΔ_eval : frameEval v Δ_poly = MP.det := by
      change evF MP_poly.det = (MP_poly.map evF).det
      exact evF.map_det MP_poly
    have hMP_mulVec : ∀ (u : Fin m → ℂ) (r : Fin m),
        MP.mulVec u r = bP.repr (πP (∑ j : Fin m, u j • v j)) r := by
      intro u r
      simp only [MP, Matrix.mulVec, dotProduct, Matrix.map_apply, MP_poly, Matrix.of_apply]
      have hev_entry : ∀ j : Fin m, evF (frameLinearPoly j (cP r)) = bP.repr (πP (v j)) r :=
        fun j => frameEval_frameLinearPoly v j (cP r)
      simp_rw [hev_entry, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hspan : Submodule.span ℂ (Set.range v) = S.subspace := span_range_frame_eq S hv hvS
    have hdet_iff : MP.det ≠ 0 ↔ S ∈ Set.range (Grassmannian.graphChart hmn Q P hPQ) := by
      rw [Grassmannian.range_graphChart hmn Q P hPQ]
      constructor
      · intro hdet
        rw [Set.mem_ofPred_eq, eq_bot_iff]
        rintro z ⟨hzS, hzQ⟩
        rw [SetLike.mem_coe, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hzS
        obtain ⟨u, rfl⟩ := hzS
        have hπP0 : πP (∑ j : Fin m, u j • v j) = 0 := complProjP_eq_zero_of_mem_right hPQ hzQ
        have hmul0 : MP.mulVec u = 0 := by
          ext r
          rw [hMP_mulVec u r, hπP0, map_zero, Finsupp.zero_apply]
          rfl
        have hu0 : u = 0 := by
          by_contra hune
          exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hune, hmul0⟩)
        simp [hu0]
      · intro hinf hdet0
        rw [Set.mem_ofPred_eq] at hinf
        obtain ⟨u, hune, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        let z : Cn n := ∑ j : Fin m, u j • v j
        have hz_ne : z ≠ 0 := by
          intro hz0
          exact hune (funext fun j => Fintype.linearIndependent_iff.mp hv u hz0 j)
        have hzS : z ∈ S.subspace := by
          rw [← hspan]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hπP0 : πP z = 0 := by
          apply bP.repr.injective
          ext r
          rw [← hMP_mulVec u r, hmul0, map_zero]
          simp
        have hzQ : z ∈ Q.subspace := by
          have hadd := complProj_add_eq hPQ z
          rw [hπP0, Submodule.coe_zero, zero_add] at hadd
          rw [← hadd]
          exact (πQ z).2
        have hz_bot : z ∈ (⊥ : Submodule ℂ (Cn n)) := hinf ▸ ⟨hzS, hzQ⟩
        exact hz_ne ((Submodule.mem_bot ℂ).mp hz_bot)
    by_cases hS_range : S ∈ Set.range (Grassmannian.graphChart hmn Q P hPQ)
    · obtain ⟨A, rfl⟩ := hS_range
      have hdet_ne : MP.det ≠ 0 := hdet_iff.mpr ⟨A, rfl⟩
      have hMQ_eq : MQ = (Matrix.of fun s r => bQ.repr (A (bP r)) s) * MP := by
        ext s j
        have hvj_mem : v j ∈ (Grassmannian.graphChart hmn Q P hPQ A).subspace := hvS j
        obtain ⟨p_j, hp_j⟩ := (Grassmannian.mem_graphChart_iff hmn Q P hPQ A (v j)).mp hvj_mem
        have hπP_vj : πP (v j) = p_j := by rw [hp_j]; exact complProjP_add hPQ p_j (A p_j)
        have hπQ_vj : πQ (v j) = A p_j := by rw [hp_j]; exact complProjQ_add hPQ p_j (A p_j)
        have hA_pj : A p_j = ∑ r : Fin m, (bP.repr p_j r) • A (bP r) := by
          conv_lhs => rw [← bP.sum_repr p_j, map_sum]
          refine Finset.sum_congr rfl fun r _ => map_smul A _ _
        simp only [MQ, MP, Matrix.map_apply, Matrix.mul_apply, MQ_poly, MP_poly, Matrix.of_apply]
        have hevQ : evF (frameLinearPoly j (cQ s)) = bQ.repr (πQ (v j)) s :=
          frameEval_frameLinearPoly v j (cQ s)
        have hevP : ∀ r, evF (frameLinearPoly j (cP r)) = bP.repr (πP (v j)) r :=
          fun r => frameEval_frameLinearPoly v j (cP r)
        rw [hevQ, hπQ_vj, hA_pj, map_sum]
        simp only [hevP, hπP_vj, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hAdj : MQ * MP.adjugate = MP.det • (Matrix.of fun s r => bQ.repr (A (bP r)) s) := by
        rw [hMQ_eq, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      have hL_eval : ∀ i : Fin N, frameEval v (L_poly i) = MP.det * basisV.repr A i := by
        intro i
        change evF (L_poly i) = _
        simp only [L_poly, map_sum, map_mul, hC]
        have hterm : ∀ (s : Fin (n - m)) (r : Fin m),
            evF ((MQ_poly * MP_poly.adjugate) s r) = MP.det * bQ.repr (A (bP r)) s := by
          intro s r
          have hmap : evF ((MQ_poly * MP_poly.adjugate) s r) =
              (MQ_poly.map evF * MP_poly.adjugate.map evF) s r := by
            change ((MQ_poly * MP_poly.adjugate).map evF) s r = _
            rw [Matrix.map_mul]
          have hadj : MP_poly.adjugate.map evF = (MP_poly.map evF).adjugate :=
            RingHom.map_adjugate evF MP_poly
          rw [hmap, hadj]
          change (MQ * MP.adjugate) s r = _
          rw [hAdj, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        simp_rw [hterm]
        have hrepr : basisV.repr A i =
            ∑ s : Fin (n - m), ∑ r : Fin m,
              bQ.repr (A (bP r)) s * basisV.repr (E_op s r) i := by
          conv_lhs => rw [hE_decomp A]
          simp [map_sum, map_smul]
        rw [hrepr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
      have hH_eval : frameEval v H_poly = MP.det ^ (D + 1) * b A := by
        change evF H_poly = _
        dsimp only [H_poly]
        rw [map_mul, show evF Δ_poly = MP.det from hΔ_eval, map_sum, hbp A]
        have hp_eval : MvPolynomial.eval (fun i => basisV.repr A i) p =
            ∑ α ∈ p.support, p.coeff α * ∏ i ∈ α.support, (basisV.repr A i) ^ α i := by
          conv_lhs => rw [p.as_sum, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod]
        rw [hp_eval, pow_succ', mul_assoc]
        conv_lhs => rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hdeg_le : α.degree ≤ D := Finset.le_sup (f := Finsupp.degree) hα
        rw [map_mul, map_mul, hC, map_pow, show evF Δ_poly = MP.det from hΔ_eval, map_prod]
        have hprod_eval : (∏ i ∈ α.support, evF (L_poly i ^ α i)) =
            MP.det ^ α.degree * ∏ i ∈ α.support, (basisV.repr A i) ^ α i := by
          have hpow : ∀ i ∈ α.support,
              evF (L_poly i ^ α i) = MP.det ^ α i * (basisV.repr A i) ^ α i := by
            intro i _
            rw [map_pow, show evF (L_poly i) = MP.det * basisV.repr A i from hL_eval i, mul_pow]
          rw [Finset.prod_congr rfl hpow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            ← Finsupp.degree_apply]
        rw [hprod_eval]
        calc MP.det * (p.coeff α * MP.det ^ (D - α.degree) *
              (MP.det ^ α.degree * ∏ i ∈ α.support, basisV.repr A i ^ α i))
            = MP.det * (p.coeff α * (MP.det ^ (D - α.degree) * MP.det ^ α.degree) *
                ∏ i ∈ α.support, basisV.repr A i ^ α i) := by ring
          _ = MP.det * (p.coeff α * MP.det ^ D * ∏ i ∈ α.support, basisV.repr A i ^ α i) := by
              rw [← pow_add, Nat.sub_add_cancel hdeg_le]
          _ = MP.det ^ D * (p.coeff α * ∏ i ∈ α.support, basisV.repr A i ^ α i) * MP.det := by ring
          _ = MP.det * (MP.det ^ D * (p.coeff α * ∏ i ∈ α.support, basisV.repr A i ^ α i)) := by ring
      have hmemZ : Grassmannian.graphChart hmn Q P hPQ A ∈ Z ↔ b A = 0 := by
        simp only [Z, Set.mem_union, Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_image,
          Set.mem_ofPred_eq]
        constructor
        · rintro (hnot | ⟨A', hA', hEq⟩)
          · exact False.elim (hnot A rfl)
          · rw [← (Grassmannian.graphChart_injective hmn Q P hPQ hEq)]
            exact hA'
        · intro hb0
          exact Or.inr ⟨A, hb0, rfl⟩
      rw [hmemZ, hH_eval, mul_eq_zero, or_iff_right (pow_ne_zero (D + 1) hdet_ne)]
    · have hdet0 : MP.det = 0 := by
        by_contra hne
        exact hS_range (hdet_iff.mp hne)
      have hmemZ : S ∈ Z := Or.inl hS_range
      have hH0 : frameEval v H_poly = 0 := by
        change evF H_poly = 0
        dsimp only [H_poly]
        rw [map_mul, show evF Δ_poly = MP.det from hΔ_eval, hdet0, zero_mul]
      simp [hmemZ, hH0]
  have hZ_proper : ProjectiveGeneric.IsProperZariskiClosed Z := by
    refine isProperZariskiClosed_of_chart_poly_ne_zero hmn Q P hPQ hZ_closed
      ⟨N, basisV, p, hbp⟩ hb_ne fun A hA => ?_
    rcases hA with hnot | ⟨A', hA', hEq⟩
    · exact False.elim (hnot ⟨A, rfl⟩)
    · rw [← Grassmannian.graphChart_injective hmn Q P hPQ hEq]
      exact hA'
  exact ⟨Z, hZ_proper, rfl⟩

theorem isProperZariskiClosed_union {m n : ℕ} (hmn : m ≤ n)
    {Z₁ Z₂ : Set (Gr m n)}
    (h₁ : ProjectiveGeneric.IsProperZariskiClosed Z₁)
    (h₂ : ProjectiveGeneric.IsProperZariskiClosed Z₂) :
    ProjectiveGeneric.IsProperZariskiClosed (Z₁ ∪ Z₂) := by
  refine ⟨h₁.1.union h₂.1, fun hUniv => ?_⟩
  have hG₁ : Grassmannian.IsZariskiClosed hmn Z₁ :=
    isZariskiClosed_grassmannian_of_proj hmn h₁.1
  have hG₂ : Grassmannian.IsZariskiClosed hmn Z₂ :=
    isZariskiClosed_grassmannian_of_proj hmn h₂.1
  have hnd₁ := (Grassmannian.zariskiClosed_ne_univ_prop hmn hG₁ h₁.2).1
  have hnd₂ := (Grassmannian.zariskiClosed_ne_univ_prop hmn hG₂ h₂.2).1
  have hd₁ : Dense Z₁ᶜ := interior_eq_empty_iff_dense_compl.mp
    (hG₁.isClosed.isNowhereDense_iff.mp hnd₁)
  have hd₂ : Dense Z₂ᶜ := interior_eq_empty_iff_dense_compl.mp
    (hG₂.isClosed.isNowhereDense_iff.mp hnd₂)
  have hd₁₂ : Dense (Z₁ᶜ ∩ Z₂ᶜ) :=
    hd₁.inter_of_isOpen_left hd₂ hG₁.isClosed.isOpen_compl
  have : Nonempty (Gr m n) := Gr.nonempty_of_le hmn
  obtain ⟨S, hS₁, hS₂⟩ := hd₁₂.nonempty
  have hmem : S ∈ Z₁ ∪ Z₂ := hUniv ▸ Set.mem_univ S
  exact hmem.elim hS₁ hS₂

theorem isProperZariskiClosed_biUnion {ι : Type*} {m n : ℕ} (hmn : m ≤ n)
    (s : Finset ι) (Z : ι → Set (Gr m n))
    (hZ : ∀ i ∈ s, ProjectiveGeneric.IsProperZariskiClosed (Z i)) :
    ProjectiveGeneric.IsProperZariskiClosed (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ProjectiveGeneric.isProperZariskiClosed_empty hmn
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isProperZariskiClosed_union hmn
      (hZ a (Finset.mem_insert_self a s))
      (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-! ### 2. Dehomogenization and incidence dimension counts -/

private lemma eval_dehomogAlgHom {m : ℕ} (k : Fin (m + 1)) (v : Fin m → ℂ)
    (f : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial.eval v (dehomogAlgHom k f) =
      MvPolynomial.eval (Fin.insertNth k (1 : ℂ) v) f := by
  change (MvPolynomial.aeval (R := ℂ) v) (dehomogAlgHom k f) =
    MvPolynomial.aeval (R := ℂ) (Fin.insertNth k (1 : ℂ) v) f
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.coe_comp, Function.comp_apply, dehomogAlgHom, MvPolynomial.aeval_X]
  rcases eq_or_ne j k with rfl | hne
  · simp [Fin.insertNth_apply_same]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [Fin.insertNth_apply_succAbove]

private lemma dehomogAlgHom_surjective {m : ℕ} (k : Fin (m + 1)) :
    Function.Surjective (dehomogAlgHom k) := by
  let sAlg : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X (k.succAbove i)
  have hcomp : (dehomogAlgHom k).comp sAlg = AlgHom.id ℂ (MvPolynomial (Fin m) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sAlg, dehomogAlgHom, Fin.insertNth_apply_succAbove]
  exact Function.RightInverse.surjective fun g => AlgHom.congr_fun hcomp g

private lemma eq_zero_of_isHomogeneous_dehomogAlgHom_eq_zero {m N : ℕ} (k : Fin (m + 1))
    {h : MvPolynomial (Fin (m + 1)) ℂ} (hh : h.IsHomogeneous N)
    (hdeh : dehomogAlgHom k h = 0) : h = 0 := by
  have hmul0 : MvPolynomial.X k * h = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := Catlin.Standard.Holomorphic.mvPolynomial_exists_eval_ne_zero_cn hne
    have hzk : z k ≠ 0 := by
      intro h0
      apply hz
      simp [map_mul, h0]
    let v : Fin m → ℂ := fun i => z (k.succAbove i) / z k
    have hz_eq : (fun j => z j) = fun j => ((z k) • Cn.mk (Fin.insertNth k (1 : ℂ) v)) j := by
      ext j
      rcases eq_or_ne j k with rfl | hne'
      · simp [Fin.insertNth_apply_same]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne'
        simp only [PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, v]
        field_simp
    have hev_h : MvPolynomial.eval (fun j => z j) h = 0 := by
      rw [hz_eq, isHomogeneous_eval_smul hh (z k) (Cn.mk (Fin.insertNth k (1 : ℂ) v))]
      have hev1 : MvPolynomial.eval (fun j => (Cn.mk (Fin.insertNth k (1 : ℂ) v)) j) h = 0 := by
        simp [← eval_dehomogAlgHom k v h, hdeh]
      rw [hev1, mul_zero]
    exact hz (by simp [map_mul, hev_h])
  exact (mul_eq_zero.mp hmul0).resolve_left (MvPolynomial.X_ne_zero k)

private lemma mem_of_dehomogAlgHom_mem_of_isHomogeneous {m r : ℕ} (k : Fin (m + 1))
    {P : Ideal (MvPolynomial (Fin (m + 1)) ℂ)} [hPp : P.IsPrime]
    (hP : IsHomogIdeal P) (hk : MvPolynomial.X k ∉ P)
    {f : MvPolynomial (Fin (m + 1)) ℂ} (hf : f.IsHomogeneous r)
    (hmem : dehomogAlgHom k f ∈ P.map (dehomogAlgHom k).toRingHom) : f ∈ P := by
  rw [Ideal.mem_map_iff_of_surjective (dehomogAlgHom k).toRingHom (dehomogAlgHom_surjective k)] at hmem
  obtain ⟨h, hhP, hh_eq⟩ := hmem
  obtain ⟨M, hMr, hMh⟩ : ∃ M : ℕ, r ≤ M ∧ h.totalDegree ≤ M :=
    ⟨max r h.totalDegree, le_max_left _ _, le_max_right _ _⟩
  let A : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.X k ^ (M - r) * f
  let B : MvPolynomial (Fin (m + 1)) ℂ :=
    ∑ s ∈ Finset.range (h.totalDegree + 1),
      MvPolynomial.X k ^ (M - s) * MvPolynomial.homogeneousComponent s h
  have hA_hom : A.IsHomogeneous M := by
    have hprod : A.IsHomogeneous ((M - r) + r) := (MvPolynomial.isHomogeneous_X_pow k (M - r)).mul hf
    rwa [show (M - r) + r = M by omega] at hprod
  have hB_hom : B.IsHomogeneous M := by
    refine MvPolynomial.IsHomogeneous.sum (Finset.range (h.totalDegree + 1))
      (fun s => MvPolynomial.X k ^ (M - s) * MvPolynomial.homogeneousComponent s h) M fun s hs => ?_
    have hs_le : s ≤ h.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hprod : (MvPolynomial.X k ^ (M - s) * MvPolynomial.homogeneousComponent s h).IsHomogeneous
        ((M - s) + s) :=
      (MvPolynomial.isHomogeneous_X_pow k (M - s)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous s h)
    rwa [show (M - s) + s = M by omega] at hprod
  have hB_mem : B ∈ P := by
    refine P.sum_mem fun s _ => P.mul_mem_left _ (hP h hhP s)
  have hAB_eq : dehomogAlgHom k (A - B) = 0 := by
    have hXk : dehomogAlgHom k (MvPolynomial.X k) = 1 := by
      simp [dehomogAlgHom, Fin.insertNth_apply_same]
    have hA_deh : dehomogAlgHom k A = dehomogAlgHom k f := by
      simp [A, map_mul, map_pow, hXk]
    have hB_deh : dehomogAlgHom k B = dehomogAlgHom k h := by
      simp only [B, map_sum, map_mul, map_pow, hXk, one_pow, one_mul]
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
    rw [map_sub, hA_deh, hB_deh]
    change dehomogAlgHom k f - dehomogAlgHom k h = 0
    exact sub_eq_zero.mpr hh_eq.symm
  have hAB : A = B :=
    sub_eq_zero.mp (eq_zero_of_isHomogeneous_dehomogAlgHom_eq_zero k (hA_hom.sub hB_hom) hAB_eq)
  have hA_mem : MvPolynomial.X k ^ (M - r) * f ∈ P := show A ∈ P from hAB ▸ hB_mem
  rcases hPp.mem_or_mem hA_mem with hpow | hfP
  · exact False.elim (hk (hPp.mem_of_pow_mem (M - r) hpow))
  · exact hfP

private lemma exists_homog_lift_dehomog {m : ℕ} (k : Fin (m + 1))
    (g : MvPolynomial (Fin m) ℂ) :
    ∃ (M : ℕ) (f : MvPolynomial (Fin (m + 1)) ℂ),
      f.IsHomogeneous M ∧ dehomogAlgHom k f = g := by
  let sAlg : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X (k.succAbove i)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : MvPolynomial (Fin (m + 1)) ℂ, f₀ = sAlg g := ⟨sAlg g, rfl⟩
  obtain ⟨M, hMf₀⟩ : ∃ M : ℕ, f₀.totalDegree ≤ M := ⟨f₀.totalDegree, le_rfl⟩
  let f : MvPolynomial (Fin (m + 1)) ℂ :=
    ∑ r ∈ Finset.range (M + 1),
      MvPolynomial.X k ^ (M - r) * MvPolynomial.homogeneousComponent r f₀
  refine ⟨M, f, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum (Finset.range (M + 1))
      (fun r => MvPolynomial.X k ^ (M - r) * MvPolynomial.homogeneousComponent r f₀) M fun r hr => ?_
    have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hprod : (MvPolynomial.X k ^ (M - r) * MvPolynomial.homogeneousComponent r f₀).IsHomogeneous
        ((M - r) + r) :=
      (MvPolynomial.isHomogeneous_X_pow k (M - r)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous r f₀)
    rwa [show (M - r) + r = M by omega] at hprod
  · have hXk : dehomogAlgHom k (MvPolynomial.X k) = 1 := by
      simp [dehomogAlgHom, Fin.insertNth_apply_same]
    have hcomp : (dehomogAlgHom k).comp sAlg = AlgHom.id ℂ (MvPolynomial (Fin m) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [sAlg, dehomogAlgHom, Fin.insertNth_apply_succAbove]
    simp only [f, map_sum, map_mul, map_pow, hXk, one_pow, one_mul]
    rw [← map_sum]
    have hsum_f₀ : ∑ r ∈ Finset.range (M + 1), MvPolynomial.homogeneousComponent r f₀ = f₀ := by
      have hsub : Finset.range (f₀.totalDegree + 1) ⊆ Finset.range (M + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · exact MvPolynomial.sum_homogeneousComponent f₀
      · intro r _ hnot
        rw [Finset.mem_range] at hnot
        exact MvPolynomial.homogeneousComponent_eq_zero r f₀ (by omega)
    rw [hsum_f₀, hf₀]
    exact AlgHom.congr_fun hcomp g

private lemma ringKrullDim_poly_domain_eq_add_one {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] {d : ℕ}
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    ringKrullDim A[X] = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
      Algebra.trdeg ℂ (FractionRing A[X]) = ((d + 1 : ℕ) : Cardinal) := by
  obtain ⟨ψ, hinj, hint⟩ := noether_normalization_fg_domain hd
  let φ₀ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] A[X] := Polynomial.mapAlgHom ψ
  let φ : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] A[X] :=
    φ₀.comp (MvPolynomial.finSuccEquiv ℂ d).toAlgHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective ψ.toRingHom hinj).comp (MvPolynomial.finSuccEquiv ℂ d).injective
  have hφ_int : φ.toRingHom.IsIntegral := by
    let : Algebra (MvPolynomial (Fin (d + 1)) ℂ) A[X] := φ.toRingHom.toAlgebra
    let S_int := integralClosure (MvPolynomial (Fin (d + 1)) ℂ) A[X]
    have hX_int : (Polynomial.X : A[X]) ∈ S_int := by
      have hX_eq : (Polynomial.X : A[X]) = φ ((MvPolynomial.finSuccEquiv ℂ d).symm Polynomial.X) := by
        simp [φ, φ₀]
      rw [hX_eq]
      exact algebraMap_mem _ _
    have hC_int : ∀ a : A, Polynomial.C a ∈ S_int := by
      intro a
      rw [mem_integralClosure_iff]
      obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint a
      let liftC : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin (d + 1)) ℂ :=
        (MvPolynomial.finSuccEquiv ℂ d).symm.toRingHom.comp Polynomial.C
      refine ⟨Q.map liftC, hQ_monic.map liftC, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : φ.toRingHom.comp liftC = Polynomial.C.comp ψ.toRingHom := by
        apply RingHom.ext
        intro r
        change φ₀ ((MvPolynomial.finSuccEquiv ℂ d)
          ((MvPolynomial.finSuccEquiv ℂ d).symm (Polynomial.C r))) = Polynomial.C (ψ r)
        rw [AlgEquiv.apply_symm_apply]
        simp [φ₀]
      have halg : algebraMap (MvPolynomial (Fin (d + 1)) ℂ) A[X] = φ.toRingHom := rfl
      rw [halg, hcomp, ← Polynomial.hom_eval₂ Q ψ.toRingHom Polynomial.C, hQ_ev, map_zero]
    intro p
    change p ∈ S_int
    rw [Polynomial.as_sum_support_C_mul_X_pow p]
    exact S_int.sum_mem fun n _ => S_int.mul_mem (hC_int (p.coeff n)) (S_int.pow_mem hX_int n)
  have hdim_AX : ringKrullDim A[X] = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_injective_isIntegral φ.toRingHom hφ_inj hφ_int,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]
  obtain ⟨d', hd', htr'⟩ := dim_eq_trdeg_of_fg_domain (A := A[X])
  have hd'_eq : d' = d + 1 := by
    rw [hdim_AX] at hd'
    exact_mod_cast hd'.symm
  rw [hd'_eq] at htr'
  exact ⟨hdim_AX, htr'⟩

theorem dehomog_prime_dim {m : ℕ} (k : Fin (m + 1))
    (P : Ideal (MvPolynomial (Fin (m + 1)) ℂ)) [P.IsPrime]
    (hP : IsHomogIdeal P) (hk : MvPolynomial.X k ∉ P)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin (m + 1)) ℂ ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    (P.map (dehomogAlgHom k).toRingHom).IsPrime ∧
      mvZeroLocusCn (P.map (dehomogAlgHom k).toRingHom) =
        {z' : Cn m | Cn.mk (Fin.insertNth k 1 (fun i : Fin m => z' i)) ∈ mvZeroLocusCn P} ∧
      ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ P.map (dehomogAlgHom k).toRingHom) =
        (d : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let S := MvPolynomial (Fin m) ℂ
  let φ := dehomogAlgHom k
  let P_k : Ideal S := P.map φ.toRingHom
  have hPk_prime : P_k.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : φ (1 : R) ∈ P_k := by
        rw [map_one, htop]
        exact Submodule.mem_top
      have h1P := mem_of_dehomogAlgHom_mem_of_isHomogeneous k hP hk
        (MvPolynomial.isHomogeneous_one _ ℂ) h1
      exact ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
    · obtain ⟨da, f, hf_hom, rfl⟩ := exists_homog_lift_dehomog k a
      obtain ⟨db, g, hg_hom, rfl⟩ := exists_homog_lift_dehomog k b
      rw [← map_mul] at hab
      have hfgP := mem_of_dehomogAlgHom_mem_of_isHomogeneous k hP hk (hf_hom.mul hg_hom) hab
      rcases ‹P.IsPrime›.mem_or_mem hfgP with hfP | hgP
      · exact Or.inl (Ideal.mem_map_of_mem φ.toRingHom hfP)
      · exact Or.inr (Ideal.mem_map_of_mem φ.toRingHom hgP)
  have hloc_eq : mvZeroLocusCn P_k =
      {z' : Cn m | Cn.mk (Fin.insertNth k 1 (fun i : Fin m => z' i)) ∈ mvZeroLocusCn P} := by
    ext z'
    simp only [mvZeroLocusCn, Set.mem_ofPred_eq, P_k]
    constructor
    · intro hz f hf
      rw [← eval_dehomogAlgHom k (fun i => z' i) f]
      exact hz (φ f) (Ideal.mem_map_of_mem φ.toRingHom hf)
    · intro hz g hg
      rw [Ideal.mem_map_iff_of_surjective (dehomogAlgHom k).toRingHom (dehomogAlgHom_surjective k)] at hg
      obtain ⟨f, hfP, rfl⟩ := hg
      change MvPolynomial.eval (fun i => z' i) (dehomogAlgHom k f) = 0
      rw [eval_dehomogAlgHom k (fun i => z' i) f]
      exact hz f hfP
  have hdim_eq : ringKrullDim (S ⧸ P_k) = (d : WithBot ℕ∞) := by
    let : P_k.IsPrime := hPk_prime
    let A := S ⧸ P_k
    have : IsDomain A := Ideal.Quotient.isDomain P_k
    let α₀ : R →ₐ[ℂ] S[X] := MvPolynomial.aeval
      (Fin.insertNth k Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X))
    let α : R →ₐ[ℂ] A[X] := (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ P_k)).comp α₀
    have hα₀_hom : ∀ {r : ℕ} {f : R}, f.IsHomogeneous r →
        α₀ f = Polynomial.C (φ f) * Polynomial.X ^ r := by
      intro r f hf
      have hgen : ∀ j : Fin (m + 1),
          α₀ (MvPolynomial.X j) = Polynomial.C (φ (MvPolynomial.X j)) * Polynomial.X := by
        intro j
        rcases eq_or_ne j k with rfl | hne
        · dsimp only [α₀, φ, dehomogAlgHom]
          rw [MvPolynomial.aeval_X]
          simp [Fin.insertNth_apply_same]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          dsimp only [α₀, φ, dehomogAlgHom]
          rw [MvPolynomial.aeval_X]
          simp [Fin.insertNth_apply_succAbove]
      have hmon : ∀ (s : Fin (m + 1) →₀ ℕ) (c : ℂ),
          α₀ (MvPolynomial.monomial s c) =
            Polynomial.C (φ (MvPolynomial.monomial s c)) * Polynomial.X ^ s.degree := by
        intro s c
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]
        simp only [map_pow, hgen, Finsupp.prod]
        have hαC : α₀ (MvPolynomial.C c) = algebraMap ℂ S[X] c := MvPolynomial.aeval_C _ c
        have hφC : φ (MvPolynomial.C c) = algebraMap ℂ S c := MvPolynomial.aeval_C _ c
        have hC_eq : (algebraMap ℂ S[X] c) = Polynomial.C (algebraMap ℂ S c) := by
          rw [IsScalarTower.algebraMap_apply ℂ S S[X], Polynomial.algebraMap_eq]
        rw [hαC, hC_eq, hφC]
        simp_rw [mul_pow]
        simp only [Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
          ← Finsupp.degree_apply, map_mul]
        ring
      conv_lhs => rw [f.as_sum, map_sum]
      conv_rhs => rw [f.as_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_deg : s.degree = r := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp hs (hf.coeff_eq_zero hne)
      rw [hmon s (f.coeff s), hs_deg]
    have hker_α : RingHom.ker α.toRingHom = P := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        rw [← MvPolynomial.sum_homogeneousComponent f]
        refine P.sum_mem fun r hr => ?_
        have hcomp_hom : (MvPolynomial.homogeneousComponent r f).IsHomogeneous r :=
          MvPolynomial.homogeneousComponent_isHomogeneous r f
        have hα_sum : α f = ∑ s ∈ Finset.range (f.totalDegree + 1),
            Polynomial.C (Ideal.Quotient.mk P_k (φ (MvPolynomial.homogeneousComponent s f))) *
              Polynomial.X ^ s := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          change Polynomial.map (Ideal.Quotient.mk P_k)
            (α₀ (MvPolynomial.homogeneousComponent s f)) = _
          rw [hα₀_hom (MvPolynomial.homogeneousComponent_isHomogeneous s f),
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        have hcoeff0 : (α f).coeff r = 0 := by rw [show α f = 0 from hf]; simp
        rw [hα_sum, Polynomial.finsetSum_coeff] at hcoeff0
        simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, hr, ↓reduceIte] at hcoeff0
        have hmem_Pk : φ (MvPolynomial.homogeneousComponent r f) ∈ P_k :=
          Ideal.Quotient.eq_zero_iff_mem.mp hcoeff0
        exact mem_of_dehomogAlgHom_mem_of_isHomogeneous k hP hk hcomp_hom hmem_Pk
      · intro f hf
        rw [RingHom.mem_ker]
        rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        change Polynomial.map (Ideal.Quotient.mk P_k)
          (α₀ (MvPolynomial.homogeneousComponent r f)) = 0
        rw [hα₀_hom (MvPolynomial.homogeneousComponent_isHomogeneous r f),
          Polynomial.map_mul, Polynomial.map_C]
        change Polynomial.C (Ideal.Quotient.mk P_k (φ (MvPolynomial.homogeneousComponent r f))) * _ = 0
        have hzero : Ideal.Quotient.mk P_k (φ (MvPolynomial.homogeneousComponent r f)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.toRingHom (hP f hf r))
        rw [hzero, map_zero, zero_mul]
    let α_bar : R ⧸ P →ₐ[ℂ] A[X] :=
      { toRingHom := Ideal.Quotient.lift P α.toRingHom (le_of_eq hker_α.symm)
        commutes' := fun c => by
          change α (algebraMap ℂ R c) = algebraMap ℂ A[X] c
          exact α.commutes c }
    have hα_bar_inj : Function.Injective α_bar := by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf_ker : f ∈ RingHom.ker α.toRingHom := hx
      rw [hker_α] at hf_ker
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf_ker
    have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    let toF := IsScalarTower.toAlgHom ℂ A[X] (FractionRing A[X])
    let g : R ⧸ P →ₐ[ℂ] FractionRing A[X] := toF.comp α_bar
    have hg_inj : Function.Injective g :=
      (IsFractionRing.injective A[X] (FractionRing A[X])).comp hα_bar_inj
    let Φ : FractionRing (R ⧸ P) →ₐ[ℂ] FractionRing A[X] :=
      IsFractionRing.liftAlgHom hg_inj
    have hΦ_surj : Function.Surjective Φ := by
      have hX_mem : toF Polynomial.X ∈ Set.range Φ := by
        refine ⟨algebraMap (R ⧸ P) _ (Ideal.Quotient.mk P (MvPolynomial.X k)), ?_⟩
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
        change toF (α (MvPolynomial.X k)) = toF Polynomial.X
        dsimp only [α, α₀]
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
        simp
      have hC_mem : ∀ a : A, toF (Polynomial.C a) ∈ Set.range Φ := by
        intro a
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
        induction s using MvPolynomial.induction_on with
        | C c =>
          refine ⟨algebraMap ℂ (FractionRing (R ⧸ P)) c, ?_⟩
          rw [Φ.commutes]
          have hc_eq : Polynomial.C (Ideal.Quotient.mk P_k (MvPolynomial.C c)) =
              algebraMap ℂ A[X] c := by
            rw [← MvPolynomial.algebraMap_eq]
            change Polynomial.C (algebraMap S A (algebraMap ℂ S c)) = _
            rw [← IsScalarTower.algebraMap_apply ℂ S A c, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply ℂ A A[X] c]
          rw [hc_eq, toF.commutes]
        | add s₁ s₂ hs₁ hs₂ =>
          obtain ⟨u₁, hu₁⟩ := hs₁
          obtain ⟨u₂, hu₂⟩ := hs₂
          refine ⟨u₁ + u₂, ?_⟩
          rw [map_add, hu₁, hu₂, ← map_add, ← Polynomial.C_add, ← map_add]
        | mul_X s i ihs =>
          obtain ⟨u, hu⟩ := ihs
          let w_i := algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
            (Ideal.Quotient.mk P (MvPolynomial.X (k.succAbove i)))
          let w_k := algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
            (Ideal.Quotient.mk P (MvPolynomial.X k))
          have hwk_val : Φ w_k = toF Polynomial.X := by
            rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
            change toF (α (MvPolynomial.X k)) = toF Polynomial.X
            dsimp only [α, α₀]
            rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
            simp
          have hwi_val : Φ w_i = toF
              (Polynomial.C (Ideal.Quotient.mk P_k (MvPolynomial.X i)) * Polynomial.X) := by
            rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
            change toF (α (MvPolynomial.X (k.succAbove i))) = _
            dsimp only [α, α₀]
            rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove]
            simp
          have hX_ne : toF Polynomial.X ≠ 0 := by
            intro h0
            have hX0 : (Polynomial.X : A[X]) = 0 :=
              (IsFractionRing.injective A[X] (FractionRing A[X])) (h0.trans (map_zero _).symm)
            exact Polynomial.X_ne_zero hX0
          refine ⟨u * (w_i / w_k), ?_⟩
          rw [map_mul, map_div₀, hu, hwi_val, hwk_val, map_mul,
            mul_div_cancel_right₀ _ hX_ne, ← map_mul, ← Polynomial.C_mul, ← map_mul]
      have hpoly_mem : ∀ q : A[X], toF q ∈ Set.range Φ := by
        intro q
        rw [Polynomial.as_sum_support_C_mul_X_pow q]
        induction q.support using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert n t hn ih =>
          rw [Finset.sum_insert hn, map_add]
          obtain ⟨u₁, hu₁⟩ := hC_mem (q.coeff n)
          obtain ⟨u₂, hu₂⟩ := hX_mem
          obtain ⟨u₃, hu₃⟩ := ih
          refine ⟨u₁ * u₂ ^ n + u₃, ?_⟩
          rw [map_add, map_mul, map_pow, hu₁, hu₂, hu₃, ← map_pow, ← map_mul]
      intro y
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A[X] y
      obtain ⟨ua, hua⟩ := hpoly_mem a
      obtain ⟨ub, hub⟩ := hpoly_mem b
      refine ⟨ua / ub, ?_⟩
      rw [map_div₀, hua, hub]
      rfl
    let e_frac : FractionRing (R ⧸ P) ≃ₐ[ℂ] FractionRing A[X] :=
      AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective, hΦ_surj⟩
    have htr_eq : Algebra.trdeg ℂ (FractionRing (R ⧸ P)) =
        Algebra.trdeg ℂ (FractionRing A[X]) :=
      le_antisymm
        (trdeg_le_of_injective e_frac.toAlgHom e_frac.injective)
        (trdeg_le_of_injective e_frac.symm.toAlgHom e_frac.symm.injective)
    obtain ⟨dP, hdP, htrP⟩ := dim_eq_trdeg_of_fg_domain (A := R ⧸ P)
    obtain ⟨d', hd', _⟩ := dim_eq_trdeg_of_fg_domain (A := A)
    have hAX := ringKrullDim_poly_domain_eq_add_one hd'
    have hdP_eq : dP = d + 1 := by
      rw [hd] at hdP
      exact_mod_cast hdP.symm
    have hcard_eq : ((d + 1 : ℕ) : Cardinal) = ((d' + 1 : ℕ) : Cardinal) := by
      rw [← hdP_eq, ← htrP, htr_eq, hAX.2]
    have hnat_eq : d + 1 = d' + 1 := Nat.cast_injective hcard_eq
    have hd'_eq : d' = d := by omega
    rwa [hd'_eq] at hd'
  exact ⟨hPk_prime, hloc_eq, hdim_eq⟩

/-! ### Private Helpers: Linear Algebra and Elimination for Incidence Image -/

private lemma span_cols_eq_top_of_rows_linearIndependent {m n : ℕ}
    (u : Fin m → Cn n) (hu : LinearIndependent ℂ u) :
    Submodule.span ℂ (Set.range fun k : Fin n => fun i : Fin m => u i k) = ⊤ := by
  classical
  let cols : Fin n → (Fin m → ℂ) := fun k i => u i k
  let W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range cols)
  by_contra hne
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    rw [hbot] at hW'
    exact hne (by simpa using hW'.codisjoint.eq_top)
  obtain ⟨z, hzW', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  have hz_coord : ∃ i₀ : Fin m, z i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz0 (funext hall)
  obtain ⟨i₀, hzi₀⟩ := hz_coord
  let projW' : (Fin m → ℂ) →ₗ[ℂ] W' :=
    (LinearMap.snd ℂ W W').comp (Submodule.prodEquivOfIsCompl W W' hW').symm.toLinearMap
  let ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => (projW' x : Fin m → ℂ) i₀
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hℓ_W : ∀ w ∈ W, ℓ w = 0 := by
    intro w hw
    have hcoe : (w : Fin m → ℂ) = Submodule.prodEquivOfIsCompl W W' hW' (⟨w, hw⟩, 0) := by
      simp [Submodule.coe_prodEquivOfIsCompl']
    have h0 : projW' w = 0 := by
      change ((Submodule.prodEquivOfIsCompl W W' hW').symm w).2 = 0
      rw [hcoe, (Submodule.prodEquivOfIsCompl W W' hW').symm_apply_apply]
    simp [ℓ, h0]
  have hℓ_z : ℓ z ≠ 0 := by
    have hcoe : z = Submodule.prodEquivOfIsCompl W W' hW' (0, ⟨z, hzW'⟩) := by
      simp [Submodule.coe_prodEquivOfIsCompl']
    have hz_proj : projW' z = ⟨z, hzW'⟩ := by
      change ((Submodule.prodEquivOfIsCompl W W' hW').symm z).2 = ⟨z, hzW'⟩
      conv_lhs => rw [hcoe, (Submodule.prodEquivOfIsCompl W W' hW').symm_apply_apply]
    simpa [ℓ, hz_proj] using hzi₀
  let c : Fin m → ℂ := fun i => ℓ (Pi.single i 1)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hℓ_z
    have hz_sum : z = ∑ i : Fin m, z i • Pi.single i (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, show ℓ (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply, mul_zero]
  have hlin : ∑ i : Fin m, c i • u i = 0 := by
    apply Cn.ext
    intro k
    simp only [PiLp.zero_apply]
    have hcol_sum : cols k = ∑ i : Fin m, u i k • Pi.single i (1 : ℂ) := by
      ext i
      simp [cols, Finset.sum_apply, Pi.single_apply]
    have h0 := hℓ_W (cols k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [hcol_sum, map_sum] at h0
    simpa [c, smul_eq_mul, mul_comm] using h0
  exact hc_ne (funext fun i => Fintype.linearIndependent_iff.mp hu c hlin i)

private lemma mem_span_iff_all_minors_zero {m n : ℕ} (v : Fin m → Cn n)
    (hv : LinearIndependent ℂ v) (x : Cn n) :
    x ∈ Submodule.span ℂ (Set.range v) ↔
      ∀ col : Fin (m + 1) → Fin n,
        (Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v x i (col c)).det =
          0 := by
  classical
  constructor
  · intro hx col
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i col_idx =>
        Fin.snoc (α := fun _ => Cn n) v (∑ j : Fin m, c j • v j) i (col col_idx)
    let w : Fin (m + 1) → ℂ := Fin.snoc c (-1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have := congrFun hw0 (Fin.last m)
      simp [w] at this
    have hmul : M.transpose.mulVec w = 0 := by
      ext col_idx
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Pi.zero_apply, Fin.sum_univ_succAbove _ (Fin.last m)]
      have hsnoc_last : w (Fin.last m) = -1 := by simp [w]
      have h2 : Fin.snoc (α := fun _ => Cn n) v (∑ r : Fin m, c r • v r) (Fin.last m)
            (col col_idx) * (-1) =
          - ∑ r : Fin m, c r * v r (col col_idx) := by
        simp [Finset.sum_apply]
      have hcast : ∀ i : Fin m,
          Fin.snoc (α := fun _ => Cn n) v (∑ r : Fin m, c r • v r)
              ((Fin.last m).succAbove i) (col col_idx) *
            w ((Fin.last m).succAbove i) =
          v i (col col_idx) * c i := by
        intro i
        have hidx : (Fin.last m).succAbove i = Fin.castSucc i := by
          simp [Fin.succAbove, Fin.castSucc_lt_last]
        rw [hidx]
        simp [w]
      simp_rw [hcast]
      rw [hsnoc_last, h2]
      simp_rw [mul_comm (v _ _) (c _)]
      ring
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩
  · intro hall
    by_contra hx
    let u : Fin (m + 1) → Cn n := Fin.snoc (α := fun _ => Cn n) v x
    have hu : LinearIndependent ℂ u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      have hlast0 : c (Fin.last m) = 0 := by
        by_contra hne
        have hx_eq : x = ∑ j : Fin m, (-(c (Fin.last m))⁻¹ * c (Fin.castSucc j)) • v j := by
          have h1 : c (Fin.last m) • x = - ∑ j : Fin m, c (Fin.castSucc j) • v j := by
            rw [eq_neg_iff_add_eq_zero, add_comm]
            simp [u] at hc
            exact hc
          calc x = (c (Fin.last m))⁻¹ • (c (Fin.last m) • x) := by
                rw [inv_smul_smul₀ hne]
            _ = (c (Fin.last m))⁻¹ • (- ∑ j : Fin m, c (Fin.castSucc j) • v j) := by rw [h1]
            _ = ∑ j : Fin m, (-(c (Fin.last m))⁻¹ * c (Fin.castSucc j)) • v j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_smul, neg_mul, neg_smul]
        exact hx (hx_eq ▸ Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last, hlast0, zero_smul, add_zero] at hc
      intro i
      refine Fin.lastCases hlast0 (fun j => ?_) i
      exact Fintype.linearIndependent_iff.mp hv (fun j => c (Fin.castSucc j)) hc j
    let cols : Fin n → (Fin (m + 1) → ℂ) := fun k i => u i k
    have hspan : Submodule.span ℂ (Set.range cols) = ⊤ :=
      span_cols_eq_top_of_rows_linearIndependent u hu
    obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ cols
    have : Finite κ := Finite.of_injective a ha_inj
    let : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = Fintype.card (Fin (m + 1)) := by
      rw [← finrank_span_eq_card ha_li, ha_span, hspan, finrank_top, Module.finrank_pi ℂ]
    let e : Fin (m + 1) ≃ κ := Fintype.equivOfCardEq hcard.symm
    let col : Fin (m + 1) → Fin n := fun c => a (e c)
    have hcol_li : LinearIndependent ℂ (fun c : Fin (m + 1) => cols (col c)) :=
      ha_li.comp e e.injective
    have hdet0 := hall col
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v x i (col c)
    obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 : ∑ c : Fin (m + 1), w c • cols (col c) = 0 := by
      ext i
      have hi := congrFun hmul i
      simpa [M, cols, Matrix.mulVec, dotProduct, u, mul_comm] using hi
    exact hw_ne (funext fun c => Fintype.linearIndependent_iff.mp hcol_li w hsum0 c)

theorem incidence_image_closed_proj {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y) :
    ProjectiveGeneric.IsZariskiClosed
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} := by
  classical
  let _ := hm1
  by_cases hmn_eq : m = n
  · subst hmn_eq
    have htop : ∀ S : Gr m m, projOfSet (S : Set (Cn m)) = Set.univ := fun S => by
      have hS : S.subspace = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [S.finrank_eq]; simp [Cn])
      ext y
      have hy_sub : y.rep ∈ (S : Set (Cn m)) := by
        change y.rep ∈ S.subspace
        rw [hS]
        trivial
      exact ⟨fun _ => trivial, fun _ => ⟨y.rep, y.rep_nonzero, hy_sub, y.mk_rep⟩⟩
    by_cases hY_ne : Y.Nonempty
    · have heq : {S : Gr m m | (projOfSet (S : Set (Cn m)) ∩ Y).Nonempty} = Set.univ := by
        ext S
        simp [htop S, hY_ne]
      rw [heq]
      exact ProjectiveGeneric.isZariskiClosed_univ m m
    · rw [Set.not_nonempty_iff_eq_empty] at hY_ne
      have heq : {S : Gr m m | (projOfSet (S : Set (Cn m)) ∩ Y).Nonempty} = ∅ := by
        ext S; simp [hY_ne]
      rw [heq]
      exact ProjectiveGeneric.isZariskiClosed_empty m m
  · obtain ⟨kY, P_Y, d_Y, hP_hom, hY_eq⟩ := (isProjectiveAlgebraicSet_iff_eval_rep_zero Y).mp hY
    let Idx := Fin kY ⊕ (Fin (m + 1) → Fin n)
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let lw : Fin n ⊕ (Fin m × Fin n) → ℕ := Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)
    let minorMat : (Fin (m + 1) → Fin n) →
        Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ) :=
      fun col => Matrix.of fun i c =>
        Fin.snoc (α := fun _ => MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ)
          (fun j : Fin m => MvPolynomial.X (Sum.inr (j, col c)))
          (MvPolynomial.X (Sum.inl (col c))) i
    let F_idx : Idx → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ := fun idx =>
      match idx with
      | Sum.inl a => MvPolynomial.rename Sum.inl (P_Y a)
      | Sum.inr col => (minorMat col).det
    let d_idx : Idx → ℕ := fun idx =>
      match idx with
      | Sum.inl a => d_Y a
      | Sum.inr _ => 1
    let F : Fin (Fintype.card Idx) → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ :=
      fun idx => F_idx (eIdx.symm idx)
    let d : Fin (Fintype.card Idx) → ℕ := fun idx => d_idx (eIdx.symm idx)
    have hF_hom : ∀ idx, (F idx).IsWeightedHomogeneous lw (d idx) := by
      intro idx
      rcases hidx : eIdx.symm idx with a | col
      · simp only [F, d, F_idx, d_idx, hidx]
        have hPa : (P_Y a).IsWeightedHomogeneous 1 (d_Y a) := hP_hom a
        generalize hq : P_Y a = q at hPa
        clear hq
        induction hPa using MvPolynomial.IsWeightedHomogeneous.induction_on with
        | zero => simp [MvPolynomial.isWeightedHomogeneous_zero]
        | add p q _ _ ihp ihq => rw [map_add]; exact ihp.add ihq
        | monomial s r hs =>
          rw [MvPolynomial.rename_monomial]
          refine MvPolynomial.isWeightedHomogeneous_monomial lw _ r ?_
          rw [Finsupp.weight_apply,
            Finsupp.sum_mapDomain_index (fun a => zero_smul ℕ (lw a))
              (fun a b₁ b₂ => add_smul b₁ b₂ (lw a))]
          rw [← hs, Finsupp.weight_apply]
          simp [lw, Finsupp.sum]
      · simp only [F, d, F_idx, d_idx, hidx]
        rw [Matrix.det_apply]
        refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun σ _ => ?_
        let i₀ : Fin (m + 1) := σ.symm (Fin.last m)
        have hprod : (∏ i : Fin (m + 1), (minorMat col) (σ i) i).IsWeightedHomogeneous lw 1 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hfirst : ((minorMat col) (σ i₀) i₀).IsWeightedHomogeneous lw 1 := by
            have hσi : σ i₀ = Fin.last m := Equiv.apply_symm_apply σ (Fin.last m)
            simp only [minorMat, Matrix.of_apply, hσi, Fin.snoc_last]
            exact MvPolynomial.isWeightedHomogeneous_X ℂ lw (Sum.inl (col i₀))
          have hrest : (∏ i ∈ Finset.univ.erase i₀, (minorMat col) (σ i) i).IsWeightedHomogeneous
              lw 0 := by
            rw [show (0 : ℕ) = ∑ i ∈ Finset.univ.erase i₀, (0 : ℕ) by simp]
            refine MvPolynomial.IsWeightedHomogeneous.prod (Finset.univ.erase i₀)
              (fun i => (minorMat col) (σ i) i) (fun _ => 0) fun i hi => ?_
            have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            have hσ_ne : σ i ≠ Fin.last m := fun h =>
              hi_ne (σ.injective (h.trans (Equiv.apply_symm_apply σ (Fin.last m)).symm))
            obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hσ_ne
            simp only [minorMat, Matrix.of_apply, ← hj, Fin.snoc_castSucc]
            exact MvPolynomial.isWeightedHomogeneous_X ℂ lw (Sum.inr (j, col i))
          simpa using hfirst.mul hrest
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
        · simpa [hsign] using hprod
        · simpa [hsign] using hprod.neg
    refine projective_elimination_closed_gr F d hF_hom _ fun S v hv hvS => ?_
    have hspan : Submodule.span ℂ (Set.range v) = S.subspace := span_range_frame_eq S hv hvS
    have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
      fun c _ z hz => S.subspace.smul_mem c hz
    constructor
    · rintro ⟨y, hyS, hyY⟩
      refine ⟨y, fun idx => ?_⟩
      have hy_sub : y.rep ∈ Submodule.span ℂ (Set.range v) := by
        rw [hspan]; exact (mem_projOfSet_of_cone hcone y).mp hyS
      have hy_evalY : ∀ a : Fin kY, MvPolynomial.eval (fun j => y.rep j) (P_Y a) = 0 := by
        rw [hY_eq] at hyY; exact hyY
      dsimp only [F]
      rcases eIdx.symm idx with a | col
      · simp only [F_idx, MvPolynomial.eval_rename]
        have hcomp : (Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2)) ∘
            Sum.inl = fun i => y.rep i := rfl
        rw [hcomp]
        exact hy_evalY a
      · simp only [F_idx]
        let ev : MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ →+* ℂ :=
          MvPolynomial.eval (Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2))
        change ev (minorMat col).det = 0
        rw [RingHom.map_det]
        change ((minorMat col).map ev).det = 0
        have hmat_eq : (minorMat col).map ev =
            Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v y.rep i (col c) := by
          ext i c
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [minorMat, ev]
        rw [hmat_eq]
        exact (mem_span_iff_all_minors_zero v hv y.rep).mp hy_sub col
    · rintro ⟨y, hy⟩
      have hy_Y : y ∈ Y := by
        rw [hY_eq]
        intro a
        have ha := hy (eIdx (Sum.inl a))
        simp only [F, Equiv.symm_apply_apply, F_idx, MvPolynomial.eval_rename] at ha
        exact ha
      have hy_S : y ∈ projOfSet (S : Set (Cn n)) := by
        rw [mem_projOfSet_of_cone hcone]
        change y.rep ∈ S.subspace
        rw [← hspan, mem_span_iff_all_minors_zero v hv]
        intro col
        have hcol := hy (eIdx (Sum.inr col))
        simp only [F, Equiv.symm_apply_apply, F_idx] at hcol
        let ev : MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ →+* ℂ :=
          MvPolynomial.eval (Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2))
        change ev (minorMat col).det = 0 at hcol
        rw [RingHom.map_det] at hcol
        change ((minorMat col).map ev).det = 0 at hcol
        have hmat_eq : (minorMat col).map ev =
            Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v y.rep i (col c) := by
          ext i c
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [minorMat, ev]
        rwa [← hmat_eq]
      exact ⟨y, hy_S, hy_Y⟩

/-! ### Private Helpers: Vanishing Ideal, Minimal Primes, and Affine Incidence Components -/

private lemma mvZeroLocusCn_radical' {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    mvZeroLocusCn I.radical = mvZeroLocusCn I := by
  ext z
  simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
  refine ⟨fun hz f hf => hz f (Ideal.le_radical hf), fun hz f ⟨m, hm⟩ => ?_⟩
  have hpow0 : MvPolynomial.eval (fun j => z j) f ^ m = 0 := by
    rw [← map_pow]
    exact hz (f ^ m) hm
  exact eq_zero_of_pow_eq_zero hpow0

private lemma mvZeroLocusCn_sInf_eq_biUnion' {n : ℕ}
    {S : Set (Ideal (MvPolynomial (Fin n) ℂ))} (hS_fin : S.Finite) :
    mvZeroLocusCn (sInf S) = ⋃ P ∈ S, mvZeroLocusCn P := by
  classical
  ext z
  constructor
  · intro hz
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hpoly : ∀ P : S, ∃ f ∈ P.1, MvPolynomial.eval (fun j => z j) f ≠ 0 := fun ⟨P, hP⟩ => by
      by_contra hall
      push Not at hall
      exact hnot P hP hall
    let prod_f : MvPolynomial (Fin n) ℂ :=
      ∏ P ∈ hS_fin.toFinset.attach, (hpoly ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩).choose
    have hmem_sInf : prod_f ∈ sInf S := by
      rw [Ideal.mem_sInf]
      intro Q hQ
      let Q' : hS_fin.toFinset := ⟨Q, hS_fin.mem_toFinset.mpr hQ⟩
      have hmem_att : Q' ∈ hS_fin.toFinset.attach := Finset.mem_attach _ _
      dsimp [prod_f]
      rw [← Finset.mul_prod_erase _ _ hmem_att]
      exact Q.mul_mem_right _ (hpoly ⟨Q, hQ⟩).choose_spec.1
    have hev0 := hz prod_f hmem_sInf
    dsimp [prod_f] at hev0
    rw [map_prod, Finset.prod_eq_zero_iff] at hev0
    obtain ⟨P, _, hP0⟩ := hev0
    exact (hpoly ⟨P.1, hS_fin.mem_toFinset.mp P.2⟩).choose_spec.2 hP0
  · intro hz f hf
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨P, hP, hzP⟩ := hz
    exact hzP f ((Ideal.mem_sInf.mp hf) hP)

private lemma affineVanishingIdeal_mvZeroLocusCn' {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    affineVanishingIdeal (mvZeroLocusCn I) = I.radical := by
  have hloc : {x : Fin n → ℂ | Cn.mk x ∈ mvZeroLocusCn I} = MvPolynomial.zeroLocus ℂ I := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    simp only [mvZeroLocusCn, Set.mem_ofPred_eq, MvPolynomial.aeval_def, Algebra.algebraMap_self,
      MvPolynomial.eval₂_id]
  rw [affineVanishingIdeal, hloc, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

private lemma cone_eq_biUnion_minimalPrimes' {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) :
    insert (0 : Cn n) (affineCone Y) =
      ⋃ P ∈ (coneVanishingIdeal Y).minimalPrimes, mvZeroLocusCn P := by
  have hrad : (coneVanishingIdeal Y).radical = coneVanishingIdeal Y := by
    apply le_antisymm _ Ideal.le_radical
    intro f ⟨m, hm⟩
    unfold coneVanishingIdeal affineVanishingIdeal at hm ⊢
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hm ⊢
    intro x hx
    have hxm := hm x hx
    rw [map_pow] at hxm
    exact eq_zero_of_pow_eq_zero hxm
  have hcone_loc : mvZeroLocusCn (coneVanishingIdeal Y) = insert (0 : Cn n) (affineCone Y) := by
    obtain ⟨k, P, _, _, hXeq⟩ := hY.isHomogAlgebraicSet_insert_zero_affineCone
    ext z
    constructor
    · intro hz
      rw [hXeq]
      intro i
      refine hz (P i) ?_
      unfold coneVanishingIdeal affineVanishingIdeal
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [hXeq] at hx
      simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hx i
    · intro hz f hf
      unfold coneVanishingIdeal affineVanishingIdeal at hf
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
      simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
        hf (fun j => z j) (by simpa using hz)
  let S := (coneVanishingIdeal Y).minimalPrimes
  have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  conv_lhs => rw [← hcone_loc, ← hrad, ← Ideal.sInf_minimalPrimes]
  exact mvZeroLocusCn_sInf_eq_biUnion' hS_fin

private lemma one_le_dim_of_X_not_mem_homogPrime {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) ℂ)} [hPp : P.IsPrime]
    (hP : IsHomogIdeal P) {k : Fin n} (hk : MvPolynomial.X k ∉ P)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞)) :
    1 ≤ d := by
  by_contra hlt
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨ψ, _, hint⟩ := noether_normalization_fg_domain hd
  have halg_int : ∀ x : MvPolynomial (Fin n) ℂ ⧸ P,
      ∃ Q : Polynomial ℂ, Q.Monic ∧ Q.eval₂ (algebraMap ℂ _) x = 0 := by
    intro x
    obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint x
    let e0 : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ℂ := (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toAlgHom
    refine ⟨Q.map e0.toRingHom, hQ_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ P)).comp e0.toRingHom = ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [e0]
      · intro i; exact Fin.elim0 i
    rwa [hcomp]
  obtain ⟨Q, hQ_monic, hQ_ev⟩ := halg_int (Ideal.Quotient.mk P (MvPolynomial.X k))
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  rw [hsplit.eq_prod_roots_of_monic hQ_monic, Polynomial.eval₂_multiset_prod] at hQ_ev
  have : IsDomain (MvPolynomial (Fin n) ℂ ⧸ P) := Ideal.Quotient.isDomain P
  have hex : ∃ r ∈ Q.roots,
      Ideal.Quotient.mk P (MvPolynomial.X k) - algebraMap ℂ _ r = 0 := by
    simp only [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hQ_ev
    obtain ⟨_, ⟨r, hr, rfl⟩, h0⟩ := hQ_ev
    exact ⟨r, hr, by simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] using h0⟩
  obtain ⟨r, _, hr⟩ := hex
  have hmem : MvPolynomial.X k - MvPolynomial.C r ∈ P := by
    change Ideal.Quotient.mk P (MvPolynomial.X k) - Ideal.Quotient.mk P (MvPolynomial.C r) = 0 at hr
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact hr
  have h0_mem : MvPolynomial.homogeneousComponent 0 (MvPolynomial.X k - MvPolynomial.C r) ∈ P :=
    hP _ hmem 0
  have hcomp0 : MvPolynomial.homogeneousComponent 0 (MvPolynomial.X k - MvPolynomial.C r) =
      -MvPolynomial.C r := by
    rw [map_sub, MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_X (R := ℂ) k),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) r)]
    simp
  rw [hcomp0, P.neg_mem_iff] at h0_mem
  have hr0 : r = 0 := by
    by_contra hr_ne
    exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h0_mem ((IsUnit.mk0 r hr_ne).map MvPolynomial.C))
  rw [hr0, map_zero, sub_zero] at hmem
  exact hk hmem

private lemma insertCoord_apply_self {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) :
    insertCoord k c z' k = c := by
  simp [insertCoord, Fin.insertNth_apply_same]

private lemma insertCoord_linear_decomp {n : ℕ} (k : Fin n) (z' : Cn (n - 1)) :
    insertCoord k 1 z' = insertCoord k 1 0 + insertCoord k 0 z' := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext
  intro j
  simp only [insertCoord, PiLp.add_apply, Cn.mk_apply]
  rcases eq_or_ne (e j) (e k) with hjk | hne
  · have hj : j = k := e.injective hjk
    subst hj
    simp
  · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
    have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
        (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
    rw [heq]
    simp

private noncomputable def insertZeroLin {n : ℕ} (k : Fin n) : Cn (n - 1) →ₗ[ℂ] Cn n where
  toFun := insertCoord k 0
  map_add' z₁ z₂ := by
    let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
    apply Cn.ext
    intro j
    simp only [insertCoord, PiLp.add_apply, Cn.mk_apply]
    rcases eq_or_ne (e j) (e k) with hjk | hne
    · have hj : j = k := e.injective hjk
      subst hj
      simp
    · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
      have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
          (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
      rw [heq]
      simp
  map_smul' c z := by
    let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
    apply Cn.ext
    intro j
    simp only [insertCoord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Cn.mk_apply]
    rcases eq_or_ne (e j) (e k) with hjk | hne
    · have hj : j = k := e.injective hjk
      subst hj
      simp
    · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
      have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
          (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
      rw [heq]
      simp

private noncomputable def evalFirstChartAlgHom {M N : ℕ} (a : Fin M → ℂ) :
    MvPolynomial (Fin M ⊕ Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
  MvPolynomial.aeval (Sum.elim (fun idx => MvPolynomial.C (a idx)) MvPolynomial.X)

private lemma ker_evalFirstChartAlgHom {M N : ℕ} (a : Fin M → ℂ) :
    RingHom.ker (evalFirstChartAlgHom (N := N) a).toRingHom =
      (RingHom.ker (MvPolynomial.eval a)).map
        (MvPolynomial.rename (Sum.inl : Fin M → Fin M ⊕ Fin N)).toRingHom := by
  let 𝔭 : Ideal (MvPolynomial (Fin M) ℂ) := RingHom.ker (MvPolynomial.eval a)
  let J : Ideal (MvPolynomial (Fin M ⊕ Fin N) ℂ) := 𝔭.map (MvPolynomial.rename Sum.inl).toRingHom
  apply le_antisymm
  · have hdiff : ∀ f : MvPolynomial (Fin M ⊕ Fin N) ℂ,
        f - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom (N := N) a f) ∈ J := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        simp [evalFirstChartAlgHom]
      | add f₁ f₂ hf₁ hf₂ =>
        have heq : (f₁ + f₂) - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a (f₁ + f₂)) =
            (f₁ - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a f₁)) +
              (f₂ - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a f₂)) := by
          simp only [map_add]; ring
        rw [heq]
        exact J.add_mem hf₁ hf₂
      | mul_X f x ihf =>
        rcases x with idx | j
        · have heq : f * MvPolynomial.X (Sum.inl idx) -
              MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a (f * MvPolynomial.X (Sum.inl idx))) =
              (f - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a f)) *
                MvPolynomial.X (Sum.inl idx) +
              MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a f) *
                MvPolynomial.rename Sum.inl (MvPolynomial.X idx - MvPolynomial.C (a idx)) := by
            simp only [map_mul, map_sub, evalFirstChartAlgHom, MvPolynomial.aeval_X, Sum.elim_inl,
              MvPolynomial.rename_X, MvPolynomial.rename_C]
            ring
          rw [heq]
          have hmem : MvPolynomial.X idx - MvPolynomial.C (a idx) ∈ 𝔭 := by
            simp [𝔭, RingHom.mem_ker]
          exact J.add_mem (J.mul_mem_right _ ihf) (J.mul_mem_left _ (Ideal.mem_map_of_mem _ hmem))
        · have heq : f * MvPolynomial.X (Sum.inr j) -
              MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a (f * MvPolynomial.X (Sum.inr j))) =
              (f - MvPolynomial.rename Sum.inr (evalFirstChartAlgHom a f)) *
                MvPolynomial.X (Sum.inr j) := by
            simp only [map_mul, evalFirstChartAlgHom, MvPolynomial.aeval_X, Sum.elim_inr,
              MvPolynomial.rename_X]
            ring
          rw [heq]
          exact J.mul_mem_right _ ihf
    intro f hf
    rw [RingHom.mem_ker] at hf
    change evalFirstChartAlgHom a f = 0 at hf
    have hd := hdiff f
    rw [hf, map_zero, sub_zero] at hd
    exact hd
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change evalFirstChartAlgHom a (MvPolynomial.rename Sum.inl g) = 0
    have hcomp : (evalFirstChartAlgHom (N := N) a).comp (renameAlgHom ℂ Sum.inl) =
        (Algebra.ofId ℂ (MvPolynomial (Fin N) ℂ)).comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro idx
      simp [evalFirstChartAlgHom, renameAlgHom]
    have hval := AlgHom.congr_fun hcomp g
    simp only [AlgHom.coe_comp, Function.comp_apply, renameAlgHom_apply] at hval
    rw [hval]
    have hg0 : MvPolynomial.eval a g = 0 := hg
    simp [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id, hg0]

private lemma evalFirstChartAlgHom_surjective {M N : ℕ} (a : Fin M → ℂ) :
    Function.Surjective (evalFirstChartAlgHom (N := N) a) := by
  have hcomp : (evalFirstChartAlgHom (N := N) a).comp (renameAlgHom ℂ Sum.inr) =
      AlgHom.id ℂ (MvPolynomial (Fin N) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [evalFirstChartAlgHom, renameAlgHom]
  exact Function.RightInverse.surjective fun g => AlgHom.congr_fun hcomp g

private lemma quotient_away_fractionRing_equiv {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (u : A) (hu : u ≠ 0) :
    Nonempty (FractionRing A ≃ₐ[ℂ] FractionRing (Localization.Away u)) := by
  let A_u := Localization.Away u
  have hAu_sub : Submonoid.powers u ≤ nonZeroDivisors A := by
    rintro _ ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero k hu
  have : IsDomain A_u := IsLocalization.isDomain_localization hAu_sub
  have hinj_loc : Function.Injective (algebraMap A A_u) :=
    IsLocalization.injective A_u hAu_sub
  let g : A →ₐ[ℂ] FractionRing A_u :=
    (IsScalarTower.toAlgHom ℂ A_u (FractionRing A_u)).comp (IsScalarTower.toAlgHom ℂ A A_u)
  have hg_inj : Function.Injective g := (IsFractionRing.injective A_u _).comp hinj_loc
  let Φ : FractionRing A →ₐ[ℂ] FractionRing A_u := IsFractionRing.liftAlgHom hg_inj
  have hsurj : Function.Surjective Φ := by
    have hAu_mem : ∀ y : A_u, algebraMap A_u (FractionRing A_u) y ∈ Set.range Φ := by
      intro y
      let r := (IsLocalization.Away.sec u y).1
      let t := (IsLocalization.Away.sec u y).2
      have hsec : y * algebraMap A A_u (u ^ t) = algebraMap A A_u r :=
        IsLocalization.Away.sec_spec u y
      have hut : algebraMap A_u (FractionRing A_u) (algebraMap A A_u (u ^ t)) ≠ 0 := by
        intro h0
        have h1 := (IsFractionRing.injective A_u _) (h0.trans (map_zero _).symm)
        have h2 := hinj_loc (h1.trans (map_zero _).symm)
        exact pow_ne_zero t hu h2
      refine ⟨algebraMap A (FractionRing A) r / algebraMap A (FractionRing A) (u ^ t), ?_⟩
      rw [map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
        IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      change algebraMap A_u (FractionRing A_u) (algebraMap A A_u r) /
          algebraMap A_u (FractionRing A_u) (algebraMap A A_u (u ^ t)) = _
      rw [← hsec, map_mul, mul_div_cancel_right₀ _ hut]
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A_u z
    obtain ⟨ua, hua⟩ := hAu_mem a
    obtain ⟨ub, hub⟩ := hAu_mem b
    refine ⟨ua / ub, ?_⟩
    rw [map_div₀, hua, hub]
  exact ⟨AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective, hsurj⟩⟩

private lemma mvPoly_domain_trdeg {K δ : ℕ} {A_base : Type*} [CommRing A_base] [IsDomain A_base]
    [Algebra ℂ A_base] [Algebra.FiniteType ℂ A_base]
    (hdim : ringKrullDim A_base = (δ : WithBot ℕ∞)) :
    Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin K) A_base)) = ((δ + K : ℕ) : Cardinal) := by
  let D := MvPolynomial (Fin K) A_base
  obtain ⟨ψ, hinj, hint⟩ := noether_normalization_fg_domain hdim
  let φ₀ : MvPolynomial (Fin K) (MvPolynomial (Fin δ) ℂ) →ₐ[ℂ] D :=
    { toRingHom := MvPolynomial.map ψ.toRingHom
      commutes' := fun c => by
        change MvPolynomial.map ψ.toRingHom
            (MvPolynomial.C (algebraMap ℂ (MvPolynomial (Fin δ) ℂ) c)) =
          MvPolynomial.C (algebraMap ℂ A_base c)
        rw [MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (ψ.commutes c) }
  let e_sum := MvPolynomial.sumAlgEquiv ℂ (Fin K) (Fin δ)
  let e_fin := (MvPolynomial.renameEquiv ℂ (finSumFinEquiv.trans (finCongr (Nat.add_comm K δ)))).symm
  let φ : MvPolynomial (Fin (δ + K)) ℂ →ₐ[ℂ] D := φ₀.comp (e_sum.toAlgHom.comp e_fin.toAlgHom)
  have hφ_inj : Function.Injective φ :=
    (MvPolynomial.map_injective _ hinj).comp (e_sum.injective.comp e_fin.injective)
  have hφ_int : φ.toRingHom.IsIntegral := by
    let : Algebra (MvPolynomial (Fin (δ + K)) ℂ) D := φ.toRingHom.toAlgebra
    let S_int := integralClosure (MvPolynomial (Fin (δ + K)) ℂ) D
    have hX_int : ∀ i : Fin K, (MvPolynomial.X i : D) ∈ S_int := by
      intro i
      let idx := (finSumFinEquiv.trans (finCongr (Nat.add_comm K δ))) (Sum.inl i)
      have hX_eq : (MvPolynomial.X i : D) = φ (MvPolynomial.X idx) := by
        simp [φ, φ₀, e_sum, e_fin, idx]
        change MvPolynomial.X i = MvPolynomial.map ψ.toRingHom (MvPolynomial.X i)
        rw [MvPolynomial.map_X]
      rw [hX_eq]
      exact algebraMap_mem _ _
    have hC_int : ∀ a : A_base, (MvPolynomial.C a : D) ∈ S_int := by
      intro a
      rw [mem_integralClosure_iff]
      obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint a
      let liftC : MvPolynomial (Fin δ) ℂ →+* MvPolynomial (Fin (δ + K)) ℂ :=
        e_fin.symm.toRingHom.comp (e_sum.symm.toRingHom.comp MvPolynomial.C)
      refine ⟨Q.map liftC, hQ_monic.map liftC, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : φ.toRingHom.comp liftC = MvPolynomial.C.comp ψ.toRingHom := by
        apply RingHom.ext
        intro r
        change φ₀ (e_sum (e_fin (e_fin.symm (e_sum.symm (MvPolynomial.C r))))) =
          MvPolynomial.C (ψ r)
        rw [e_fin.apply_symm_apply, e_sum.apply_symm_apply]
        change MvPolynomial.map ψ.toRingHom (MvPolynomial.C r) = MvPolynomial.C (ψ r)
        rw [MvPolynomial.map_C]
        rfl
      have halg : algebraMap (MvPolynomial (Fin (δ + K)) ℂ) D = φ.toRingHom := rfl
      rw [halg, hcomp, ← Polynomial.hom_eval₂ Q ψ.toRingHom MvPolynomial.C, hQ_ev, map_zero]
    intro p
    change p ∈ S_int
    rw [p.as_sum]
    refine S_int.sum_mem fun α _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    exact S_int.mul_mem (hC_int (p.coeff α))
      (S_int.prod_mem fun i _ => S_int.pow_mem (hX_int i) (α i))
  have hdim_D : ringKrullDim D = ((δ + K : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_injective_isIntegral φ.toRingHom hφ_inj hφ_int,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]
  obtain ⟨d', hd', htr'⟩ := dim_eq_trdeg_of_fg_domain (A := D)
  have hd'_eq : d' = δ + K := by
    rw [hdim_D] at hd'
    exact_mod_cast hd'.symm
  rwa [← hd'_eq]

private noncomputable def incidenceIdeal {m n : ℕ} (hmn : m < n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace)
    (k : Fin n) (P_i : Ideal (MvPolynomial (Fin n) ℂ)) :
    Ideal (MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ) :=
  let e_n : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  let P_i' := P_i.map (MvPolynomial.renameEquiv ℂ e_n).toRingHom
  let P_ik := P_i'.map (dehomogAlgHom (e_n k)).toRingHom
  let πP := complProjP hPQ
  let πQ := complProjQ hPQ
  let L_P : Fin m → MvPolynomial (Fin (n - 1)) ℂ := fun r =>
    MvPolynomial.C (bP.repr (πP (insertCoord k 1 0)) r) +
      linearFormMvPoly ((bP.coord r).comp (πP.comp (insertZeroLin k)))
  let L_Q : Fin (n - m) → MvPolynomial (Fin (n - 1)) ℂ := fun s =>
    MvPolynomial.C (bQ.repr (πQ (insertCoord k 1 0)) s) +
      linearFormMvPoly ((bQ.coord s).comp (πQ.comp (insertZeroLin k)))
  let incEq : Fin (n - m) → MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ := fun s =>
    MvPolynomial.rename Sum.inr (L_Q s) -
      ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s))) *
        MvPolynomial.rename Sum.inr (L_P r)
  let _ := hmn
  P_ik.map (MvPolynomial.rename (Sum.inr : Fin (n - 1) → Fin (m * (n - m)) ⊕ Fin (n - 1))).toRingHom ⊔
    Ideal.span (Set.range incEq)

private lemma incidenceIdeal_zeroLocus_iff {m n : ℕ} (hmn : m < n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace)
    (k : Fin n) (P_i : Ideal (MvPolynomial (Fin n) ℂ))
    (A : P →L[ℂ] Q.subspace) (z' : Cn (n - 1)) :
    (∀ f ∈ incidenceIdeal hmn Q P hPQ bP bQ k P_i,
      MvPolynomial.eval
        (Sum.elim (fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx)
          (fun j => z' j)) f = 0) ↔
      insertCoord k 1 z' ∈ mvZeroLocusCn P_i ∧
        complProjQ hPQ (insertCoord k 1 z') = A (complProjP hPQ (insertCoord k 1 z')) := by
  classical
  let e_n : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  let P_i' := P_i.map (MvPolynomial.renameEquiv ℂ e_n).toRingHom
  let P_ik := P_i'.map (dehomogAlgHom (e_n k)).toRingHom
  let πP := complProjP hPQ
  let πQ := complProjQ hPQ
  let L_P : Fin m → MvPolynomial (Fin (n - 1)) ℂ := fun r =>
    MvPolynomial.C (bP.repr (πP (insertCoord k 1 0)) r) +
      linearFormMvPoly ((bP.coord r).comp (πP.comp (insertZeroLin k)))
  let L_Q : Fin (n - m) → MvPolynomial (Fin (n - 1)) ℂ := fun s =>
    MvPolynomial.C (bQ.repr (πQ (insertCoord k 1 0)) s) +
      linearFormMvPoly ((bQ.coord s).comp (πQ.comp (insertZeroLin k)))
  let a : Fin (m * (n - m)) → ℂ :=
    fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx
  have hLP_eval : ∀ r : Fin m,
      MvPolynomial.eval (fun j => z' j) (L_P r) = bP.repr (πP (insertCoord k 1 z')) r := by
    intro r
    simp only [L_P, map_add, MvPolynomial.eval_C, eval_linearFormMvPoly, LinearMap.comp_apply,
      Module.Basis.coord_apply, insertZeroLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [insertCoord_linear_decomp k z', map_add, map_add, Finsupp.coe_add, Pi.add_apply]
  have hLQ_eval : ∀ s : Fin (n - m),
      MvPolynomial.eval (fun j => z' j) (L_Q s) = bQ.repr (πQ (insertCoord k 1 z')) s := by
    intro s
    simp only [L_Q, map_add, MvPolynomial.eval_C, eval_linearFormMvPoly, LinearMap.comp_apply,
      Module.Basis.coord_apply, insertZeroLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [insertCoord_linear_decomp k z', map_add, map_add, Finsupp.coe_add, Pi.add_apply]
  have hA_eval : ∀ s : Fin (n - m),
      (∑ r : Fin m, a (finProdFinEquiv (r, s)) * bP.repr (πP (insertCoord k 1 z')) r) =
        bQ.repr (A (πP (insertCoord k 1 z'))) s := by
    intro s
    have hsum : πP (insertCoord k 1 z') =
        ∑ r : Fin m, bP.repr (πP (insertCoord k 1 z')) r • bP r :=
      (bP.sum_repr (πP (insertCoord k 1 z'))).symm
    conv_rhs => rw [hsum, map_sum]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show a (finProdFinEquiv (r, s)) = bQ.repr (A (bP r)) s from
      chartHomBasis_repr_apply hmn.le Q P hPQ bP bQ A r s, mul_comm]
  have hP_ik_iff : (∀ g ∈ P_ik, MvPolynomial.eval (fun j => z' j) g = 0) ↔
      insertCoord k 1 z' ∈ mvZeroLocusCn P_i := by
    constructor
    · intro hz f hf
      have hf' : (MvPolynomial.renameEquiv ℂ e_n) f ∈ P_i' :=
        Ideal.mem_map_of_mem _ hf
      have hf'' := hz _ (Ideal.mem_map_of_mem (dehomogAlgHom (e_n k)).toRingHom hf')
      change MvPolynomial.eval (fun j => z' j)
        (dehomogAlgHom (e_n k) ((MvPolynomial.renameEquiv ℂ e_n) f)) = 0 at hf''
      rw [eval_dehomogAlgHom (e_n k) (fun j => z' j)] at hf''
      change MvPolynomial.eval (Fin.insertNth (e_n k) (1 : ℂ) (fun j => z' j))
        (MvPolynomial.rename e_n f) = 0 at hf''
      rw [MvPolynomial.eval_rename] at hf''
      exact hf''
    · intro hz g hg
      rw [Ideal.mem_map_iff_of_surjective (dehomogAlgHom (e_n k)).toRingHom
        (dehomogAlgHom_surjective (e_n k))] at hg
      obtain ⟨f', hf', rfl⟩ := hg
      rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.renameEquiv ℂ e_n).toRingHom
        (MvPolynomial.renameEquiv ℂ e_n).surjective] at hf'
      obtain ⟨f, hf, rfl⟩ := hf'
      change MvPolynomial.eval (fun j => z' j)
        (dehomogAlgHom (e_n k) ((MvPolynomial.renameEquiv ℂ e_n) f)) = 0
      rw [eval_dehomogAlgHom (e_n k) (fun j => z' j)]
      change MvPolynomial.eval (Fin.insertNth (e_n k) (1 : ℂ) (fun j => z' j))
        (MvPolynomial.rename e_n f) = 0
      rw [MvPolynomial.eval_rename]
      exact hz f hf
  unfold incidenceIdeal
  constructor
  · intro hall
    refine ⟨hP_ik_iff.mp fun g hg => ?_, ?_⟩
    · have := hall (MvPolynomial.rename Sum.inr g)
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
      simpa [MvPolynomial.eval_rename] using this
    · apply bQ.repr.injective
      ext s
      let inc := MvPolynomial.rename Sum.inr (L_Q s) -
        ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s))) *
          MvPolynomial.rename Sum.inr (L_P r)
      have hinc : inc ∈ P_ik.map (MvPolynomial.rename Sum.inr).toRingHom ⊔
          Ideal.span (Set.range fun s' : Fin (n - m) =>
            MvPolynomial.rename Sum.inr (L_Q s') -
              ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s'))) *
                MvPolynomial.rename Sum.inr (L_P r)) :=
        Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩)
      have hev0 : MvPolynomial.eval (Sum.elim a (fun j => z' j)) inc = 0 :=
        hall inc hinc
      simp only [inc, map_sub, map_sum, map_mul, MvPolynomial.eval_rename,
        MvPolynomial.eval_X, Sum.elim_inl] at hev0
      have hcomp : (Sum.elim a (fun j => z' j)) ∘ Sum.inr = fun j => z' j := rfl
      rw [hcomp] at hev0
      simp_rw [hLQ_eval, hLP_eval] at hev0
      rw [hA_eval s] at hev0
      exact sub_eq_zero.mp hev0
  · rintro ⟨hzP, hzQ⟩ f hf
    rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    have hu0 : MvPolynomial.eval (Sum.elim a (fun j => z' j)) u = 0 := by
      have hle : P_ik.map (MvPolynomial.rename (Sum.inr : Fin (n - 1) →
            Fin (m * (n - m)) ⊕ Fin (n - 1))).toRingHom ≤
          RingHom.ker (MvPolynomial.eval (Sum.elim a (fun j => z' j))) := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change MvPolynomial.eval (Sum.elim a (fun j => z' j)) (MvPolynomial.rename Sum.inr g) = 0
        rw [MvPolynomial.eval_rename]
        exact hP_ik_iff.mpr hzP g hg
      exact hle hu
    have hv0 : MvPolynomial.eval (Sum.elim a (fun j => z' j)) v = 0 := by
      rw [Ideal.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_mul]
      have hinc0 : MvPolynomial.eval (Sum.elim a (fun j => z' j))
          (MvPolynomial.rename Sum.inr (L_Q s) -
            ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s))) *
              MvPolynomial.rename Sum.inr (L_P r)) = 0 := by
        simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_rename,
          MvPolynomial.eval_X, Sum.elim_inl]
        have hcomp : (Sum.elim a (fun j => z' j)) ∘ Sum.inr = fun j => z' j := rfl
        rw [hcomp]
        simp_rw [hLQ_eval, hLP_eval]
        rw [hA_eval s, hzQ, sub_self]
      rw [hinc0, mul_zero]
    have ha_eq : (fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx) = a := rfl
    rw [ha_eq, hu0, hv0, add_zero]


private lemma trdeg_eq_of_away_quot_equiv {R_AZ D_ring : Type}
    [CommRing R_AZ] [CommRing D_ring] [IsDomain D_ring] [Algebra ℂ R_AZ] [Algebra ℂ D_ring]
    (L_μ : R_AZ) (ℓ_D : D_ring) (hℓ : ℓ_D ≠ 0)
    (C : Ideal R_AZ) (hC_prime : C.IsPrime) (hμ_not_C : L_μ ∉ C)
    (e_C_D : (Localization.Away L_μ ⧸ C.map (algebraMap R_AZ (Localization.Away L_μ))) ≃ₐ[ℂ]
      Localization.Away ℓ_D) :
    Algebra.trdeg ℂ (FractionRing (R_AZ ⧸ C)) = Algebra.trdeg ℂ (FractionRing D_ring) := by
  let S_loc := Localization.Away L_μ
  let D_loc := Localization.Away ℓ_D
  let C_loc : Ideal S_loc := C.map (algebraMap R_AZ S_loc)
  let : C.IsPrime := hC_prime
  have hD_sub : Submonoid.powers ℓ_D ≤ nonZeroDivisors D_ring := by
    rintro _ ⟨t, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero t hℓ
  have : IsDomain D_loc := IsLocalization.isDomain_localization hD_sub
  let M_L : Submonoid R_AZ := Submonoid.powers L_μ
  have hdisj_C : Disjoint (M_L : Set R_AZ) (C : Set R_AZ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ htC
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hC_prime.ne_top (Ideal.eq_top_of_isUnit_mem C (by simpa using htC) isUnit_one)
    · exact hμ_not_C (hC_prime.mem_of_pow_mem t htC)
  have hCloc_prime : C_loc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M_L S_loc C hC_prime hdisj_C
  have hunder : C_loc.comap (algebraMap R_AZ S_loc) = C :=
    IsLocalization.under_map_of_isPrime_disjoint M_L S_loc hC_prime hdisj_C
  let q_inj : (R_AZ ⧸ C) →ₐ[ℂ] (S_loc ⧸ C_loc) :=
    { toRingHom := Ideal.quotientMap C_loc (algebraMap R_AZ S_loc) Ideal.le_comap_map
      commutes' := fun _ => rfl }
  have hq_inj : Function.Injective q_inj :=
    Ideal.quotientMap_injective' (H := Ideal.le_comap_map) (le_of_eq hunder)
  have : IsDomain (R_AZ ⧸ C) := Ideal.Quotient.isDomain C
  let : C_loc.IsPrime := hCloc_prime
  have : IsDomain (S_loc ⧸ C_loc) := Ideal.Quotient.isDomain C_loc
  let g_C : (R_AZ ⧸ C) →ₐ[ℂ] FractionRing D_loc :=
    (IsScalarTower.toAlgHom ℂ D_loc (FractionRing D_loc)).comp (e_C_D.toAlgHom.comp q_inj)
  have hg_C_inj : Function.Injective g_C :=
    (IsFractionRing.injective D_loc _).comp (e_C_D.injective.comp hq_inj)
  let Φ_C : FractionRing (R_AZ ⧸ C) →ₐ[ℂ] FractionRing D_loc :=
    IsFractionRing.liftAlgHom hg_C_inj
  have hΦ_C_surj : Function.Surjective Φ_C := by
    have hD_mem : ∀ d : D_loc, algebraMap D_loc (FractionRing D_loc) d ∈ Set.range Φ_C := by
      intro d
      obtain ⟨u, rfl⟩ := e_C_D.surjective d
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
      let r := (IsLocalization.Away.sec L_μ y).1
      let t := (IsLocalization.Away.sec L_μ y).2
      have hsec : y * algebraMap R_AZ S_loc (L_μ ^ t) = algebraMap R_AZ S_loc r :=
        IsLocalization.Away.sec_spec L_μ y
      have hLt_ne : algebraMap D_loc (FractionRing D_loc)
          (e_C_D (q_inj (Ideal.Quotient.mk C (L_μ ^ t)))) ≠ 0 := by
        intro h0
        have h1 := (IsFractionRing.injective D_loc _) (h0.trans (map_zero _).symm)
        have h2 := e_C_D.injective (h1.trans (map_zero _).symm)
        have h3 := hq_inj (h2.trans (map_zero _).symm)
        exact hC_prime.ne_top (Ideal.eq_top_of_isUnit_mem C
          (hC_prime.mem_of_pow_mem t (Ideal.Quotient.eq_zero_iff_mem.mp h3) |> fun hm =>
            False.elim (hμ_not_C hm)) isUnit_one)
      refine ⟨algebraMap (R_AZ ⧸ C) _ (Ideal.Quotient.mk C r) /
          algebraMap (R_AZ ⧸ C) _ (Ideal.Quotient.mk C (L_μ ^ t)), ?_⟩
      rw [map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
        IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      change algebraMap D_loc (FractionRing D_loc) (e_C_D (q_inj (Ideal.Quotient.mk C r))) /
          algebraMap D_loc (FractionRing D_loc)
            (e_C_D (q_inj (Ideal.Quotient.mk C (L_μ ^ t)))) =
        algebraMap D_loc (FractionRing D_loc) (e_C_D (Ideal.Quotient.mk C_loc y))
      have hq_r : q_inj (Ideal.Quotient.mk C r) =
          Ideal.Quotient.mk C_loc (algebraMap R_AZ S_loc r) := rfl
      have hq_Lt : q_inj (Ideal.Quotient.mk C (L_μ ^ t)) =
          Ideal.Quotient.mk C_loc (algebraMap R_AZ S_loc (L_μ ^ t)) := rfl
      rw [hq_r, hq_Lt, ← hsec, map_mul, map_mul, map_mul, mul_div_cancel_right₀]
      rwa [← hq_Lt]
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D_loc z
    obtain ⟨ua, hua⟩ := hD_mem a
    obtain ⟨ub, hub⟩ := hD_mem b
    refine ⟨ua / ub, ?_⟩
    rw [map_div₀, hua, hub]
  let e_frac_CD : FractionRing (R_AZ ⧸ C) ≃ₐ[ℂ] FractionRing D_loc :=
    AlgEquiv.ofBijective Φ_C ⟨Φ_C.toRingHom.injective, hΦ_C_surj⟩
  obtain ⟨e_frac_D⟩ := quotient_away_fractionRing_equiv ℓ_D hℓ
  let e_frac_tot : FractionRing (R_AZ ⧸ C) ≃ₐ[ℂ] FractionRing D_ring :=
    e_frac_CD.trans e_frac_D.symm
  exact le_antisymm
    (trdeg_le_of_injective e_frac_tot.toAlgHom e_frac_tot.injective)
    (trdeg_le_of_injective e_frac_tot.symm.toAlgHom e_frac_tot.symm.injective)

private lemma incidence_loc_quot_equiv {m n : ℕ} (hm1 : 1 ≤ m)
    (P_ik : Ideal (MvPolynomial (Fin (n - 1)) ℂ))
    (L_P : Fin m → MvPolynomial (Fin (n - 1)) ℂ)
    (L_Q : Fin (n - m) → MvPolynomial (Fin (n - 1)) ℂ)
    (μ : Fin m) :
    let R_AZ := MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ
    let incEq : Fin (n - m) → R_AZ := fun s =>
      MvPolynomial.rename Sum.inr (L_Q s) -
        ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s))) *
          MvPolynomial.rename Sum.inr (L_P r)
    let I_inc : Ideal R_AZ :=
      P_ik.map (MvPolynomial.rename (Sum.inr : Fin (n - 1) →
        Fin (m * (n - m)) ⊕ Fin (n - 1))).toRingHom ⊔ Ideal.span (Set.range incEq)
    let L_μ_AZ : R_AZ := MvPolynomial.rename Sum.inr (L_P μ)
    let A_base := MvPolynomial (Fin (n - 1)) ℂ ⧸ P_ik
    let K_rem : ℕ := (m - 1) * (n - m)
    let D_ring := MvPolynomial (Fin K_rem) A_base
    let ℓ_bar : A_base := Ideal.Quotient.mk P_ik (L_P μ)
    let ℓ_D : D_ring := MvPolynomial.C ℓ_bar
    let D_loc := Localization.Away ℓ_D
    let S_loc := Localization.Away L_μ_AZ
    let I_inc_loc : Ideal S_loc := I_inc.map (algebraMap R_AZ S_loc)
    Nonempty ((S_loc ⧸ I_inc_loc) ≃ₐ[ℂ] D_loc) := by
  classical
  intro R_AZ incEq I_inc L_μ_AZ A_base K_rem D_ring ℓ_bar ℓ_D D_loc S_loc I_inc_loc
  let e_rem : Fin (m - 1) × Fin (n - m) ≃ Fin K_rem := finProdFinEquiv
  let e_m : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let μ' : Fin ((m - 1) + 1) := e_m μ
  let toD : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] D_loc :=
    (IsScalarTower.toAlgHom ℂ D_ring D_loc).comp
      ((cAlgHom ℂ A_base (Fin K_rem)).comp (Ideal.Quotient.mkₐ ℂ P_ik))
  let xD : Fin (m - 1) → Fin (n - m) → D_loc := fun r' s =>
    algebraMap D_ring D_loc (MvPolynomial.X (e_rem (r', s)))
  let val_μ : Fin (n - m) → D_loc := fun s =>
    IsLocalization.Away.invSelf ℓ_D *
      (toD (L_Q s) - ∑ r' : Fin (m - 1), xD r' s * toD (L_P (e_m.symm (μ'.succAbove r'))))
  let varMap : Fin (m * (n - m)) ⊕ Fin (n - 1) → D_loc := Sum.elim
    (fun idx =>
      let p := finProdFinEquiv.symm idx
      Fin.insertNth (α := fun _ => D_loc) μ' (val_μ p.2) (fun r' => xD r' p.2) (e_m p.1))
    (fun j => toD (MvPolynomial.X j))
  let Ψ_AZ : R_AZ →ₐ[ℂ] D_loc := MvPolynomial.aeval varMap
  have hΨ_inr : ∀ g : MvPolynomial (Fin (n - 1)) ℂ,
      Ψ_AZ (MvPolynomial.rename Sum.inr g) = toD g := by
    intro g
    have hcomp : Ψ_AZ.comp (renameAlgHom ℂ Sum.inr) = toD := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, renameAlgHom_apply, MvPolynomial.rename_X]
      dsimp only [Ψ_AZ, varMap]
      rw [MvPolynomial.aeval_X, Sum.elim_inr]
    have hval := AlgHom.congr_fun hcomp g
    rw [AlgHom.comp_apply, renameAlgHom_apply] at hval
    exact hval
  have hΨ_Lμ : IsUnit (Ψ_AZ L_μ_AZ) := by
    rw [show L_μ_AZ = MvPolynomial.rename Sum.inr (L_P μ) from rfl, hΨ_inr]
    change IsUnit (algebraMap D_ring D_loc ℓ_D)
    exact IsLocalization.Away.algebraMap_isUnit ℓ_D
  let Ψ_loc : S_loc →ₐ[ℂ] D_loc := IsLocalization.Away.liftAlgHom L_μ_AZ hΨ_Lμ
  have hΨ_on_mk : ∀ f : R_AZ, Ψ_loc (algebraMap R_AZ S_loc f) = Ψ_AZ f := fun f => by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hI_ker : I_inc_loc ≤ RingHom.ker Ψ_loc.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change Ψ_loc (algebraMap R_AZ S_loc f) = 0
    rw [hΨ_on_mk]
    rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    have hu0 : Ψ_AZ u = 0 := by
      have hle : P_ik.map (MvPolynomial.rename (Sum.inr : Fin (n - 1) →
            Fin (m * (n - m)) ⊕ Fin (n - 1))).toRingHom ≤
          RingHom.ker Ψ_AZ.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Ψ_AZ (MvPolynomial.rename Sum.inr g) = 0
        rw [hΨ_inr]
        have hmk : Ideal.Quotient.mk P_ik g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
        change algebraMap D_ring D_loc (MvPolynomial.C (Ideal.Quotient.mk P_ik g)) = 0
        rw [hmk, map_zero, map_zero]
      exact hle hu
    have hv0 : Ψ_AZ v = 0 := by
      have hle : Ideal.span (Set.range incEq) ≤ RingHom.ker Ψ_AZ.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨s, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change Ψ_AZ (incEq s) = 0
        simp only [incEq, map_sub, map_sum, map_mul, hΨ_inr]
        rw [Fintype.sum_equiv e_m _
          (fun t => Ψ_AZ (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm t, s)))) *
            toD (L_P (e_m.symm t))) (fun r => by simp)]
        rw [Fin.sum_univ_succAbove _ μ', Equiv.symm_apply_apply]
        have hΨ_var : ∀ r : Fin m,
            Ψ_AZ (MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s)))) =
              Fin.insertNth (α := fun _ => D_loc) μ' (val_μ s) (fun r' => xD r' s) (e_m r) := by
          intro r
          change MvPolynomial.aeval varMap (MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s)))) = _
          rw [MvPolynomial.aeval_X]
          dsimp only [varMap]
          rw [Sum.elim_inl, Equiv.symm_apply_apply]
        have hμ_term : Ψ_AZ (MvPolynomial.X (Sum.inl (finProdFinEquiv (μ, s)))) * toD (L_P μ) =
            toD (L_Q s) - ∑ r' : Fin (m - 1), xD r' s * toD (L_P (e_m.symm (μ'.succAbove r'))) := by
          rw [hΨ_var μ]
          change Fin.insertNth (α := fun _ => D_loc) μ' (val_μ s) (fun r' => xD r' s) μ' * toD (L_P μ) = _
          rw [Fin.insertNth_apply_same]
          dsimp only [val_μ]
          have htoD_eq : toD (L_P μ) = algebraMap D_ring D_loc ℓ_D := rfl
          rw [htoD_eq, mul_right_comm, mul_comm (IsLocalization.Away.invSelf ℓ_D) _,
            IsLocalization.Away.mul_invSelf, one_mul]
        have hrest_term : ∀ r' : Fin (m - 1),
            Ψ_AZ (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove r'), s)))) *
              toD (L_P (e_m.symm (μ'.succAbove r'))) =
            xD r' s * toD (L_P (e_m.symm (μ'.succAbove r'))) := by
          intro r'
          rw [hΨ_var (e_m.symm (μ'.succAbove r')), Equiv.apply_symm_apply,
            Fin.insertNth_apply_succAbove]
        simp_rw [hrest_term, hμ_term]
        ring
      exact hle hv
    change Ψ_AZ u + Ψ_AZ v = 0
    rw [hu0, hv0, add_zero]
  let ρ_base0 : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] S_loc ⧸ I_inc_loc :=
    (Ideal.Quotient.mkₐ ℂ I_inc_loc).comp
      ((IsScalarTower.toAlgHom ℂ R_AZ S_loc).comp (renameAlgHom ℂ Sum.inr))
  have hPik_le_ker : P_ik ≤ RingHom.ker ρ_base0.toRingHom := by
    intro g hg
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (renameAlgHom ℂ Sum.inr g)) = 0
    rw [renameAlgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  let ρ_base : A_base →ₐ[ℂ] S_loc ⧸ I_inc_loc :=
    { toRingHom := Ideal.Quotient.lift P_ik ρ_base0.toRingHom hPik_le_ker
      commutes' := fun c => by
        change ρ_base0 (algebraMap ℂ _ c) = algebraMap ℂ (S_loc ⧸ I_inc_loc) c
        exact ρ_base0.commutes c }
  have hρ_base_mk : ∀ g : MvPolynomial (Fin (n - 1)) ℂ,
      ρ_base (Ideal.Quotient.mk P_ik g) =
        Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (MvPolynomial.rename Sum.inr g)) := by
    intro g
    have h1 : ρ_base (Ideal.Quotient.mk P_ik g) = ρ_base0.toRingHom g :=
      Ideal.Quotient.lift_mk P_ik ρ_base0.toRingHom hPik_le_ker
    rw [h1]
    change Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (renameAlgHom ℂ Sum.inr g)) = _
    rw [renameAlgHom_apply]
  let xS : Fin K_rem → S_loc ⧸ I_inc_loc := fun idx =>
    let p := e_rem.symm idx
    Ideal.Quotient.mk I_inc_loc
      (algebraMap R_AZ S_loc (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove p.1), p.2)))))
  let ρ_D : D_ring →ₐ[ℂ] S_loc ⧸ I_inc_loc :=
    { toRingHom := MvPolynomial.eval₂Hom ρ_base.toRingHom xS
      commutes' := fun c => by
        change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.C (algebraMap ℂ A_base c)) = _
        rw [MvPolynomial.eval₂Hom_C]
        exact ρ_base.commutes c }
  have hρ_ℓ : IsUnit (ρ_D ℓ_D) := by
    have hval : ρ_D ℓ_D = Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc L_μ_AZ) := by
      change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.C ℓ_bar) = _
      rw [MvPolynomial.eval₂Hom_C]
      change ρ_base (Ideal.Quotient.mk P_ik (L_P μ)) = _
      exact hρ_base_mk (L_P μ)
    rw [hval]
    exact (IsLocalization.Away.algebraMap_isUnit L_μ_AZ).map (Ideal.Quotient.mk I_inc_loc)
  let ρ_loc : D_loc →ₐ[ℂ] S_loc ⧸ I_inc_loc := IsLocalization.Away.liftAlgHom ℓ_D hρ_ℓ
  have hρ_on_mk : ∀ d : D_ring, ρ_loc (algebraMap D_ring D_loc d) = ρ_D d := fun d => by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hρ_toD : ∀ g : MvPolynomial (Fin (n - 1)) ℂ,
      ρ_loc (toD g) =
        Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (MvPolynomial.rename Sum.inr g)) := by
    intro g
    change ρ_loc (algebraMap D_ring D_loc (MvPolynomial.C (Ideal.Quotient.mk P_ik g))) = _
    rw [hρ_on_mk]
    change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.C (Ideal.Quotient.mk P_ik g)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact hρ_base_mk g
  have hρΨ : ρ_loc.comp Ψ_loc = Ideal.Quotient.mkₐ ℂ I_inc_loc := by
    apply AlgHom.ext
    intro y
    change (ρ_loc.toRingHom.comp Ψ_loc.toRingHom) y =
      (Ideal.Quotient.mkₐ ℂ I_inc_loc).toRingHom y
    congr 1
    apply IsLocalization.ringHom_ext (Submonoid.powers L_μ_AZ)
    apply MvPolynomial.ringHom_ext
    · intro c
      change ρ_loc (Ψ_loc (algebraMap R_AZ S_loc (MvPolynomial.C c))) =
        Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (MvPolynomial.C c))
      rw [hΨ_on_mk, ← MvPolynomial.algebraMap_eq, Ψ_AZ.commutes, ρ_loc.commutes]
      exact IsScalarTower.algebraMap_apply ℂ S_loc (S_loc ⧸ I_inc_loc) c
    · intro v
      change ρ_loc (Ψ_loc (algebraMap R_AZ S_loc (MvPolynomial.X v))) =
        Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (MvPolynomial.X v))
      rw [hΨ_on_mk]
      rcases v with idx | j
      · rcases e_prod : finProdFinEquiv.symm idx with ⟨r, s⟩
        have hidx : finProdFinEquiv (r, s) = idx := by
          rw [← e_prod, Equiv.apply_symm_apply]
        have hΨ_var : ∀ r₀ : Fin m,
            Ψ_AZ (MvPolynomial.X (Sum.inl (finProdFinEquiv (r₀, s)))) =
              Fin.insertNth (α := fun _ => D_loc) μ' (val_μ s) (fun r' => xD r' s) (e_m r₀) := by
          intro r₀
          change MvPolynomial.aeval varMap (MvPolynomial.X (Sum.inl (finProdFinEquiv (r₀, s)))) = _
          rw [MvPolynomial.aeval_X]
          dsimp only [varMap]
          rw [Sum.elim_inl, Equiv.symm_apply_apply]
        rcases eq_or_ne (e_m r) μ' with hr_eq | hr_ne
        · have hr : r = μ := e_m.injective hr_eq
          rw [show (MvPolynomial.X (Sum.inl idx) : R_AZ) =
              MvPolynomial.X (Sum.inl (finProdFinEquiv (μ, s))) by rw [← hidx, hr]]
          rw [hΨ_var μ]
          change ρ_loc (Fin.insertNth (α := fun _ => D_loc) μ' (val_μ s) (fun r' => xD r' s) μ') = _
          rw [Fin.insertNth_apply_same]
          dsimp only [val_μ]
          rw [map_mul, map_sub, map_sum]
          have hρ_inv : ρ_loc (IsLocalization.Away.invSelf ℓ_D) *
              Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc L_μ_AZ) = 1 := by
            have h1 : ρ_loc (algebraMap D_ring D_loc ℓ_D) *
                ρ_loc (IsLocalization.Away.invSelf ℓ_D) = 1 := by
              rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
            have hℓ_eq : ρ_loc (algebraMap D_ring D_loc ℓ_D) =
                Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc L_μ_AZ) := by
              rw [hρ_on_mk]
              change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.C ℓ_bar) = _
              rw [MvPolynomial.eval₂Hom_C]
              exact hρ_base_mk (L_P μ)
            calc
              ρ_loc (IsLocalization.Away.invSelf ℓ_D) *
                  Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc L_μ_AZ)
                = ρ_loc (IsLocalization.Away.invSelf ℓ_D) *
                    ρ_loc (algebraMap D_ring D_loc ℓ_D) :=
                  congrArg (ρ_loc (IsLocalization.Away.invSelf ℓ_D) * ·) hℓ_eq.symm
              _ = ρ_loc (algebraMap D_ring D_loc ℓ_D) *
                    ρ_loc (IsLocalization.Away.invSelf ℓ_D) := mul_comm _ _
              _ = 1 := h1
          have hρ_xD : ∀ r' : Fin (m - 1),
              ρ_loc (xD r' s) = Ideal.Quotient.mk I_inc_loc
                (algebraMap R_AZ S_loc
                  (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove r'), s))))) := by
            intro r'
            change ρ_loc (algebraMap D_ring D_loc (MvPolynomial.X (e_rem (r', s)))) = _
            rw [hρ_on_mk]
            change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.X (e_rem (r', s))) = _
            rw [MvPolynomial.eval₂Hom_X']
            simp [xS, e_rem]
          simp_rw [map_mul, hρ_toD, hρ_xD]
          have hinc_mem : Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc (incEq s)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩)))
          simp only [incEq, map_sub, map_sum, map_mul] at hinc_mem
          rw [Fintype.sum_equiv e_m _
            (fun t =>
              Ideal.Quotient.mk I_inc_loc
                (algebraMap R_AZ S_loc (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm t, s))))) *
              Ideal.Quotient.mk I_inc_loc
                (algebraMap R_AZ S_loc (MvPolynomial.rename Sum.inr (L_P (e_m.symm t)))))
            (fun r0 => by simp)] at hinc_mem
          rw [Fin.sum_univ_succAbove _ μ', Equiv.symm_apply_apply] at hinc_mem
          have hsub_eq : Ideal.Quotient.mk I_inc_loc
                (algebraMap R_AZ S_loc (MvPolynomial.rename Sum.inr (L_Q s))) -
              ∑ r' : Fin (m - 1),
                Ideal.Quotient.mk I_inc_loc
                  (algebraMap R_AZ S_loc
                    (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove r'), s))))) *
                Ideal.Quotient.mk I_inc_loc
                  (algebraMap R_AZ S_loc
                    (MvPolynomial.rename Sum.inr (L_P (e_m.symm (μ'.succAbove r'))))) =
              Ideal.Quotient.mk I_inc_loc
                (algebraMap R_AZ S_loc (MvPolynomial.X (Sum.inl (finProdFinEquiv (μ, s))))) *
              Ideal.Quotient.mk I_inc_loc (algebraMap R_AZ S_loc L_μ_AZ) := by
            rw [← sub_eq_zero] at hinc_mem ⊢
            convert hinc_mem using 1
            ring
          rw [hsub_eq, mul_left_comm, hρ_inv, mul_one]
        · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hr_ne
          have hr : r = e_m.symm (μ'.succAbove r') := by rw [hr', Equiv.symm_apply_apply]
          rw [show (MvPolynomial.X (Sum.inl idx) : R_AZ) =
              MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove r'), s))) by
            rw [← hidx, hr]]
          rw [hΨ_var (e_m.symm (μ'.succAbove r')), Equiv.apply_symm_apply,
            Fin.insertNth_apply_succAbove]
          change ρ_loc (algebraMap D_ring D_loc (MvPolynomial.X (e_rem (r', s)))) = _
          rw [hρ_on_mk]
          change (MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.X (e_rem (r', s))) = _
          rw [MvPolynomial.eval₂Hom_X']
          simp [xS, e_rem]
      · have hXj : Ψ_AZ (MvPolynomial.X (Sum.inr j)) = toD (MvPolynomial.X j) := by
          rw [← MvPolynomial.rename_X Sum.inr, hΨ_inr]
        rw [hXj, hρ_toD]
        simp
  have hker_eq : RingHom.ker Ψ_loc.toRingHom = I_inc_loc := by
    apply le_antisymm _ hI_ker
    intro y hy
    rw [RingHom.mem_ker] at hy
    change Ψ_loc y = 0 at hy
    have h1 := AlgHom.congr_fun hρΨ y
    change ρ_loc (Ψ_loc y) = Ideal.Quotient.mk I_inc_loc y at h1
    rw [hy, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
  let Ψ_bar : S_loc ⧸ I_inc_loc →ₐ[ℂ] D_loc :=
    { toRingHom := Ideal.Quotient.lift I_inc_loc Ψ_loc.toRingHom (le_of_eq hker_eq.symm)
      commutes' := fun c => by
        change Ψ_loc (algebraMap ℂ S_loc c) = algebraMap ℂ D_loc c
        exact Ψ_loc.commutes c }
  have hΨρ : Ψ_bar.comp ρ_loc = AlgHom.id ℂ D_loc := by
    apply AlgHom.ext
    intro y
    change (Ψ_bar.toRingHom.comp ρ_loc.toRingHom) y = (AlgHom.id ℂ D_loc).toRingHom y
    congr 1
    apply IsLocalization.ringHom_ext (Submonoid.powers ℓ_D)
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ψ_bar (ρ_loc (algebraMap D_ring D_loc (MvPolynomial.C (Ideal.Quotient.mk P_ik g)))) =
        algebraMap D_ring D_loc (MvPolynomial.C (Ideal.Quotient.mk P_ik g))
      rw [hρ_on_mk]
      change Ψ_bar ((MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.C (Ideal.Quotient.mk P_ik g))) = _
      rw [MvPolynomial.eval₂Hom_C]
      change Ψ_bar (ρ_base (Ideal.Quotient.mk P_ik g)) = _
      rw [hρ_base_mk]
      change Ψ_loc (algebraMap R_AZ S_loc (MvPolynomial.rename Sum.inr g)) = _
      rw [hΨ_on_mk, hΨ_inr]
      rfl
    · intro idx
      change Ψ_bar (ρ_loc (algebraMap D_ring D_loc (MvPolynomial.X idx))) =
        algebraMap D_ring D_loc (MvPolynomial.X idx)
      rw [hρ_on_mk]
      change Ψ_bar ((MvPolynomial.eval₂Hom ρ_base.toRingHom xS) (MvPolynomial.X idx)) = _
      rw [MvPolynomial.eval₂Hom_X']
      dsimp only [xS]
      change Ψ_loc (algebraMap R_AZ S_loc
        (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove (e_rem.symm idx).1),
          (e_rem.symm idx).2))))) = _
      rw [hΨ_on_mk]
      change MvPolynomial.aeval varMap
        (MvPolynomial.X (Sum.inl (finProdFinEquiv (e_m.symm (μ'.succAbove (e_rem.symm idx).1),
          (e_rem.symm idx).2)))) = _
      rw [MvPolynomial.aeval_X]
      dsimp only [varMap]
      rw [Sum.elim_inl, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        Fin.insertNth_apply_succAbove]
      simp [xD, e_rem]
  have hΨbar_ρ : ρ_loc.comp Ψ_bar = AlgHom.id ℂ (S_loc ⧸ I_inc_loc) := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ρ_loc (Ψ_loc y) = Ideal.Quotient.mk I_inc_loc y
    exact AlgHom.congr_fun hρΨ y
  let e_quot_D : (S_loc ⧸ I_inc_loc) ≃ₐ[ℂ] D_loc :=
    AlgEquiv.ofAlgHom Ψ_bar ρ_loc hΨρ hΨbar_ρ
  exact ⟨e_quot_D⟩

private lemma incidenceIdeal_minimalPrime_dim {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P) (bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace)
    (k : Fin n) (P_i : Ideal (MvPolynomial (Fin n) ℂ)) [hPi_prime : P_i.IsPrime]
    (hPi_hom : IsHomogIdeal P_i) (hk : MvPolynomial.X k ∉ P_i)
    {δ : ℕ} (hδ : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P_i) = ((δ + 1 : ℕ) : WithBot ℕ∞))
    {C : Ideal (MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ)}
    (hC : C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i).minimalPrimes) :
    ringKrullDim (MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ ⧸ C) =
      ((δ + (m - 1) * (n - m) : ℕ) : WithBot ℕ∞) := by
  classical
  let e_n : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  let ePoly : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n - 1 + 1)) ℂ :=
    MvPolynomial.renameEquiv ℂ e_n
  let P_i' : Ideal (MvPolynomial (Fin (n - 1 + 1)) ℂ) := P_i.map ePoly.toRingHom
  have hPi'_prime : P_i'.IsPrime := Ideal.map_isPrime_of_equiv ePoly.toRingEquiv
  have hPi'_hom : IsHomogIdeal P_i' := by
    intro f hf deg
    rw [Ideal.mem_map_iff_of_surjective ePoly.toRingHom ePoly.surjective] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hcomp : MvPolynomial.homogeneousComponent deg (ePoly.toRingHom g) =
        ePoly (MvPolynomial.homogeneousComponent deg g) := by
      change MvPolynomial.homogeneousComponent deg (ePoly g) = _
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g, map_sum, map_sum]
      have hterm : ∀ d ∈ Finset.range (g.totalDegree + 1),
          MvPolynomial.homogeneousComponent deg (ePoly (MvPolynomial.homogeneousComponent d g)) =
            if deg = d then ePoly (MvPolynomial.homogeneousComponent d g) else 0 := by
        intro d _
        have hhd : (ePoly (MvPolynomial.homogeneousComponent d g)).IsHomogeneous d := by
          have hh := MvPolynomial.homogeneousComponent_isHomogeneous d g
          change (MvPolynomial.homogeneousComponent d g).IsWeightedHomogeneous 1 d at hh
          generalize hq : MvPolynomial.homogeneousComponent d g = q at hh ⊢
          clear hq
          induction hh using MvPolynomial.IsWeightedHomogeneous.induction_on with
          | zero => simp [MvPolynomial.isHomogeneous_zero]
          | add p q _ _ ihp ihq => rw [map_add]; exact ihp.add ihq
          | monomial s r hs =>
            change (MvPolynomial.rename e_n (MvPolynomial.monomial s r)).IsHomogeneous d
            rw [MvPolynomial.rename_monomial]
            refine MvPolynomial.isHomogeneous_monomial r ?_
            rw [Finsupp.degree_mapDomain, ← hs, Finsupp.weight_apply, Finsupp.degree_apply]
            simp [Finsupp.sum]
        exact MvPolynomial.homogeneousComponent_of_mem hhd
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : deg ≤ g.totalDegree
      · rw [Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hle)]
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.homogeneousComponent_eq_zero deg g (Nat.lt_of_not_le hle), map_zero]
        · intro d hd_mem
          have : d < g.totalDegree + 1 := Finset.mem_range.mp hd_mem
          simp [show deg ≠ d by omega]
    rw [hcomp]
    exact Ideal.mem_map_of_mem ePoly.toRingHom (hPi_hom g hg deg)
  have hk' : MvPolynomial.X (e_n k) ∉ P_i' := by
    intro hmem
    rw [Ideal.mem_map_iff_of_surjective ePoly.toRingHom ePoly.surjective] at hmem
    obtain ⟨g, hg, hg_eq⟩ := hmem
    have hX : ePoly (MvPolynomial.X k) = MvPolynomial.X (e_n k) := by
      simp [ePoly]
    have hge : g = MvPolynomial.X k := ePoly.injective (hg_eq.trans hX.symm)
    exact hk (hge ▸ hg)
  have hdim' : ringKrullDim (MvPolynomial (Fin (n - 1 + 1)) ℂ ⧸ P_i') =
      ((δ + 1 : ℕ) : WithBot ℕ∞) := by
    let e_quot : (MvPolynomial (Fin n) ℂ ⧸ P_i) ≃+*
        (MvPolynomial (Fin (n - 1 + 1)) ℂ ⧸ P_i') :=
      Ideal.quotientEquiv P_i P_i' ePoly.toRingEquiv rfl
    rw [← ringKrullDim_eq_of_ringEquiv e_quot, hδ]
  let P_ik : Ideal (MvPolynomial (Fin (n - 1)) ℂ) := P_i'.map (dehomogAlgHom (e_n k)).toRingHom
  obtain ⟨hPik_prime, _, hPik_dim⟩ := dehomog_prime_dim (e_n k) P_i' hPi'_hom hk' hdim'
  let πP := complProjP hPQ
  let πQ := complProjQ hPQ
  let L_P : Fin m → MvPolynomial (Fin (n - 1)) ℂ := fun r =>
    MvPolynomial.C (bP.repr (πP (insertCoord k 1 0)) r) +
      linearFormMvPoly ((bP.coord r).comp (πP.comp (insertZeroLin k)))
  let L_Q : Fin (n - m) → MvPolynomial (Fin (n - 1)) ℂ := fun s =>
    MvPolynomial.C (bQ.repr (πQ (insertCoord k 1 0)) s) +
      linearFormMvPoly ((bQ.coord s).comp (πQ.comp (insertZeroLin k)))
  let R_AZ := MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ
  let incEq : Fin (n - m) → R_AZ := fun s =>
    MvPolynomial.rename Sum.inr (L_Q s) -
      ∑ r : Fin m, MvPolynomial.X (Sum.inl (finProdFinEquiv (r, s))) *
        MvPolynomial.rename Sum.inr (L_P r)
  let I_inc := incidenceIdeal hmn Q P hPQ bP bQ k P_i
  have hC_prime : C.IsPrime := hC.1.1
  have hI_le_C : I_inc ≤ C := hC.1.2
  have hex_μ : ∃ μ : Fin m, MvPolynomial.rename Sum.inr (L_P μ) ∉ C := by
    by_contra hall
    push Not at hall
    let J_full : Ideal R_AZ :=
      I_inc ⊔ Ideal.span (Set.range fun μ : Fin m => MvPolynomial.rename Sum.inr (L_P μ))
    have hJ_le_C : J_full ≤ C := sup_le hI_le_C (Ideal.span_le.mpr (by rintro _ ⟨μ, rfl⟩; exact hall μ))
    have hzl_emp : MvPolynomial.zeroLocus ℂ J_full = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false, MvPolynomial.mem_zeroLocus_iff]
      intro hx
      let a : Fin (m * (n - m)) → ℂ := fun idx => x (Sum.inl idx)
      let A : P →L[ℂ] Q.subspace := (chartHomEquiv hmn.le Q P hPQ bP bQ).symm a
      let z' : Cn (n - 1) := Cn.mk fun j => x (Sum.inr j)
      have ha_repr : ∀ idx, (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx = a idx := fun idx => by
        simp [chartHomBasis, A]
      have hx_eval : ∀ f ∈ I_inc,
          MvPolynomial.eval (Sum.elim (fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx)
            (fun j => z' j)) f = 0 := by
        intro f hf
        have hxf := hx f (Ideal.mem_sup_left hf)
        have harg : (Sum.elim (fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A idx)
            (fun j => z' j)) = x := by
          ext (idx | j) <;> simp [ha_repr, z', a]
        rw [harg]
        simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hxf
      have hPQ_rel := ((incidenceIdeal_zeroLocus_iff hmn Q P hPQ bP bQ k P_i A z').mp hx_eval).2
      have hπP0 : πP (insertCoord k 1 z') = 0 := by
        apply bP.repr.injective
        ext μ
        have hxμ := hx (MvPolynomial.rename Sum.inr (L_P μ))
          (Ideal.mem_sup_right (Ideal.subset_span ⟨μ, rfl⟩))
        simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
          MvPolynomial.eval_rename] at hxμ
        have hevμ : MvPolynomial.eval (fun j => z' j) (L_P μ) = 0 := hxμ
        simp only [L_P, map_add, MvPolynomial.eval_C, eval_linearFormMvPoly, LinearMap.comp_apply,
          Module.Basis.coord_apply, insertZeroLin, LinearMap.coe_mk, AddHom.coe_mk] at hevμ
        rw [← Finsupp.add_apply, ← map_add, ← map_add, ← insertCoord_linear_decomp] at hevμ
        simpa using hevμ
      have hπQ0 : πQ (insertCoord k 1 z') = 0 := by
        change πQ (insertCoord k 1 z') = A (πP (insertCoord k 1 z')) at hPQ_rel
        rw [hPQ_rel, hπP0, map_zero]
      have hz0 : insertCoord k 1 z' = 0 := by
        have hadd := complProj_add_eq hPQ (insertCoord k 1 z')
        rw [show complProjP hPQ (insertCoord k 1 z') = 0 from hπP0,
          show complProjQ hPQ (insertCoord k 1 z') = 0 from hπQ0] at hadd
        simpa using hadd.symm
      have hk1 : (insertCoord k 1 z') k = 1 := insertCoord_apply_self k 1 z'
      rw [hz0, PiLp.zero_apply] at hk1
      exact one_ne_zero hk1.symm
    have h1_rad : (1 : R_AZ) ∈ J_full.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J_full, hzl_emp,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact False.elim hx
    have h1_C : (1 : R_AZ) ∈ C :=
      hC_prime.isRadical.radical ▸ (Ideal.radical_mono hJ_le_C h1_rad)
    exact hC_prime.ne_top ((Ideal.eq_top_iff_one C).mpr h1_C)
  obtain ⟨μ, hμ_not_C⟩ := hex_μ
  let L_μ_AZ : R_AZ := MvPolynomial.rename Sum.inr (L_P μ)
  have hLPμ_not_Pik : L_P μ ∉ P_ik := fun hmem =>
    hμ_not_C (hI_le_C (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hmem)))
  let A_base := MvPolynomial (Fin (n - 1)) ℂ ⧸ P_ik
  have : IsDomain A_base := Ideal.Quotient.isDomain P_ik
  let K_rem : ℕ := (m - 1) * (n - m)
  let e_rem : Fin (m - 1) × Fin (n - m) ≃ Fin K_rem := finProdFinEquiv
  let D_ring := MvPolynomial (Fin K_rem) A_base
  let ℓ_bar : A_base := Ideal.Quotient.mk P_ik (L_P μ)
  have hℓ_bar_ne : ℓ_bar ≠ 0 := fun h0 =>
    hLPμ_not_Pik (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let ℓ_D : D_ring := MvPolynomial.C ℓ_bar
  have hℓ_D_ne : ℓ_D ≠ 0 := by
    intro h0
    apply hℓ_bar_ne
    have := congrArg (fun p : D_ring => p.coeff 0) h0
    simpa [ℓ_D] using this
  let e_m : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let μ' : Fin ((m - 1) + 1) := e_m μ
  let D_loc := Localization.Away ℓ_D
  let S_loc := Localization.Away L_μ_AZ
  let I_inc_loc : Ideal S_loc := I_inc.map (algebraMap R_AZ S_loc)
  let C_loc : Ideal S_loc := C.map (algebraMap R_AZ S_loc)
  obtain ⟨e_quot_D⟩ := incidence_loc_quot_equiv hm1 P_ik L_P L_Q μ
  have hD_sub : Submonoid.powers ℓ_D ≤ nonZeroDivisors D_ring := by
    rintro _ ⟨t, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero t hℓ_D_ne
  have : IsDomain D_loc := IsLocalization.isDomain_localization hD_sub
  have hI_loc_prime : I_inc_loc.IsPrime := by
    have : IsDomain (S_loc ⧸ I_inc_loc) := Function.Injective.isDomain e_quot_D.toRingHom e_quot_D.injective
    exact (Ideal.Quotient.isDomain_iff_prime I_inc_loc).mp this
  let M_L : Submonoid R_AZ := Submonoid.powers L_μ_AZ
  have hdisj_C : Disjoint (M_L : Set R_AZ) (C : Set R_AZ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ htC
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hC_prime.ne_top (Ideal.eq_top_of_isUnit_mem C (by simpa using htC) isUnit_one)
    · exact hμ_not_C (hC_prime.mem_of_pow_mem t htC)
  have hCloc_prime : C_loc.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M_L S_loc C hC_prime hdisj_C
  have hI_comap_prime : (I_inc_loc.comap (algebraMap R_AZ S_loc)).IsPrime :=
    hI_loc_prime.comap _
  have hI_le_comap : I_inc ≤ I_inc_loc.comap (algebraMap R_AZ S_loc) := Ideal.le_comap_map
  have hcomap_le_C : I_inc_loc.comap (algebraMap R_AZ S_loc) ≤ C := by
    have hunder : C_loc.comap (algebraMap R_AZ S_loc) = C :=
      IsLocalization.under_map_of_isPrime_disjoint M_L S_loc hC_prime hdisj_C
    rw [← hunder]
    exact Ideal.comap_mono (Ideal.map_mono hI_le_C)
  have hC_eq_comap : I_inc_loc.comap (algebraMap R_AZ S_loc) = C :=
    le_antisymm hcomap_le_C (hC.2 ⟨hI_comap_prime, hI_le_comap⟩ hcomap_le_C)
  have hCloc_eq : C_loc = I_inc_loc := by
    dsimp only [C_loc]
    rw [← hC_eq_comap]
    exact IsLocalization.map_under M_L S_loc I_inc_loc
  let e_C_I : (S_loc ⧸ C_loc) ≃ₐ[ℂ] (S_loc ⧸ I_inc_loc) :=
    { toRingEquiv := Ideal.quotEquivOfEq hCloc_eq
      commutes' := fun _ => rfl }
  have htr_eq : Algebra.trdeg ℂ (FractionRing (R_AZ ⧸ C)) =
      Algebra.trdeg ℂ (FractionRing D_ring) :=
    trdeg_eq_of_away_quot_equiv L_μ_AZ ℓ_D hℓ_D_ne C hC_prime hμ_not_C (e_C_I.trans e_quot_D)
  let : C.IsPrime := hC_prime
  have : IsDomain (R_AZ ⧸ C) := Ideal.Quotient.isDomain C
  have htr_D : Algebra.trdeg ℂ (FractionRing D_ring) = ((δ + K_rem : ℕ) : Cardinal) :=
    mvPoly_domain_trdeg hPik_dim
  obtain ⟨dC, hdC, htrC⟩ := dim_eq_trdeg_of_fg_domain (A := R_AZ ⧸ C)
  have hdC_eq : dC = δ + K_rem := by
    have hcast : (dC : Cardinal) = ((δ + K_rem : ℕ) : Cardinal) := by
      rw [← htrC, htr_eq, htr_D]
    exact Nat.cast_injective hcast
  rw [hdC, hdC_eq]

private lemma exists_insertCoord_smul {n : ℕ} (v : Cn n) (hv : v ≠ 0) :
    ∃ (k : Fin n) (c : ℂ) (z' : Cn (n - 1)),
      c ≠ 0 ∧ c • v = insertCoord k 1 z' ∧
        insertCoord k 1 z' ∈ (ProjCn.mk v hv).submodule := by
  have hcoord : ∃ k : Fin n, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (Cn.ext hall)
  obtain ⟨k, hvk⟩ := hcoord
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  let c : ℂ := (v k)⁻¹
  let z' : Cn (n - 1) := Cn.mk fun i : Fin (n - 1) => c * v (e.symm ((e k).succAbove i))
  have hc0 : c ≠ 0 := inv_ne_zero hvk
  have heq : c • v = insertCoord k 1 z' := by
    apply Cn.ext
    intro j
    simp only [PiLp.smul_apply, smul_eq_mul, insertCoord, Cn.mk_apply]
    rcases eq_or_ne (e j) (e k) with hjk | hne
    · have hjk' : j = k := e.injective hjk
      subst hjk'
      simp [c, inv_mul_cancel₀ hvk]
    · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
      have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
          (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
      rw [heq, Fin.insertNth_apply_succAbove]
      have hj_eq : j = e.symm ((e k).succAbove i) := by rw [hij, Equiv.symm_apply_apply]
      rw [hj_eq]
  refine ⟨k, c, z', hc0, heq, ?_⟩
  rw [← heq]
  exact Submodule.smul_mem _ c ((ProjCn.mem_submodule_iff hv).mp rfl)

theorem isProperZariskiClosed_inter_nonempty_of_dim_lt {m n : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (hdim : projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ)) :
    ProjectiveGeneric.IsProperZariskiClosed
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} := by
  classical
  by_cases hY_ne : Y.Nonempty
  · have hS_min_eq := cone_eq_biUnion_minimalPrimes' hY
    let S_min := (coneVanishingIdeal Y).minimalPrimes
    have hS_fin : S_min.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
    have hm_lt : m < n := by
      obtain ⟨y, hy⟩ := hY_ne
      have hy_cone : y.rep ∈ insert (0 : Cn n) (affineCone Y) :=
        Or.inr ⟨y.rep_nonzero, by simpa using hy⟩
      rw [hS_min_eq, Set.mem_iUnion₂] at hy_cone
      obtain ⟨P₀, hP₀, hyP₀⟩ := hy_cone
      have : P₀.IsPrime := hP₀.1.1
      have hP₀_hom : IsHomogIdeal P₀ := (isHomogIdeal_coneVanishingIdeal hY).2 P₀ hP₀
      have hcoord : ∃ k : Fin n, y.rep k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact y.rep_nonzero (Cn.ext hall)
      obtain ⟨k₀, hk₀⟩ := hcoord
      have hk₀_not : MvPolynomial.X k₀ ∉ P₀ := fun hmem =>
        hk₀ (by simpa using hyP₀ (MvPolynomial.X k₀) hmem)
      obtain ⟨d₀, hd₀, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P₀)
      have hd₀_ge : 1 ≤ d₀ := one_le_dim_of_X_not_mem_homogPrime hP₀_hom hk₀_not hd₀
      have hdim_ge0 : ((0 : ℕ) : WithBot ℕ) ≤ projDimWithBot Y := by
        rw [projDimWithBot_eq_algebraic_dim hY]
        refine le_trans (WithBot.coe_le_coe.mpr (Nat.zero_le (d₀ - 1))) ?_
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨P₀, hP₀, d₀, hd₀_ge, hd₀, rfl⟩
        rintro _ ⟨P', hP', d', _, hd', rfl⟩
        have : P'.IsPrime := hP'.1.1
        have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P') ≤
            ringKrullDim (MvPolynomial (Fin n) ℂ) :=
          Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P'))
            (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
        rw [hd', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
        have hdn : d' ≤ n := by exact_mod_cast hle
        exact_mod_cast (by omega : d' - 1 ≤ n)
      have hlt' : ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
        calc ((m - 1 : ℕ) : WithBot ℕ)
            = ((0 : ℕ) : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) := by simp
          _ ≤ projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) := add_le_add hdim_ge0 le_rfl
          _ < ((n - 1 : ℕ) : WithBot ℕ) := hdim
      have hmn_lt : m - 1 < n - 1 := WithBot.coe_lt_coe.mp hlt'
      omega
    let Q : Gr (n - m) n := Gr.stdPlane (Nat.sub_le n m)
    let P : Submodule ℂ (Cn n) := Q.subspaceᗮ
    have hPQ : IsCompl P Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
    let bP : Module.Basis (Fin m) ℂ P :=
      Module.finBasisOfFinrankEq ℂ P (Grassmannian.finrank_of_isCompl hmn Q hPQ)
    let bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace :=
      Module.finBasisOfFinrankEq ℂ Q.subspace Q.finrank_eq
    let bV : Module.Basis (Fin (m * (n - m))) ℂ (P →L[ℂ] Q.subspace) :=
      chartHomBasis hmn Q P hPQ bP bQ
    let B_ring := MvPolynomial (Fin (m * (n - m))) ℂ
    let R_AZ := MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ
    have hcomp_poly : ∀ (P_i : S_min) (k : Fin n), MvPolynomial.X k ∉ P_i.1 →
        ∀ C ∈ (incidenceIdeal hm_lt Q P hPQ bP bQ k P_i.1).minimalPrimes,
          ∃ G : B_ring, G ≠ 0 ∧ MvPolynomial.rename Sum.inl G ∈ C := by
      intro ⟨P_i, hPi⟩ k hk C hC
      have : P_i.IsPrime := hPi.1.1
      have hPi_hom : IsHomogIdeal P_i := (isHomogIdeal_coneVanishingIdeal hY).2 P_i hPi
      obtain ⟨d_i, hd_i, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P_i)
      have hd_i1 : 1 ≤ d_i := one_le_dim_of_X_not_mem_homogPrime hPi_hom hk hd_i
      let δ_i := d_i - 1
      have hδ_i : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P_i) =
          ((δ_i + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hd_i, show δ_i + 1 = d_i by omega]
      have hC_dim := incidenceIdeal_minimalPrime_dim hm1 hm_lt Q P hPQ bP bQ k P_i hPi_hom hk
        hδ_i hC
      have hδ_le_proj : ((δ_i : ℕ) : WithBot ℕ) ≤ projDimWithBot Y := by
        rw [projDimWithBot_eq_algebraic_dim hY]
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨P_i, hPi, d_i, hd_i1, hd_i, rfl⟩
        rintro _ ⟨P', hP', d', _, hd', rfl⟩
        have : P'.IsPrime := hP'.1.1
        have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P') ≤
            ringKrullDim (MvPolynomial (Fin n) ℂ) :=
          Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P'))
            (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
        rw [hd', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
        have hdn : d' ≤ n := by exact_mod_cast hle
        exact_mod_cast (by omega : d' - 1 ≤ n)
      have hδ_lt : δ_i < n - m := by
        have hlt_wb : ((δ_i + (m - 1) : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
          calc ((δ_i + (m - 1) : ℕ) : WithBot ℕ)
              = (δ_i : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) := by push_cast; rfl
            _ ≤ projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) := add_le_add hδ_le_proj le_rfl
            _ < ((n - 1 : ℕ) : WithBot ℕ) := hdim
        have : δ_i + (m - 1) < n - 1 := WithBot.coe_lt_coe.mp hlt_wb
        omega
      let φ_C : B_ring →ₐ[ℂ] R_AZ ⧸ C :=
        (Ideal.Quotient.mkₐ ℂ C).comp (renameAlgHom ℂ Sum.inl)
      have hnot_inj : ¬ Function.Injective φ_C := by
        intro hinj
        have : C.IsPrime := hC.1.1
        have : IsDomain (R_AZ ⧸ C) := Ideal.Quotient.isDomain C
        let g_C : B_ring →ₐ[ℂ] FractionRing (R_AZ ⧸ C) :=
          (IsScalarTower.toAlgHom ℂ (R_AZ ⧸ C) _).comp φ_C
        have hg_inj : Function.Injective g_C :=
          (IsFractionRing.injective (R_AZ ⧸ C) _).comp hinj
        let Φ_C : FractionRing B_ring →ₐ[ℂ] FractionRing (R_AZ ⧸ C) :=
          IsFractionRing.liftAlgHom hg_inj
        obtain ⟨dB, hdB, htrB⟩ := dim_eq_trdeg_of_fg_domain (A := B_ring)
        obtain ⟨dC, hdC, htrC⟩ := dim_eq_trdeg_of_fg_domain (A := R_AZ ⧸ C)
        have hdB_eq : dB = m * (n - m) := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
            ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hdB
          exact_mod_cast hdB.symm
        have hdC_eq : dC = δ_i + (m - 1) * (n - m) := by
          rw [hC_dim] at hdC
          exact_mod_cast hdC.symm
        have hle_tr : (dB : Cardinal) ≤ (dC : Cardinal) := by
          rw [← htrB, ← htrC]
          exact trdeg_le_of_injective Φ_C Φ_C.toRingHom.injective
        have hle_nat : m * (n - m) ≤ δ_i + (m - 1) * (n - m) := by
          rw [hdB_eq, hdC_eq] at hle_tr
          exact Nat.cast_le.mp hle_tr
        have hmul_eq : m * (n - m) = (n - m) + (m - 1) * (n - m) := by
          calc m * (n - m) = (1 + (m - 1)) * (n - m) := by congr 1; omega
            _ = (n - m) + (m - 1) * (n - m) := by rw [add_mul, one_mul]
        omega
      have hker_ne : RingHom.ker φ_C.toRingHom ≠ ⊥ := fun hbot =>
        hnot_inj ((RingHom.injective_iff_ker_eq_bot _).mpr hbot)
      obtain ⟨G, hG_ker, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hG_mem : MvPolynomial.rename Sum.inl G ∈ C :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← renameAlgHom_apply]; exact hG_ker)
      exact ⟨G, hG0, hG_mem⟩
    let triples : Finset (Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hm_lt Q P hPQ bP bQ k P_i.1).minimalPrimes}) :=
      hS_fin.toFinset.attach.sigma fun P_i =>
        (Finset.univ.filter fun k : Fin n => MvPolynomial.X k ∉ P_i.1).sigma fun k =>
          (Ideal.finite_minimalPrimes_of_isNoetherianRing _
            (incidenceIdeal hm_lt Q P hPQ bP bQ k P_i.1)).toFinset.attach.image
              (fun C => ⟨C.1, (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).mem_toFinset.mp C.2⟩)
    let G_of : (Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hm_lt Q P hPQ bP bQ k P_i.1).minimalPrimes}) →
        B_ring := fun tr =>
      if hk : MvPolynomial.X tr.2.1 ∉ tr.1.1 then
        (hcomp_poly ⟨tr.1.1, hS_fin.mem_toFinset.mp tr.1.2⟩ tr.2.1 hk tr.2.2.1 tr.2.2.2).choose
      else 1
    let G_tot : B_ring := ∏ tr ∈ triples, G_of tr
    have hG_tot_ne : G_tot ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro tr _
      dsimp only [G_of]
      by_cases hk : MvPolynomial.X tr.2.1 ∉ tr.1.1
      · rw [dite_eq_left hk]
        exact (hcomp_poly ⟨tr.1.1, hS_fin.mem_toFinset.mp tr.1.2⟩ tr.2.1 hk
          tr.2.2.1 tr.2.2.2).choose_spec.1
      · simp [hk]
    let f_chart : (P →L[ℂ] Q.subspace) → ℂ := fun A =>
      MvPolynomial.eval (fun idx => bV.repr A idx) G_tot
    have hf_ne : f_chart ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := Catlin.Standard.Holomorphic.mvPolynomial_exists_eval_ne_zero_cn hG_tot_ne
      intro hf0
      apply ha₀
      let A₀ : P →L[ℂ] Q.subspace := bV.equivFun.symm (fun k => a₀ k)
      have hA₀ : ∀ idx, bV.repr A₀ idx = a₀ idx := fun idx => by
        change bV.equivFun (bV.equivFun.symm (fun k => a₀ k)) idx = a₀ idx
        rw [bV.equivFun.apply_symm_apply]
      have h0 := congrFun hf0 A₀
      dsimp only [f_chart] at h0
      simp_rw [hA₀] at h0
      exact h0
    refine isProperZariskiClosed_of_chart_poly_ne_zero hmn Q P hPQ
      (incidence_image_closed_proj hm1 hmn hY) ⟨m * (n - m), bV, G_tot, fun _ => rfl⟩ hf_ne ?_
    intro A hA
    obtain ⟨y, hyS, hyY⟩ := hA
    obtain ⟨k, c, z', hc0, hcv, hz_sub⟩ := exists_insertCoord_smul y.rep y.rep_nonzero
    have hz_cone : insertCoord k 1 z' ∈ affineCone Y := by
      rw [← hcv]
      exact (affineCone_smul_iff Y hc0 y.rep).mpr ⟨y.rep_nonzero, by simpa using hyY⟩
    have hz_in : insertCoord k 1 z' ∈ insert (0 : Cn n) (affineCone Y) := Or.inr hz_cone
    rw [hS_min_eq, Set.mem_iUnion₂] at hz_in
    obtain ⟨P_i, hPi, hzPi⟩ := hz_in
    have hk_not : MvPolynomial.X k ∉ P_i := by
      intro hmem
      have hev := hzPi (MvPolynomial.X k) hmem
      have hk1 : insertCoord k 1 z' k = 1 := insertCoord_apply_self k 1 z'
      simp only [MvPolynomial.eval_X, hk1] at hev
      exact one_ne_zero hev
    have hzS : insertCoord k 1 z' ∈ (Grassmannian.graphChart hmn Q P hPQ A).subspace := by
      have hcone : ∀ (t : ℂ), t ≠ 0 →
          ∀ w ∈ ((Grassmannian.graphChart hmn Q P hPQ A : Gr m n) : Set (Cn n)),
            t • w ∈ ((Grassmannian.graphChart hmn Q P hPQ A : Gr m n) : Set (Cn n)) :=
        fun t _ w hw => (Grassmannian.graphChart hmn Q P hPQ A).subspace.smul_mem t hw
      have hy_rep : y.rep ∈ (Grassmannian.graphChart hmn Q P hPQ A).subspace :=
        (mem_projOfSet_of_cone hcone y).mp hyS
      rw [← hcv]
      exact (Grassmannian.graphChart hmn Q P hPQ A).subspace.smul_mem c hy_rep
    obtain ⟨p_z, hp_z⟩ := (Grassmannian.mem_graphChart_iff hmn Q P hPQ A _).mp hzS
    have hPQ_eq : complProjQ hPQ (insertCoord k 1 z') =
        A (complProjP hPQ (insertCoord k 1 z')) := by
      rw [hp_z, complProjQ_add, complProjP_add]
    have hI_eval := (incidenceIdeal_zeroLocus_iff hm_lt Q P hPQ bP bQ k P_i A z').mpr
      ⟨hzPi, hPQ_eq⟩
    let I_inc := incidenceIdeal hm_lt Q P hPQ bP bQ k P_i
    have hI_min_fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I_inc
    have hex_C : ∃ C ∈ I_inc.minimalPrimes,
        ∀ f ∈ C, MvPolynomial.eval
          (Sum.elim (fun idx => bV.repr A idx) (fun j => z' j)) f = 0 := by
      by_contra hnone
      push Not at hnone
      let prod_f : R_AZ := ∏ C ∈ hI_min_fin.toFinset.attach,
        (hnone C.1 (hI_min_fin.mem_toFinset.mp C.2)).choose
      have hprod_mem : prod_f ∈ I_inc.radical := by
        rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
        intro C hC
        let C' : hI_min_fin.toFinset := ⟨C, hI_min_fin.mem_toFinset.mpr hC⟩
        have hmem : C' ∈ hI_min_fin.toFinset.attach := Finset.mem_attach _ _
        dsimp only [prod_f]
        rw [← Finset.mul_prod_erase _ _ hmem]
        exact C.mul_mem_right _ (hnone C hC).choose_spec.1
      obtain ⟨t, ht⟩ := hprod_mem
      have hpow0 : MvPolynomial.eval
          (Sum.elim (fun idx => bV.repr A idx) (fun j => z' j)) prod_f ^ t = 0 := by
        rw [← map_pow]
        exact hI_eval (prod_f ^ t) ht
      have hev0 := eq_zero_of_pow_eq_zero hpow0
      dsimp only [prod_f] at hev0
      rw [map_prod, Finset.prod_eq_zero_iff] at hev0
      obtain ⟨C', _, hC'0⟩ := hev0
      exact (hnone C'.1 (hI_min_fin.mem_toFinset.mp C'.2)).choose_spec.2 hC'0
    obtain ⟨C, hC, hC_eval⟩ := hex_C
    let tr : Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hm_lt Q P hPQ bP bQ k P_i.1).minimalPrimes} :=
      ⟨⟨P_i, hS_fin.mem_toFinset.mpr hPi⟩, k, ⟨C, hC⟩⟩
    have htr_mem : tr ∈ triples := by
      simp only [triples, Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hk_not, Finset.mem_image.mpr ⟨⟨C, hI_min_fin.mem_toFinset.mpr hC⟩,
        Finset.mem_attach _ _, rfl⟩⟩
    have hGC_zero : MvPolynomial.eval (fun idx => bV.repr A idx) (G_of tr) = 0 := by
      dsimp only [G_of]
      rw [dite_eq_left hk_not]
      have hGC_mem := (hcomp_poly ⟨P_i, hPi⟩ k hk_not C hC).choose_spec.2
      have hev := hC_eval _ hGC_mem
      simpa [MvPolynomial.eval_rename] using hev
    change MvPolynomial.eval (fun idx => bV.repr A idx) G_tot = 0
    dsimp only [G_tot]
    rw [map_prod]
    exact Finset.prod_eq_zero htr_mem hGC_zero
  · rw [Set.not_nonempty_iff_eq_empty] at hY_ne
    have hemp : {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} = ∅ := by
      ext S; simp [hY_ne]
    rw [hemp]
    exact ProjectiveGeneric.isProperZariskiClosed_empty hmn

theorem incidence_dim_and_image_closed {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y) :
    ProjectiveGeneric.IsZariskiClosed
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} ∧
    (projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) →
      ProjectiveGeneric.IsProperZariskiClosed
        {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty}) :=
  ⟨incidence_image_closed_proj hm1 hmn hY,
    isProperZariskiClosed_inter_nonempty_of_dim_lt hm1 hmn hY⟩

theorem incidence_generic_fibre_dim_le {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    {d : ℕ} (hd : projDimWithBot Y ≤ (d : WithBot ℕ)) (hge : n - m ≤ d) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      ∀ S : Gr m n, S ∉ Z → ∀ k : Fin n,
        affineAlgDimWithBot
          {z' : Cn (n - 1) |
            insertCoord k 1 z' ∈ affineCone (projOfSet (S : Set (Cn n)) ∩ Y)} ≤
          ((d + m - n : ℕ) : WithBot ℕ) := by
  classical
  let _ := hge
  by_cases hY_ne : Y.Nonempty
  · have hS_min_eq := cone_eq_biUnion_minimalPrimes' hY
    let S_min := (coneVanishingIdeal Y).minimalPrimes
    have hS_fin : S_min.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
    let Q : Gr (n - m) n := Gr.stdPlane (Nat.sub_le n m)
    let P : Submodule ℂ (Cn n) := Q.subspaceᗮ
    have hPQ : IsCompl P Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
    let bP : Module.Basis (Fin m) ℂ P :=
      Module.finBasisOfFinrankEq ℂ P (Grassmannian.finrank_of_isCompl hmn.le Q hPQ)
    let bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace :=
      Module.finBasisOfFinrankEq ℂ Q.subspace Q.finrank_eq
    let bV : Module.Basis (Fin (m * (n - m))) ℂ (P →L[ℂ] Q.subspace) :=
      chartHomBasis hmn.le Q P hPQ bP bQ
    let B_ring := MvPolynomial (Fin (m * (n - m))) ℂ
    let R_AZ := MvPolynomial (Fin (m * (n - m)) ⊕ Fin (n - 1)) ℂ
    let triples : Finset (Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1).minimalPrimes}) :=
      hS_fin.toFinset.attach.sigma fun P_i =>
        (Finset.univ.filter fun k : Fin n => MvPolynomial.X k ∉ P_i.1).sigma fun k =>
          (Ideal.finite_minimalPrimes_of_isNoetherianRing _
            (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1)).toFinset.attach.image
              (fun C => ⟨C.1, (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).mem_toFinset.mp C.2⟩)
    have hcomp_poly : ∀ (P_i : S_min) (k : Fin n), MvPolynomial.X k ∉ P_i.1 →
        ∀ C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1).minimalPrimes,
          ∃ b : B_ring, b ≠ 0 ∧
            (MvPolynomial.rename Sum.inl b ∈ C ∨
              (Function.Injective ((Ideal.Quotient.mkₐ ℂ C).comp
                  (renameAlgHom ℂ Sum.inl)) ∧
                ∀ 𝔭 : Ideal B_ring, 𝔭.IsMaximal → b ∉ 𝔭 →
                  𝔭.map ((Ideal.Quotient.mkₐ ℂ C).comp
                    (renameAlgHom ℂ Sum.inl)).toRingHom ≠ ⊤ ∧
                  ringKrullDim ((R_AZ ⧸ C) ⧸
                    𝔭.map ((Ideal.Quotient.mkₐ ℂ C).comp
                      (renameAlgHom ℂ Sum.inl)).toRingHom) ≤
                    ((d + m - n : ℕ) : WithBot ℕ∞))) := by
      intro ⟨P_i, hPi⟩ k hk C hC
      have : P_i.IsPrime := hPi.1.1
      have hPi_hom : IsHomogIdeal P_i := (isHomogIdeal_coneVanishingIdeal hY).2 P_i hPi
      obtain ⟨d_i, hd_i, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P_i)
      have hd_i1 : 1 ≤ d_i := one_le_dim_of_X_not_mem_homogPrime hPi_hom hk hd_i
      let δ_i := d_i - 1
      have hδ_i : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P_i) =
          ((δ_i + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hd_i, show δ_i + 1 = d_i by omega]
      have hC_dim := incidenceIdeal_minimalPrime_dim hm1 hmn Q P hPQ bP bQ k P_i hPi_hom hk
        hδ_i hC
      have hδ_le_d : δ_i ≤ d := by
        have hδ_le_proj : ((δ_i : ℕ) : WithBot ℕ) ≤ projDimWithBot Y := by
          rw [projDimWithBot_eq_algebraic_dim hY]
          refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨P_i, hPi, d_i, hd_i1, hd_i, rfl⟩
          rintro _ ⟨P', hP', d', _, hd', rfl⟩
          have : P'.IsPrime := hP'.1.1
          have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P') ≤
              ringKrullDim (MvPolynomial (Fin n) ℂ) :=
            Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P'))
              (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
          rw [hd', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
            ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
          have hdn : d' ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : d' - 1 ≤ n)
        exact WithBot.coe_le_coe.mp (hδ_le_proj.trans hd)
      let φ_C : B_ring →ₐ[ℂ] R_AZ ⧸ C :=
        (Ideal.Quotient.mkₐ ℂ C).comp (renameAlgHom ℂ Sum.inl)
      by_cases hinj : Function.Injective φ_C
      · have : C.IsPrime := hC.1.1
        have : IsDomain (R_AZ ⧸ C) := Ideal.Quotient.isDomain C
        have hdB : ringKrullDim B_ring = ((m * (n - m) : ℕ) : WithBot ℕ∞) := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
            ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]
        obtain ⟨b, hb0, hb_spec⟩ := fibreDim_le_generic_of_dominant φ_C hinj hdB hC_dim
        refine ⟨b, hb0, Or.inr ⟨hinj, fun 𝔭 h𝔭 hbp => ?_⟩⟩
        obtain ⟨hne_top, hdim_fib⟩ := hb_spec 𝔭 h𝔭 hbp
        refine ⟨hne_top, ?_⟩
        rw [hdim_fib]
        have hsub_le : δ_i + (m - 1) * (n - m) - m * (n - m) ≤ d + m - n := by
          have hmul : m * (n - m) = (n - m) + (m - 1) * (n - m) := by
            calc m * (n - m) = (1 + (m - 1)) * (n - m) := by congr 1; omega
              _ = (n - m) + (m - 1) * (n - m) := by rw [add_mul, one_mul]
          omega
        exact_mod_cast hsub_le
      · have hker_ne : RingHom.ker φ_C.toRingHom ≠ ⊥ := fun hbot =>
          hinj ((RingHom.injective_iff_ker_eq_bot _).mpr hbot)
        obtain ⟨G, hG_ker, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hG_mem : MvPolynomial.rename Sum.inl G ∈ C :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← renameAlgHom_apply]; exact hG_ker)
        exact ⟨G, hG0, Or.inl hG_mem⟩
    let b_of : (Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1).minimalPrimes}) →
        B_ring := fun tr =>
      if hk : MvPolynomial.X tr.2.1 ∉ tr.1.1 then
        (hcomp_poly ⟨tr.1.1, hS_fin.mem_toFinset.mp tr.1.2⟩ tr.2.1 hk tr.2.2.1 tr.2.2.2).choose
      else 1
    let b_tot : B_ring := ∏ tr ∈ triples, b_of tr
    have hb_tot_ne : b_tot ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro tr _
      dsimp only [b_of]
      by_cases hk : MvPolynomial.X tr.2.1 ∉ tr.1.1
      · rw [dite_eq_left hk]
        exact (hcomp_poly ⟨tr.1.1, hS_fin.mem_toFinset.mp tr.1.2⟩ tr.2.1 hk
          tr.2.2.1 tr.2.2.2).choose_spec.1
      · simp [hk]
    let b_fn : (P →L[ℂ] Q.subspace) → ℂ := fun A =>
      MvPolynomial.eval (fun idx => bV.repr A idx) b_tot
    have hb_fn_ne : b_fn ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := Catlin.Standard.Holomorphic.mvPolynomial_exists_eval_ne_zero_cn hb_tot_ne
      intro hf0
      apply ha₀
      let A₀ : P →L[ℂ] Q.subspace := bV.equivFun.symm (fun k => a₀ k)
      have hA₀ : ∀ idx, bV.repr A₀ idx = a₀ idx := fun idx => by
        change bV.equivFun (bV.equivFun.symm (fun k => a₀ k)) idx = a₀ idx
        rw [bV.equivFun.apply_symm_apply]
      have h0 := congrFun hf0 A₀
      dsimp only [b_fn] at h0
      simp_rw [hA₀] at h0
      exact h0
    obtain ⟨Z, hZ_prop, hZ_eq⟩ := liftChartPoly_frame hmn.le Q P hPQ
      ⟨m * (n - m), bV, b_tot, fun _ => rfl⟩ hb_fn_ne
    refine ⟨Z, hZ_prop, fun S hS_not k => ?_⟩
    rw [hZ_eq] at hS_not
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_range, not_or, Set.mem_image,
      Set.mem_ofPred_eq, not_exists, not_and] at hS_not
    obtain ⟨h_in_range, hA₀_ne⟩ := hS_not
    obtain ⟨A₀, rfl⟩ := not_forall_not.mp h_in_range
    have hbA₀_ne : b_fn A₀ ≠ 0 := fun hb0 => hA₀_ne A₀ hb0 rfl
    let a₀ : Fin (m * (n - m)) → ℂ := fun idx => bV.repr A₀ idx
    let evA₀ : R_AZ →ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ := evalFirstChartAlgHom a₀
    let 𝔭₀ : Ideal B_ring := RingHom.ker (MvPolynomial.eval a₀)
    have h𝔭₀_max : 𝔭₀.IsMaximal := by
      refine RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval a₀) fun c => ⟨MvPolynomial.C c, by simp⟩
    let S_min_k : Finset (Ideal (MvPolynomial (Fin n) ℂ)) :=
      hS_fin.toFinset.filter fun P_i => MvPolynomial.X k ∉ P_i
    let J_fin : Finset (Ideal (MvPolynomial (Fin (n - 1)) ℂ)) :=
      S_min_k.attach.biUnion fun P_i =>
        (Ideal.finite_minimalPrimes_of_isNoetherianRing _
          (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1)).toFinset.attach.image fun C =>
            C.1.map evA₀.toRingHom
    let V : Set (Cn (n - 1)) :=
      {z' : Cn (n - 1) | insertCoord k 1 z' ∈
        affineCone (projOfSet ((Grassmannian.graphChart hmn.le Q P hPQ A₀ : Gr m n) : Set (Cn n)) ∩ Y)}
    have hV_eq : V = ⋃ J ∈ J_fin, mvZeroLocusCn J := by
      ext z'
      have hz_ne : insertCoord k 1 z' ≠ 0 := by
        intro h0
        have hk1 := insertCoord_apply_self k 1 z'
        rw [h0, PiLp.zero_apply] at hk1
        exact one_ne_zero hk1.symm
      have hV_iff : z' ∈ V ↔
          (insertCoord k 1 z' ∈ (Grassmannian.graphChart hmn.le Q P hPQ A₀).subspace ∧
            insertCoord k 1 z' ∈ insert (0 : Cn n) (affineCone Y)) := by
        simp only [V, affineCone, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨_, hS_mem, hY_mem⟩
          refine ⟨?_, Or.inr ⟨hz_ne, ?_⟩⟩
          · obtain ⟨v, hv, hvS, hv_eq⟩ := hS_mem
            have hmem : insertCoord k 1 z' ∈ (ProjCn.mk v hv).submodule :=
              hv_eq ▸ (ProjCn.mem_submodule_iff hz_ne).mp rfl
            rw [show (ProjCn.mk v hv).submodule = ℂ ∙ v from Projectivization.submodule_mk v hv,
              Submodule.mem_span_singleton] at hmem
            obtain ⟨c, hc⟩ := hmem
            rw [← hc]
            exact (Grassmannian.graphChart hmn.le Q P hPQ A₀).subspace.smul_mem c hvS
          · simpa using hY_mem
        · rintro ⟨hS_mem, h0 | ⟨_, hY_mem⟩⟩
          · exact False.elim (hz_ne h0)
          · refine ⟨hz_ne, ⟨insertCoord k 1 z', hz_ne, hS_mem, rfl⟩, ?_⟩
            simpa using hY_mem
      rw [hV_iff, hS_min_eq, Set.mem_iUnion₂]
      constructor
      · rintro ⟨hS_mem, P_i, hPi, hzPi⟩
        have hk_not : MvPolynomial.X k ∉ P_i := by
          intro hmem
          have hev := hzPi (MvPolynomial.X k) hmem
          have hk1 := insertCoord_apply_self k 1 z'
          simp only [MvPolynomial.eval_X, hk1] at hev
          exact one_ne_zero hev
        obtain ⟨p_z, hp_z⟩ := (Grassmannian.mem_graphChart_iff hmn.le Q P hPQ A₀ _).mp hS_mem
        have hPQ_eq : complProjQ hPQ (insertCoord k 1 z') =
            A₀ (complProjP hPQ (insertCoord k 1 z')) := by
          rw [hp_z, complProjQ_add, complProjP_add]
        have hI_eval := (incidenceIdeal_zeroLocus_iff hmn Q P hPQ bP bQ k P_i A₀ z').mpr
          ⟨hzPi, hPQ_eq⟩
        let I_inc := incidenceIdeal hmn Q P hPQ bP bQ k P_i
        have hI_min_fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I_inc
        have hex_C : ∃ C ∈ I_inc.minimalPrimes,
            ∀ f ∈ C, MvPolynomial.eval (Sum.elim a₀ (fun j => z' j)) f = 0 := by
          by_contra hnone
          push Not at hnone
          let prod_f : R_AZ := ∏ C ∈ hI_min_fin.toFinset.attach,
            (hnone C.1 (hI_min_fin.mem_toFinset.mp C.2)).choose
          have hprod_mem : prod_f ∈ I_inc.radical := by
            rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
            intro C hC
            let C' : hI_min_fin.toFinset := ⟨C, hI_min_fin.mem_toFinset.mpr hC⟩
            have hmem : C' ∈ hI_min_fin.toFinset.attach := Finset.mem_attach _ _
            dsimp only [prod_f]
            rw [← Finset.mul_prod_erase _ _ hmem]
            exact C.mul_mem_right _ (hnone C hC).choose_spec.1
          obtain ⟨t, ht⟩ := hprod_mem
          have ha₀_eq : (fun idx => (chartHomBasis hmn.le Q P hPQ bP bQ).repr A₀ idx) = a₀ := rfl
          have hpow0 := hI_eval (prod_f ^ t) ht
          rw [ha₀_eq, map_pow] at hpow0
          have hev0 := eq_zero_of_pow_eq_zero hpow0
          dsimp only [prod_f] at hev0
          rw [map_prod, Finset.prod_eq_zero_iff] at hev0
          obtain ⟨C', _, hC'0⟩ := hev0
          exact (hnone C'.1 (hI_min_fin.mem_toFinset.mp C'.2)).choose_spec.2 hC'0
        obtain ⟨C, hC, hC_eval⟩ := hex_C
        refine Set.mem_iUnion₂.mpr ⟨C.map evA₀.toRingHom, ?_, ?_⟩
        · simp only [J_fin, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
            Subtype.exists]
          exact ⟨P_i, Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hPi, hk_not⟩,
            C, hI_min_fin.mem_toFinset.mpr hC, rfl⟩
        · intro g hg
          rw [Ideal.mem_map_iff_of_surjective (evalFirstChartAlgHom a₀).toRingHom
            (evalFirstChartAlgHom_surjective a₀)] at hg
          obtain ⟨f, hfC, rfl⟩ := hg
          change MvPolynomial.eval (fun j => z' j) (evalFirstChartAlgHom a₀ f) = 0
          have hev_eq : MvPolynomial.eval (fun j => z' j) (evalFirstChartAlgHom a₀ f) =
              MvPolynomial.eval (Sum.elim a₀ (fun j => z' j)) f := by
            change (MvPolynomial.aeval (R := ℂ) (fun j => z' j))
              (MvPolynomial.aeval (Sum.elim (fun idx => MvPolynomial.C (a₀ idx)) MvPolynomial.X) f) =
              MvPolynomial.aeval (R := ℂ) (Sum.elim a₀ (fun j => z' j)) f
            rw [← AlgHom.comp_apply]
            congr 1
            apply MvPolynomial.algHom_ext
            rintro (idx | j) <;> simp
          rw [hev_eq]
          exact hC_eval f hfC
      · intro hzJ
        rw [Set.mem_iUnion₂] at hzJ
        obtain ⟨J, hJ, hzJ⟩ := hzJ
        simp only [J_fin, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
          Subtype.exists] at hJ
        obtain ⟨P_i, hPi_k, C, hC, rfl⟩ := hJ
        have hPi : P_i ∈ S_min := hS_fin.mem_toFinset.mp (Finset.mem_filter.mp hPi_k).1
        have hC' : C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i).minimalPrimes :=
          (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).mem_toFinset.mp hC
        have hI_eval : ∀ f ∈ incidenceIdeal hmn Q P hPQ bP bQ k P_i,
            MvPolynomial.eval (Sum.elim a₀ (fun j => z' j)) f = 0 := by
          intro f hf
          have hev_eq : MvPolynomial.eval (Sum.elim a₀ (fun j => z' j)) f =
              MvPolynomial.eval (fun j => z' j) (evalFirstChartAlgHom a₀ f) := by
            change MvPolynomial.aeval (R := ℂ) (Sum.elim a₀ (fun j => z' j)) f =
              (MvPolynomial.aeval (R := ℂ) (fun j => z' j))
                (MvPolynomial.aeval (Sum.elim (fun idx => MvPolynomial.C (a₀ idx)) MvPolynomial.X) f)
            rw [← AlgHom.comp_apply]
            congr 1
            apply MvPolynomial.algHom_ext
            rintro (idx | j) <;> simp
          rw [hev_eq]
          exact hzJ _ (Ideal.mem_map_of_mem _ (hC'.1.2 hf))
        obtain ⟨hzPi, hPQ_eq⟩ := (incidenceIdeal_zeroLocus_iff hmn Q P hPQ bP bQ k P_i A₀ z').mp
          hI_eval
        refine ⟨?_, P_i, hPi, hzPi⟩
        rw [Grassmannian.mem_graphChart_iff]
        refine ⟨complProjP hPQ (insertCoord k 1 z'), ?_⟩
        rw [← hPQ_eq, complProj_add_eq]
    have hV_ideal : affineVanishingIdeal V = J_fin.inf fun J => J.radical := by
      have hbi : (⋃ J ∈ J_fin, mvZeroLocusCn J) = ⋃ J ∈ (J_fin : Set _), mvZeroLocusCn J := rfl
      rw [hV_eq]
      apply le_antisymm
      · refine Finset.le_inf fun J hJ => ?_
        rw [← affineVanishingIdeal_mvZeroLocusCn' J]
        intro f hf x hx
        exact hf x (Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩)
      · intro f hf
        unfold affineVanishingIdeal
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        have hx' : Cn.mk x ∈ ⋃ J ∈ J_fin, mvZeroLocusCn J := hx
        rw [Set.mem_iUnion₂] at hx'
        obtain ⟨J, hJ, hxJ⟩ := hx'
        have hfJ : f ∈ J.radical :=
          (Finset.inf_le (f := fun J : Ideal (MvPolynomial (Fin (n - 1)) ℂ) => J.radical) hJ) hf
        rw [← affineVanishingIdeal_mvZeroLocusCn' J, affineVanishingIdeal,
          MvPolynomial.mem_vanishingIdeal_iff] at hfJ
        exact hfJ x hxJ
    unfold affineAlgDimWithBot
    refine csSup_le' ?_
    rintro _ ⟨R, hR, dR, hdR, rfl⟩
    have hR_prime : R.IsPrime := hR.1.1
    have hinf_le : J_fin.inf (fun J => J.radical) ≤ R := by
      rw [← hV_ideal]
      exact hR.1.2
    obtain ⟨J, hJ_fin, hJ_rad_le⟩ := (hR_prime.inf_le').mp hinf_le
    have hJ_le : J ≤ R := Ideal.le_radical.trans hJ_rad_le
    simp only [J_fin, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Subtype.exists] at hJ_fin
    obtain ⟨P_i, hPi_k, C, hC_fin, rfl⟩ := hJ_fin
    have hPi : P_i ∈ S_min := hS_fin.mem_toFinset.mp (Finset.mem_filter.mp hPi_k).1
    have hk_not : MvPolynomial.X k ∉ P_i := (Finset.mem_filter.mp hPi_k).2
    have hC : C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i).minimalPrimes :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).mem_toFinset.mp hC_fin
    let tr : Σ (P_i : hS_fin.toFinset) (k : Fin n),
        {C : Ideal R_AZ // C ∈ (incidenceIdeal hmn Q P hPQ bP bQ k P_i.1).minimalPrimes} :=
      ⟨⟨P_i, hS_fin.mem_toFinset.mpr hPi⟩, k, ⟨C, hC⟩⟩
    have htr_mem : tr ∈ triples := by
      simp only [triples, Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hk_not, Finset.mem_image.mpr
        ⟨⟨C, (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).mem_toFinset.mpr hC⟩,
          Finset.mem_attach _ _, rfl⟩⟩
    have hb_tr_ne : MvPolynomial.eval a₀ (b_of tr) ≠ 0 := by
      intro h0
      apply hbA₀_ne
      change MvPolynomial.eval a₀ b_tot = 0
      dsimp only [b_tot]
      rw [map_prod]
      exact Finset.prod_eq_zero htr_mem h0
    have hb_not_𝔭 : (b_of tr) ∉ 𝔭₀ := fun hmem => hb_tr_ne hmem
    have hb_spec := (hcomp_poly ⟨P_i, hPi⟩ k hk_not C hC).choose_spec.2
    have hb_eq : b_of tr = (hcomp_poly ⟨P_i, hPi⟩ k hk_not C hC).choose := by
      dsimp only [b_of]; rw [dite_eq_left hk_not]
    rw [← hb_eq] at hb_spec
    rcases hb_spec with hker_mem | ⟨_, hdim_spec⟩
    · exfalso
      have hev_unit : MvPolynomial.C (MvPolynomial.eval a₀ (b_of tr)) ∈ C.map evA₀.toRingHom := by
        have h1 : evA₀ (MvPolynomial.rename Sum.inl (b_of tr)) ∈ C.map evA₀.toRingHom :=
          Ideal.mem_map_of_mem _ hker_mem
        have hcomp : evA₀.comp (renameAlgHom ℂ Sum.inl) =
            (Algebra.ofId ℂ (MvPolynomial (Fin (n - 1)) ℂ)).comp (MvPolynomial.aeval a₀) := by
          apply MvPolynomial.algHom_ext
          intro idx
          rw [AlgHom.comp_apply, renameAlgHom_apply, MvPolynomial.rename_X]
          dsimp only [evA₀, evalFirstChartAlgHom]
          rw [MvPolynomial.aeval_X, Sum.elim_inl]
          simp
        have hval := AlgHom.congr_fun hcomp (b_of tr)
        rw [AlgHom.coe_comp, Function.comp_apply, renameAlgHom_apply] at hval
        simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
          hval ▸ h1
      have htop : C.map evA₀.toRingHom = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hev_unit ((IsUnit.mk0 _ hb_tr_ne).map MvPolynomial.C)
      exact hR_prime.ne_top (top_unique (htop ▸ hJ_le))
    · obtain ⟨_, hdim_fib⟩ := hdim_spec 𝔭₀ h𝔭₀_max hb_not_𝔭
      let φ_C : B_ring →ₐ[ℂ] R_AZ ⧸ C :=
        (Ideal.Quotient.mkₐ ℂ C).comp (renameAlgHom ℂ Sum.inl)
      let θ : R_AZ ⧸ C →+* MvPolynomial (Fin (n - 1)) ℂ ⧸ C.map evA₀.toRingHom :=
        Ideal.quotientMap (C.map evA₀.toRingHom) evA₀.toRingHom Ideal.le_comap_map
      have hθ_surj : Function.Surjective θ :=
        Ideal.quotientMap_surjective (evalFirstChartAlgHom_surjective a₀)
      have hθ_ker : RingHom.ker θ = 𝔭₀.map φ_C.toRingHom := by
        apply le_antisymm
        · intro x hx
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [RingHom.mem_ker] at hx
          change Ideal.Quotient.mk (C.map evA₀.toRingHom) (evA₀ f) = 0 at hx
          rw [Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_map_iff_of_surjective evA₀.toRingHom (evalFirstChartAlgHom_surjective a₀)] at hx
          obtain ⟨h, hhC, hh_eq⟩ := hx
          have hker_ev : f - h ∈ RingHom.ker evA₀.toRingHom := by
            rw [RingHom.mem_ker, map_sub]
            change evA₀ f - evA₀ h = 0
            change evA₀ h = evA₀ f at hh_eq
            rw [hh_eq, sub_self]
          rw [ker_evalFirstChartAlgHom a₀] at hker_ev
          have hmk_eq : Ideal.Quotient.mk C f = Ideal.Quotient.mk C (f - h) := by
            rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hhC, sub_zero]
          rw [hmk_eq]
          have hsub : Ideal.map (Ideal.Quotient.mk C)
              (Ideal.map (MvPolynomial.rename (Sum.inl : Fin (m * (n - m)) →
                Fin (m * (n - m)) ⊕ Fin (n - 1))).toRingHom 𝔭₀) ≤ 𝔭₀.map φ_C.toRingHom := by
            rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
            intro g hg
            rw [Ideal.mem_comap, Ideal.mem_comap]
            change Ideal.Quotient.mk C (MvPolynomial.rename Sum.inl g) ∈ 𝔭₀.map φ_C.toRingHom
            rw [← renameAlgHom_apply]
            exact Ideal.mem_map_of_mem φ_C.toRingHom hg
          exact hsub (Ideal.mem_map_of_mem (Ideal.Quotient.mk C) hker_ev)
        · rw [Ideal.map_le_iff_le_comap]
          intro g hg
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Ideal.Quotient.mk (C.map evA₀.toRingHom) (evA₀ (renameAlgHom ℂ Sum.inl g)) = 0
          rw [renameAlgHom_apply]
          have hcomp : evA₀.comp (renameAlgHom ℂ Sum.inl) =
              (Algebra.ofId ℂ (MvPolynomial (Fin (n - 1)) ℂ)).comp (MvPolynomial.aeval a₀) := by
            apply MvPolynomial.algHom_ext
            intro idx
            rw [AlgHom.comp_apply, renameAlgHom_apply, MvPolynomial.rename_X]
            dsimp only [evA₀, evalFirstChartAlgHom]
            rw [MvPolynomial.aeval_X, Sum.elim_inl]
            simp
          have hg0 : MvPolynomial.eval a₀ g = 0 := hg
          have hval := AlgHom.congr_fun hcomp g
          rw [AlgHom.coe_comp, Function.comp_apply, renameAlgHom_apply] at hval
          have hval' : evA₀ (MvPolynomial.rename Sum.inl g) = 0 := by
            simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
              hg0] using hval
          rw [hval', map_zero]
      let e_fib := (Ideal.quotEquivOfEq hθ_ker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hθ_surj)
      have hdim_eq : ringKrullDim ((R_AZ ⧸ C) ⧸ 𝔭₀.map φ_C.toRingHom) =
          ringKrullDim (MvPolynomial (Fin (n - 1)) ℂ ⧸ C.map evA₀.toRingHom) :=
        ringKrullDim_eq_of_ringEquiv e_fib
      have hdim_J : ringKrullDim (MvPolynomial (Fin (n - 1)) ℂ ⧸ C.map evA₀.toRingHom) ≤
          ((d + m - n : ℕ) : WithBot ℕ∞) := by
        rw [← hdim_eq]
        exact hdim_fib
      let q_R : MvPolynomial (Fin (n - 1)) ℂ ⧸ C.map evA₀.toRingHom →+*
          MvPolynomial (Fin (n - 1)) ℂ ⧸ R :=
        Ideal.quotientMap R (RingHom.id _) (by simpa using hJ_le)
      have hdim_R_le : ringKrullDim (MvPolynomial (Fin (n - 1)) ℂ ⧸ R) ≤
          ringKrullDim (MvPolynomial (Fin (n - 1)) ℂ ⧸ C.map evA₀.toRingHom) :=
        Order.krullDim_le_of_strictMono (PrimeSpectrum.comap q_R)
          (RingHom.strictMono_comap_of_surjective (Ideal.quotientMap_surjective Function.surjective_id))
      have hle_tot : (dR : WithBot ℕ∞) ≤ ((d + m - n : ℕ) : WithBot ℕ∞) :=
        hdR ▸ hdim_R_le.trans hdim_J
      exact_mod_cast hle_tot
  · rw [Set.not_nonempty_iff_eq_empty] at hY_ne
    refine ⟨∅, ProjectiveGeneric.isProperZariskiClosed_empty hmn.le, fun S _ k => ?_⟩
    have hemp : {z' : Cn (n - 1) |
        insertCoord k 1 z' ∈ affineCone (projOfSet (S : Set (Cn n)) ∩ Y)} = ∅ := by
      ext z'; simp [affineCone, hY_ne]
    rw [hemp]
    unfold affineAlgDimWithBot
    have hV_top : affineVanishingIdeal (∅ : Set (Cn (n - 1))) = ⊤ := by
      unfold affineVanishingIdeal
      rw [Ideal.eq_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact False.elim hx
    rw [hV_top]
    have hmin_emp : (⊤ : Ideal (MvPolynomial (Fin (n - 1)) ℂ)).minimalPrimes = ∅ := by
      ext P
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hP
      exact hP.1.1.ne_top (top_unique hP.1.2)
    rw [hmin_emp]
    simp

end Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety
