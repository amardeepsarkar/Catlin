import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge

/-!
# Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination

Main theorem of projective elimination theory over `ℂ` (Harris Thm. 3.5, Mumford):
the image of a closed projective-affine or biprojective algebraic correspondence under projection
to the affine, projective, or Grassmannian factor is Zariski closed, proved via Macaulay
resultant matrices and the Nullstellensatz. Deduces projectivity of linear projection from an
external point `p₀ ∉ Y`.

Supporting infrastructure for `pf-p10-proj-elim` and downstream `Projective` modules.

## Main declarations

* `IsHomogInLeft`, `IsBihomog`.
* `isHomogInLeft_eval_wellDefined`.
* `projective_elimination_closed` (target of `pf-p10-proj-elim`).
* `projective_elimination_closed_homog`, `projective_elimination_closed_proj`,
  `projective_elimination_closed_gr`, `isProjectiveAlgebraicSet_projFromPoint`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge

namespace Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination

/-! ### Core definitions -/

/-- A polynomial in `ℂ[x₁, …, xₙ, y₁, …, y_M]` is homogeneous of degree `d` in the left
(projective) block `Fin n`. -/
def IsHomogInLeft {n M : ℕ} (F : MvPolynomial (Fin n ⊕ Fin M) ℂ) (d : ℕ) : Prop :=
  F.IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) d

/-- A polynomial in `ℂ[x₁, …, xₙ, y₁, …, y_M]` is bihomogeneous of bidegree `(d, e)` in the left
`Fin n` and right `Fin M` blocks. -/
def IsBihomog {n M : ℕ} (F : MvPolynomial (Fin n ⊕ Fin M) ℂ) (d e : ℕ) : Prop :=
  IsHomogInLeft F d ∧
    F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => (1 : ℕ))) e

/-! ### Private Helpers: Partial Evaluation, Block Decomposition, and Macaulay Matrices -/

private def leftWeight (n M : ℕ) : Fin n ⊕ Fin M → ℕ :=
  Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)

private def rightWeight (n M : ℕ) : Fin n ⊕ Fin M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => (1 : ℕ))

private noncomputable def evalLeft {n M : ℕ} (y : Cn M) :
    MvPolynomial (Fin n ⊕ Fin M) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j)))

private lemma eval_evalLeft {n M : ℕ} (x : Fin n → ℂ) (y : Cn M)
    (F : MvPolynomial (Fin n ⊕ Fin M) ℂ) :
    MvPolynomial.eval x (evalLeft y F) = MvPolynomial.eval (Sum.elim x (fun j => y j)) F := by
  change (MvPolynomial.aeval (R := ℂ) x) (evalLeft y F) =
    MvPolynomial.aeval (R := ℂ) (Sum.elim x (fun j => y j)) F
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (i | j) <;> simp [evalLeft]

private lemma isHomogeneous_evalLeft {n M d : ℕ}
    {F : MvPolynomial (Fin n ⊕ Fin M) ℂ} (hF : IsHomogInLeft F d) (y : Cn M) :
    (evalLeft y F).IsHomogeneous d := by
  classical
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [MvPolynomial.isHomogeneous_zero]
  | add p q _ _ ihp ihq =>
    rw [map_add]
    exact ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : evalLeft y (MvPolynomial.C r : MvPolynomial (Fin n ⊕ Fin M) ℂ) = MvPolynomial.C r := by
      simp [evalLeft]
    rw [hC]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ r
    dsimp only [Finsupp.prod]
    simp_rw [map_pow]
    have hdeg : (∑ k ∈ s.support, s k * leftWeight n M k) = d := by
      rw [← hs, Finsupp.weight_apply]
      simp [leftWeight, Finsupp.sum]
    rw [← hdeg]
    exact MvPolynomial.IsHomogeneous.prod s.support
      (fun k => (evalLeft y (MvPolynomial.X k)) ^ s k)
      (fun k => s k * leftWeight n M k) fun k _ => by
        cases k with
        | inl i =>
          simp only [evalLeft, MvPolynomial.aeval_X, Sum.elim_inl, leftWeight, mul_one]
          exact MvPolynomial.isHomogeneous_X_pow i (s (Sum.inl i))
        | inr j =>
          simp only [evalLeft, MvPolynomial.aeval_X, Sum.elim_inr, leftWeight, mul_zero]
          rw [← map_pow]
          exact MvPolynomial.isHomogeneous_C _ _

private lemma isHomogInLeft_aeval {n m M d : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d)
    {L : Fin n → MvPolynomial (Fin m ⊕ Fin M) ℂ}
    (hL : ∀ i : Fin n, (L i).IsWeightedHomogeneous (leftWeight m M) 1) :
    IsHomogInLeft (MvPolynomial.aeval L P) d := by
  change P.IsWeightedHomogeneous 1 d at hP
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [MvPolynomial.isWeightedHomogeneous_zero, IsHomogInLeft]
  | add p q _ _ ihp ihq =>
    rw [map_add]
    exact ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.aeval_monomial]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ r
    dsimp only [Finsupp.prod]
    have hdeg : (∑ i ∈ s.support, s i) = d := by
      rw [← hs, Finsupp.weight_apply]
      simp [Finsupp.sum]
    change (∏ i ∈ s.support, L i ^ s i).IsWeightedHomogeneous (leftWeight m M) d
    rw [← hdeg]
    exact MvPolynomial.IsWeightedHomogeneous.prod s.support
      (fun i => L i ^ s i) (fun i => s i) fun i _ => by
        simpa [smul_eq_mul] using (hL i).pow (s i)

private noncomputable def toLeftPoly {n M : ℕ} :
    MvPolynomial (Fin n ⊕ Fin M) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) (MvPolynomial (Fin M) ℂ) :=
  MvPolynomial.sumAlgEquiv ℂ (Fin n) (Fin M)

private lemma map_eval_toLeftPoly {n M : ℕ} (y : Cn M)
    (F : MvPolynomial (Fin n ⊕ Fin M) ℂ) :
    MvPolynomial.map (MvPolynomial.eval (fun j => y j)) (toLeftPoly F) = evalLeft y F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [toLeftPoly, evalLeft]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, hp]
    cases k with
    | inl i => simp [toLeftPoly, evalLeft]
    | inr j => simp [toLeftPoly, evalLeft]

private lemma isHomogeneous_coeff_prod_toLeftPoly {n M : ℕ} (r : ℂ) (s : Fin n ⊕ Fin M →₀ ℕ)
    (t : Finset (Fin n ⊕ Fin M)) (α : Fin n →₀ ℕ) :
    ((MvPolynomial.C (MvPolynomial.C r) *
        ∏ k ∈ t, (toLeftPoly (MvPolynomial.X k)) ^ s k).coeff α).IsHomogeneous
      (∑ k ∈ t, s k * rightWeight n M k) := by
  classical
  induction t using Finset.induction_on generalizing α with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.sum_empty, MvPolynomial.coeff_C]
    split_ifs
    · exact MvPolynomial.isHomogeneous_C _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | @insert k t hkt ih =>
    rw [Finset.prod_insert hkt, Finset.sum_insert hkt]
    have hmul : MvPolynomial.C (MvPolynomial.C r) *
        ((toLeftPoly (MvPolynomial.X k)) ^ s k *
          ∏ k' ∈ t, (toLeftPoly (MvPolynomial.X k')) ^ s k') =
        (toLeftPoly (MvPolynomial.X k)) ^ s k *
          (MvPolynomial.C (MvPolynomial.C r) *
            ∏ k' ∈ t, (toLeftPoly (MvPolynomial.X k')) ^ s k') := by
      ring
    rw [hmul]
    cases k with
    | inl i =>
      have hX : (toLeftPoly (MvPolynomial.X (Sum.inl i : Fin n ⊕ Fin M))) ^ s (Sum.inl i) =
          MvPolynomial.monomial (Finsupp.single i (s (Sum.inl i))) (1 : MvPolynomial (Fin M) ℂ) := by
        simp [toLeftPoly, MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.coeff_monomial_mul',
        show rightWeight n M (Sum.inl i) = 0 from rfl, mul_zero, zero_add]
      split_ifs
      · simpa using ih (α - Finsupp.single i (s (Sum.inl i)))
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | inr j =>
      have hX : (toLeftPoly (MvPolynomial.X (Sum.inr j : Fin n ⊕ Fin M))) ^ s (Sum.inr j) =
          MvPolynomial.C (MvPolynomial.X j ^ s (Sum.inr j)) := by
        rw [← map_pow]
        simp [toLeftPoly]
      rw [hX, MvPolynomial.coeff_C_mul, show rightWeight n M (Sum.inr j) = 1 from rfl, mul_one]
      exact (MvPolynomial.isHomogeneous_X_pow j (s (Sum.inr j))).mul (ih α)

private lemma isHomogeneous_toLeftPoly_coeff {n M e : ℕ}
    {F : MvPolynomial (Fin n ⊕ Fin M) ℂ}
    (hF : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => (1 : ℕ))) e)
    (α : Fin n →₀ ℕ) :
    ((toLeftPoly F).coeff α).IsHomogeneous e := by
  classical
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [MvPolynomial.isHomogeneous_zero]
  | add p q _ _ ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : toLeftPoly (MvPolynomial.C r : MvPolynomial (Fin n ⊕ Fin M) ℂ) =
        MvPolynomial.C (MvPolynomial.C r) := by
      simp [toLeftPoly]
    rw [hC]
    dsimp only [Finsupp.prod]
    simp_rw [map_pow]
    have hdeg : (∑ k ∈ s.support, s k * rightWeight n M k) = e := by
      rw [← hs, Finsupp.weight_apply]
      simp [rightWeight, Finsupp.sum]
    rw [← hdeg]
    exact isHomogeneous_coeff_prod_toLeftPoly r s s.support α

private noncomputable def monDeg (n N : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (N + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))).filter
    (fun α => α.degree = N)

private lemma mem_monDeg {n N : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monDeg n N ↔ α.degree = N := by
  unfold monDeg
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hdeg⟩
    have hle : ∀ i : Fin n, α i < N + 1 := fun i => by
      have hi_le : α i ≤ α.degree := by
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]
          exact Nat.zero_le _
      omega
    refine ⟨fun i => ⟨α i, hle i⟩, Finset.mem_univ _, ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply α

private noncomputable def macaulayCols {k : ℕ} (n : ℕ) (d : Fin k → ℕ) (N : ℕ) :
    Finset (Σ _ : Fin k, Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin k)).sigma fun a =>
    if d a ≤ N then monDeg n (N - d a) else ∅

private lemma mem_macaulayCols {k n : ℕ} {d : Fin k → ℕ} {N : ℕ}
    {p : Σ _ : Fin k, Fin n →₀ ℕ} :
    p ∈ macaulayCols n d N ↔ p.2.degree + d p.1 = N := by
  rcases p with ⟨a, β⟩
  unfold macaulayCols
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
  split_ifs with hle
  · rw [mem_monDeg]
    omega
  · simp only [Finset.notMem_empty, false_iff]
    omega

private noncomputable def macaulayMat {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d : Fin k → ℕ) (N : ℕ) :
    Matrix ↥(monDeg n N) ↥(macaulayCols n d N) (MvPolynomial (Fin M) ℂ) :=
  fun row col => (MvPolynomial.monomial col.1.2 1 * toLeftPoly (F col.1.1)).coeff row.1

private noncomputable def macaulayMinor {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d : Fin k → ℕ) (N : ℕ)
    (γ : ↥(monDeg n N) → ↥(macaulayCols n d N)) : MvPolynomial (Fin M) ℂ :=
  ((macaulayMat F d N).submatrix id γ).det

private lemma isHomogeneous_macaulayMinor {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d e : Fin k → ℕ)
    (hbihom : ∀ a : Fin k, IsBihomog (F a) (d a) (e a)) (N : ℕ)
    (γ : ↥(monDeg n N) → ↥(macaulayCols n d N)) :
    (macaulayMinor F d N γ).IsHomogeneous (∑ i : ↥(monDeg n N), e (γ i).1.1) := by
  classical
  unfold macaulayMinor
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun σ _ => ?_
  have hprod :
      (∏ i : ↥(monDeg n N), ((macaulayMat F d N).submatrix id γ) (σ i) i).IsHomogeneous
        (∑ i : ↥(monDeg n N), e (γ i).1.1) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, macaulayMat, MvPolynomial.coeff_monomial_mul',
      one_mul]
    split_ifs
    · exact isHomogeneous_toLeftPoly_coeff (hbihom (γ i).1.1).2 _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · simpa [hsign] using hprod
  · simpa [hsign] using hprod.neg

private lemma span_cols_eq_top_iff_exists_det_ne_zero {R C : Type*}
    [Fintype R] [DecidableEq R] [Fintype C] (A : Matrix R C ℂ) :
    Submodule.span ℂ (Set.range fun j : C => fun i : R => A i j) = ⊤ ↔
      ∃ γ : R → C, (A.submatrix id γ).det ≠ 0 := by
  classical
  let cols : C → (R → ℂ) := fun j i => A i j
  constructor
  · intro hspan
    obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ cols
    have : Finite κ := Finite.of_injective a ha_inj
    let : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = Fintype.card R := by
      rw [← finrank_span_eq_card ha_li, ha_span, hspan, finrank_top, Module.finrank_pi ℂ]
    let e : R ≃ κ := Fintype.equivOfCardEq hcard.symm
    let γ : R → C := fun i => a (e i)
    have hγ_li : LinearIndependent ℂ (fun k : R => cols (γ k)) :=
      ha_li.comp e e.injective
    refine ⟨γ, fun hdet0 => ?_⟩
    obtain ⟨u, hu_ne, hu_vec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 : ∑ k : R, u k • cols (γ k) = 0 := by
      ext i
      have hi := congrFun hu_vec i
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, mul_comm] using hi
    exact hu_ne (funext fun k => Fintype.linearIndependent_iff.mp hγ_li u hsum0 k)
  · rintro ⟨γ, hdet⟩
    rw [eq_top_iff]
    intro v _
    let B : Matrix R R ℂ := A.submatrix id γ
    let u : R → ℂ := B⁻¹.mulVec v
    have hBu : B.mulVec u = v := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hv_eq : v = ∑ k : R, u k • cols (γ k) := by
      ext i
      have hi := congrFun hBu i
      simpa [B, Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, mul_comm] using hi.symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ k, rfl⟩)

/-! ### Main Elimination Theorems -/

theorem isHomogInLeft_eval_wellDefined {n M d : ℕ}
    {F : MvPolynomial (Fin n ⊕ Fin M) ℂ} (hF : IsHomogInLeft F d)
    {v : Cn n} (hv : v ≠ 0) (y : Cn M) :
    MvPolynomial.eval (Sum.elim (fun i => v i) (fun j => y j)) F = 0 ↔
      MvPolynomial.eval (Sum.elim (fun i => (ProjCn.mk v hv).rep i) (fun j => y j)) F = 0 := by
  have hv_sub : v ∈ (ProjCn.mk v hv).submodule := (ProjCn.mem_submodule_iff hv).mp rfl
  let yP : Projectivization ℂ (Cn n) := ProjCn.mk v hv
  have hvP : v ∈ Projectivization.submodule yP := hv_sub
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
  obtain ⟨c, hc⟩ := hvP
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; exact hv hc.symm
  have hveq : v = c • (ProjCn.mk v hv).rep := hc.symm
  rw [← eval_evalLeft, ← eval_evalLeft]
  have h1 : (fun i => v i) = (fun i => (c • (ProjCn.mk v hv).rep) i) := by
    ext i; exact congrArg (fun z : Cn n => z i) hveq
  rw [h1, isHomogeneous_eval_smul (isHomogeneous_evalLeft hF y) c (ProjCn.mk v hv).rep]
  simp [pow_ne_zero d hc0]

private lemma macaulay_elimination_pos {n M k : ℕ} (_hn : 1 ≤ n)
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d : Fin k → ℕ)
    (hhom : ∀ a : Fin k, IsHomogInLeft (F a) (d a)) :
    let J : Ideal (MvPolynomial (Fin M) ℂ) :=
      Ideal.span {G : MvPolynomial (Fin M) ℂ |
        ∃ (N : ℕ) (_ : 1 ≤ N) (γ : ↥(monDeg n N) → ↥(macaulayCols n d N)),
          G = macaulayMinor F d N γ}
    {y : Cn M | ∃ x : ProjCn n, ∀ a : Fin k,
      MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F a) = 0} =
    {y : Cn M | ∀ G ∈ J, MvPolynomial.eval (fun j => y j) G = 0} := by
  classical
  intro J
  ext y
  let f : Fin k → MvPolynomial (Fin n) ℂ := fun a => evalLeft y (F a)
  let I_y : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range f)
  let m0 : Ideal (MvPolynomial (Fin n) ℂ) :=
    Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i)
  have hf_hom : ∀ a : Fin k, (f a).IsHomogeneous (d a) :=
    fun a => isHomogeneous_evalLeft (hhom a) y
  have hstepA :
      (∃ x : ProjCn n, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F a) = 0) ↔
      ¬ (MvPolynomial.zeroLocus ℂ I_y ⊆ {(0 : Fin n → ℂ)}) := by
    have hzl : MvPolynomial.zeroLocus ℂ I_y =
        {v : Fin n → ℂ | ∀ a : Fin k, MvPolynomial.eval v (f a) = 0} := by
      rw [MvPolynomial.zeroLocus_span]
      ext v
      simp
    rw [hzl]
    constructor
    · rintro ⟨x, hx⟩ hsub
      have hx_mem : (fun i => x.rep i) ∈
          {v : Fin n → ℂ | ∀ a : Fin k, MvPolynomial.eval v (f a) = 0} := fun a => by
        rw [eval_evalLeft]
        exact hx a
      have hx0 : (fun i => x.rep i) = 0 := hsub hx_mem
      exact x.rep_nonzero (Cn.ext fun i => congrFun hx0 i)
    · intro hnot
      rw [Set.not_subset] at hnot
      obtain ⟨v, hv_mem, hv_ne⟩ := hnot
      have hv_cn : Cn.mk v ≠ 0 := fun h0 => hv_ne (funext fun i => by
        simpa using congrArg (fun z : Cn n => z i) h0)
      refine ⟨ProjCn.mk (Cn.mk v) hv_cn, fun a => ?_⟩
      rw [← isHomogInLeft_eval_wellDefined (hhom a) hv_cn y, ← eval_evalLeft]
      exact hv_mem a
  have hstepB :
      MvPolynomial.zeroLocus ℂ I_y ⊆ {(0 : Fin n → ℂ)} ↔ m0 ≤ I_y.radical := by
    constructor
    · intro hsub
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      change MvPolynomial.X i ∈ I_y.radical
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I_y,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      have hv0 : v = 0 := hsub hv
      simp [hv0]
    · intro hle v hv
      rw [Set.mem_singleton_iff]
      ext i
      have hXi : MvPolynomial.X i ∈ I_y.radical := hle (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨m, hm⟩ := hXi
      have hev : MvPolynomial.aeval (R := ℂ) v ((MvPolynomial.X i) ^ m) = 0 := hv _ hm
      simp only [map_pow, MvPolynomial.aeval_X, pow_eq_zero_iff'] at hev
      exact hev.1
  have hstepC :
      m0 ≤ I_y.radical ↔
        ∃ N : ℕ, 1 ≤ N ∧ ∀ α ∈ monDeg n N, MvPolynomial.monomial α (1 : ℂ) ∈ I_y := by
    constructor
    · intro hle
      have hpow : ∀ i : Fin n, ∃ m : ℕ, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ m ∈ I_y :=
        fun i => hle (Ideal.subset_span ⟨i, rfl⟩)
      let m : Fin n → ℕ := fun i => (hpow i).choose
      let N : ℕ := (∑ i : Fin n, m i) + 1
      refine ⟨N, by omega, fun α hα => ?_⟩
      have hdeg : α.degree = N := mem_monDeg.mp hα
      have hex : ∃ i : Fin n, m i ≤ α i := by
        by_contra hall
        push Not at hall
        have hsum_le : α.degree ≤ ∑ i : Fin n, m i := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun i _ => (hall i).le
        omega
      obtain ⟨i, hi⟩ := hex
      have hle_single : Finsupp.single i (m i) ≤ α := Finsupp.single_le_iff.mpr hi
      have hfac : MvPolynomial.monomial α (1 : ℂ) =
          MvPolynomial.monomial (α - Finsupp.single i (m i)) (1 : ℂ) *
            (MvPolynomial.X i) ^ m i := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le hle_single]
      rw [hfac]
      exact I_y.mul_mem_left _ (hpow i).choose_spec
    · rintro ⟨N, _, hmon⟩
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨N, ?_⟩
      rw [MvPolynomial.X_pow_eq_monomial]
      exact hmon (Finsupp.single i N) (mem_monDeg.mpr (Finsupp.degree_single i N))
  have hstepD :
      ∀ N : ℕ, (∀ α ∈ monDeg n N, MvPolynomial.monomial α (1 : ℂ) ∈ I_y) ↔
        ∃ γ : ↥(monDeg n N) → ↥(macaulayCols n d N),
          MvPolynomial.eval (fun j => y j) (macaulayMinor F d N γ) ≠ 0 := by
    intro N
    let evY : MvPolynomial (Fin M) ℂ →+* ℂ := MvPolynomial.eval (fun j => y j)
    let A_y : Matrix ↥(monDeg n N) ↥(macaulayCols n d N) ℂ :=
      (macaulayMat F d N).map evY
    let g : ↥(macaulayCols n d N) → MvPolynomial (Fin n) ℂ :=
      fun col => MvPolynomial.monomial col.1.2 (1 : ℂ) * f col.1.1
    have hg_mem : ∀ col : ↥(macaulayCols n d N), g col ∈ I_y := fun col =>
      I_y.mul_mem_left _ (Ideal.subset_span ⟨col.1.1, rfl⟩)
    have hg_hom : ∀ col : ↥(macaulayCols n d N), (g col).IsHomogeneous N := fun col => by
      have hcol := mem_macaulayCols.mp col.2
      rw [← hcol]
      exact (MvPolynomial.isHomogeneous_monomial (1 : ℂ) rfl).mul (hf_hom col.1.1)
    have hA_entry : ∀ row col, A_y row col = (g col).coeff row.1 := by
      intro row col
      simp only [A_y, Matrix.map_apply, evY, macaulayMat]
      have hmap : MvPolynomial.eval (fun j => y j)
          ((MvPolynomial.monomial col.1.2 1 * toLeftPoly (F col.1.1)).coeff row.1) =
          (MvPolynomial.map (MvPolynomial.eval (fun j => y j))
            (MvPolynomial.monomial col.1.2 1 * toLeftPoly (F col.1.1))).coeff row.1 := by
        rw [MvPolynomial.coeff_map]
      rw [hmap, map_mul, MvPolynomial.map_monomial, map_one, map_eval_toLeftPoly]
    have hev_minor : ∀ γ, MvPolynomial.eval (fun j => y j) (macaulayMinor F d N γ) =
        (A_y.submatrix id γ).det := by
      intro γ
      unfold macaulayMinor
      change evY (((macaulayMat F d N).submatrix id γ).det) = (A_y.submatrix id γ).det
      rw [RingHom.map_det]
      rfl
    simp_rw [hev_minor]
    rw [← span_cols_eq_top_iff_exists_det_ne_zero A_y]
    simp_rw [hA_entry]
    constructor
    · intro hmon
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = ∑ row : ↥(monDeg n N), v row • Pi.single row (1 : ℂ) := by
        ext row
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun row _ => Submodule.smul_mem _ _ ?_
      have hmemI : MvPolynomial.monomial row.1 (1 : ℂ) ∈ I_y := hmon row.1 row.2
      obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmemI
      have hcomp : MvPolynomial.monomial row.1 (1 : ℂ) =
          ∑ a : Fin k, MvPolynomial.homogeneousComponent N (q a * f a) := by
        have hhom_row : (MvPolynomial.monomial row.1 (1 : ℂ)).IsHomogeneous N :=
          MvPolynomial.isHomogeneous_monomial (1 : ℂ) (mem_monDeg.mp row.2)
        rw [← MvPolynomial.homogeneousComponent_eq_self hhom_row, ← hq, map_sum]
      have hqa : ∀ a : Fin k,
          MvPolynomial.homogeneousComponent N (q a * f a) =
            ∑ β ∈ (q a).support,
              if hβ : β.degree + d a = N then
                (q a).coeff β • g ⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩
              else 0 := by
        intro a
        conv_lhs => rw [(q a).as_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hmon_c : MvPolynomial.monomial β ((q a).coeff β) =
            (q a).coeff β • MvPolynomial.monomial β (1 : ℂ) := by
          ext; simp
        rw [hmon_c, smul_mul_assoc, map_smul]
        have hmon_hom : (MvPolynomial.monomial β (1 : ℂ) * f a).IsHomogeneous (β.degree + d a) :=
          (MvPolynomial.isHomogeneous_monomial (1 : ℂ) rfl).mul (hf_hom a)
        rw [MvPolynomial.homogeneousComponent_of_mem hmon_hom]
        by_cases hβ : β.degree + d a = N
        · simp only [hβ.symm, ↓reduceIte]
          simp only [↓reduceDIte]
          rfl
        · simp only [Ne.symm hβ, ↓reduceIte, smul_zero]
          simp only [hβ, ↓reduceDIte]
      have hsingle : Pi.single row (1 : ℂ) =
          ∑ a : Fin k, ∑ β ∈ (q a).support,
            if hβ : β.degree + d a = N then
              (q a).coeff β • (fun r : ↥(monDeg n N) => (g ⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩).coeff r.1)
            else 0 := by
        ext r
        have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff r.1) hcomp
        simp_rw [hqa] at hcoeff
        simp only [MvPolynomial.coeff_sum] at hcoeff
        have hite : ∀ a : Fin k, ∀ β ∈ (q a).support,
            (if hβ : β.degree + d a = N then (q a).coeff β • g ⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩ else 0).coeff r.1 =
              (if hβ : β.degree + d a = N then
                (q a).coeff β • (fun r : ↥(monDeg n N) => (g ⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩).coeff r.1)
              else 0) r := by
          intro a β _
          split_ifs <;> simp
        have hcoeff' : ((MvPolynomial.monomial row.1 (1 : ℂ)).coeff r.1) =
            ∑ a : Fin k, ∑ β ∈ (q a).support,
              (if hβ : β.degree + d a = N then
                (q a).coeff β • (fun r : ↥(monDeg n N) => (g ⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩).coeff r.1)
              else 0) r := by
          rw [hcoeff]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β hβ => hite a β hβ
        simp only [Finset.sum_apply]
        rw [← hcoeff']
        by_cases hr : row = r
        · subst hr; simp
        · have hne : row.1 ≠ r.1 := fun h => hr (Subtype.ext h)
          simp [hr, MvPolynomial.coeff_monomial, hne]
      rw [hsingle]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun β _ => ?_
      split_ifs with hβ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨a, β⟩, mem_macaulayCols.mpr hβ⟩, rfl⟩)
      · exact Submodule.zero_mem _
    · intro hspan α hα
      let row : ↥(monDeg n N) := ⟨α, hα⟩
      have hmem : Pi.single row (1 : ℂ) ∈
          Submodule.span ℂ (Set.range fun col : ↥(macaulayCols n d N) =>
            fun r : ↥(monDeg n N) => (g col).coeff r.1) := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
      let P : MvPolynomial (Fin n) ℂ := ∑ col : ↥(macaulayCols n d N), c col • g col
      have hP_mem : P ∈ I_y :=
        I_y.sum_mem fun col _ => by
          rw [MvPolynomial.smul_eq_C_mul]
          exact I_y.mul_mem_left _ (hg_mem col)
      have hP_hom : P.IsHomogeneous N :=
        MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun col _ => by
          rw [MvPolynomial.smul_eq_C_mul]
          exact (hg_hom col).C_mul (c col)
      have hP_eq : P = MvPolynomial.monomial α (1 : ℂ) := by
        apply MvPolynomial.ext
        intro β
        by_cases hβ : β.degree = N
        · have hrow := congrFun hc ⟨β, mem_monDeg.mpr hβ⟩
          simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
            Finset.sum_apply, Pi.smul_apply] at hrow ⊢
          rw [hrow]
          by_cases hba : α = β
          · subst hba
            have heq : row = ⟨α, mem_monDeg.mpr hβ⟩ := rfl
            simp [heq]
          · have hne : row ≠ ⟨β, mem_monDeg.mpr hβ⟩ := fun h => hba (congrArg Subtype.val h)
            simp [hne.symm, MvPolynomial.coeff_monomial, hba]
        · rw [hP_hom.coeff_eq_zero hβ, MvPolynomial.coeff_monomial]
          split_ifs with hab
          · exact absurd (hab ▸ mem_monDeg.mp hα) hβ
          · rfl
      rwa [← hP_eq]
  constructor
  · intro hy G hG
    have hnot : ¬ (∃ N : ℕ, 1 ≤ N ∧
        ∃ γ : ↥(monDeg n N) → ↥(macaulayCols n d N),
          MvPolynomial.eval (fun j => y j) (macaulayMinor F d N γ) ≠ 0) := by
      rintro ⟨N, hN, γ, hγ⟩
      have hC : ∃ N' : ℕ, 1 ≤ N' ∧ ∀ α ∈ monDeg n N', MvPolynomial.monomial α (1 : ℂ) ∈ I_y :=
        ⟨N, hN, (hstepD N).mpr ⟨γ, hγ⟩⟩
      exact (hstepA.mp hy) (hstepB.mpr (hstepC.mpr hC))
    push Not at hnot
    change G ∈ J at hG
    simp only [← RingHom.mem_ker (f := MvPolynomial.eval (fun j => y j))]
    refine (Ideal.span_le.mpr ?_) hG
    rintro _ ⟨N, hN, γ, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact hnot N hN γ
  · intro hy
    change ∃ x : ProjCn n, _
    rw [hstepA]
    intro hsub
    obtain ⟨N, hN, hmon⟩ := hstepC.mp (hstepB.mp hsub)
    obtain ⟨γ, hγ⟩ := (hstepD N).mp hmon
    exact hγ (hy _ (Ideal.subset_span ⟨N, hN, γ, rfl⟩))

private lemma isHomogAlgebraicSet_of_cone_zeroLocus {m : ℕ}
    {T : Set (MvPolynomial (Fin m) ℂ)} (hT : T.Finite)
    (hcone : ∀ (c : ℂ), c ≠ 0 →
      ∀ z ∈ {z : Cn m | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0},
        c • z ∈ {z : Cn m | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0}) :
    IsHomogAlgebraicSet {z : Cn m | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0} := by
  classical
  let X : Set (Cn m) := {z : Cn m | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0}
  let pairs : Finset (Σ _ : MvPolynomial (Fin m) ℂ, ℕ) :=
    hT.toFinset.sigma fun G => Finset.range (G.totalDegree + 1)
  let e : ↥pairs ≃ Fin pairs.card := pairs.equivFin
  refine ⟨pairs.card,
    fun idx => MvPolynomial.homogeneousComponent (e.symm idx).1.2 (e.symm idx).1.1,
    fun idx => (e.symm idx).1.2,
    fun idx => MvPolynomial.homogeneousComponent_mem _ _, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz idx
    let G : MvPolynomial (Fin m) ℂ := (e.symm idx).1.1
    let r : ℕ := (e.symm idx).1.2
    have hmem : (⟨G, r⟩ : Σ _ : MvPolynomial (Fin m) ℂ, ℕ) ∈ pairs := (e.symm idx).2
    simp only [pairs, Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_range] at hmem
    let q : Polynomial ℂ :=
      ∑ i ∈ Finset.range (G.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval (fun j => z j) (MvPolynomial.homogeneousComponent i G)) *
          Polynomial.X ^ i
    have hq_zero : ∀ c : ℂ, c ≠ 0 → q.eval c = 0 := by
      intro c hc0
      have hcz : c • z ∈ X := hcone c hc0 z hz
      have hGc : MvPolynomial.eval (fun j => (c • z) j) G = 0 := hcz G hmem.1
      have hsum : G = ∑ i ∈ Finset.range (G.totalDegree + 1),
          MvPolynomial.homogeneousComponent i G :=
        (MvPolynomial.sum_homogeneousComponent (φ := G)).symm
      calc q.eval c
          = ∑ i ∈ Finset.range (G.totalDegree + 1),
              MvPolynomial.eval (fun j => z j) (MvPolynomial.homogeneousComponent i G) * c ^ i := by
            simp [q, Polynomial.eval_finsetSum]
        _ = ∑ i ∈ Finset.range (G.totalDegree + 1),
              c ^ i * MvPolynomial.eval (fun j => z j) (MvPolynomial.homogeneousComponent i G) := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ i ∈ Finset.range (G.totalDegree + 1),
              MvPolynomial.eval (fun j => (c • z) j) (MvPolynomial.homogeneousComponent i G) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (isHomogeneous_eval_smul (MvPolynomial.homogeneousComponent_mem i G) c z).symm
        _ = MvPolynomial.eval (fun j => (c • z) j) G := by
            conv_rhs => rw [hsum]
            simp [map_sum]
        _ = 0 := hGc
    have hq0 : q = 0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) q.roots.toFinset)
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, not_or] at hc
      exact hc.2 (hq_zero c hc.1)
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff r) hq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, hmem.2, ↓reduceIte] at hcoeff
    exact hcoeff
  · intro hz G hGT
    have hsum : G = ∑ i ∈ Finset.range (G.totalDegree + 1),
        MvPolynomial.homogeneousComponent i G :=
      (MvPolynomial.sum_homogeneousComponent (φ := G)).symm
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hmem : (⟨G, i⟩ : Σ _ : MvPolynomial (Fin m) ℂ, ℕ) ∈ pairs := by
      simp only [pairs, Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_range]
      exact ⟨hGT, Finset.mem_range.mp hi⟩
    simpa [e] using hz (e ⟨⟨G, i⟩, hmem⟩)

private lemma eval_rep_eq_zero_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous d) {v : Cn n} (hv0 : v ≠ 0)
    (hv : MvPolynomial.eval (fun i => v i) P = 0) :
    MvPolynomial.eval (fun i => (ProjCn.mk v hv0).rep i) P = 0 := by
  have hv_sub : v ∈ (ProjCn.mk v hv0).submodule := (ProjCn.mem_submodule_iff hv0).mp rfl
  let vP : Projectivization ℂ (Cn n) := ProjCn.mk v hv0
  have hvP : v ∈ Projectivization.submodule vP := hv_sub
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
  obtain ⟨u, hu⟩ := hvP
  change u • (ProjCn.mk v hv0).rep = v at hu
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hu; exact hv0 hu.symm
  rw [← hu, isHomogeneous_eval_smul hP u (ProjCn.mk v hv0).rep] at hv
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hu0)

/-- Main Theorem of Elimination Theory (affine base): the projection to `ℂ^M` of a projective
algebraic correspondence in `ℙ(ℂⁿ) × ℂ^M` is Zariski closed. -/
theorem projective_elimination_closed {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d : Fin k → ℕ)
    (hhom : ∀ a : Fin k, IsHomogInLeft (F a) (d a)) :
    ∃ T : Set (MvPolynomial (Fin M) ℂ), T.Finite ∧
      {y : Cn M | ∃ x : ProjCn n, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F a) = 0} =
      {y : Cn M | ∀ G ∈ T, MvPolynomial.eval (fun j => y j) G = 0} := by
  by_cases hn : 1 ≤ n
  · let S_gen : Set (MvPolynomial (Fin M) ℂ) :=
      {G : MvPolynomial (Fin M) ℂ |
        ∃ (N : ℕ) (_ : 1 ≤ N) (γ : ↥(monDeg n N) → ↥(macaulayCols n d N)),
          G = macaulayMinor F d N γ}
    let J : Ideal (MvPolynomial (Fin M) ℂ) := Ideal.span S_gen
    have hfg : J.FG := IsNoetherian.noetherian J
    obtain ⟨S, hS⟩ := hfg
    refine ⟨(S : Set (MvPolynomial (Fin M) ℂ)), S.finite_toSet, ?_⟩
    rw [macaulay_elimination_pos hn F d hhom]
    ext y
    change (∀ G ∈ J, MvPolynomial.eval (fun j => y j) G = 0) ↔
      (∀ G ∈ (S : Set (MvPolynomial (Fin M) ℂ)), MvPolynomial.eval (fun j => y j) G = 0)
    constructor
    · intro hy G hG
      exact hy G (hS ▸ Ideal.subset_span hG)
    · intro hy G hG
      change G ∈ RingHom.ker (MvPolynomial.eval (fun j => y j))
      refine (hS ▸ Ideal.span_le.mpr ?_) hG
      intro s hs
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact hy s hs
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨{1}, Set.finite_singleton 1, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_one, one_ne_zero,
      iff_false, not_exists]
    intro x
    exact absurd (Cn.ext fun i => Fin.elim0 i) x.rep_nonzero

/-- Bihomogeneous elimination theorem: if `F` is bihomogeneous, the projected cone in `ℂ^M` is a
homogeneous algebraic set. -/
theorem projective_elimination_closed_homog {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d e : Fin k → ℕ)
    (hbihom : ∀ a : Fin k, IsBihomog (F a) (d a) (e a)) :
    IsHomogAlgebraicSet
      {y : Cn M | ∃ x : ProjCn n, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F a) = 0} := by
  classical
  by_cases hn : 1 ≤ n
  · let S_gen : Set (MvPolynomial (Fin M) ℂ) :=
      {G : MvPolynomial (Fin M) ℂ |
        ∃ (N : ℕ) (_ : 1 ≤ N) (γ : ↥(monDeg n N) → ↥(macaulayCols n d N)),
          G = macaulayMinor F d N γ}
    let J : Ideal (MvPolynomial (Fin M) ℂ) := Ideal.span S_gen
    have hfg : J.FG := IsNoetherian.noetherian J
    obtain ⟨S, hS⟩ := hfg
    let U : Finset (MvPolynomial (Fin M) ℂ) :=
      S.biUnion fun s =>
        if hs : s ∈ Ideal.span S_gen then
          (Submodule.mem_span_finite_of_mem_span hs).choose
        else ∅
    have hU_sub : (U : Set (MvPolynomial (Fin M) ℂ)) ⊆ S_gen := by
      intro G hG
      simp only [U, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, exists_prop] at hG
      obtain ⟨s, _, hGU⟩ := hG
      split_ifs at hGU with hs
      · exact (Submodule.mem_span_finite_of_mem_span hs).choose_spec.1 hGU
      · simp at hGU
    have hU_span : Ideal.span (U : Set (MvPolynomial (Fin M) ℂ)) = J := by
      apply le_antisymm
      · exact Ideal.span_le.mpr (fun G hG => Ideal.subset_span (hU_sub hG))
      · rw [← hS, Ideal.span_le]
        intro s hs
        have hsJ : s ∈ Ideal.span S_gen := by
          change s ∈ J
          rw [← hS]
          exact Ideal.subset_span hs
        have hsub : ↑(if h : s ∈ Ideal.span S_gen then
              (Submodule.mem_span_finite_of_mem_span h).choose else ∅) ⊆
            (U : Set (MvPolynomial (Fin M) ℂ)) := by
          intro G hG
          simp only [U, Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨s, hs, hG⟩
        have hmem_s : s ∈ Ideal.span (↑(if h : s ∈ Ideal.span S_gen then
              (Submodule.mem_span_finite_of_mem_span h).choose else ∅) :
              Set (MvPolynomial (Fin M) ℂ)) := by
          simp only [hsJ, ↓reduceDIte]
          exact (Submodule.mem_span_finite_of_mem_span hsJ).choose_spec.2
        exact Ideal.span_mono hsub hmem_s
    have hgen_hom : ∀ G ∈ S_gen, ∃ deg : ℕ, G.IsHomogeneous deg := by
      rintro G ⟨N, _, γ, rfl⟩
      exact ⟨_, isHomogeneous_macaulayMinor F d e hbihom N γ⟩
    let eqv : ↥U ≃ Fin U.card := U.equivFin
    refine ⟨U.card,
      fun idx => (eqv.symm idx).1,
      fun idx => (hgen_hom _ (hU_sub (eqv.symm idx).2)).choose,
      fun idx => (hgen_hom _ (hU_sub (eqv.symm idx).2)).choose_spec, ?_⟩
    rw [macaulay_elimination_pos hn F d (fun a => (hbihom a).1)]
    ext y
    change (∀ G ∈ J, MvPolynomial.eval (fun j => y j) G = 0) ↔
      ∀ idx : Fin U.card, MvPolynomial.eval (fun j => y j) (eqv.symm idx).1 = 0
    constructor
    · intro hy idx
      exact hy _ (hU_span ▸ Ideal.subset_span (eqv.symm idx).2)
    · intro hy G hG
      change G ∈ RingHom.ker (MvPolynomial.eval (fun j => y j))
      refine (hU_span ▸ Ideal.span_le.mpr ?_) hG
      intro u hu
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      simpa [eqv] using hy (eqv ⟨u, hu⟩)
  · have hn0 : n = 0 := by omega
    subst hn0
    have hemp : {y : Cn M | ∃ x : ProjCn 0, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F a) = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact absurd (Cn.ext fun i => Fin.elim0 i) x.rep_nonzero
    rw [hemp]
    exact isHomogAlgebraicSet_empty M

/-- Biprojective elimination theorem: the projection to `ℙ(ℂ^M)` of a bihomogeneous correspondence
in `ℙ(ℂⁿ) × ℙ(ℂ^M)` is projective algebraic. -/
theorem projective_elimination_closed_proj {n M k : ℕ}
    (F : Fin k → MvPolynomial (Fin n ⊕ Fin M) ℂ) (d e : Fin k → ℕ)
    (hbihom : ∀ a : Fin k, IsBihomog (F a) (d a) (e a)) :
    IsProjectiveAlgebraicSet
      {y : ProjCn M | ∃ x : ProjCn n, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y.rep j)) (F a) = 0} := by
  let X : Set (Cn M) :=
    {z : Cn M | ∃ x : ProjCn n, ∀ a : Fin k,
      MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => z j)) (F a) = 0}
  have hX : IsHomogAlgebraicSet X := projective_elimination_closed_homog F d e hbihom
  refine ⟨X, hX, ?_⟩
  ext y
  rw [mem_projOfSet_of_cone (fun _ hc _ hz => hX.smul_mem hc hz)]
  rfl

/-- Grassmannian elimination theorem: a `GL_m`-invariant projective correspondence over frames of
`S ∈ Gr(m, n)` projects to a `ProjectiveGeneric.IsZariskiClosed` subset of `Gr(m, n)`. -/
theorem projective_elimination_closed_gr {r m n k : ℕ}
    (F : Fin k → MvPolynomial (Fin r ⊕ (Fin m × Fin n)) ℂ) (d : Fin k → ℕ)
    (hhom : ∀ a : Fin k,
      (F a).IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) (d a))
    (E : Set (Gr m n))
    (hE : ∀ (S : Gr m n) (v : Fin m → Cn n), LinearIndependent ℂ v → (∀ j, v j ∈ S) →
      (S ∈ E ↔ ∃ x : ProjCn r, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun p : Fin m × Fin n => v p.1 p.2))
          (F a) = 0)) :
    ProjectiveGeneric.IsZariskiClosed E := by
  classical
  let eProd : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let σ : Fin r ⊕ (Fin m × Fin n) ≃ Fin r ⊕ Fin (m * n) :=
    Equiv.sumCongr (Equiv.refl (Fin r)) eProd
  let F' : Fin k → MvPolynomial (Fin r ⊕ Fin (m * n)) ℂ :=
    fun a => MvPolynomial.rename σ (F a)
  have hhom' : ∀ a : Fin k, IsHomogInLeft (F' a) (d a) := by
    intro a s hs
    dsimp only [F'] at hs
    rw [← MvPolynomial.mem_support_iff, MvPolynomial.support_rename_of_injective σ.injective] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have hwt : Finsupp.weight (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0))
        (Finsupp.mapDomain σ t) =
        Finsupp.weight (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) t := by
      have h1 : (Finsupp.mapDomain σ t).sum
          (fun i c => c • Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i) =
          ∑ i : Fin r ⊕ Fin (m * n),
            (Finsupp.mapDomain σ t) i • Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i :=
        Finsupp.sum_fintype _ _ (fun _ => zero_smul ℕ _)
      have h2 : t.sum (fun i c => c • Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i) =
          ∑ i : Fin r ⊕ (Fin m × Fin n), t i • Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i :=
        Finsupp.sum_fintype _ _ (fun _ => zero_smul ℕ _)
      rw [Finsupp.weight_apply, Finsupp.weight_apply, h1, h2, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finsupp.mapDomain_apply_of_injective σ.injective]
      cases u <;> simp [σ]
    rw [hwt]
    exact hhom a (MvPolynomial.mem_support_iff.mp ht)
  obtain ⟨T', hT', hT'_eq⟩ := projective_elimination_closed F' d hhom'
  refine ⟨MvPolynomial.rename eProd.symm '' T', hT'.image _, fun S v hv hvS => ?_⟩
  let y : Cn (m * n) := Cn.mk (fun q : Fin (m * n) => v (eProd.symm q).1 (eProd.symm q).2)
  have heq_y : y ∈ {y : Cn (m * n) | ∃ x : ProjCn r, ∀ a : Fin k,
      MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F' a) = 0} ↔
      y ∈ {y : Cn (m * n) | ∀ G ∈ T', MvPolynomial.eval (fun j => y j) G = 0} := by
    rw [hT'_eq]
  rw [hE S v hv hvS]
  have hL : (∃ x : ProjCn r, ∀ a : Fin k,
      MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun p : Fin m × Fin n => v p.1 p.2))
        (F a) = 0) ↔
      y ∈ {y : Cn (m * n) | ∃ x : ProjCn r, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => x.rep i) (fun j => y j)) (F' a) = 0} := by
    refine exists_congr fun x => forall_congr' fun a => ?_
    simp only [F', MvPolynomial.eval_rename]
    have harg : (Sum.elim (fun i => x.rep i) (fun j => y j)) ∘ σ =
        Sum.elim (fun i => x.rep i) (fun p : Fin m × Fin n => v p.1 p.2) := by
      ext (i | p)
      · simp [σ]
      · simp [σ, y]
    rw [harg]
  have hR : (∀ G ∈ MvPolynomial.rename eProd.symm '' T', frameEval v G = 0) ↔
      y ∈ {y : Cn (m * n) | ∀ G ∈ T', MvPolynomial.eval (fun j => y j) G = 0} := by
    simp only [Set.forall_mem_image, frameEval, MvPolynomial.eval_rename, Set.mem_ofPred_eq]
    refine forall₂_congr fun G _ => ?_
    have harg : (fun p : Fin m × Fin n => v p.1 p.2) ∘ eProd.symm = (fun j => y j) := by
      ext q; simp [y]
    rw [harg]
  rw [hL, hR]
  exact heq_y

/-- Algebraicity part of `found:projective-generic` (d): linear projection of `Y` from an external
point `p₀ ∉ Y` is a projective algebraic subset of `ℙ(ℂ^{n-1})`. -/
theorem isProjectiveAlgebraicSet_projFromPoint {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) {p₀ : ProjCn n} (hp₀ : p₀ ∉ Y)
    (π : Cn n →ₗ[ℂ] Cn (n - 1)) (hker : LinearMap.ker π = p₀.submodule) :
    IsProjectiveAlgebraicSet (projOfSet (π '' affineCone Y)) := by
  by_cases hn2 : n ≤ 1
  · have hn0 : n - 1 = 0 := by omega
    have hemp : projOfSet (π '' affineCone Y) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      have hy0 : y.rep = 0 := Cn.ext fun i => Fin.elim0 (hn0 ▸ i)
      exact y.rep_nonzero hy0
    rw [hemp]
    exact isProjectiveAlgebraicSet_empty (n - 1)
  · have hrange : LinearMap.range π = ⊤ := by
      have hrk := LinearMap.finrank_range_add_finrank_ker π
      have hker_dim : Module.finrank ℂ (LinearMap.ker π) = 1 := by
        rw [hker]
        let pP : Projectivization ℂ (Cn n) := p₀
        change Module.finrank ℂ (Projectivization.submodule pP) = 1
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton pP.rep_nonzero
      have hn_dim : Module.finrank ℂ (Cn n) = n := by simp [Cn]
      have hm_dim : Module.finrank ℂ (Cn (n - 1)) = n - 1 := by simp [Cn]
      rw [hker_dim, hn_dim] at hrk
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hm_dim]
      omega
    have hw : ∀ j : Fin (n - 1), ∃ v : Cn n, π v = Cn.e j := fun j =>
      LinearMap.range_eq_top.mp hrange (Cn.e j)
    let w : Fin (n - 1) → Cn n := fun j => (hw j).choose
    have hw_spec : ∀ j : Fin (n - 1), π (w j) = Cn.e j := fun j => (hw j).choose_spec
    let σ : Cn (n - 1) →ₗ[ℂ] Cn n :=
      { toFun := fun z => ∑ j : Fin (n - 1), z j • w j
        map_add' := fun z₁ z₂ => by
          simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hpi_sigma : ∀ z : Cn (n - 1), π (σ z) = z := by
      intro z
      change π (∑ j : Fin (n - 1), z j • w j) = z
      rw [map_sum]
      have hsum : (∑ j : Fin (n - 1), π (z j • w j)) = ∑ j : Fin (n - 1), z j • (Cn.e j : Cn (n - 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hw_spec j]
      rw [hsum]
      apply Cn.ext
      intro k
      simp [Cn.e]
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb.symm]) (by simp)]
      simp
    obtain ⟨k, P, d, hPhom, hYeq⟩ := (isProjectiveAlgebraicSet_iff_eval_rep_zero Y).mp hY
    let L : Fin n → MvPolynomial (Fin 2 ⊕ Fin (n - 1)) ℂ := fun i =>
      MvPolynomial.X (Sum.inl 0) *
          (∑ j : Fin (n - 1), MvPolynomial.C (w j i) * MvPolynomial.X (Sum.inr j)) +
        MvPolynomial.X (Sum.inl 1) * MvPolynomial.C (p₀.rep i)
    have hL_hom : ∀ i : Fin n, (L i).IsWeightedHomogeneous (leftWeight 2 (n - 1)) 1 := fun i => by
      have hsum : (∑ j : Fin (n - 1), MvPolynomial.C (w j i) * MvPolynomial.X (Sum.inr j)).IsWeightedHomogeneous
          (leftWeight 2 (n - 1)) 0 := by
        refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ
          (fun j => MvPolynomial.C (w j i) * MvPolynomial.X (Sum.inr j)) 0 fun j _ => ?_
        exact MvPolynomial.IsWeightedHomogeneous.C_mul
          (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (leftWeight 2 (n - 1)) (Sum.inr j)) (w j i)
      have h1 : (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ Fin (n - 1)) *
          ∑ j : Fin (n - 1), MvPolynomial.C (w j i) * MvPolynomial.X (Sum.inr j)).IsWeightedHomogeneous
            (leftWeight 2 (n - 1)) 1 := by
        have hmul := (MvPolynomial.isWeightedHomogeneous_X (R := ℂ)
            (leftWeight 2 (n - 1)) (Sum.inl 0)).mul hsum
        simpa [leftWeight] using hmul
      have h2 : (MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ Fin (n - 1)) *
          MvPolynomial.C (p₀.rep i)).IsWeightedHomogeneous (leftWeight 2 (n - 1)) 1 := by
        have hmul := (MvPolynomial.isWeightedHomogeneous_X (R := ℂ)
            (leftWeight 2 (n - 1)) (Sum.inl 1)).mul
          (MvPolynomial.isWeightedHomogeneous_C (leftWeight 2 (n - 1)) (p₀.rep i))
        simpa [leftWeight] using hmul
      exact h1.add h2
    have hL_eval : ∀ (t : Fin 2 → ℂ) (z : Cn (n - 1)) (i : Fin n),
        MvPolynomial.eval (Sum.elim t (fun j => z j)) (L i) =
          (t 0 • σ z + t 1 • p₀.rep) i := by
      intro t z i
      simp only [L, map_add, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Sum.elim_inl, Sum.elim_inr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hσi : (σ z) i = ∑ j : Fin (n - 1), z j * w j i := by
        change (∑ j : Fin (n - 1), z j • w j) i = ∑ j : Fin (n - 1), z j * w j i
        simp
      rw [hσi, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    let F : Fin k → MvPolynomial (Fin 2 ⊕ Fin (n - 1)) ℂ := fun a => MvPolynomial.aeval L (P a)
    have hF_hom : ∀ a : Fin k, IsHomogInLeft (F a) (d a) :=
      fun a => isHomogInLeft_aeval (hPhom a) hL_hom
    have hF_eval : ∀ (t : Fin 2 → ℂ) (z : Cn (n - 1)) (a : Fin k),
        MvPolynomial.eval (Sum.elim t (fun j => z j)) (F a) =
          MvPolynomial.eval (fun i => (t 0 • σ z + t 1 • p₀.rep) i) (P a) := by
      intro t z a
      have h1 : MvPolynomial.eval (Sum.elim t (fun j => z j)) (F a) =
          MvPolynomial.eval (fun i => MvPolynomial.eval (Sum.elim t (fun j => z j)) (L i)) (P a) := by
        change (MvPolynomial.aeval (R := ℂ) (Sum.elim t (fun j => z j))) (MvPolynomial.aeval L (P a)) =
          MvPolynomial.aeval (R := ℂ) (fun i => MvPolynomial.eval (Sum.elim t (fun j => z j)) (L i)) (P a)
        rw [← AlgHom.comp_apply]
        congr 1
        apply MvPolynomial.algHom_ext
        intro i; simp
      rw [h1]
      exact congrArg (fun x => MvPolynomial.eval x (P a)) (funext fun i => hL_eval t z i)
    obtain ⟨T, hT, hT_eq⟩ := projective_elimination_closed F d hF_hom
    let X_proj : Set (Cn (n - 1)) :=
      {z : Cn (n - 1) | ∃ t : ProjCn 2, ∀ a : Fin k,
        MvPolynomial.eval (Sum.elim (fun i => t.rep i) (fun j => z j)) (F a) = 0}
    have hX_cone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X_proj, c • z ∈ X_proj := by
      rintro c hc0 z ⟨t, ht⟩
      let t'_vec : Cn 2 := Cn.mk ![c⁻¹ * t.rep 0, t.rep 1]
      have ht'_ne : t'_vec ≠ 0 := by
        intro h0
        apply t.rep_nonzero
        apply Cn.ext
        intro i
        fin_cases i
        · have h00 := congrArg (fun v : Cn 2 => v 0) h0
          simp only [t'_vec, Matrix.cons_val_zero, PiLp.zero_apply,
            mul_eq_zero, inv_eq_zero, hc0, false_or] at h00
          exact h00
        · have h01 := congrArg (fun v : Cn 2 => v 1) h0
          simpa [t'_vec] using h01
      let t' : ProjCn 2 := ProjCn.mk t'_vec ht'_ne
      refine ⟨t', fun a => ?_⟩
      rw [← isHomogInLeft_eval_wellDefined (hF_hom a) ht'_ne (c • z), hF_eval]
      have hvec : (t'_vec 0 • σ (c • z) + t'_vec 1 • p₀.rep) =
          (t.rep 0 • σ z + t.rep 1 • p₀.rep) := by
        change (c⁻¹ * t.rep 0) • σ (c • z) + t.rep 1 • p₀.rep = t.rep 0 • σ z + t.rep 1 • p₀.rep
        rw [map_smul, smul_smul]
        congr 2
        field_simp
      rw [hvec, ← hF_eval]
      exact ht a
    have hX_homog : IsHomogAlgebraicSet X_proj := by
      have hcone_T : ∀ (c : ℂ), c ≠ 0 →
          ∀ z ∈ {z : Cn (n - 1) | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0},
            c • z ∈ {z : Cn (n - 1) | ∀ G ∈ T, MvPolynomial.eval (fun j => z j) G = 0} := by
        intro c hc0 z hz
        rw [← hT_eq] at hz ⊢
        exact hX_cone c hc0 z hz
      dsimp only [X_proj]
      rw [hT_eq]
      exact isHomogAlgebraicSet_of_cone_zeroLocus hT hcone_T
    have hpi_cone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ π '' affineCone Y, c • z ∈ π '' affineCone Y := by
      rintro c hc0 _ ⟨v, hv, rfl⟩
      exact ⟨c • v, (affineCone_smul_iff Y hc0 v).mpr hv, map_smul π c v⟩
    have hproj_eq : projOfSet (π '' affineCone Y) = projOfSet X_proj := by
      ext y
      rw [mem_projOfSet_of_cone hpi_cone, mem_projOfSet_of_cone hX_cone]
      constructor
      · rintro ⟨v, ⟨hv0, hvY⟩, hvy⟩
        have hdiff : v - σ y.rep ∈ LinearMap.ker π := by
          simp [LinearMap.mem_ker, hvy, hpi_sigma]
        rw [hker] at hdiff
        let pP : Projectivization ℂ (Cn n) := p₀
        have hpP : v - σ y.rep ∈ Projectivization.submodule pP := hdiff
        rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hpP
        obtain ⟨c, hc⟩ := hpP
        change c • p₀.rep = v - σ y.rep at hc
        have hv_eq : v = (1 : ℂ) • σ y.rep + c • p₀.rep := by
          calc v = σ y.rep + (v - σ y.rep) := (add_sub_cancel _ _).symm
            _ = (1 : ℂ) • σ y.rep + c • p₀.rep := by rw [one_smul, hc]
        let t_vec : Cn 2 := Cn.mk ![1, c]
        have ht_ne : t_vec ≠ 0 := by
          intro h0
          have h00 := congrArg (fun u : Cn 2 => u 0) h0
          simp [t_vec] at h00
        refine ⟨ProjCn.mk t_vec ht_ne, fun a => ?_⟩
        rw [← isHomogInLeft_eval_wellDefined (hF_hom a) ht_ne y.rep, hF_eval]
        have h1c : t_vec 0 • σ y.rep + t_vec 1 • p₀.rep = v := by
          simp [t_vec, hv_eq]
        rw [h1c]
        have hvY' : ProjCn.mk v hv0 ∈ Y := by simpa using hvY
        have hrepY : ∀ a : Fin k, MvPolynomial.eval (fun i => (ProjCn.mk v hv0).rep i) (P a) = 0 := by
          rw [hYeq] at hvY'
          exact hvY'
        have hvs := (ProjCn.mem_submodule_iff hv0).mp rfl
        let vP : Projectivization ℂ (Cn n) := ProjCn.mk v hv0
        have hvP : v ∈ Projectivization.submodule vP := hvs
        rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
        obtain ⟨u, hu⟩ := hvP
        change u • (ProjCn.mk v hv0).rep = v at hu
        rw [← hu, isHomogeneous_eval_smul (hPhom a) u (ProjCn.mk v hv0).rep, hrepY a, mul_zero]
      · rintro ⟨t, ht⟩
        by_cases ht0 : t.rep 0 = 0
        · have ht1 : t.rep 1 ≠ 0 := by
            intro h1
            apply t.rep_nonzero
            apply Cn.ext
            intro i
            fin_cases i <;> simp [ht0, h1]
          let v : Cn n := t.rep 1 • p₀.rep
          have hv0 : v ≠ 0 := smul_ne_zero ht1 p₀.rep_nonzero
          have hvY : ProjCn.mk v hv0 ∈ Y := by
            rw [hYeq]
            intro a
            have hpa : MvPolynomial.eval (fun i => v i) (P a) = 0 := by
              have hta := ht a
              rw [hF_eval, ht0, zero_smul, zero_add] at hta
              exact hta
            exact eval_rep_eq_zero_of_isHomogeneous (hPhom a) hv0 hpa
          have hmk_p0 : ProjCn.mk v hv0 = p₀ := by
            rw [ProjCn.mem_submodule_iff]
            exact Submodule.smul_mem _ _ ((ProjCn.mem_submodule_iff p₀.rep_nonzero).mp (ProjCn.mk_rep p₀))
          exact False.elim (hp₀ (hmk_p0 ▸ hvY))
        · let v : Cn n := (t.rep 0)⁻¹ • (t.rep 0 • σ y.rep + t.rep 1 • p₀.rep)
          have hpi_v : π v = y.rep := by
            dsimp [v]
            rw [map_smul, map_add, map_smul, map_smul, hpi_sigma]
            have hp0_ker : π p₀.rep = 0 := by
              rw [← LinearMap.mem_ker, hker]
              exact (ProjCn.mem_submodule_iff p₀.rep_nonzero).mp (ProjCn.mk_rep p₀)
            rw [hp0_ker, smul_zero, add_zero, inv_smul_smul₀ ht0]
          have hv0 : v ≠ 0 := by
            intro h0
            apply y.rep_nonzero
            rw [← hpi_v, h0, map_zero]
          have hvY : v ∈ affineCone Y := by
            refine ⟨hv0, ?_⟩
            rw [hYeq]
            intro a
            have hpa : MvPolynomial.eval (fun i => v i) (P a) = 0 := by
              have hta := ht a
              rw [hF_eval] at hta
              have hveq : (fun i => v i) =
                  (fun i => ((t.rep 0)⁻¹ • (t.rep 0 • σ y.rep + t.rep 1 • p₀.rep)) i) := rfl
              rw [hveq, isHomogeneous_eval_smul (hPhom a) (t.rep 0)⁻¹ _, hta, mul_zero]
            exact eval_rep_eq_zero_of_isHomogeneous (hPhom a) hv0 hpa
          exact ⟨v, hvY, hpi_v⟩
    exact ⟨X_proj, hX_homog, hproj_eq⟩

end Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination
