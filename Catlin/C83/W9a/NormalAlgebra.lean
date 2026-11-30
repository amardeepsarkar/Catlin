import Catlin.C83.W9c.AmpObjects
import Catlin.C83.W9a.FrameDbar
import Catlin.C83.W9a.FrameTheta

set_option autoImplicit false

open scoped BigOperators ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.C83.W9

section NormalAlgebraDefs

private noncomputable def naBasisForm {n p r : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (J : MultiIdx n r) : PQForm n p r :=
  sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0)

private noncomputable def naDivLBar {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
  ((sys.tildeKappa y)⁻¹ : ℂ) *
    ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y

private noncomputable def naD1 {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (r + 1)) (FormIdx n p r) ℂ :=
  open Classical in
  fun a b =>
    if a.1 = b.1 then
      ∑ j ∈ a.2.1.attach,
        if MultiIdx.erase a.2 j.1 j.2 = b.2 then
          koszulSign p * wedgeSign a.2.1 j.1 * sys.bCoeff j.1 ⟨i.val, by omega⟩ y
        else 0
    else 0

private noncomputable def naD1_0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (r + 1)) (FormIdx n p r) ℂ :=
  fun a b => sys.coeffIJ (S.dbar (naBasisForm sys b.1 b.2)) a.1 a.2 (sys.Ψinv y)

private noncomputable def naD2 {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (r - 1)) (FormIdx n p r) ℂ :=
  open Classical in
  fun a b =>
    if hr : 1 ≤ r then
      if a.1 = b.1 then
        ∑ j : Fin n,
          if hj : j ∉ a.2.1 then
            if MultiIdx.insertPred hr j a.2 hj = b.2 then
              (-1 : ℂ) ^ (p + 1) * wedgeSign a.2.1 j *
                conj (sys.bCoeff j ⟨i.val, by omega⟩ y)
            else 0
          else 0
      else 0
    else 0

private noncomputable def naD2_0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (r - 1)) (FormIdx n p r) ℂ :=
  open Classical in
  fun a b =>
    if hr : 1 ≤ r then
      (if a.1 = b.1 then
        ∑ j : Fin n,
          if hj : j ∉ a.2.1 then
            if MultiIdx.insertPred hr j a.2 hj = b.2 then
              (-1 : ℂ) ^ (p + 1) * wedgeSign a.2.1 j * conj (naDivLBar sys j y)
            else 0
          else 0
      else 0) +
      conj (sys.coeffIJ (S.dbarPred (naBasisForm sys a.1 a.2)) b.1 b.2 (sys.Ψinv y))
    else 0

private noncomputable def naScale {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) : ℂ :=
  (-1 : ℂ) ^ (p + r) * ((sys.aFn y)⁻¹ : ℂ)

private noncomputable def naA {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p r) (FormIdx n p r) ℂ :=
  open Classical in
  fun a b =>
    if hmem : S.normalIdx ∈ a.2.1 then
      let K := MultiIdx.erasePred a.2 S.normalIdx hmem;
      -(naScale sys p r y) * naD2 sys p r i y (a.1, K) b
    else
      let L := MultiIdx.insert S.normalIdx a.2 hmem;
      -(naScale sys p r y) * naD1 sys p r i y (a.1, L) b

private noncomputable def naA0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) :
    Matrix (FormIdx n p r) (FormIdx n p r) ℂ :=
  open Classical in
  fun a b =>
    if hmem : S.normalIdx ∈ a.2.1 then
      let K := MultiIdx.erasePred a.2 S.normalIdx hmem;
      -(naScale sys p r y) * naD2_0 S sys p r y (a.1, K) b
    else
      let L := MultiIdx.insert S.normalIdx a.2 hmem;
      -(naScale sys p r y) * naD1_0 S sys p r y (a.1, L) b

private noncomputable def naB1 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) :
    Matrix (FormIdx n p r) (FormIdx n p (r + 1)) ℂ :=
  open Classical in
  fun a c =>
    if hnot : S.normalIdx ∉ a.2.1 then
      let L := MultiIdx.insert S.normalIdx a.2 hnot;
      if c = (a.1, L) then naScale sys p r y else 0
    else 0

private noncomputable def naB2 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (y : C87.ChartSpace n) :
    Matrix (FormIdx n p r) (FormIdx n p (r - 1)) ℂ :=
  open Classical in
  fun a c =>
    if hmem : S.normalIdx ∈ a.2.1 then
      let K := MultiIdx.erasePred a.2 S.normalIdx hmem;
      if c = (a.1, K) then naScale sys p r y else 0
    else 0

private noncomputable def naOps {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p q : ℕ) :
    NormalAlgebraMatrixData n p q where
  D1 := naD1 sys p q
  D1_0 := naD1_0 S sys p q
  D2 := naD2 sys p q
  D2_0 := naD2_0 S sys p q
  A := naA S sys p q
  A0 := naA0 S sys p q
  B1 := naB1 S sys p q
  B2 := naB2 S sys p q
  AFlat := naA S sys p (q - 1)
  AFlat0 := naA0 S sys p (q - 1)

end NormalAlgebraDefs

section SmoothnessHelpers

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic

private lemma na_det_ne_zero {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private lemma na_contDiffOn_basisForm {n p r : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (J : MultiIdx n r) :
    ContDiffOn ℝ ∞ (naBasisForm sys I J) sys.Uc := by
  have hβ := contDiffOn_wedgeBasisElem_dualCoframe (U := sys.Uc) (p := p) (q := r) sys.smooth_L
    (fun z hz => na_det_ne_zero sys hz) I J
  refine hβ.congr fun w hw => ?_
  rw [(isDualCoframeAt_dualCoframeAt (na_det_ne_zero sys hw)).wedgeBasisElem_eq_ofFrameCoeff]
  change C87.ofFrameCoeff (fun a => sys.L a w) _ = _
  congr 1
  apply FormFiber.ext
  intro I' J'
  rw [coeff_single_formIdx]
  rfl

private lemma na_contDiffOn_dbar_basisForm {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (J : MultiIdx n r) (I' : MultiIdx n p) (L' : MultiIdx n (r + 1)) :
    ContDiffOn ℝ ∞ (sys.coeffIJ (S.dbar (naBasisForm sys I J)) I' L') sys.Uc := by
  have hb : ContDiffOn ℝ ∞ (naBasisForm sys I J) sys.Uc := na_contDiffOn_basisForm sys I J
  have hdbar : ContDiffOn ℝ ∞ (S.dbar (naBasisForm sys I J)) sys.Uc := by
    rw [PQForm.contDiffOn_iff_coeff]
    intro I₀ L₀
    have hcoeff : PQForm.coeff (S.dbar (naBasisForm sys I J)) I₀ L₀ =
        fun z => koszulSign p * ∑ k ∈ L₀.1.attach,
          wedgeSign L₀.1 k.1 *
            dzbarLim S.Ω k.1 (PQForm.coeff (naBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2)) z :=
      rfl
    rw [hcoeff]
    refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => contDiffOn_const.mul ?_)
    have hf : ContDiffOn ℝ ∞
        (PQForm.coeff (naBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2)) sys.Uc :=
      (PQForm.contDiffOn_iff_coeff _ sys.Uc).mp hb _ _
    have hfd : ContDiffOn ℝ ∞
        (fderiv ℝ (PQForm.coeff (naBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc :=
      hf.fderiv_of_isOpen sys.isOpen_Uc le_rfl
    have hdz : ContDiffOn ℝ ∞
        (dzbar k.1 (PQForm.coeff (naBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc :=
      contDiffOn_const.mul ((hfd.clm_apply contDiffOn_const).add
        (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
    exact hdz.congr fun z hz =>
      dzbarLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc (hf.of_le (by simp)) k.1 hz
  exact (PQForm.contDiffOn_iff_coeff _ _).mp
    (C87.contDiffOn_formFrameCoeff sys.smooth_L hdbar) I' L'

private lemma na_contDiffOn_divLBar {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (naDivLBar sys j) (sys.Ψ '' sys.Uc) := by
  have hk : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa
  have hkinv : ContDiffOn ℝ ∞ (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) (sys.Ψ '' sys.Uc) :=
    hk.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hy).ne'
  have hsum : ContDiffOn ℝ ∞
      (fun y => ∑ i : Fin (2 * n),
        C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y)
      (sys.Ψ '' sys.Uc) := by
    refine ContDiffOn.sum fun i _ => ?_
    have hprod : ContDiffOn ℝ ∞ (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ))
        (sys.Ψ '' sys.Uc) := (sys.contDiffOn_bCoeff j i).mul hk
    exact (hprod.fderiv_of_isOpen sys.isOpen_image le_rfl).clm_apply contDiffOn_const
  exact hkinv.mul hsum

private lemma na_contDiffOn_scale {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ) :
    ContDiffOn ℝ ∞ (naScale sys p r) (sys.Ψ '' sys.Uc) := by
  have ha : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn
  have hainv : ContDiffOn ℝ ∞ (fun y => ((sys.aFn y)⁻¹ : ℂ)) (sys.Ψ '' sys.Uc) :=
    ha.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne'
  exact contDiffOn_const.mul hainv

private lemma na_contDiffOn_ite {n : ℕ} {U : Set (C87.ChartSpace n)} (P : Prop) [Decidable P]
    {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => if P then f y else 0) U := by
  by_cases hP : P
  · simpa [hP] using hf
  · simpa [hP] using contDiffOn_const

private lemma na_contDiffOn_D1 {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (a : FormIdx n p (r + 1)) (b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naD1 sys p r i y a b) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naD1
  refine na_contDiffOn_ite (a.1 = b.1) (ContDiffOn.sum fun j _ => ?_)
  exact na_contDiffOn_ite (MultiIdx.erase a.2 j.1 j.2 = b.2)
    (contDiffOn_const.mul (sys.contDiffOn_bCoeff j.1 ⟨i.val, by omega⟩))

private lemma na_contDiffOn_D1_0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naD1_0 S sys p r y a b) (sys.Ψ '' sys.Uc) :=
  (na_contDiffOn_dbar_basisForm S sys b.1 b.2 a.1 a.2).comp sys.smooth_Ψinv sys.mapsTo_Ψinv

private lemma na_contDiffOn_D2 {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (a : FormIdx n p (r - 1)) (b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naD2 sys p r i y a b) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naD2
  by_cases hr : 1 ≤ r
  · simp only [hr, ↓reduceDIte]
    refine na_contDiffOn_ite (a.1 = b.1) (ContDiffOn.sum fun j _ => ?_)
    by_cases hj : j ∉ a.2.1
    · simp only [hj]
      exact na_contDiffOn_ite (MultiIdx.insertPred hr j a.2 hj = b.2)
        (contDiffOn_const.mul
          (Complex.conjCLE.contDiff.comp_contDiffOn (sys.contDiffOn_bCoeff j ⟨i.val, by omega⟩)))
    · simp only [hj]
      exact contDiffOn_const
  · simp only [hr, ↓reduceDIte]
    exact contDiffOn_const

private lemma na_contDiffOn_D2_0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (a : FormIdx n p (r - 1)) (b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naD2_0 S sys p r y a b) (sys.Ψ '' sys.Uc) := by
  classical
  cases r with
  | zero =>
    have heq : (fun y => naD2_0 S sys p 0 y a b) = fun _ => 0 := by
      funext y; simp [naD2_0]
    rw [heq]
    exact contDiffOn_const
  | succ s =>
    have hr : 1 ≤ s + 1 := Nat.succ_pos s
    have hD : (fun y => naD2_0 S sys p (s + 1) y a b) = fun y =>
        (if a.1 = b.1 then
          ∑ j : Fin n,
            if hj : j ∉ a.2.1 then
              if MultiIdx.insertPred hr j a.2 hj = b.2 then
                (-1 : ℂ) ^ (p + 1) * wedgeSign a.2.1 j * conj (naDivLBar sys j y)
              else 0
            else 0
        else 0) +
        conj (sys.coeffIJ (S.dbar (naBasisForm sys a.1 a.2)) b.1 b.2 (sys.Ψinv y)) := by
      funext y
      simp only [naD2_0, hr, ↓reduceDIte, Setting.dbarPred_succ]
    rw [hD]
    refine ContDiffOn.add ?_ ?_
    · refine na_contDiffOn_ite (a.1 = b.1) (ContDiffOn.sum fun j _ => ?_)
      by_cases hj : j ∉ a.2.1
      · simp only [hj]
        exact na_contDiffOn_ite (MultiIdx.insertPred hr j a.2 hj = b.2)
          (contDiffOn_const.mul
            (Complex.conjCLE.contDiff.comp_contDiffOn (na_contDiffOn_divLBar sys j)))
      · simp only [hj]
        exact contDiffOn_const
    · exact Complex.conjCLE.contDiff.comp_contDiffOn
        ((na_contDiffOn_dbar_basisForm S sys a.1 a.2 b.1 b.2).comp sys.smooth_Ψinv sys.mapsTo_Ψinv)

private lemma na_contDiffOn_A {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (i : Fin (2 * n - 1)) (a b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naA S sys p r i y a b) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naA
  by_cases hmem : S.normalIdx ∈ a.2.1
  · simp only [hmem, ↓reduceDIte]
    exact (na_contDiffOn_scale sys p r).neg.mul (na_contDiffOn_D2 sys p r i _ b)
  · simp only [hmem, ↓reduceDIte]
    exact (na_contDiffOn_scale sys p r).neg.mul (na_contDiffOn_D1 sys p r i _ b)

private lemma na_contDiffOn_A0 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (a b : FormIdx n p r) :
    ContDiffOn ℝ ∞ (fun y => naA0 S sys p r y a b) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naA0
  by_cases hmem : S.normalIdx ∈ a.2.1
  · simp only [hmem, ↓reduceDIte]
    exact (na_contDiffOn_scale sys p r).neg.mul (na_contDiffOn_D2_0 S sys p r _ b)
  · simp only [hmem, ↓reduceDIte]
    exact (na_contDiffOn_scale sys p r).neg.mul (na_contDiffOn_D1_0 S sys p r _ b)

private lemma na_contDiffOn_B1 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (a : FormIdx n p r) (c : FormIdx n p (r + 1)) :
    ContDiffOn ℝ ∞ (fun y => naB1 S sys p r y a c) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naB1
  by_cases hnot : S.normalIdx ∉ a.2.1
  · simp only [hnot]
    exact na_contDiffOn_ite _ (na_contDiffOn_scale sys p r)
  · simp only [hnot]
    exact contDiffOn_const

private lemma na_contDiffOn_B2 {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p r : ℕ)
    (a : FormIdx n p r) (c : FormIdx n p (r - 1)) :
    ContDiffOn ℝ ∞ (fun y => naB2 S sys p r y a c) (sys.Ψ '' sys.Uc) := by
  classical
  unfold naB2
  by_cases hmem : S.normalIdx ∈ a.2.1
  · simp only [hmem, ↓reduceDIte]
    exact na_contDiffOn_ite _ (na_contDiffOn_scale sys p r)
  · simp only [hmem, ↓reduceDIte]
    exact contDiffOn_const

private lemma na_smoothOn_ops {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (p q : ℕ) :
    (naOps S sys p q).SmoothOn (sys.Ψ '' sys.Uc) :=
  ⟨fun i a b => na_contDiffOn_D1 sys p q i a b,
   fun a b => na_contDiffOn_D1_0 S sys p q a b,
   fun i a b => na_contDiffOn_D2 sys p q i a b,
   fun a b => na_contDiffOn_D2_0 S sys p q a b,
   fun i a b => na_contDiffOn_A S sys p q i a b,
   fun a b => na_contDiffOn_A0 S sys p q a b,
   fun a b => na_contDiffOn_B1 S sys p q a b,
   fun a b => na_contDiffOn_B2 S sys p q a b,
   fun i a b => na_contDiffOn_A S sys p (q - 1) i a b,
   fun a b => na_contDiffOn_A0 S sys p (q - 1) a b⟩

end SmoothnessHelpers

section BoundaryDerivativeHelpers

private lemma na_isOpen_image_of_subset {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) : IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rw [sys.left_inv z (hO_sub hzO)]
      exact hzO
    · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hy
      rwa [sys.left_inv z hzUc] at hy
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma na_chartBasis_sum_coord {n : ℕ} (hn : 1 ≤ n) (v : C87.ChartSpace n) :
    v = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v) • C87.chartBasisVec n μ := by
  rcases v with ⟨x, r⟩
  apply Prod.ext
  · apply PiLp.ext
    intro α
    have hα : α.val < 2 * n - 1 := α.isLt
    let μ₀ : Fin (2 * n) := ⟨α.val, by omega⟩
    have hsum : (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1) α =
        ∑ μ : Fin (2 * n), ((C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1 α) := by
      have : ∀ (s : Finset (Fin (2 * n))),
          (∑ μ ∈ s, (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1) α =
            ∑ μ ∈ s, ((C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1 α) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact this Finset.univ
    change x α = (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ)).1 α
    rw [Prod.fst_sum, hsum, Fintype.sum_eq_single μ₀]
    · simp [μ₀, C87.chartCoordCLM, C87.chartBasisVec, hα]
    · intro μ hμ
      by_cases hlt : μ.val < 2 * n - 1
      · have hne : (⟨μ.val, hlt⟩ : Fin (2 * n - 1)) ≠ α := fun heq => by
          have hv : μ.val = α.val := congrArg (Fin.val (n := 2 * n - 1)) heq
          exact hμ (Fin.ext hv)
        simp [C87.chartCoordCLM, C87.chartBasisVec, hlt, Ne.symm hne]
      · simp [C87.chartBasisVec, hlt]
  · change r = (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ)).2
    rw [Prod.snd_sum, Fintype.sum_eq_single (C87.chartNormalIdx hn)]
    · simp [C87.chartNormalIdx, C87.chartCoordCLM, C87.chartBasisVec]
    · intro μ hμ
      have hlt : μ.val < 2 * n - 1 := by
        have := μ.isLt
        have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ (Fin.ext hv)
        omega
      simp [C87.chartBasisVec, hlt]

private lemma na_ckUpToBoundaryW9_linear {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (T : F →L[ℝ] G) {f : Cn n → F} (hf : CkUpToBoundaryW9 1 Ω O f) :
    CkUpToBoundaryW9 1 Ω O (fun x => T (f x)) := by
  obtain ⟨hcd, hcont, hder⟩ := hf
  refine ⟨T.contDiff.comp_contDiffOn hcd, T.continuous.comp_continuousOn hcont, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hder 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] F) := fun x => continuousMultilinearCurryFin1 ℝ (Cn n) F (D1 x)
  have hDl_cont : ContinuousOn Dl (O ∩ closure Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) F).continuous.comp_continuousOn hD1_cont
  let compT : Cn n → (Cn n →L[ℝ] G) := fun x => T.comp (Dl x)
  have hcompT_cont : ContinuousOn compT (O ∩ closure Ω) :=
    ((ContinuousLinearMap.compL ℝ (Cn n) F G T).continuous).comp_continuousOn hDl_cont
  refine ⟨fun x => (continuousMultilinearCurryFin1 ℝ (Cn n) G).symm (compT x), ?_, ?_⟩
  · exact (continuousMultilinearCurryFin1 ℝ (Cn n) G).symm.continuous.comp_continuousOn hcompT_cont
  · intro x hx
    have hdiff : DifferentiableAt ℝ f x :=
      (hcd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
    have hDl_eq : Dl x = fderiv ℝ f x := by
      ext1 v
      rw [continuousMultilinearCurryFin1_apply, hD1_eq x hx, iteratedFDeriv_one_apply]
      rfl
    ext v
    have hlhs : (continuousMultilinearCurryFin1 ℝ (Cn n) G).symm (compT x) v =
        T (fderiv ℝ f x (v 0)) := by
      simp [compT, hDl_eq, continuousMultilinearCurryFin1_symm_apply]
    have hrhs : iteratedFDeriv ℝ 1 (fun z => T (f z)) x v =
        T (fderiv ℝ f x (v 0)) := by
      rw [iteratedFDeriv_one_apply, show (fun z => T (f z)) = T ∘ f from rfl,
        (T.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
      simp
    rw [hlhs, hrhs]

private lemma na_ckUpToBoundaryW9_mul {n : ℕ} {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {f g : Cn n → ℂ} (hf : CkUpToBoundaryW9 1 Ω O f) (hg : CkUpToBoundaryW9 1 Ω O g) :
    CkUpToBoundaryW9 1 Ω O (fun x => f x * g x) := by
  obtain ⟨hf_cd, hf_cont, hf_der⟩ := hf
  obtain ⟨hg_cd, hg_cont, hg_der⟩ := hg
  refine ⟨hf_cd.mul hg_cd, hf_cont.mul hg_cont, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  obtain ⟨Df1, hDf1_cont, hDf1_eq⟩ := hf_der 1 le_rfl le_rfl
  obtain ⟨Dg1, hDg1_cont, hDg1_eq⟩ := hg_der 1 le_rfl le_rfl
  let Df : Cn n → (Cn n →L[ℝ] ℂ) := fun x => continuousMultilinearCurryFin1 ℝ (Cn n) ℂ (Df1 x)
  let Dg : Cn n → (Cn n →L[ℝ] ℂ) := fun x => continuousMultilinearCurryFin1 ℝ (Cn n) ℂ (Dg1 x)
  have hDf_cont : ContinuousOn Df (O ∩ closure Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).continuous.comp_continuousOn hDf1_cont
  have hDg_cont : ContinuousOn Dg (O ∩ closure Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).continuous.comp_continuousOn hDg1_cont
  let D : Cn n → (Cn n →L[ℝ] ℂ) := fun x => f x • Dg x + g x • Df x
  have hD_cont : ContinuousOn D (O ∩ closure Ω) :=
    (hf_cont.smul hDg_cont).add (hg_cont.smul hDf_cont)
  refine ⟨fun x => (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).symm (D x), ?_, ?_⟩
  · exact (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).symm.continuous.comp_continuousOn hD_cont
  · intro x hx
    have hdiff_f : DifferentiableAt ℝ f x :=
      (hf_cd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
    have hdiff_g : DifferentiableAt ℝ g x :=
      (hg_cd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
    have hDf_eq : Df x = fderiv ℝ f x := by
      ext1 v; rw [continuousMultilinearCurryFin1_apply, hDf1_eq x hx, iteratedFDeriv_one_apply]; rfl
    have hDg_eq : Dg x = fderiv ℝ g x := by
      ext1 v; rw [continuousMultilinearCurryFin1_apply, hDg1_eq x hx, iteratedFDeriv_one_apply]; rfl
    ext v
    change D x (v 0) = iteratedFDeriv ℝ 1 (fun z => f z * g z) x v
    rw [iteratedFDeriv_one_apply, fderiv_fun_mul hdiff_f hdiff_g]
    simp [D, hDf_eq, hDg_eq]

private lemma na_ckUpToBoundaryW9_add {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f g : Cn n → F}
    (hf : CkUpToBoundaryW9 1 Ω O f) (hg : CkUpToBoundaryW9 1 Ω O g) :
    CkUpToBoundaryW9 1 Ω O (fun x => f x + g x) := by
  obtain ⟨hf_cd, hf_cont, hf_der⟩ := hf
  obtain ⟨hg_cd, hg_cont, hg_der⟩ := hg
  refine ⟨hf_cd.add hg_cd, hf_cont.add hg_cont, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  obtain ⟨Df1, hDf1_cont, hDf1_eq⟩ := hf_der 1 le_rfl le_rfl
  obtain ⟨Dg1, hDg1_cont, hDg1_eq⟩ := hg_der 1 le_rfl le_rfl
  refine ⟨fun x => Df1 x + Dg1 x, hDf1_cont.add hDg1_cont, fun x hx => ?_⟩
  have hdiff_f : DifferentiableAt ℝ f x :=
    (hf_cd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
  have hdiff_g : DifferentiableAt ℝ g x :=
    (hg_cd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
  ext v
  rw [add_apply, hDf1_eq x hx, hDg1_eq x hx, iteratedFDeriv_one_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_fun_add hdiff_f hdiff_g]
  simp

private lemma na_ckUpToBoundaryW9_sum {n : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) (s : Finset ι)
    {Ffn : ι → Cn n → F} (hF : ∀ i ∈ s, CkUpToBoundaryW9 1 Ω O (Ffn i)) :
    CkUpToBoundaryW9 1 Ω O (fun x => ∑ i ∈ s, Ffn i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CkInterClosureW9.zero 1 Ω O
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, Ffn i x) =
        fun x => Ffn a x + ∑ i ∈ s, Ffn i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact na_ckUpToBoundaryW9_add hΩ hO (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma na_ckUpToBoundaryW9_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O U : Set (Cn n)} (hU : IsOpen U) (hsub : O ∩ closure Ω ⊆ U)
    {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f U) :
    CkUpToBoundaryW9 1 Ω O f := by
  have hOI : O ∩ Ω ⊆ O ∩ closure Ω := Set.inter_subset_inter_right O subset_closure
  refine ⟨(hf.of_le (by simp)).mono (hOI.trans hsub), hf.continuousOn.mono hsub, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  refine ⟨iteratedFDeriv ℝ 1 f, ?_, fun _ _ => rfl⟩
  exact (ContinuousOn.continuousOn_iteratedFDeriv hf hU (by simp)).mono hsub

private lemma na_ckUpToBoundaryW9_coeffIJ {n r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n r s} (hu : CkUpToBoundaryW9 1 S.Ω O u)
    (I : MultiIdx n r) (J : MultiIdx n s) :
    CkUpToBoundaryW9 1 S.Ω O (sys.coeffIJ u I J) := by
  have hOcl_sub : O ∩ closure S.Ω ⊆ sys.Uc := fun _ hx => hO_sub hx.1
  have hLa : ∀ (a i : Fin n), ContDiffOn ℝ ∞ (fun z => sys.L a z i) sys.Uc := fun a i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i
  have huIJ : ∀ (I' : MultiIdx n r) (J' : MultiIdx n s),
      CkUpToBoundaryW9 1 S.Ω O (PQForm.coeff u I' J') := by
    intro I' J'
    let Pr : FormFiber n r s →L[ℝ] ℂ :=
      (EuclideanSpace.proj ((I', J') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).restrictScalars ℝ
    exact na_ckUpToBoundaryW9_linear S.isOpen_Ω hO Pr hu
  have hdet1 : ∀ I' : MultiIdx n r, CkUpToBoundaryW9 1 S.Ω O
      (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det) := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, sys.L (I.toTuple k) z (I'.toTuple (σ k)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine na_ckUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc hOcl_sub ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hLa _ _)
  have hdet2 : ∀ J' : MultiIdx n s, CkUpToBoundaryW9 1 S.Ω O
      (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det) := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, conj (sys.L (J.toTuple k) z (J'.toTuple (σ k))) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine na_ckUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc hOcl_sub ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n r, ∑ J' : MultiIdx n s,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine na_ckUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
    na_ckUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun J' _ => ?_
  exact na_ckUpToBoundaryW9_mul S.isOpen_Ω hO
    (na_ckUpToBoundaryW9_mul S.isOpen_Ω hO (huIJ I' J') (hdet1 I')) (hdet2 J')

private lemma na_fderivLim_eq_of_ck1 {n : ℕ} (S : Setting n) {O : Set (Cn n)} (hO : IsOpen O)
    {f : Cn n → ℂ} (hf : CkUpToBoundaryW9 1 S.Ω O f) {z : Cn n} (hz : z ∈ O ∩ closure S.Ω) :
    ∃ L : Cn n →L[ℝ] ℂ,
      Filter.Tendsto (fderiv ℝ f) (𝓝[S.Ω] z) (𝓝 L) ∧ fderivLim S.Ω f z = L := by
  obtain ⟨_, _, hf_der⟩ := hf
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hf_der 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] ℂ) := fun w => continuousMultilinearCurryFin1 ℝ (Cn n) ℂ (D1 w)
  have hDl_cont : ContinuousOn Dl (O ∩ closure S.Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).continuous.comp_continuousOn hD1_cont
  have hDl_eq : ∀ w ∈ O ∩ S.Ω, Dl w = fderiv ℝ f w := by
    intro w hw
    ext1 v
    rw [continuousMultilinearCurryFin1_apply, hD1_eq w hw, iteratedFDeriv_one_apply]
    rfl
  have hnhds_Ω : 𝓝[O ∩ S.Ω] z = 𝓝[S.Ω] z :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hO.mem_nhds hz.1))
  have ht : Filter.Tendsto (fderiv ℝ f) (𝓝[S.Ω] z) (𝓝 (Dl z)) := by
    rw [← hnhds_Ω]
    have h0 : Filter.Tendsto Dl (𝓝[O ∩ S.Ω] z) (𝓝 (Dl z)) :=
      ((hDl_cont z hz).mono (Set.inter_subset_inter_right O subset_closure)).tendsto
    have hev : Dl =ᶠ[𝓝[O ∩ S.Ω] z] fderiv ℝ f := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hDl_eq w hw
    exact h0.congr' hev
  exact ⟨Dl z, ht, fderivLim_eq_of_tendsto hz.2 ht⟩

private lemma na_dzLim_const_mul {n : ℕ} (S : Setting n) {O : Set (Cn n)} (hO : IsOpen O)
    {f : Cn n → ℂ} (hf : CkUpToBoundaryW9 1 S.Ω O f) {z : Cn n} (hz : z ∈ O ∩ closure S.Ω)
    (c : ℂ) (k : Fin n) :
    dzLim S.Ω k (fun w => c * f w) z = c * dzLim S.Ω k f z := by
  obtain ⟨L, hLt, hL⟩ := na_fderivLim_eq_of_ck1 S hO hf hz
  have hc_cont : Continuous (fun T : Cn n →L[ℝ] ℂ => c • T) := continuous_const_smul c
  have hnhds_Ω : 𝓝[O ∩ S.Ω] z = 𝓝[S.Ω] z :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hO.mem_nhds hz.1))
  have hev : (fun w => c • fderiv ℝ f w) =ᶠ[𝓝[S.Ω] z] fderiv ℝ (fun w => c * f w) := by
    rw [← hnhds_Ω]
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hdiff : DifferentiableAt ℝ f w :=
      (hf.1.differentiableOn one_ne_zero w hw).differentiableAt ((hO.inter S.isOpen_Ω).mem_nhds hw)
    change c • fderiv ℝ f w = fderiv ℝ (fun x => c • f x) w
    exact (fderiv_const_smul hdiff c).symm
  have hct : Filter.Tendsto (fderiv ℝ (fun w => c * f w)) (𝓝[S.Ω] z) (𝓝 (c • L)) :=
    ((hc_cont.tendsto L).comp hLt).congr' hev
  have hLc : fderivLim S.Ω (fun w => c * f w) z = c • L := fderivLim_eq_of_tendsto hz.2 hct
  simp only [dzLim, hLc, hL, smul_apply, smul_eq_mul]
  ring

private lemma na_fderivHalfSpace_comp_Ψ {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p r} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (I : MultiIdx n p) (J : MultiIdx n r) :
    (fderivHalfSpace (tildeVec sys u (I, J)) y).comp (fderiv ℝ sys.Ψ (sys.Ψinv y)) =
      fderivLim S.Ω (sys.coeffIJ u I J) (sys.Ψinv y) := by
  rcases hy with ⟨z₀, hz₀, rfl⟩
  have hz₀Uc : z₀ ∈ sys.Uc := hO_sub hz₀.1
  have hz_eq : sys.Ψinv (sys.Ψ z₀) = z₀ := sys.left_inv z₀ hz₀Uc
  rw [hz_eq]
  have hf_ck : CkUpToBoundaryW9 1 S.Ω O (sys.coeffIJ u I J) :=
    na_ckUpToBoundaryW9_coeffIJ S sys hO hO_sub (hu 1) I J
  obtain ⟨hf_cd, _, hf_der⟩ := hf_ck
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hf_der 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] ℂ) := fun z =>
    continuousMultilinearCurryFin1 ℝ (Cn n) ℂ (D1 z)
  have hDl_cont : ContinuousOn Dl (O ∩ closure S.Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) ℂ).continuous.comp_continuousOn hD1_cont
  have hDl_eq : ∀ w ∈ O ∩ S.Ω, Dl w = fderiv ℝ (sys.coeffIJ u I J) w := by
    intro w hw
    ext1 v
    rw [continuousMultilinearCurryFin1_apply, hD1_eq w hw, iteratedFDeriv_one_apply]
    rfl
  have hnhds_Ω : 𝓝[O ∩ S.Ω] z₀ = 𝓝[S.Ω] z₀ :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hO.mem_nhds hz₀.1))
  have hDl_tend_Ω : Filter.Tendsto (fderiv ℝ (sys.coeffIJ u I J)) (𝓝[S.Ω] z₀) (𝓝 (Dl z₀)) := by
    rw [← hnhds_Ω]
    have ht : Filter.Tendsto Dl (𝓝[O ∩ S.Ω] z₀) (𝓝 (Dl z₀)) :=
      ((hDl_cont z₀ hz₀).mono (Set.inter_subset_inter_right O subset_closure)).tendsto
    have hev : Dl =ᶠ[𝓝[O ∩ S.Ω] z₀] fderiv ℝ (sys.coeffIJ u I J) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hDl_eq w hw
    exact ht.congr' hev
  have hfderivLim_eq : fderivLim S.Ω (sys.coeffIJ u I J) z₀ = Dl z₀ :=
    fderivLim_eq_of_tendsto hz₀.2 hDl_tend_Ω
  let U := sys.Ψ '' O
  let H := C87.halfSpaceOpen (2 * n - 1)
  have hU_open : IsOpen U := na_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hy_U : sys.Ψ z₀ ∈ U := ⟨z₀, hz₀.1, rfl⟩
  have hy_cl : sys.Ψ z₀ ∈ C87.halfSpaceClosed (2 * n - 1) := by
    change (sys.Ψ z₀).2 ≤ 0
    rw [sys.last_eq_r z₀ hz₀Uc]
    exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz₀Uc)).mp hz₀.2
  have hmaps_op : Set.MapsTo sys.Ψinv (U ∩ H) (O ∩ S.Ω) := by
    rintro w ⟨⟨z, hzO, rfl⟩, hwH⟩
    have hzw : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzw]; exact hzO, ?_⟩
    rw [hzw]
    refine (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hwH
  have hnhds_H : 𝓝[U ∩ H] (sys.Ψ z₀) = 𝓝[H] (sys.Ψ z₀) :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hy_U))
  have hmaps_cl : Set.MapsTo sys.Ψinv (U ∩ closure H) (O ∩ closure S.Ω) := by
    rintro w ⟨⟨z, hzO, rfl⟩, hwcl⟩
    rw [closure_halfSpaceOpen_eq_closed] at hwcl
    have hzw : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzw]; exact hzO, ?_⟩
    rw [hzw]
    refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hwcl
  have hΨinv_cont : ContinuousOn sys.Ψinv (U ∩ closure H) :=
    sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  have hDl_chart_cont : ContinuousOn (fun w => Dl (sys.Ψinv w)) (U ∩ closure H) :=
    hDl_cont.comp hΨinv_cont hmaps_cl
  have hΨinv'_cont : ContinuousOn (fderiv ℝ sys.Ψinv) (U ∩ closure H) :=
    (sys.smooth_Ψinv.continuousOn_fderiv_of_isOpen sys.isOpen_image (by simp)).mono
      (Set.inter_subset_left.trans hU_sub)
  have hcomp_cont :
      ContinuousOn (fun w => (Dl (sys.Ψinv w)).comp (fderiv ℝ sys.Ψinv w)) (U ∩ closure H) :=
    ((ContinuousLinearMap.compL ℝ (C87.ChartSpace n) (Cn n) ℂ).continuous.comp_continuousOn
      hDl_chart_cont).clm_apply hΨinv'_cont
  have hy_clH : sys.Ψ z₀ ∈ U ∩ closure H :=
    ⟨hy_U, by rwa [closure_halfSpaceOpen_eq_closed]⟩
  have hcomp_tend : Filter.Tendsto (fun w => (Dl (sys.Ψinv w)).comp (fderiv ℝ sys.Ψinv w))
      (𝓝[H] (sys.Ψ z₀)) (𝓝 ((Dl z₀).comp (fderiv ℝ sys.Ψinv (sys.Ψ z₀)))) := by
    rw [← hnhds_H]
    have ht := ((hcomp_cont (sys.Ψ z₀) hy_clH).mono
      (Set.inter_subset_inter_right U subset_closure)).tendsto
    simpa [hz_eq] using ht
  have hev_chart : (fun w => (Dl (sys.Ψinv w)).comp (fderiv ℝ sys.Ψinv w)) =ᶠ[𝓝[H] (sys.Ψ z₀)]
      fderiv ℝ (tildeVec sys u (I, J)) := by
    rw [← hnhds_H]
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwUH : w ∈ U ∩ H := hw
    have hw_sub : w ∈ sys.Ψ '' sys.Uc := hU_sub hw.1
    have hloc : tildeVec sys u (I, J) =ᶠ[𝓝 w] fun x => sys.coeffIJ u I J (sys.Ψinv x) := by
      filter_upwards [((hU_open.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).mem_nhds hwUH)] with x hx
      have hxUc : x ∈ sys.Ψ '' sys.Uc := hU_sub hx.1
      have hxcl : x.2 ≤ 0 := le_of_lt (show x.2 < 0 from hx.2)
      simp [tildeVec, tildeCoeff, hxUc, hxcl]
    have hdiff_f : DifferentiableAt ℝ (sys.coeffIJ u I J) (sys.Ψinv w) :=
      (hf_cd.differentiableOn one_ne_zero (sys.Ψinv w) (hmaps_op hwUH)).differentiableAt
        ((hO.inter S.isOpen_Ω).mem_nhds (hmaps_op hwUH))
    have hdiff_Ψinv : DifferentiableAt ℝ sys.Ψinv w :=
      (sys.smooth_Ψinv.differentiableOn (by simp) w hw_sub).differentiableAt
        (sys.isOpen_image.mem_nhds hw_sub)
    rw [hloc.fderiv_eq]
    change Dl (sys.Ψinv w) ∘SL fderiv ℝ sys.Ψinv w = fderiv ℝ (sys.coeffIJ u I J ∘ sys.Ψinv) w
    rw [fderiv_comp w hdiff_f hdiff_Ψinv, hDl_eq (sys.Ψinv w) (hmaps_op hwUH)]
  have hfderivH : fderivHalfSpace (tildeVec sys u (I, J)) (sys.Ψ z₀) =
      (Dl z₀).comp (fderiv ℝ sys.Ψinv (sys.Ψ z₀)) :=
    fderivHalfSpace_eq_of_tendsto hy_cl (hcomp_tend.congr' hev_chart)
  rw [hfderivH, hfderivLim_eq, ContinuousLinearMap.comp_assoc]
  have hdiffΨ : DifferentiableAt ℝ sys.Ψ z₀ :=
    (sys.smooth_Ψ.differentiableOn (by simp) z₀ hz₀Uc).differentiableAt (sys.isOpen_Uc.mem_nhds hz₀Uc)
  have hdiffΨinv : DifferentiableAt ℝ sys.Ψinv (sys.Ψ z₀) :=
    (sys.smooth_Ψinv.differentiableOn (by simp) (sys.Ψ z₀) (hU_sub hy_U)).differentiableAt
      (sys.isOpen_image.mem_nhds (hU_sub hy_U))
  have hev_id : (sys.Ψinv ∘ sys.Ψ) =ᶠ[𝓝 z₀] fun w => w := by
    filter_upwards [sys.isOpen_Uc.mem_nhds hz₀Uc] with w hw
    exact sys.left_inv w hw
  have hcomp_id : (fderiv ℝ sys.Ψinv (sys.Ψ z₀)).comp (fderiv ℝ sys.Ψ z₀) =
      ContinuousLinearMap.id ℝ (Cn n) := by
    rw [← fderiv_comp z₀ hdiffΨinv hdiffΨ, hev_id.fderiv_eq, fderiv_fun_id]
  rw [hcomp_id, ContinuousLinearMap.comp_id]

private lemma na_sum_conj_dzbar_eq {n : ℕ} (D : Cn n →L[ℝ] ℂ) (v : Cn n) :
    (∑ k : Fin n, conj (v k) * ((1 / 2 : ℂ) * (D (Cn.e k) + Complex.I * D (Complex.I • Cn.e k)))) =
      (1 / 2 : ℂ) * (D v + Complex.I * D (Complex.I • v)) := by
  have hterm : ∀ k : Fin n,
      (1 / 2 : ℂ) * (D (v k • (Cn.e k : Cn n)) + Complex.I * D (Complex.I • (v k • (Cn.e k : Cn n)))) =
        conj (v k) * ((1 / 2 : ℂ) * (D (Cn.e k) + Complex.I * D (Complex.I • Cn.e k))) := by
    intro k
    have hc1 : v k • (Cn.e k : Cn n) =
        ((v k).re : ℝ) • (Cn.e k : Cn n) + ((v k).im : ℝ) • (Complex.I • (Cn.e k : Cn n)) := by
      conv_lhs => rw [← Complex.re_add_im (v k)]
      simp only [add_smul, mul_smul, Complex.coe_smul]
    have hc2 : Complex.I • (v k • (Cn.e k : Cn n)) =
        (-((v k).im) : ℝ) • (Cn.e k : Cn n) + ((v k).re : ℝ) • (Complex.I • (Cn.e k : Cn n)) := by
      rw [hc1, smul_add, smul_comm Complex.I ((v k).re : ℝ), smul_comm Complex.I ((v k).im : ℝ),
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul, add_comm]
    have hconj : conj (v k) = ((v k).re : ℂ) - ((v k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hD_smul : ∀ (r : ℝ) (w : Cn n), D (r • w) = (r : ℂ) * D w := fun r w => by
      rw [D.map_smul, Complex.real_smul]
    rw [hc2, hc1, D.map_add, D.map_add, hD_smul, hD_smul, hD_smul, hD_smul, hconj]
    simp only [Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  conv_rhs =>
    rw [Cn.eq_sum_smul_e v, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (hterm k).symm

private lemma na_sum_dz_eq {n : ℕ} (D : Cn n →L[ℝ] ℂ) (v : Cn n) :
    (∑ k : Fin n, v k * ((1 / 2 : ℂ) * (D (Cn.e k) - Complex.I * D (Complex.I • Cn.e k)))) =
      (1 / 2 : ℂ) * (D v - Complex.I * D (Complex.I • v)) := by
  have hterm : ∀ k : Fin n,
      (1 / 2 : ℂ) * (D (v k • (Cn.e k : Cn n)) - Complex.I * D (Complex.I • (v k • (Cn.e k : Cn n)))) =
        v k * ((1 / 2 : ℂ) * (D (Cn.e k) - Complex.I * D (Complex.I • Cn.e k))) := by
    intro k
    have hc1 : v k • (Cn.e k : Cn n) =
        ((v k).re : ℝ) • (Cn.e k : Cn n) + ((v k).im : ℝ) • (Complex.I • (Cn.e k : Cn n)) := by
      conv_lhs => rw [← Complex.re_add_im (v k)]
      simp only [add_smul, mul_smul, Complex.coe_smul]
    have hc2 : Complex.I • (v k • (Cn.e k : Cn n)) =
        (-((v k).im) : ℝ) • (Cn.e k : Cn n) + ((v k).re : ℝ) • (Complex.I • (Cn.e k : Cn n)) := by
      rw [hc1, smul_add, smul_comm Complex.I ((v k).re : ℝ), smul_comm Complex.I ((v k).im : ℝ),
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul, add_comm]
    have hvk : v k = ((v k).re : ℂ) + ((v k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hD_smul : ∀ (r : ℝ) (w : Cn n), D (r • w) = (r : ℂ) * D w := fun r w => by
      rw [D.map_smul, Complex.real_smul]
    rw [hc2, hc1, D.map_add, D.map_add, hD_smul, hD_smul, hD_smul, hD_smul]
    conv_rhs => rw [hvk]
    simp only [Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  conv_rhs =>
    rw [Cn.eq_sum_smul_e v, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (hterm k).symm

private lemma na_sum_chart_split {n : ℕ} (hn : 1 ≤ n) (F : Fin (2 * n) → ℂ) :
    (∑ μ : Fin (2 * n), F μ) =
      (∑ i : Fin (2 * n - 1), F ⟨i.val, by omega⟩) + F (C87.chartNormalIdx hn) := by
  have hdim : (2 * n - 1) + 1 = 2 * n := by omega
  let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr hdim
  rw [← Equiv.sum_comp e F, Fin.sum_univ_castSucc]
  congr 1

private lemma na_partialChartH_tang {n : ℕ} (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n)
    (i : Fin (2 * n - 1)) :
    fderivHalfSpace g y (C87.chartBasisVec n ⟨i.val, by omega⟩) = partialTangentialH i g y := by
  have hi : i.val < 2 * n - 1 := i.isLt
  simp [C87.chartBasisVec, hi, partialTangentialH, C87.tangentialUnit]

private lemma na_partialChartH_normal {n : ℕ} (hn : 1 ≤ n) (g : C87.ChartSpace n → ℂ)
    (y : C87.ChartSpace n) :
    fderivHalfSpace g y (C87.chartBasisVec n (C87.chartNormalIdx hn)) = partialNormalH g y := by
  have hnot : ¬ (C87.chartNormalIdx hn).val < 2 * n - 1 := by
    simp [C87.chartNormalIdx]
  simp [C87.chartBasisVec, hnot, partialNormalH]

private lemma na_Lbar_chart_eq {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p r} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (I : MultiIdx n p) (J : MultiIdx n r) (j : Fin n) :
    (∑ k : Fin n, conj (sys.L j (sys.Ψinv y) k) *
      dzbarLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
      (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
        else 0) +
      ∑ i : Fin (2 * n - 1),
        sys.bCoeff j ⟨i.val, by omega⟩ y *
          partialTangentialH i (tildeVec sys u (I, J)) y := by
  have hyUc : y ∈ sys.Ψ '' sys.Uc := by
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨z, hO_sub hz.1, rfl⟩
  let H' := fderivHalfSpace (tildeVec sys u (I, J)) y
  let z := sys.Ψinv y
  have hcomp := na_fderivHalfSpace_comp_Ψ S sys hO hO_sub hu hy I J
  change H'.comp (fderiv ℝ sys.Ψ z) = fderivLim S.Ω (sys.coeffIJ u I J) z at hcomp
  have h1 : (∑ k : Fin n, conj (sys.L j z k) * dzbarLim S.Ω k (sys.coeffIJ u I J) z) =
      (1 / 2 : ℂ) * (H' (fderiv ℝ sys.Ψ z (sys.L j z)) +
        Complex.I * H' (fderiv ℝ sys.Ψ z (Complex.I • sys.L j z))) := by
    have hs := na_sum_conj_dzbar_eq (H'.comp (fderiv ℝ sys.Ψ z)) (sys.L j z)
    simp only [ContinuousLinearMap.comp_apply] at hs
    simp only [dzbarLim]
    rw [← hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    exact hs
  let v₁ := fderiv ℝ sys.Ψ z (sys.L j z)
  let v₂ := fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)
  have hv₁ : H' v₁ = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v₁ : ℂ) * H' (C87.chartBasisVec n μ) := by
    conv_lhs => rw [na_chartBasis_sum_coord S.hn v₁]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Complex.real_smul]
  have hv₂ : H' v₂ = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v₂ : ℂ) * H' (C87.chartBasisVec n μ) := by
    conv_lhs => rw [na_chartBasis_sum_coord S.hn v₂]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Complex.real_smul]
  rw [h1]
  change (1 / 2 : ℂ) * (H' v₁ + Complex.I * H' v₂) = _
  rw [hv₁, hv₂, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hsum : (∑ μ : Fin (2 * n),
      (1 / 2 : ℂ) * ((C87.chartCoordCLM n μ v₁ : ℂ) * H' (C87.chartBasisVec n μ) +
        Complex.I * ((C87.chartCoordCLM n μ v₂ : ℂ) * H' (C87.chartBasisVec n μ)))) =
      ∑ μ : Fin (2 * n), sys.bCoeff j μ y * H' (C87.chartBasisVec n μ) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [AdmissibleSystem.bCoeff, z, v₁, v₂]
    ring
  rw [hsum, na_sum_chart_split S.hn, add_comm]
  congr 1
  · rw [na_partialChartH_normal S.hn]
    by_cases hj : j = S.normalIdx
    · subst hj
      simp [sys.bCoeff_normal_eq_aFn hyUc]
    · simp [hj, sys.bCoeff_normal_tangential hj hyUc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [na_partialChartH_tang]

private lemma na_Lhol_chart_eq {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p r} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (I : MultiIdx n p) (J : MultiIdx n r) (j : Fin n) :
    (∑ k : Fin n, sys.L j (sys.Ψinv y) k *
      dzLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
      (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
        else 0) +
      ∑ i : Fin (2 * n - 1),
        conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
          partialTangentialH i (tildeVec sys u (I, J)) y := by
  have hyUc : y ∈ sys.Ψ '' sys.Uc := by
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨z, hO_sub hz.1, rfl⟩
  let H' := fderivHalfSpace (tildeVec sys u (I, J)) y
  let z := sys.Ψinv y
  have hcomp := na_fderivHalfSpace_comp_Ψ S sys hO hO_sub hu hy I J
  change H'.comp (fderiv ℝ sys.Ψ z) = fderivLim S.Ω (sys.coeffIJ u I J) z at hcomp
  have h1 : (∑ k : Fin n, sys.L j z k * dzLim S.Ω k (sys.coeffIJ u I J) z) =
      (1 / 2 : ℂ) * (H' (fderiv ℝ sys.Ψ z (sys.L j z)) -
        Complex.I * H' (fderiv ℝ sys.Ψ z (Complex.I • sys.L j z))) := by
    have hs := na_sum_dz_eq (H'.comp (fderiv ℝ sys.Ψ z)) (sys.L j z)
    simp only [ContinuousLinearMap.comp_apply] at hs
    simp only [dzLim]
    rw [← hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    exact hs
  let v₁ := fderiv ℝ sys.Ψ z (sys.L j z)
  let v₂ := fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)
  have hv₁ : H' v₁ = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v₁ : ℂ) * H' (C87.chartBasisVec n μ) := by
    conv_lhs => rw [na_chartBasis_sum_coord S.hn v₁]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Complex.real_smul]
  have hv₂ : H' v₂ = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v₂ : ℂ) * H' (C87.chartBasisVec n μ) := by
    conv_lhs => rw [na_chartBasis_sum_coord S.hn v₂]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Complex.real_smul]
  rw [h1]
  change (1 / 2 : ℂ) * (H' v₁ - Complex.I * H' v₂) = _
  rw [hv₁, hv₂, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum : (∑ μ : Fin (2 * n),
      (1 / 2 : ℂ) * ((C87.chartCoordCLM n μ v₁ : ℂ) * H' (C87.chartBasisVec n μ) -
        Complex.I * ((C87.chartCoordCLM n μ v₂ : ℂ) * H' (C87.chartBasisVec n μ)))) =
      ∑ μ : Fin (2 * n), conj (sys.bCoeff j μ y) * H' (C87.chartBasisVec n μ) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [AdmissibleSystem.bCoeff, map_mul, map_add, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, z, v₁, v₂]
    ring
  rw [hsum, na_sum_chart_split S.hn, add_comm]
  congr 1
  · rw [na_partialChartH_normal S.hn]
    by_cases hj : j = S.normalIdx
    · subst hj
      simp [sys.bCoeff_normal_eq_aFn hyUc]
    · simp [hj, sys.bCoeff_normal_tangential hj hyUc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [na_partialChartH_tang]

end BoundaryDerivativeHelpers

section NormalAlgebraCore

private lemma na_frameCoeff_sum {n p r : ℕ} {α : Type*} (Lv : Fin n → Cn n) (s : Finset α)
    (F : α → FormFiber n p r) :
    C87.frameCoeff Lv (∑ x ∈ s, F x) = ∑ x ∈ s, C87.frameCoeff Lv (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [C87.frameCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, C87.frameCoeff_add, ih, Finset.sum_insert ha]

private lemma na_coeff_sum {n p r : ℕ} {α : Type*} (s : Finset α) (F : α → FormFiber n p r)
    (I : MultiIdx n p) (J : MultiIdx n r) :
    FormFiber.coeff (∑ x ∈ s, F x) I J = ∑ x ∈ s, FormFiber.coeff (F x) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

private lemma na_coeffIJ_ofCoeff {n p r : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (c : PQForm n p r) (I : MultiIdx n p) (J : MultiIdx n r) {z : Cn n} (hz : z ∈ sys.Uc) :
    sys.coeffIJ (sys.ofCoeff c) I J z = PQForm.coeff c I J z := by
  change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))) I J = FormFiber.coeff (c z) I J
  rw [C87.frameCoeff_ofFrameCoeff (na_det_ne_zero sys hz)]

private lemma na_tildeVec_mem {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω)) :
    y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 ∧ sys.Ψinv y ∈ O ∩ closure S.Ω := by
  rcases hy with ⟨z, hz, rfl⟩
  have hzUc : z ∈ sys.Uc := hO_sub hz.1
  have hyUc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
  have hyle : (sys.Ψ z).2 ≤ 0 := by
    rw [sys.last_eq_r z hzUc]
    exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hz.2
  have hzinv : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
  exact ⟨hyUc, hyle, by rwa [hzinv]⟩

private lemma na_tildeVec_eq_coeffIJ {n p r : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) (v : PQForm n p r)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω)) (a : FormIdx n p r) :
    tildeVec sys v a y = sys.coeffIJ v a.1 a.2 (sys.Ψinv y) := by
  have hmem := na_tildeVec_mem sys hO_sub hy
  simp [tildeVec, tildeCoeff, hmem.1, hmem.2.1]

private lemma na_step1_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω)) :
    (∀ (L : MultiIdx n (r + 1)), S.normalIdx ∈ L.1 →
      koszulSign p * wedgeSign L.1 S.normalIdx = (-1 : ℂ) ^ (p + r)) ∧
    (∀ (I : MultiIdx n p) (J : MultiIdx n r) (j : Fin n),
      (∑ k : Fin n, conj (sys.L j (sys.Ψinv y) k) *
        dzbarLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
        (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
          else 0) +
        ∑ i : Fin (2 * n - 1),
          sys.bCoeff j ⟨i.val, by omega⟩ y *
            partialTangentialH i (tildeVec sys u (I, J)) y) := by
  refine ⟨fun L hmem => ?_, fun I J j => na_Lbar_chart_eq S sys hO hO_sub hu hy I J j⟩
  rw [← wedgeSign_erase_self L.1 S.normalIdx, S.wedgeSign_normalIdx_erase L hmem]
  simp [koszulSign, pow_add]

private lemma na_step2_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p r)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (a : FormIdx n p (r + 1)) :
    tildeVec sys (S.dbar u) a y =
      (sys.aFn y : ℂ) * (normalMatrixS1 n p r).mulVec (fun b => partialNormalH (tildeVec sys u b) y) a +
        (∑ i : Fin (2 * n - 1),
          (naD1 sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
        (naD1_0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a := by
  rcases a with ⟨I, L⟩
  have hmem := na_tildeVec_mem sys hO_sub hy
  have hzUc : sys.Ψinv y ∈ sys.Uc := hO_sub hmem.2.2.1
  rw [na_tildeVec_eq_coeffIJ sys hO_sub (S.dbar u) hy (I, L)]
  have hfd := ((frameDbar S sys hbideg hO hO_sub u).2 hu (sys.Ψinv y) hmem.2.2).2 I L
  rw [hfd]
  have hs1 := na_step1_core S sys O hO hO_sub u hu y hy
  have hE1 : sys.coeffIJ
      (fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n r,
        (sys.coeffIJ u I' J' w) • S.dbar (naBasisForm sys I' J') w) I L (sys.Ψinv y) =
      (naD1_0 S sys p r y).mulVec (fun b => tildeVec sys u b y) (I, L) := by
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
      (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n r,
        (sys.coeffIJ u I' J' (sys.Ψinv y)) • S.dbar (naBasisForm sys I' J') (sys.Ψinv y))) I L = _
    rw [na_frameCoeff_sum, na_coeff_sum]
    have hsum : (∑ I' : MultiIdx n p, FormFiber.coeff
        (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
          (∑ J' : MultiIdx n r,
            (sys.coeffIJ u I' J' (sys.Ψinv y)) • S.dbar (naBasisForm sys I' J') (sys.Ψinv y))) I L) =
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n r,
          naD1_0 S sys p r y (I, L) (I', J') * tildeVec sys u (I', J') y := by
      refine Finset.sum_congr rfl fun I' _ => ?_
      rw [na_frameCoeff_sum, na_coeff_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [C87.frameCoeff_smul, FormFiber.coeff_smul,
        na_tildeVec_eq_coeffIJ sys hO_sub u hy (I', J')]
      exact mul_comm _ _
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using
      (Fintype.sum_prod_type (fun b : FormIdx n p r =>
        naD1_0 S sys p r y (I, L) b * tildeVec sys u b y)).symm
  have hnorm : (koszulSign p * ∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
      (if j.1 = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.erase L j.1 j.2)) y
        else 0)) =
      (sys.aFn y : ℂ) *
        (normalMatrixS1 n p r).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (I, L) := by
    rw [mulVec_normalMatrixS1 S.hn]
    change _ = (sys.aFn y : ℂ) * if hL : S.normalIdx ∈ L.1 then
        (-1 : ℂ) ^ (p + r) * partialNormalH (tildeVec sys u (I, MultiIdx.erase L S.normalIdx hL)) y
      else 0
    by_cases hL : S.normalIdx ∈ L.1
    · simp only [hL, ↓reduceDIte]
      rw [Finset.mul_sum, Finset.sum_eq_single ⟨S.normalIdx, hL⟩]
      · simp only [↓reduceIte]
        have hs := hs1.1 L hL
        calc koszulSign p * (wedgeSign L.1 S.normalIdx *
              ((sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.erase L S.normalIdx hL)) y))
            = (koszulSign p * wedgeSign L.1 S.normalIdx) * (sys.aFn y : ℂ) *
                partialNormalH (tildeVec sys u (I, MultiIdx.erase L S.normalIdx hL)) y := by ring
          _ = (-1 : ℂ) ^ (p + r) * (sys.aFn y : ℂ) *
                partialNormalH (tildeVec sys u (I, MultiIdx.erase L S.normalIdx hL)) y := by rw [hs]
          _ = (sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) *
                partialNormalH (tildeVec sys u (I, MultiIdx.erase L S.normalIdx hL)) y) := by ring
      · intro j _ hj
        have hj' : j.1 ≠ S.normalIdx := fun heq => hj (Subtype.ext heq)
        simp [hj']
      · intro habs
        exact absurd (Finset.mem_attach L.1 ⟨S.normalIdx, hL⟩) habs
    · simp only [hL, ↓reduceDIte, mul_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj' : j.1 ≠ S.normalIdx := fun heq => hL (heq ▸ j.2)
      simp [hj']
  have htang : (koszulSign p * ∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
      ∑ i : Fin (2 * n - 1),
        sys.bCoeff j.1 ⟨i.val, by omega⟩ y *
          partialTangentialH i (tildeVec sys u (I, MultiIdx.erase L j.1 j.2)) y) =
      ∑ i : Fin (2 * n - 1),
        (naD1 sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) (I, L) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j ∈ L.1.attach, koszulSign p * (wedgeSign L.1 j.1 *
        (sys.bCoeff j.1 ⟨i.val, by omega⟩ y *
          partialTangentialH i (tildeVec sys u (I, MultiIdx.erase L j.1 j.2)) y))) =
      ∑ b : FormIdx n p r, naD1 sys p r i y (I, L) b * partialTangentialH i (tildeVec sys u b) y
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun J' _ => by
      simp [naD1, Ne.symm hI'])]
    have hD1 : ∀ J' : MultiIdx n r,
        naD1 sys p r i y (I, L) (I, J') =
          ∑ j ∈ L.1.attach,
            if MultiIdx.erase L j.1 j.2 = J' then
              koszulSign p * wedgeSign L.1 j.1 * sys.bCoeff j.1 ⟨i.val, by omega⟩ y
            else 0 := fun J' => by simp [naD1]
    simp_rw [hD1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_eq_single (MultiIdx.erase L j.1 j.2) (fun J' hJ' => by simp [Ne.symm hJ'])]
    simp only [↓reduceIte]
    ring
  have hsplit : (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
      (∑ k : Fin n, conj (sys.L j.1 (sys.Ψinv y) k) *
        dzbarLim S.Ω k (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) (sys.Ψinv y))) =
      (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
        (if j.1 = S.normalIdx then
          (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.erase L j.1 j.2)) y
        else 0)) +
      (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
        ∑ i : Fin (2 * n - 1),
          sys.bCoeff j.1 ⟨i.val, by omega⟩ y *
            partialTangentialH i (tildeVec sys u (I, MultiIdx.erase L j.1 j.2)) y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs1.2 I (MultiIdx.erase L j.1 j.2) j.1, mul_add]
  dsimp only [naBasisForm] at hE1
  rw [hsplit, mul_add, hnorm, htang, hE1]

private lemma na_step3_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω)) :
    (1 ≤ r → ∀ (K : MultiIdx n (r - 1)), S.normalIdx ∉ K.1 →
      (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 S.normalIdx = (-1 : ℂ) ^ (p + r)) ∧
    (∀ (I : MultiIdx n p) (J : MultiIdx n r) (j : Fin n),
      (∑ k : Fin n, sys.L j (sys.Ψinv y) k *
        dzLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
        (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
          else 0) +
        ∑ i : Fin (2 * n - 1),
          conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
            partialTangentialH i (tildeVec sys u (I, J)) y) := by
  refine ⟨fun hq K hnot => ?_, fun I J j => na_Lhol_chart_eq S sys hO hO_sub hu hy I J j⟩
  rw [S.wedgeSign_normalIdx_notMem K hnot, ← pow_add, show (p + 1) + (r - 1) = p + r by omega]

private lemma na_step4_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p r)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (a : FormIdx n p (r - 1)) :
    tildeVec sys (S.vartheta u) a y =
      (sys.aFn y : ℂ) * (normalMatrixS2 n p r).mulVec (fun b => partialNormalH (tildeVec sys u b) y) a +
        (∑ i : Fin (2 * n - 1),
          (naD2 sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
        (naD2_0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a := by
  rcases a with ⟨I, K⟩
  cases r with
  | zero =>
    rw [na_tildeVec_eq_coeffIJ sys hO_sub (S.vartheta u) hy (I, K), S.vartheta_zero_deg u]
    have h0_l : sys.coeffIJ (0 : PQForm n p 0) I K (sys.Ψinv y) = 0 := by
      simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
    have h0_s2 : (normalMatrixS2 n p 0).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (I, K) = 0 := by
      simp [Matrix.mulVec, dotProduct, normalMatrixS2]
    have h0_d2 : ∀ i, naD2 sys p 0 i y = 0 := fun i => by ext a b; simp [naD2]
    have h0_d20 : naD2_0 S sys p 0 y = 0 := by ext a b; simp [naD2_0]
    simp [h0_l, h0_s2, h0_d2, h0_d20]
  | succ s =>
    have hr : 1 ≤ s + 1 := Nat.succ_pos s
    have hmem := na_tildeVec_mem sys hO_sub hy
    have hzUc : sys.Ψinv y ∈ sys.Uc := hO_sub hmem.2.2.1
    have hy_eq : sys.Ψ (sys.Ψinv y) = y := sys.right_inv hmem.1
    rw [na_tildeVec_eq_coeffIJ sys hO_sub (S.vartheta u) hy (I, K)]
    have hft := ((frameTheta S sys hbideg).2.2 hO hO_sub u).2 hu (sys.Ψinv y) hmem.2.2
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
      (S.vartheta u (sys.Ψinv y))) I K = _
    rw [hft]
    dsimp only
    rw [C87.frameCoeff_add, FormFiber.coeff_add]
    have hterm1 : FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        (sys.ofCoeff (PQForm.ofCoeff fun I₀ K₀ w =>
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            ((∑ k : Fin n, sys.L j w k * dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w) +
              conj (((sys.tildeKappa (sys.Ψ w))⁻¹ : ℂ) *
                ∑ i : Fin (2 * n), C87.partialChart i (fun v => sys.bCoeff j i v * (sys.tildeKappa v : ℂ)) (sys.Ψ w)) *
                C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w))
          (sys.Ψinv y))) I K =
        (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          ((∑ k : Fin n, sys.L j (sys.Ψinv y) k *
              dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) (sys.Ψinv y)) +
            conj (naDivLBar sys j y) * C87.formFrameCoeffPrependBar sys.L u I j K (sys.Ψinv y)) := by
      have h1 := na_coeffIJ_ofCoeff sys (PQForm.ofCoeff fun I₀ K₀ w =>
        (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          ((∑ k : Fin n, sys.L j w k * dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w) +
            conj (((sys.tildeKappa (sys.Ψ w))⁻¹ : ℂ) *
              ∑ i : Fin (2 * n), C87.partialChart i (fun v => sys.bCoeff j i v * (sys.tildeKappa v : ℂ)) (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w))
        I K hzUc
      change sys.coeffIJ _ I K (sys.Ψinv y) = _
      rw [h1]
      change (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          ((∑ k : Fin n, sys.L j (sys.Ψinv y) k *
              dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) (sys.Ψinv y)) +
            conj (((sys.tildeKappa (sys.Ψ (sys.Ψinv y)))⁻¹ : ℂ) *
              ∑ i : Fin (2 * n),
                C87.partialChart i (fun v => sys.bCoeff j i v * (sys.tildeKappa v : ℂ)) (sys.Ψ (sys.Ψinv y))) *
              C87.formFrameCoeffPrependBar sys.L u I j K (sys.Ψinv y)) = _
      rw [hy_eq]
      rfl
    have hterm2 : FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        (sys.ofCoeff (PQForm.ofCoeff fun I₀ K₀ w =>
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (s + 1),
            conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I₀ K₀)) I' J' w) * sys.coeffIJ u I' J' w)
          (sys.Ψinv y))) I K =
        ∑ b : FormIdx n p (s + 1),
          conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I K)) b.1 b.2 (sys.Ψinv y)) *
            tildeVec sys u b y := by
      have h2 := na_coeffIJ_ofCoeff sys (PQForm.ofCoeff fun I₀ K₀ w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (s + 1),
          conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I₀ K₀)) I' J' w) * sys.coeffIJ u I' J' w)
        I K hzUc
      change sys.coeffIJ _ I K (sys.Ψinv y) = _
      rw [h2]
      change (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (s + 1),
          conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I K)) I' J' (sys.Ψinv y)) *
            sys.coeffIJ u I' J' (sys.Ψinv y)) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
      rw [na_tildeVec_eq_coeffIJ sys hO_sub u hy (I', J')]
    dsimp only [naBasisForm] at hterm2
    rw [hterm1, hterm2]
    have hs3 := na_step3_core S sys O hO hO_sub u hu y hy
    have hj_term : ∀ j : Fin n,
        ((∑ k : Fin n, sys.L j (sys.Ψinv y) k *
            dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) (sys.Ψinv y)) +
          conj (naDivLBar sys j y) * C87.formFrameCoeffPrependBar sys.L u I j K (sys.Ψinv y)) =
        if hj : j ∉ K.1 then
          let J := MultiIdx.insertPred hr j K hj;
          wedgeSign K.1 j *
            ((if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
              else 0) +
              (∑ i : Fin (2 * n - 1),
                conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                  partialTangentialH i (tildeVec sys u (I, J)) y) +
              conj (naDivLBar sys j y) * tildeVec sys u (I, J) y)
        else 0 := by
      intro j
      by_cases hj : j ∉ K.1
      · rw [dite_eq_left hj]
        set J := MultiIdx.insertPred hr j K hj
        have heq_pre : C87.formFrameCoeffPrependBar sys.L u I j K =
            fun w => wedgeSign K.1 j * sys.coeffIJ u I J w := by
          funext w
          exact prependCoeff_of_notMem hr _ hj
        have hck : CkUpToBoundaryW9 1 S.Ω O (sys.coeffIJ u I J) :=
          na_ckUpToBoundaryW9_coeffIJ S sys hO hO_sub (hu 1) I J
        have hLhol_smul : (∑ k : Fin n, sys.L j (sys.Ψinv y) k *
            dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) (sys.Ψinv y)) =
            wedgeSign K.1 j * ∑ k : Fin n, sys.L j (sys.Ψinv y) k *
              dzLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y) := by
          rw [heq_pre, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [na_dzLim_const_mul S hO hck hmem.2.2 (wedgeSign K.1 j) k]
          ring
        have htv : sys.coeffIJ u I J (sys.Ψinv y) = tildeVec sys u (I, J) y :=
          (na_tildeVec_eq_coeffIJ sys hO_sub u hy (I, J)).symm
        rw [hLhol_smul, hs3.2 I J j, heq_pre]
        dsimp only
        rw [htv]
        ring
      · have hmemK : j ∈ K.1 := not_not.mp hj
        rw [dite_eq_right hj]
        have heq0 : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := by
          funext w; exact prependCoeff_of_mem _ hmemK
        rw [heq0]
        simp [dzLim_zero S.isOpen_Ω]
    simp_rw [hj_term]
    have hnorm : ((-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        if hj : j ∉ K.1 then
          wedgeSign K.1 j *
            (if j = S.normalIdx then
              (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
            else 0)
        else 0) =
        (sys.aFn y : ℂ) *
          (normalMatrixS2 n p (s + 1)).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (I, K) := by
      rw [mulVec_normalMatrixS2 S.hn hr]
      change _ = (sys.aFn y : ℂ) * if hK : lastCoordIdx S.hn ∈ K.1 then 0 else
          (-1 : ℂ) ^ (p + (s + 1)) * partialNormalH (tildeVec sys u (I, ⟨Insert.insert (lastCoordIdx S.hn) K.1, _⟩)) y
      by_cases hK : S.normalIdx ∈ K.1
      · have hK' : lastCoordIdx S.hn ∈ K.1 := hK
        rw [dite_eq_left hK', mul_zero, Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∉ K.1
        · rw [dite_eq_left hj]
          have hj' : j ≠ S.normalIdx := fun heq => hj (heq ▸ hK)
          rw [ite_eq_right hj', mul_zero, mul_zero]
        · rw [dite_eq_right hj, mul_zero]
      · have hK' : lastCoordIdx S.hn ∉ K.1 := hK
        rw [dite_eq_right hK', Finset.mul_sum, Finset.sum_eq_single S.normalIdx]
        · rw [dite_eq_left hK, ite_eq_left rfl]
          have hs := hs3.1 hr K hK
          let J0 : MultiIdx n (s + 1) :=
            ⟨Insert.insert (lastCoordIdx S.hn) K.1, by
              rw [Finset.card_insert_of_notMem hK', K.2, Nat.sub_add_cancel hr]⟩
          have hidx : MultiIdx.insertPred hr S.normalIdx K hK = J0 := MultiIdx.ext rfl
          rw [hidx]
          calc (-1 : ℂ) ^ (p + 1) * (wedgeSign K.1 S.normalIdx * ((sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J0)) y))
              = ((-1 : ℂ) ^ (p + 1) * wedgeSign K.1 S.normalIdx) * (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J0)) y := by ring
            _ = (-1 : ℂ) ^ (p + (s + 1)) * (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J0)) y := by rw [hs]
            _ = (sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + (s + 1)) * partialNormalH (tildeVec sys u (I, J0)) y) := by ring
        · intro j _ hj_ne
          by_cases hj : j ∉ K.1
          · rw [dite_eq_left hj, ite_eq_right hj_ne, mul_zero, mul_zero]
          · rw [dite_eq_right hj, mul_zero]
        · intro habs
          exact absurd (Finset.mem_univ S.normalIdx) habs
    have htang : ((-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        if hj : j ∉ K.1 then
          wedgeSign K.1 j * ∑ i : Fin (2 * n - 1),
            conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
              partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
        else 0) =
        ∑ i : Fin (2 * n - 1),
          (naD2 sys p (s + 1) i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) (I, K) := by
      have hswap : ∀ j : Fin n,
          (if hj : j ∉ K.1 then
            wedgeSign K.1 j * ∑ i : Fin (2 * n - 1),
              conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
          else 0) =
          ∑ i : Fin (2 * n - 1),
            if hj : j ∉ K.1 then
              wedgeSign K.1 j * conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
            else 0 := fun j => by
        by_cases hj : j ∉ K.1
        · rw [dite_eq_left hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dite_eq_left hj]
          ring
        · rw [dite_eq_right hj]
          simp only [dite_eq_right hj, Finset.sum_const_zero]
      simp_rw [hswap]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n, _ =
        ∑ b : FormIdx n p (s + 1), naD2 sys p (s + 1) i y (I, K) b *
          partialTangentialH i (tildeVec sys u b) y
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun J' _ => by
        simp [naD2, hr, Ne.symm hI'])]
      have hD2 : ∀ J' : MultiIdx n (s + 1),
          naD2 sys p (s + 1) i y (I, K) (I, J') =
            ∑ j : Fin n,
              if hj : j ∉ K.1 then
                if MultiIdx.insertPred hr j K hj = J' then
                  (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 j * conj (sys.bCoeff j ⟨i.val, by omega⟩ y)
                else 0
              else 0 := fun J' => by simp [naD2, hr]
      simp_rw [hD2, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ K.1
      · simp_rw [dite_eq_left hj]
        rw [Fintype.sum_eq_single (MultiIdx.insertPred hr j K hj) (fun J' hJ' => by simp [Ne.symm hJ'])]
        rw [ite_eq_left rfl]
        ring
      · simp_rw [dite_eq_right hj]
        simp [mul_zero]
    have hdiv : ((-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        if hj : j ∉ K.1 then
          wedgeSign K.1 j * (conj (naDivLBar sys j y) * tildeVec sys u (I, MultiIdx.insertPred hr j K hj) y)
        else 0) +
        (∑ b : FormIdx n p (s + 1),
          conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I K)) b.1 b.2 (sys.Ψinv y)) *
            tildeVec sys u b y) =
        (naD2_0 S sys p (s + 1) y).mulVec (fun b => tildeVec sys u b y) (I, K) := by
      have hD20_split : (naD2_0 S sys p (s + 1) y).mulVec (fun b => tildeVec sys u b y) (I, K) =
          (∑ b : FormIdx n p (s + 1),
            (if I = b.1 then
              ∑ j : Fin n,
                if hj : j ∉ K.1 then
                  if MultiIdx.insertPred hr j K hj = b.2 then
                    (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 j * conj (naDivLBar sys j y)
                  else 0
                else 0
            else 0) * tildeVec sys u b y) +
          ∑ b : FormIdx n p (s + 1),
            conj (sys.coeffIJ (S.dbarPred (naBasisForm sys I K)) b.1 b.2 (sys.Ψinv y)) *
              tildeVec sys u b y := by
        simp only [Matrix.mulVec, dotProduct, naD2_0, hr, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
      rw [hD20_split]
      refine congrArg (· + _) ?_
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun J' _ => by
        simp [Ne.symm hI'])]
      dsimp only
      simp only [ite_true]
      have hleft : ∀ J' : MultiIdx n (s + 1),
          ((∑ j : Fin n,
              if hj : j ∉ K.1 then
                if MultiIdx.insertPred hr j K hj = J' then
                  (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 j * conj (naDivLBar sys j y)
                else 0
              else 0) * tildeVec sys u (I, J') y) =
          ∑ j : Fin n,
            if hj : j ∉ K.1 then
              if MultiIdx.insertPred hr j K hj = J' then
                (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 j * conj (naDivLBar sys j y) * tildeVec sys u (I, J') y
              else 0
            else 0 := fun J' => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ K.1
        · rw [dite_eq_left hj, dite_eq_left hj]
          by_cases hJ : MultiIdx.insertPred hr j K hj = J'
          · rw [ite_eq_left hJ, ite_eq_left hJ]
          · rw [ite_eq_right hJ, ite_eq_right hJ, zero_mul]
        · rw [dite_eq_right hj, dite_eq_right hj, zero_mul]
      simp_rw [hleft]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ K.1
      · simp_rw [dite_eq_left hj]
        rw [Fintype.sum_eq_single (MultiIdx.insertPred hr j K hj) (fun J' hJ' => by simp [Ne.symm hJ'])]
        rw [ite_eq_left rfl]
        ring
      · simp_rw [dite_eq_right hj]
        simp [mul_zero]
    have hsplit : (∑ j : Fin n,
        if hj : j ∉ K.1 then
          wedgeSign K.1 j *
            ((if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
              else 0) +
              (∑ i : Fin (2 * n - 1),
                conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                  partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y) +
              conj (naDivLBar sys j y) * tildeVec sys u (I, MultiIdx.insertPred hr j K hj) y)
        else 0) =
        (∑ j : Fin n,
          if hj : j ∉ K.1 then
            wedgeSign K.1 j *
              (if j = S.normalIdx then
                (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
              else 0)
          else 0) +
        (∑ j : Fin n,
          if hj : j ∉ K.1 then
            wedgeSign K.1 j * ∑ i : Fin (2 * n - 1),
              conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
          else 0) +
        (∑ j : Fin n,
          if hj : j ∉ K.1 then
            wedgeSign K.1 j * (conj (naDivLBar sys j y) * tildeVec sys u (I, MultiIdx.insertPred hr j K hj) y)
          else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ K.1
      · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
        ring
      · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]
        ring
    dsimp only [naBasisForm] at hdiv
    rw [hsplit]
    calc ((-1 : ℂ) ^ (p + 1) *
            ((∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j *
                (if j = S.normalIdx then
                  (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
                else 0) else 0) +
              (∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j * ∑ i : Fin (2 * n - 1),
                conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                  partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y else 0) +
              (∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j *
                (conj (naDivLBar sys j y) * tildeVec sys u (I, MultiIdx.insertPred hr j K hj) y) else 0))) +
          (∑ b : FormIdx n p (s + 1),
            conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
              if I' = I ∧ J' = K then 1 else 0))) b.1 b.2 (sys.Ψinv y)) * tildeVec sys u b y)
        = (-1 : ℂ) ^ (p + 1) * (∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j *
              (if j = S.normalIdx then
                (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y
              else 0) else 0) +
            (-1 : ℂ) ^ (p + 1) * (∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j * ∑ i : Fin (2 * n - 1),
              conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                partialTangentialH i (tildeVec sys u (I, MultiIdx.insertPred hr j K hj)) y else 0) +
            ((-1 : ℂ) ^ (p + 1) * (∑ j : Fin n, if hj : j ∉ K.1 then wedgeSign K.1 j *
                (conj (naDivLBar sys j y) * tildeVec sys u (I, MultiIdx.insertPred hr j K hj) y) else 0) +
              (∑ b : FormIdx n p (s + 1),
                conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
                  if I' = I ∧ J' = K then 1 else 0))) b.1 b.2 (sys.Ψinv y)) * tildeVec sys u b y)) := by ring
      _ = (sys.aFn y : ℂ) * (normalMatrixS2 n p (s + 1)).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (I, K) +
            (∑ i : Fin (2 * n - 1),
              (naD2 sys p (s + 1) i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) (I, K)) +
            (naD2_0 S sys p (s + 1) y).mulVec (fun b => tildeVec sys u b y) (I, K) := by
          rw [hnorm, htang, hdiv]

private lemma na_step5_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p r)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (a : FormIdx n p r) (hnot : S.normalIdx ∉ a.2.1) :
    partialNormalH (tildeVec sys u a) y =
      (∑ i : Fin (2 * n - 1),
        (naA S sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
      (naA0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a +
      (naB1 S sys p r y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
      (naB2 S sys p r y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a := by
  have hmem := na_tildeVec_mem sys hO_sub hy
  have ha_pos : 0 < sys.aFn y := sys.aFn_pos hmem.1
  have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  let L := MultiIdx.insert S.normalIdx a.2 hnot
  have hd1 := na_step2_core S sys hbideg O hO hO_sub u hu y hy (a.1, L)
  have hS1 : (normalMatrixS1 n p r).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (a.1, L) =
      (-1 : ℂ) ^ (p + r) * partialNormalH (tildeVec sys u a) y := by
    rw [mulVec_normalMatrixS1 S.hn]
    have hL : lastCoordIdx S.hn ∈ L.1 := MultiIdx.mem_insert_self S.normalIdx a.2 hnot
    simp only [hL, ↓reduceDIte]
    have heq : (a.1, MultiIdx.erase L (lastCoordIdx S.hn) hL) = a :=
      Prod.ext rfl (MultiIdx.erase_insert S.normalIdx a.2 hnot)
    rw [heq]
  rw [hS1] at hd1
  have hA : ∀ i : Fin (2 * n - 1),
      (naA S sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a =
        -(naScale sys p r y) *
          (naD1 sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) (a.1, L) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, naA, hnot, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hA0 : (naA0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a =
      -(naScale sys p r y) * (naD1_0 S sys p r y).mulVec (fun b => tildeVec sys u b y) (a.1, L) := by
    simp only [Matrix.mulVec, dotProduct, naA0, hnot, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hB1 : (naB1 S sys p r y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a =
      naScale sys p r y * tildeVec sys (S.dbar u) (a.1, L) y := by
    simp only [Matrix.mulVec, dotProduct, naB1, hnot]
    rw [Fintype.sum_eq_single (a.1, L) (fun c hc => by simp [L, hc])]
    simp [L]
  have hB2 : (naB2 S sys p r y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a = 0 := by
    simp only [Matrix.mulVec, dotProduct, naB2, hnot, ↓reduceDIte]
    simp
  rw [hA0, hB1, hB2]
  simp_rw [hA]
  rw [← Finset.mul_sum, hd1]
  have hsign : (-1 : ℂ) ^ (p + r) * (-1 : ℂ) ^ (p + r) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsc : naScale sys p r y * ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) *
      partialNormalH (tildeVec sys u a) y)) = partialNormalH (tildeVec sys u a) y := by
    dsimp [naScale]
    calc (-1 : ℂ) ^ (p + r) * (sys.aFn y : ℂ)⁻¹ *
          ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) * partialNormalH (tildeVec sys u a) y))
        = ((-1 : ℂ) ^ (p + r) * (-1 : ℂ) ^ (p + r)) * ((sys.aFn y : ℂ)⁻¹ * (sys.aFn y : ℂ)) *
            partialNormalH (tildeVec sys u a) y := by ring
      _ = partialNormalH (tildeVec sys u a) y := by
          rw [hsign, inv_mul_cancel₀ ha_ne, one_mul, one_mul]
  calc partialNormalH (tildeVec sys u a) y
      = naScale sys p r y * ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) *
          partialNormalH (tildeVec sys u a) y)) := hsc.symm
    _ = _ := by ring

private lemma na_step6_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p r)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (a : FormIdx n p r) (hmem : S.normalIdx ∈ a.2.1) :
    partialNormalH (tildeVec sys u a) y =
      (∑ i : Fin (2 * n - 1),
        (naA S sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
      (naA0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a +
      (naB1 S sys p r y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
      (naB2 S sys p r y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a := by
  have hy_mem := na_tildeVec_mem sys hO_sub hy
  have ha_pos : 0 < sys.aFn y := sys.aFn_pos hy_mem.1
  have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hr : 1 ≤ r := a.2.2 ▸ Finset.card_pos.mpr ⟨S.normalIdx, hmem⟩
  let K := MultiIdx.erasePred a.2 S.normalIdx hmem
  have hd2 := na_step4_core S sys hbideg O hO hO_sub u hu y hy (a.1, K)
  have hS2 : (normalMatrixS2 n p r).mulVec (fun b => partialNormalH (tildeVec sys u b) y) (a.1, K) =
      (-1 : ℂ) ^ (p + r) * partialNormalH (tildeVec sys u a) y := by
    rw [mulVec_normalMatrixS2 S.hn hr]
    have hnot : lastCoordIdx S.hn ∉ K.1 := MultiIdx.notMem_erasePred a.2 S.normalIdx hmem
    simp only [hnot, ↓reduceDIte]
    have hins : (⟨Insert.insert (lastCoordIdx S.hn) K.1, by
        rw [Finset.card_insert_of_notMem hnot, K.2, Nat.sub_add_cancel hr]⟩ : MultiIdx n r) = a.2 :=
      MultiIdx.insertPred_erasePred a.2 S.normalIdx hmem
    have heq : (a.1, (⟨Insert.insert (lastCoordIdx S.hn) K.1, by
        rw [Finset.card_insert_of_notMem hnot, K.2, Nat.sub_add_cancel hr]⟩ : MultiIdx n r)) = a :=
      Prod.ext rfl hins
    rw [heq]
  rw [hS2] at hd2
  have hA : ∀ i : Fin (2 * n - 1),
      (naA S sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a =
        -(naScale sys p r y) *
          (naD2 sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) (a.1, K) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, naA, hmem, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hA0 : (naA0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a =
      -(naScale sys p r y) * (naD2_0 S sys p r y).mulVec (fun b => tildeVec sys u b y) (a.1, K) := by
    simp only [Matrix.mulVec, dotProduct, naA0, hmem, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hB1 : (naB1 S sys p r y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a = 0 := by
    simp only [Matrix.mulVec, dotProduct, naB1, hmem, not_true_eq_false, ↓reduceDIte]
    simp
  have hB2 : (naB2 S sys p r y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a =
      naScale sys p r y * tildeVec sys (S.vartheta u) (a.1, K) y := by
    simp only [Matrix.mulVec, dotProduct, naB2, hmem]
    rw [Fintype.sum_eq_single (a.1, K) (fun c hc => by simp [K, hc])]
    simp [K]
  rw [hA0, hB1, hB2]
  simp_rw [hA]
  rw [← Finset.mul_sum, hd2]
  have hsign : (-1 : ℂ) ^ (p + r) * (-1 : ℂ) ^ (p + r) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsc : naScale sys p r y * ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) *
      partialNormalH (tildeVec sys u a) y)) = partialNormalH (tildeVec sys u a) y := by
    dsimp [naScale]
    calc (-1 : ℂ) ^ (p + r) * (sys.aFn y : ℂ)⁻¹ *
          ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) * partialNormalH (tildeVec sys u a) y))
        = ((-1 : ℂ) ^ (p + r) * (-1 : ℂ) ^ (p + r)) * ((sys.aFn y : ℂ)⁻¹ * (sys.aFn y : ℂ)) *
            partialNormalH (tildeVec sys u a) y := by ring
      _ = partialNormalH (tildeVec sys u a) y := by
          rw [hsign, inv_mul_cancel₀ ha_ne, one_mul, one_mul]
  calc partialNormalH (tildeVec sys u a) y
      = naScale sys p r y * ((sys.aFn y : ℂ) * ((-1 : ℂ) ^ (p + r) *
          partialNormalH (tildeVec sys u a) y)) := hsc.symm
    _ = _ := by ring

private lemma na_step7_core {n p r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p r)
    (O : Set (Cn n)) (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p r) (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (y : C87.ChartSpace n) (hy : y ∈ sys.Ψ '' (O ∩ closure S.Ω))
    (a : FormIdx n p r) :
    partialNormalH (tildeVec sys u a) y =
      (∑ i : Fin (2 * n - 1),
        (naA S sys p r i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
      (naA0 S sys p r y).mulVec (fun b => tildeVec sys u b y) a +
      (naB1 S sys p r y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
      (naB2 S sys p r y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a := by
  by_cases hmem : S.normalIdx ∈ a.2.1
  · exact na_step6_core S sys hbideg O hO hO_sub u hu y hy a hmem
  · exact na_step5_core S sys hbideg O hO hO_sub u hu y hy a hmem

end NormalAlgebraCore

/-- [c83:aux:W9-normal-algebra] Normal-derivative decomposition of `∂̄ u` and `ϑ_g u` in chart component vectors `ũ` with constant normal matrices `S_1, S_2` and smooth matrices `D^{(1)}, D^{(2)}, A, B_1, B_2` on `Ψ(U_c)` expressing `∂_t ũ` in terms of tangential derivatives, `ũ`, `∂̄ u`, and `ϑ_g u`. -/
theorem normalAlgebra {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    ∃ ops : NormalAlgebraMatrixData n p q,
      ops.SmoothOn (sys.Ψ '' sys.Uc) ∧
      (∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            (∀ a : FormIdx n p (q + 1),
              tildeVec sys (S.dbar u) a y = chartD1 sys ops (tildeVec sys u) a y) ∧
            (∀ a : FormIdx n p (q - 1),
              tildeVec sys (S.vartheta u) a y = chartD2 sys ops (tildeVec sys u) a y) ∧
            (∀ a : FormIdx n p q,
              partialNormalH (tildeVec sys u a) y =
                (∑ i : Fin (2 * n - 1),
                  (ops.A i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
                (ops.A0 y).mulVec (fun b => tildeVec sys u b y) a +
                (ops.B1 y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
                (ops.B2 y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a)) ∧
      (1 ≤ q → IsNormalAlgebraOps S sys p q ops) := by
  let ops : NormalAlgebraMatrixData n p q := naOps S sys p q
  have step1 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            (∀ (L : MultiIdx n (q + 1)), S.normalIdx ∈ L.1 →
              koszulSign p * wedgeSign L.1 S.normalIdx = (-1 : ℂ) ^ (p + q)) ∧
            (∀ (I : MultiIdx n p) (J : MultiIdx n q) (j : Fin n),
              (∑ k : Fin n, conj (sys.L j (sys.Ψinv y) k) *
                dzbarLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
                (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
                  else 0) +
                ∑ i : Fin (2 * n - 1),
                  sys.bCoeff j ⟨i.val, by omega⟩ y *
                    partialTangentialH i (tildeVec sys u (I, J)) y) :=
    fun O hO hO_sub u hu y hy => na_step1_core S sys O hO hO_sub u hu y hy
  have step2 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            ∀ a : FormIdx n p (q + 1),
              tildeVec sys (S.dbar u) a y = chartD1 sys ops (tildeVec sys u) a y :=
    fun O hO hO_sub u hu y hy a => na_step2_core S sys hbideg O hO hO_sub u hu y hy a
  have step3 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            (1 ≤ q → ∀ (K : MultiIdx n (q - 1)), S.normalIdx ∉ K.1 →
              (-1 : ℂ) ^ (p + 1) * wedgeSign K.1 S.normalIdx = (-1 : ℂ) ^ (p + q)) ∧
            (∀ (I : MultiIdx n p) (J : MultiIdx n q) (j : Fin n),
              (∑ k : Fin n, sys.L j (sys.Ψinv y) k *
                dzLim S.Ω k (sys.coeffIJ u I J) (sys.Ψinv y)) =
                (if j = S.normalIdx then (sys.aFn y : ℂ) * partialNormalH (tildeVec sys u (I, J)) y
                  else 0) +
                ∑ i : Fin (2 * n - 1),
                  conj (sys.bCoeff j ⟨i.val, by omega⟩ y) *
                    partialTangentialH i (tildeVec sys u (I, J)) y) :=
    fun O hO hO_sub u hu y hy => na_step3_core S sys O hO hO_sub u hu y hy
  have step4 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            ∀ a : FormIdx n p (q - 1),
              tildeVec sys (S.vartheta u) a y = chartD2 sys ops (tildeVec sys u) a y :=
    fun O hO hO_sub u hu y hy a => na_step4_core S sys hbideg O hO hO_sub u hu y hy a
  have step5 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            ∀ a : FormIdx n p q, S.normalIdx ∉ a.2.1 →
              partialNormalH (tildeVec sys u a) y =
                (∑ i : Fin (2 * n - 1),
                  (ops.A i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
                (ops.A0 y).mulVec (fun b => tildeVec sys u b y) a +
                (ops.B1 y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
                (ops.B2 y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a :=
    fun O hO hO_sub u hu y hy a hnot => na_step5_core S sys hbideg O hO hO_sub u hu y hy a hnot
  have step6 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            ∀ a : FormIdx n p q, S.normalIdx ∈ a.2.1 →
              partialNormalH (tildeVec sys u a) y =
                (∑ i : Fin (2 * n - 1),
                  (ops.A i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
                (ops.A0 y).mulVec (fun b => tildeVec sys u b y) a +
                (ops.B1 y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
                (ops.B2 y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a :=
    fun O hO hO_sub u hu y hy a hmem => na_step6_core S sys hbideg O hO hO_sub u hu y hy a hmem
  have step7 :
      ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
          ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω),
            ∀ a : FormIdx n p q,
              partialNormalH (tildeVec sys u a) y =
                (∑ i : Fin (2 * n - 1),
                  (ops.A i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
                (ops.A0 y).mulVec (fun b => tildeVec sys u b y) a +
                (ops.B1 y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
                (ops.B2 y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a :=
    fun O hO hO_sub u hu y hy a => na_step7_core S sys hbideg O hO hO_sub u hu y hy a
  have hSmooth : ops.SmoothOn (sys.Ψ '' sys.Uc) :=
    na_smoothOn_ops S sys p q
  have hIsOps : 1 ≤ q → IsNormalAlgebraOps S sys p q ops := by
    intro hq
    refine
      { smooth_ops := hSmooth
        dbar_eq_chartD1 := fun O hO hO_sub u hu y hy a => step2 O hO hO_sub u hu y hy a
        vartheta_eq_chartD2 := fun O hO hO_sub u hu y hy a => step4 O hO hO_sub u hu y hy a
        normal_deriv_pq := fun O hO hO_sub u hu y hy a => step7 O hO hO_sub u hu y hy a
        normal_deriv_pred_harmonic := ?_ }
    cases q with
    | zero => exact absurd hq (by omega)
    | succ r =>
      intro O hO hO_sub v hv hdbar hvth y hy a
      have hpred := na_step7_core S sys hbideg.pred O hO hO_sub v hv y hy a
      have hmem := na_tildeVec_mem sys hO_sub hy
      have hd0 : (fun b => tildeVec sys (S.dbar v) b y) = 0 := by
        funext b
        rw [na_tildeVec_eq_coeffIJ sys hO_sub (S.dbar v) hy b]
        have hzv : S.dbar v (sys.Ψinv y) = 0 := by
          change S.dbarPred (q := r + 1) v (sys.Ψinv y) = 0
          exact hdbar (sys.Ψinv y) hmem.2.2
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
          hzv, C87.frameCoeff_zero]
      have hv0 : (fun b => tildeVec sys (S.vartheta v) b y) = 0 := by
        funext b
        rw [na_tildeVec_eq_coeffIJ sys hO_sub (S.vartheta v) hy b]
        have hzv : S.vartheta v (sys.Ψinv y) = 0 := hvth (sys.Ψinv y) hmem.2.2
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
          hzv, C87.frameCoeff_zero]
      dsimp only [ops, naOps]
      rw [hd0, hv0, Matrix.mulVec_zero, Matrix.mulVec_zero] at hpred
      simpa using hpred
  refine ⟨ops, hSmooth, fun O hO hO_sub u hu y hy => ?_, hIsOps⟩
  exact ⟨step2 O hO hO_sub u hu y hy, step4 O hO hO_sub u hu y hy, step7 O hO hO_sub u hu y hy⟩

end Catlin.C83.W9
