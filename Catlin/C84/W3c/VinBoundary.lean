import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W3c.Bprime
import Catlin.C84.W4a.LevelPredicate
import Catlin.DF78.W3b.NullSpace
import Catlin.DF78.W3b.MemNullSpaceIff
import Catlin.DF78.W3b.Prop4
import Catlin.Standard.BracketRestriction
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Catlin.DF78
open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private noncomputable def restrictPolyVar {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    Poly (Fin J.card) :=
  if hj : j ∈ J then Poly.z ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0

private noncomputable def restrictPolyVarBar {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    Poly (Fin J.card) :=
  if hj : j ∈ J then Poly.zbar ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0

private noncomputable def restrictPoly {n : ℕ} (J : Finset (Fin n)) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin J.card) :=
  MvPolynomial.aeval (Sum.elim (restrictPolyVar J) (restrictPolyVarBar J))

private theorem orderEmbOfFin_orderIso_symm {n : ℕ} (J : Finset (Fin n)) {k : Fin n}
    (hk : k ∈ J) :
    J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨k, hk⟩) = k := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)

private theorem toFn_restrictPoly {n : ℕ} (J : Finset (Fin n)) (Q : Poly (Fin n))
    (u : Cn J.card) :
    Poly.toFn (restrictPoly J Q) u = Poly.toFn Q (embedSubspace J u) := by
  change Poly.zeval (restrictPoly J Q) (fun r => u r) =
    Poly.zeval Q (fun k => embedSubspace J u k)
  induction Q using MvPolynomial.induction_on with
  | C c =>
      simp [restrictPoly, Poly.zeval]
  | add p q hp hq =>
      simp only [map_add, Poly.zeval_add, hp, hq]
  | mul_X p s hp =>
      simp only [map_mul, Poly.zeval_mul, hp]
      congr 1
      rcases s with k | k
      · simp only [restrictPoly, MvPolynomial.aeval_X, Sum.elim_inl]
        by_cases hk : k ∈ J
        · simp only [restrictPolyVar, hk, ↓reduceDIte, Poly.z, Poly.zeval, MvPolynomial.eval_X,
            Sum.elim_inl]
          conv_rhs => rw [← orderEmbOfFin_orderIso_symm J hk, embedSubspace_apply_orderEmb]
        · simp [restrictPolyVar, hk, embedSubspace_apply_of_notMem J u hk, Poly.zeval]
      · simp only [restrictPoly, MvPolynomial.aeval_X, Sum.elim_inr]
        by_cases hk : k ∈ J
        · simp only [restrictPolyVarBar, hk, ↓reduceDIte, Poly.zbar, Poly.zeval, MvPolynomial.eval_X,
            Sum.elim_inr]
          conv_rhs => rw [← orderEmbOfFin_orderIso_symm J hk, embedSubspace_apply_orderEmb]
        · simp [restrictPolyVarBar, hk, embedSubspace_apply_of_notMem J u hk, Poly.zeval]

private theorem orderIsoOfFin_fin_val {N : ℕ} (hcard : Fintype.card (Fin N) = N) (i : Fin N) :
    ((Finset.univ : Finset (Fin N)).orderIsoOfFin hcard i).1 = i := by
  let e : Fin N ≃o ↥(Finset.univ : Finset (Fin N)) :=
    { toFun := fun k => ⟨k, Finset.mem_univ k⟩
      invFun := fun k => k.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heq : (Finset.univ : Finset (Fin N)).orderIsoOfFin hcard = e := Subsingleton.elim _ _
  simp [heq, e]

private theorem fderiv_mvPoly_eval {k : ℕ} (P : MvPolynomial (Fin k) ℝ) (x v : Fin k → ℝ) :
    fderiv ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y P) x v =
      ∑ r : Fin k, v r * MvPolynomial.eval x (MvPolynomial.pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hc : (fun y : Fin k → ℝ => MvPolynomial.eval y (MvPolynomial.C a)) = fun _ => a :=
        funext fun y => by simp
      rw [hc]
      simp
  | add p q hp hq =>
      have ha : (fun y : Fin k → ℝ => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q :=
        funext fun y => by simp
      have hdp : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPolyEval p).contDiffAt.differentiableAt (by simp)
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPolyEval q).contDiffAt.differentiableAt (by simp)
      rw [ha, fderiv_fun_add hdp hdq]
      simp only [add_apply, hp, hq, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X q j hq =>
      have hm : (fun y : Fin k → ℝ => MvPolynomial.eval y (q * MvPolynomial.X j)) =
          fun y => MvPolynomial.eval y q * y j :=
        funext fun y => by simp
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPolyEval q).contDiffAt.differentiableAt (by simp)
      have hdj : DifferentiableAt ℝ (fun y : Fin k → ℝ => y j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).differentiableAt
      have hfj : fderiv ℝ (fun y : Fin k → ℝ => y j) x =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).fderiv
      rw [hm, fderiv_fun_mul hdq hdj]
      simp only [add_apply, smul_apply, hq, hfj,
        ContinuousLinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      have hsum' :
          (∑ x_1 : Fin k, v x_1 * (MvPolynomial.eval x q * MvPolynomial.eval x (if j = x_1 then 1 else 0))) =
            v j * MvPolynomial.eval x q := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [mul_comm]
        · intro r _ hrj
          simp [Ne.symm hrj]
      rw [hsum']
      have hmul :
          (∑ r : Fin k, v r * (MvPolynomial.eval x (MvPolynomial.pderiv r q) * x j)) =
            (∑ r : Fin k, v r * MvPolynomial.eval x (MvPolynomial.pderiv r q)) * x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hmul]
      ring

private theorem fderiv_realPolyEval {n : ℕ} (P : MvPolynomial (Fin (2 * n)) ℝ) (z v : Cn n) :
    fderiv ℝ (realPolyEval P) z v =
      ∑ r : Fin (2 * n), realCoord r v * realPolyEval (MvPolynomial.pderiv r P) z := by
  have heq : realPolyEval P = (fun y : Fin (2 * n) → ℝ => MvPolynomial.eval y P) ∘
      ⇑(realCoordsCLM (n := n)) :=
    funext fun u => by simp [realPolyEval]
  have hd : DifferentiableAt ℝ (fun y : Fin (2 * n) → ℝ => MvPolynomial.eval y P)
      (realCoordsCLM z) :=
    (contDiff_mvPolyEval P).contDiffAt.differentiableAt (by simp)
  have hcomp := (hd.hasFDerivAt.comp z (realCoordsCLM (n := n)).hasFDerivAt).fderiv
  rw [heq, hcomp]
  simp only [ContinuousLinearMap.comp_apply, realCoordsCLM_apply]
  exact fderiv_mvPoly_eval P (realCoords z) (realCoords v)

private theorem bracket_realPoly {n : ℕ}
    {X Y : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ} {CX CY : CVField n}
    (hXbar : CX.bar = CX.hol) (hYbar : CY.bar = CY.hol)
    (hXeq : ∀ z q, realCoord q (CX.hol z) = realPolyEval (X q) z)
    (hYeq : ∀ z q, realCoord q (CY.hol z) = realPolyEval (Y q) z) :
    (CX.bracket CY).bar = (CX.bracket CY).hol ∧
      ∀ z q, realCoord q ((CX.bracket CY).hol z) =
        realPolyEval
          (∑ r : Fin (2 * n),
            (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q)))
          z := by
  have hconjX : CX.conjugate = CX := by
    cases CX with
    | mk hol bar =>
        dsimp at hXbar
        subst hXbar
        rfl
  have hconjY : CY.conjugate = CY := by
    cases CY with
    | mk hol bar =>
        dsimp at hYbar
        subst hYbar
        rfl
  have hcb := conjugate_bracket CX CY
  rw [hconjX, hconjY] at hcb
  refine ⟨congrArg CVField.hol hcb, fun z q => ?_⟩
  have hXhol : CX.hol = fun w => ofRealCoords (fun r => realPolyEval (X r) w) := by
    funext w
    apply realCoord_ext
    intro r
    simp [hXeq w r]
  have hYhol : CY.hol = fun w => ofRealCoords (fun r => realPolyEval (Y r) w) := by
    funext w
    apply realCoord_ext
    intro r
    simp [hYeq w r]
  have hXsm : ContDiff ℝ ∞ CX.hol := by
    rw [hXhol]
    exact contDiff_ofRealCoords.comp (contDiff_pi.mpr fun r => contDiff_realPolyEval (X r))
  have hYsm : ContDiff ℝ ∞ CY.hol := by
    rw [hYhol]
    exact contDiff_ofRealCoords.comp (contDiff_pi.mpr fun r => contDiff_realPolyEval (Y r))
  let k : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
  have hXcoeff_diff : DifferentiableAt ℝ (CX.coeff k) z :=
    (((VField.contDiffOn_iff_coeff CX.hol Set.univ).mp hXsm.contDiffOn) k).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ z)) |>.differentiableAt (by simp)
  have hYcoeff_diff : DifferentiableAt ℝ (CY.coeff k) z :=
    (((VField.contDiffOn_iff_coeff CY.hol Set.univ).mp hYsm.contDiffOn) k).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ z)) |>.differentiableAt (by simp)
  have hre_apply : ∀ (A B : CVField n) (Bpoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
      A.bar = A.hol → (∀ w r, realCoord r (B.hol w) = realPolyEval (Bpoly r) w) →
      DifferentiableAt ℝ (B.coeff k) z →
      (A.apply (B.coeff k) z).re =
        fderiv ℝ (realPolyEval (Bpoly ⟨2 * k.val, by have := k.isLt; omega⟩)) z (A.hol z) := by
    intro A B Bpoly hAbar hBeq hBdiff
    rw [apply_eq_fderiv_of_bar_eq_hol hAbar]
    have hcomp := (Complex.reCLM.hasFDerivAt.comp z hBdiff.hasFDerivAt).fderiv
    have hfun : (Complex.reCLM ∘ B.coeff k) =
        realPolyEval (Bpoly ⟨2 * k.val, by have := k.isLt; omega⟩) := by
      funext w
      simpa [Function.comp_apply, CVField.coeff, VField.coeff, realCoord_even] using
        hBeq w ⟨2 * k.val, by have := k.isLt; omega⟩
    rw [← hfun]
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (A.hol z)) hcomp.symm
  have him_apply : ∀ (A B : CVField n) (Bpoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
      A.bar = A.hol → (∀ w r, realCoord r (B.hol w) = realPolyEval (Bpoly r) w) →
      DifferentiableAt ℝ (B.coeff k) z →
      (A.apply (B.coeff k) z).im =
        fderiv ℝ (realPolyEval (Bpoly ⟨2 * k.val + 1, by have := k.isLt; omega⟩)) z (A.hol z) := by
    intro A B Bpoly hAbar hBeq hBdiff
    rw [apply_eq_fderiv_of_bar_eq_hol hAbar]
    have hcomp := (Complex.imCLM.hasFDerivAt.comp z hBdiff.hasFDerivAt).fderiv
    have hfun : (Complex.imCLM ∘ B.coeff k) =
        realPolyEval (Bpoly ⟨2 * k.val + 1, by have := k.isLt; omega⟩) := by
      funext w
      simpa [Function.comp_apply, CVField.coeff, VField.coeff, realCoord_odd] using
        hBeq w ⟨2 * k.val + 1, by have := k.isLt; omega⟩
    rw [← hfun]
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (A.hol z)) hcomp.symm
  have hqlt := q.isLt
  by_cases hpar : q.val % 2 = 0
  · have hq : q = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hq, realCoord_even]
    change ((CX.bracket CY).coeff k z).re = _
    rw [CVField.bracket_coeff, Complex.sub_re,
      hre_apply CX CY Y hXbar hYeq hYcoeff_diff,
      hre_apply CY CX X hYbar hXeq hXcoeff_diff,
      fderiv_realPolyEval, fderiv_realPolyEval]
    simp only [hXeq, hYeq, ← hq, realPolyEval, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]
  · have hq : q = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hq, realCoord_odd]
    change ((CX.bracket CY).coeff k z).im = _
    rw [CVField.bracket_coeff, Complex.sub_im,
      him_apply CX CY Y hXbar hYeq hYcoeff_diff,
      him_apply CY CX X hYbar hXeq hXcoeff_diff,
      fderiv_realPolyEval, fderiv_realPolyEval]
    simp only [hXeq, hYeq, ← hq, realPolyEval, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]

private theorem nonempty_orbitData_of_isCodimOneField {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) : Nonempty (OrbitData μ L_n) := by
  classical
  have hn : 0 < n := h.hn
  have hN : 2 ≤ 2 * n := by omega
  have hcard : Fintype.card (Fin (2 * n)) = 2 * n := Fintype.card_fin (2 * n)
  let qPenult : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
  let qLast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hqp : ((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1 =
      qPenult :=
    orderIsoOfFin_fin_val hcard ⟨2 * n - 2, by omega⟩
  have hql : ((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1 =
      qLast :=
    orderIsoOfFin_fin_val hcard ⟨2 * n - 1, by omega⟩
  let Λ' : Fin (2 * n) → ℝ := fun q => 1 / doubledRecip μ q
  have hΛ'_pos : ∀ q : Fin (2 * n), 0 < Λ' q :=
    fun q => one_div_pos.mpr (doubledRecip_pos h.μ_pos q)
  have hΛ'_mono : Monotone Λ' := fun q₁ q₂ hle =>
    one_div_le_one_div_of_le (doubledRecip_pos h.μ_pos q₂) (antitone_doubledRecip h.μ_anti hle)
  have hΛ'_top :
      Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1) =
        Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1) := by
    rw [hqp, hql]
    simp only [Λ']
    rw [doubledRecip_penult_eq_last hn μ]
  have hrecip' : (fun r : Fin (2 * n) => 1 / Λ' r) = doubledRecip μ :=
    funext fun r => one_div_one_div (doubledRecip μ r)
  have hx1 := h.exists_realPoly_fieldX1
  have hx2 := h.exists_realPoly_fieldX2
  have hne_pl : qPenult ≠ qLast := by
    intro heq
    have := congrArg Fin.val heq
    simp [qPenult, qLast] at this
    omega
  let X₁ : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ := fun q =>
    if h1 : q = qPenult then 1
    else if h2 : q = qLast then 0
    else Classical.choose (hx1.2 q (by
      have hqlt := q.isLt
      have hne1 : q.val ≠ 2 * n - 2 := fun hv => h1 (Fin.ext hv)
      have hne2 : q.val ≠ 2 * n - 1 := fun hv => h2 (Fin.ext hv)
      omega))
  let X₂ : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ := fun q =>
    if h1 : q = qPenult then 0
    else if h2 : q = qLast then 1
    else Classical.choose (hx2.2 q (by
      have hqlt := q.isLt
      have hne1 : q.val ≠ 2 * n - 2 := fun hv => h1 (Fin.ext hv)
      have hne2 : q.val ≠ 2 * n - 1 := fun hv => h2 (Fin.ext hv)
      omega))
  have hX₁_penult :
      X₁ (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1) = 1 := by
    rw [hqp]
    simp [X₁]
  have hX₁_last :
      X₁ (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1) = 0 := by
    rw [hql]
    simp [X₁, hne_pl.symm]
  have hX₂_penult :
      X₂ (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1) = 0 := by
    rw [hqp]
    simp [X₂]
  have hX₂_last :
      X₂ (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1) = 1 := by
    rw [hql]
    simp [X₂, hne_pl.symm]
  have hX₁_wt : ∀ q : Fin (2 * n),
      q < ((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1 →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₁ q)
        (1 / Λ' q -
          1 / Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1)) := by
    intro q hq
    rw [hqp] at hq
    rw [hql]
    dsimp only [Λ']
    simp only [one_div_one_div]
    have hq1 : q ≠ qPenult := ne_of_lt hq
    have hq2 : q ≠ qLast := fun heq => by
      have : q.val < 2 * n - 2 := hq
      have := congrArg Fin.val heq
      simp [qLast] at this
      omega
    simp only [X₁, hq1, hq2, ↓reduceDIte]
    exact (Classical.choose_spec (hx1.2 q hq)).1
  have hX₂_wt : ∀ q : Fin (2 * n),
      q < ((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1 →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₂ q)
        (1 / Λ' q -
          1 / Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1)) := by
    intro q hq
    rw [hqp] at hq
    rw [hql]
    dsimp only [Λ']
    simp only [one_div_one_div]
    have hq1 : q ≠ qPenult := ne_of_lt hq
    have hq2 : q ≠ qLast := fun heq => by
      have : q.val < 2 * n - 2 := hq
      have := congrArg Fin.val heq
      simp [qLast] at this
      omega
    simp only [X₂, hq1, hq2, ↓reduceDIte]
    exact (Classical.choose_spec (hx2.2 q hq)).1
  have hX₁_eval : ∀ z q, realCoord q ((fieldX1 L_n).hol z) = realPolyEval (X₁ q) z := by
    intro z q
    by_cases h1 : q = qPenult
    · subst h1
      simp only [X₁, ↓reduceDIte, realPolyEval, map_one]
      exact (hx1.1 z).1
    · by_cases h2 : q = qLast
      · subst h2
        simp only [X₁, hne_pl.symm, ↓reduceDIte, realPolyEval, map_zero]
        exact (hx1.1 z).2
      · have hqlt : q.val < 2 * n - 2 := by
          have := q.isLt
          have hne1 : q.val ≠ 2 * n - 2 := fun hv => h1 (Fin.ext hv)
          have hne2 : q.val ≠ 2 * n - 1 := fun hv => h2 (Fin.ext hv)
          omega
        simp only [X₁, h1, h2, ↓reduceDIte]
        exact (Classical.choose_spec (hx1.2 q hqlt)).2 z
  have hX₂_eval : ∀ z q, realCoord q ((fieldX2 L_n).hol z) = realPolyEval (X₂ q) z := by
    intro z q
    by_cases h1 : q = qPenult
    · subst h1
      simp only [X₂, ↓reduceDIte, realPolyEval, map_zero]
      exact (hx2.1 z).1
    · by_cases h2 : q = qLast
      · subst h2
        simp only [X₂, hne_pl.symm, ↓reduceDIte, realPolyEval, map_one]
        exact (hx2.1 z).2
      · have hqlt : q.val < 2 * n - 2 := by
          have := q.isLt
          have hne1 : q.val ≠ 2 * n - 2 := fun hv => h1 (Fin.ext hv)
          have hne2 : q.val ≠ 2 * n - 1 := fun hv => h2 (Fin.ext hv)
          omega
        simp only [X₂, h1, h2, ↓reduceDIte]
        exact (Classical.choose_spec (hx2.2 q hqlt)).2 z
  obtain ⟨_, I, hPoly, Z_poly, _, hpen_iso, hlast_iso, hid, hvars_homog, hrest⟩ :=
    lem71 hN hcard hΛ'_pos hΛ'_mono hΛ'_top X₁ X₂ hX₁_penult hX₁_last hX₂_penult hX₂_last hX₁_wt hX₂_wt
  have hpen : qPenult ∈ I := by simpa [hqp] using hpen_iso
  have hlast : qLast ∈ I := by simpa [hql] using hlast_iso
  have hvars : ∀ q, (hPoly q).vars ⊆ I := fun q => (hvars_homog q).1
  have hhomog : ∀ q, MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (hPoly q)
      (doubledRecip μ q) := fun q => by
    have := (hvars_homog q).2
    rwa [hrecip'] at this
  dsimp only at hrest
  rcases hrest with ⟨_, _, _, hZ_comb71, _, hZ_kron71, _, hspan71⟩
  let eReal : Cn n ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    { toLinearEquiv :=
        { toFun := fun z => (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm (realCoords z)
          invFun := fun x => ofRealCoords ((WithLp.equiv 2 (Fin (2 * n) → ℝ)) x)
          left_inv := fun z => ofRealCoords_realCoords z
          right_inv := fun x => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            simp
          map_add' := fun z w => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            funext q
            simp [realCoord_add]
          map_smul' := fun c z => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            funext q
            simp [realCoord_smul] }
      continuous_toFun :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n) => ℝ)).comp contDiff_realCoords.continuous
      continuous_invFun :=
        contDiff_ofRealCoords.continuous.comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (2 * n) => ℝ)) }
  let DomI : Type := Subtype (fun q : Fin (2 * n) => q ∈ I)
  let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
  let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
  let embedI : EuclideanSpace ℝ DomI → (Fin (2 * n) → ℝ) :=
    fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
  let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun xI => (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm
      (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
  let M71 : Set (EuclideanSpace ℝ (Fin (2 * n))) := Set.range hMap
  have hM_eq : M71 = eReal '' Set.range (polyRealMap hPoly) := by
    ext y
    constructor
    · rintro ⟨xI, rfl⟩
      refine ⟨polyRealMap hPoly (embedI xI), ⟨embedI xI, rfl⟩, ?_⟩
      apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
      funext q
      simp [eReal, hMap]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      let xI : EuclideanSpace ℝ DomI := toVecI (fun i => x i.1)
      refine ⟨xI, ?_⟩
      apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
      funext q
      have hem : embedI xI = maskCoords I x := by
        funext r
        by_cases hr : r ∈ I <;> simp [embedI, coordsI, xI, toVecI, maskCoords, hr]
      simp [eReal, hMap, hem, eval_maskCoords_eq (hvars q)]
  let polyBracket :
      (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ) →
      (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ) →
      (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ) :=
    fun X Y q =>
      ∑ r : Fin (2 * n), (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q))
  have hpoly_to_cv :
      ∀ (Xs : _root_.List (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ))
        (Y : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
        (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
        ∃ B : CVField n,
          B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n} ∧
          B.bar = B.hol ∧
          ∀ z q, realCoord q (B.hol z) =
            realPolyEval (Xs.foldr polyBracket Y q) z := by
    intro Xs Y hXs hY
    induction Xs with
    | nil =>
        rcases hY with rfl | rfl
        · exact ⟨fieldX1 L_n, mem_rightBrackets_of_mem (by simp), rfl, hX₁_eval⟩
        · exact ⟨fieldX2 L_n, mem_rightBrackets_of_mem (by simp), rfl, hX₂_eval⟩
    | cons X Xs ih =>
        have hX : X = X₁ ∨ X = X₂ := hXs X _root_.List.mem_cons_self
        have hXs' : ∀ Z ∈ Xs, Z = X₁ ∨ Z = X₂ :=
          fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
        obtain ⟨B', hB'_mem, hB'_bar, hB'_eq⟩ := ih hXs'
        rcases hX with rfl | rfl
        · have hmem : (fieldX1 L_n).bracket B' ∈
              rightBrackets {fieldX1 L_n, fieldX2 L_n} :=
            bracket_mem_rightBrackets (by simp) hB'_mem
          obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hB'_bar hX₁_eval hB'_eq
          exact ⟨(fieldX1 L_n).bracket B', hmem, hbar, heq⟩
        · have hmem : (fieldX2 L_n).bracket B' ∈
              rightBrackets {fieldX1 L_n, fieldX2 L_n} :=
            bracket_mem_rightBrackets (by simp) hB'_mem
          obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hB'_bar hX₂_eval hB'_eq
          exact ⟨(fieldX2 L_n).bracket B', hmem, hbar, heq⟩
  have hcv_to_poly :
      ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n},
        ∃ (Xs : _root_.List (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ))
          (Y : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
          (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ (Y = X₁ ∨ Y = X₂) ∧
          B.bar = B.hol ∧
          ∀ z q, realCoord q (B.hol z) =
            realPolyEval (Xs.foldr polyBracket Y q) z := by
    refine rightBrackets_ind (fun Y hY => ?_) (fun X hX B hB ih => ?_)
    · rcases hY with rfl | rfl
      · exact ⟨[], X₁, by simp, Or.inl rfl, rfl, hX₁_eval⟩
      · exact ⟨[], X₂, by simp, Or.inr rfl, rfl, hX₂_eval⟩
    · rcases ih with ⟨Xs, Y, hXs, hY, hBbar, hBeq⟩
      rcases hX with rfl | rfl
      · obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hBbar hX₁_eval hBeq
        exact ⟨X₁ :: Xs, Y, fun Z hZ => by
          rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
          · exact Or.inl rfl
          · exact hXs Z hZ', hY, hbar, heq⟩
      · obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hBbar hX₂_eval hBeq
        exact ⟨X₂ :: Xs, Y, fun Z hZ => by
          rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
          · exact Or.inr rfl
          · exact hXs Z hZ', hY, hbar, heq⟩
  have hbtan : ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n},
      ∀ z ∈ Set.range (polyRealMap hPoly),
        B.hol z ∈ realTangent (Set.range (polyRealMap hPoly)) z := by
    intro B hB z hz
    obtain ⟨Xs, Y, hXs, hY, _, hBeq⟩ := hcv_to_poly B hB
    let B_poly := Xs.foldr polyBracket Y
    have hz71 : eReal z ∈ M71 := by
      rw [hM_eq]
      exact ⟨z, hz, rfl⟩
    have hBeval :
        eReal (B.hol z) =
          (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm
            (fun q => MvPolynomial.eval ((WithLp.equiv 2 (Fin (2 * n) → ℝ)) (eReal z)) (B_poly q)) := by
      apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
      funext q
      simpa [eReal, realPolyEval] using hBeq z q
    have hB_span :
        eReal (B.hol z) ∈
          Submodule.span ℝ {v : EuclideanSpace ℝ (Fin (2 * n)) |
            ∃ B' ∈ {B' | ∃ (Xs' : _root_.List (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ))
              (Y' : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
              (∀ X ∈ Xs', X = X₁ ∨ X = X₂) ∧ (Y' = X₁ ∨ Y' = X₂) ∧ B' = Xs'.foldr polyBracket Y'},
              v = (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm
                (fun q => MvPolynomial.eval ((WithLp.equiv 2 (Fin (2 * n) → ℝ)) (eReal z)) (B' q))} :=
      Submodule.subset_span ⟨B_poly, ⟨Xs, Y, hXs, hY, rfl⟩, hBeval⟩
    have hB_van : eReal (B.hol z) ∈
        Catlin.Standard.Calculus.vanishingTangentCr ∞ M71 (eReal z) := by
      rw [hspan71 (eReal z) hz71]
      exact hB_span
    intro φ ⟨W, hW, hzW, hφ, hvan⟩
    let W' : Set (EuclideanSpace ℝ (Fin (2 * n))) := eReal.symm ⁻¹' W
    have hW' : IsOpen W' := hW.preimage eReal.symm.continuous
    have hzW' : eReal z ∈ W' := by simpa [W'] using hzW
    have hψ : ContDiffOn ℝ ∞ (φ ∘ eReal.symm) W' :=
      hφ.comp eReal.symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hw => hw
    have hψ_van : ∀ w' ∈ M71 ∩ W', (φ ∘ eReal.symm) w' = 0 := by
      rintro w' ⟨hw'M, hw'W⟩
      rw [hM_eq] at hw'M
      rcases hw'M with ⟨w, hwM, rfl⟩
      have hwW : w ∈ W := by simpa [W'] using hw'W
      simpa using hvan w ⟨hwM, hwW⟩
    have h0 := hB_van (φ ∘ eReal.symm) ⟨W', hW', hzW', hψ, hψ_van⟩
    have hψ_diff : DifferentiableAt ℝ (φ ∘ eReal.symm) (eReal z) :=
      (hψ.contDiffAt (hW'.mem_nhds hzW')).differentiableAt (by simp)
    have hφ_eq : φ = (φ ∘ eReal.symm) ∘ ⇑eReal := by
      funext u
      simp
    have hcomp := (hψ_diff.hasFDerivAt.comp z eReal.hasFDerivAt).fderiv
    rw [hφ_eq, hcomp]
    simpa using h0
  let Z_cv : Fin (2 * n) → CVField n := fun i =>
    if i ∈ I then
      { hol := fun z => ofRealCoords (fun q => realPolyEval (Z_poly i q) z)
        bar := fun z => ofRealCoords (fun q => realPolyEval (Z_poly i q) z) }
    else zeroCVField
  have hZout : ∀ q ∉ I, Z_cv q = zeroCVField := fun q hq => by simp [Z_cv, hq]
  have hZcomb : ∀ i ∈ I, InRealPolyBracketModule {fieldX1 L_n, fieldX2 L_n} (Z_cv i) := by
    intro i hi
    obtain ⟨k, f, B_poly, hB_poly, hsum⟩ := hZ_comb71 i hi
    have hcv_each : ∀ r : Fin k, ∃ B_cv : CVField n,
        B_cv ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n} ∧
        B_cv.bar = B_cv.hol ∧
        ∀ z q, realCoord q (B_cv.hol z) = realPolyEval (B_poly r q) z := by
      intro r
      obtain ⟨Xs, Y, hXs, hY, hEq⟩ := hB_poly r
      rw [hEq]
      exact hpoly_to_cv Xs Y hXs hY
    let B_cv : Fin k → CVField n := fun r => Classical.choose (hcv_each r)
    refine ⟨k, f, B_cv, fun r => (Classical.choose_spec (hcv_each r)).1, fun z => ?_⟩
    have hhol : (Z_cv i).hol z = ∑ r : Fin k, realPolyEval (f r) z • (B_cv r).hol z := by
      apply realCoord_ext
      intro q
      simp only [Z_cv, hi, ↓reduceIte, realCoord_ofRealCoords, realPolyEval, hsum q,
        map_sum, map_mul]
      have hcoord_sum : ∀ (s : Finset (Fin k)) (v : Fin k → Cn n),
          realCoord q (∑ r ∈ s, v r) = ∑ r ∈ s, realCoord q (v r) := by
        intro s v
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, realCoord_add, ih]
      rw [hcoord_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [realCoord_smul, (Classical.choose_spec (hcv_each r)).2.2 z q]
      rfl
    have hbar : (Z_cv i).bar z = ∑ r : Fin k, realPolyEval (f r) z • (B_cv r).bar z := by
      have heqZ : (Z_cv i).bar z = (Z_cv i).hol z := by simp [Z_cv, hi]
      rw [heqZ, hhol]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(Classical.choose_spec (hcv_each r)).2.1]
    exact ⟨hhol, hbar⟩
  have hZkron : ∀ i ∈ I, ∀ i' ∈ I, ∀ z ∈ Set.range (polyRealMap hPoly),
      realCoord i' ((Z_cv i).hol z) = if i = i' then 1 else 0 := by
    intro i hi i' hi' z hz
    have hz71 : eReal z ∈ M71 := by
      rw [hM_eq]
      exact ⟨z, hz, rfl⟩
    simp only [Z_cv, hi, ↓reduceIte, realCoord_ofRealCoords, realPolyEval]
    simpa [eReal] using hZ_kron71 i hi i' hi' (eReal z) hz71
  exact ⟨OrbitData.ofPosRecip hn h.μ_pos I hpen hlast hPoly hvars hid hhomog hbtan
    Z_cv hZout hZcomb hZkron⟩

private theorem emb_last_eq {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n) (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n) (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    J.orderEmbOfFin rfl ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ = ⟨n - 1, hT.hv⟩ := by
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let lastFin : Fin J.card := ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  rcases hIdx with ⟨_, _, _, _, hJ_ins, _⟩
  have hmem : (⟨n - 1, hT.hv⟩ : Fin n) ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_orbitIdxJ_last B.hn Λ.recip L_n
  rcases hmem with ⟨r₀, hr₀⟩
  have hmax : ∀ k ∈ J, k ≤ (⟨n - 1, hT.hv⟩ : Fin n) := by
    intro k hk
    change k.val ≤ n - 1
    have hk_ins : k ∈ insert (⟨n - 1, hT.hv⟩ : Fin n) (orbitIdxJPrime Λ.recip L_n) := by
      simpa only [J, ← hJ_ins] using hk
    rcases Finset.mem_insert.mp hk_ins with rfl | hk'
    · exact le_rfl
    · exact Nat.le_of_lt (mem_orbitIdxJPrime_iff.mp hk').2
  have hr_le : ∀ r : Fin J.card, r ≤ r₀ := by
    intro r
    rw [← emb.le_iff_le, hr₀]
    exact hmax (emb r) (Finset.orderEmbOfFin_mem J rfl r)
  have hr₀_eq : r₀ = lastFin := Fin.ext (by
    have h1 : lastFin.val ≤ r₀.val := hr_le lastFin
    have h2 : r₀.val < J.card := r₀.isLt
    have h3 : lastFin.val = J.card - 1 := rfl
    omega)
  change emb lastFin = ⟨n - 1, hT.hv⟩
  rw [← hr₀, hr₀_eq]

private theorem mem_orbitIdxJPrime_iff_exists_castLE {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n) (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n) (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) (k : Fin n) :
    k ∈ orbitIdxJPrime Λ.recip L_n ↔
      ∃ a : Fin ((orbitIdxJ Λ.recip L_n).card - 1),
        (orbitIdxJ Λ.recip L_n).orderEmbOfFin rfl
          (a.castLE (Nat.sub_le (orbitIdxJ Λ.recip L_n).card 1)) = k := by
  set J := orbitIdxJ Λ.recip L_n
  have hlast := emb_last_eq B Λ hT L_n hLn hm
  dsimp only at hlast
  constructor
  · intro hk'
    obtain ⟨hkJ, hklt⟩ := mem_orbitIdxJPrime_iff.mp hk'
    have hmem : k ∈ Set.range (J.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨r, rfl⟩
    have hr_lt : r.val < J.card - 1 := by
      by_contra hge
      have hJpos : 0 < J.card :=
        Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
      have hr_eq : r = ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ :=
        Fin.ext (show r.val = J.card - 1 by
          have h1 : r.val < J.card := r.isLt
          have h2 : J.card - 1 ≤ r.val := Nat.le_of_not_lt hge
          omega)
      rw [hr_eq, hlast] at hklt
      exact (lt_irrefl (n - 1)) hklt
    exact ⟨⟨r.val, hr_lt⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    refine mem_orbitIdxJPrime_iff.mpr ⟨Finset.orderEmbOfFin_mem J rfl _, ?_⟩
    have hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    have hlt_fin : a.castLE (Nat.sub_le J.card 1) < ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ :=
      a.isLt
    have hlt_emb : J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1)) <
        J.orderEmbOfFin rfl ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ :=
      (J.orderEmbOfFin rfl).strictMono hlt_fin
    rw [hlast] at hlt_emb
    exact hlt_emb

private theorem bracket_smoothOn_univ {n : ℕ} {X Y : CVField n}
    (hX : X.SmoothOn Set.univ) (hY : Y.SmoothOn Set.univ) :
    (X.bracket Y).SmoothOn Set.univ := by
  have hXc : X.conjugate.SmoothOn Set.univ := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn Set.univ := ⟨hY.2, hY.1⟩
  refine ⟨(VField.contDiffOn_iff_coeff _ Set.univ).mpr fun k => ?_,
    (VField.contDiffOn_iff_coeff _ Set.univ).mpr fun k => ?_⟩
  · exact (hX.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY.1 k)).sub
      (hY.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff X.hol Set.univ).mp hX.1 k))
  · exact (hXc.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff Y.bar Set.univ).mp hY.2 k)).sub
      (hYc.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff X.bar Set.univ).mp hX.2 k))

private theorem bracket_smul_real {n : ℕ}
    {X Y X' Y' : CVField n} {c₁ c₂ : ℝ}
    (hY'_sm : Y'.SmoothOn Set.univ) (hX'_sm : X'.SmoothOn Set.univ)
    (hX_bar : X.bar = X.hol) (hY_bar : Y.bar = Y.hol)
    (hX'_bar : X'.bar = X'.hol) (hY'_bar : Y'.bar = Y'.hol)
    (hX_eq : ∀ z : Cn n, X.hol z = c₁ • X'.hol z)
    (hY_eq : ∀ z : Cn n, Y.hol z = c₂ • Y'.hol z) :
    ∀ z : Cn n, (X.bracket Y).hol z = (c₁ * c₂) • (X'.bracket Y').hol z := by
  intro z
  apply Cn.ext
  intro k
  simp only [CVField.bracket, VField.ofCoeff_apply, PiLp.smul_apply, Complex.real_smul]
  have happly : ∀ (A B A' B' : CVField n) (a b : ℝ),
      B'.SmoothOn Set.univ → A.bar = A.hol → A'.bar = A'.hol →
      (∀ w, A.hol w = a • A'.hol w) → (∀ w, B.hol w = b • B'.hol w) →
      A.apply (B.hol.coeff k) z = ((a * b : ℝ) : ℂ) * A'.apply (B'.hol.coeff k) z := by
    intro A B A' B' a b hB'_sm hA_bar hA'_bar hA_eq hB_eq
    rw [apply_eq_fderiv_of_bar_eq_hol hA_bar, apply_eq_fderiv_of_bar_eq_hol hA'_bar]
    have hB_fun : B.hol.coeff k = fun w => b • B'.hol.coeff k w := by
      funext w
      change B.hol w k = b • B'.hol w k
      rw [hB_eq w, PiLp.smul_apply]
    have hdiff : DifferentiableAt ℝ (B'.hol.coeff k) z :=
      (((VField.contDiffOn_iff_coeff B'.hol Set.univ).mp hB'_sm.1) k).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ z)) |>.differentiableAt (by simp)
    have hfd : fderiv ℝ (fun w => b • B'.hol.coeff k w) z = b • fderiv ℝ (B'.hol.coeff k) z :=
      (hdiff.hasFDerivAt.const_smul b).fderiv
    rw [hB_fun, hfd, hA_eq z]
    simp only [smul_apply, map_smul, Complex.real_smul]
    push_cast
    ring
  have h1 := happly X Y X' Y' c₁ c₂ hY'_sm hX_bar hX'_bar hX_eq hY_eq
  have h2 := happly Y X Y' X' c₂ c₁ hX'_sm hY_bar hY'_bar hY_eq hX_eq
  rw [h1, h2]
  push_cast
  ring

private theorem bracketSpanAt_eq_df78_iteratedBrackets {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) (z : Cn n) :
    bracketSpanAt L_n z =
      Submodule.span ℝ ((fun B : CVField n => B.hol z) ''
        Catlin.DF78.iteratedBrackets
          ({Catlin.DF78.reField L_n, Catlin.DF78.imField L_n} : Set (CVField n))) := by
  let genW3 : Bool → CVField n := fun b => if b then fieldX2 L_n else fieldX1 L_n
  let genDF : Bool → CVField n :=
    fun b => if b then Catlin.DF78.imField L_n else Catlin.DF78.reField L_n
  have hL_sm : ContDiffOn ℝ ∞ L_n Set.univ := h.contDiff_L.contDiffOn
  have hX1_sm : (fieldX1 L_n).SmoothOn Set.univ := ⟨hL_sm, hL_sm⟩
  have hX2_sm : (fieldX2 L_n).SmoothOn Set.univ :=
    ⟨contDiffOn_const.smul hL_sm, contDiffOn_const.smul hL_sm⟩
  have hre_sm : (Catlin.DF78.reField L_n).SmoothOn Set.univ :=
    Catlin.DF78.smoothOn_reField hL_sm
  have him_sm : (Catlin.DF78.imField L_n).SmoothOn Set.univ :=
    Catlin.DF78.smoothOn_imField hL_sm
  have him_coeff : (1 : ℂ) / (2 * Complex.I) = ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have hgen_props : ∀ b : Bool,
      (genW3 b).SmoothOn Set.univ ∧ (genDF b).SmoothOn Set.univ ∧
      (genW3 b).bar = (genW3 b).hol ∧ (genDF b).bar = (genDF b).hol ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ w : Cn n, (genDF b).hol w = c • (genW3 b).hol w := by
    intro b
    cases b
    · refine ⟨hX1_sm, hre_sm, rfl, rfl, 1 / 2, by norm_num, fun _ => rfl⟩
    · refine ⟨hX2_sm, him_sm, rfl, rfl, -1 / 2, by norm_num, fun w => ?_⟩
      change (((1 : ℂ) / (2 * Complex.I)) • L_n) w = (-1 / 2 : ℝ) • (Complex.I • L_n w)
      rw [Pi.smul_apply, him_coeff, ← smul_smul, Complex.coe_smul]
  have hpair : ∀ (bs : _root_.List Bool) (y : Bool),
      let BW3 := rightBracket (bs.map genW3) (genW3 y)
      let BDF := Catlin.DF78.rightBracket (bs.map genDF) (genDF y)
      BW3.SmoothOn Set.univ ∧ BDF.SmoothOn Set.univ ∧
      BW3.bar = BW3.hol ∧ BDF.bar = BDF.hol ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ w : Cn n, BDF.hol w = c • BW3.hol w := by
    intro bs
    induction bs with
    | nil =>
      intro y
      simpa using hgen_props y
    | cons b bs ih =>
      intro y
      obtain ⟨hBW3_sm, hBDF_sm, hBW3_bar, hBDF_bar, c₂, hc₂, hhol₂⟩ := ih y
      obtain ⟨hgW3_sm, hgDF_sm, hgW3_bar, hgDF_bar, c₁, hc₁, hhol₁⟩ := hgen_props b
      have hW3_sm' :
          ((genW3 b).bracket (rightBracket (bs.map genW3) (genW3 y))).SmoothOn Set.univ :=
        bracket_smoothOn_univ hgW3_sm hBW3_sm
      have hDF_sm' :
          ((genDF b).bracket (Catlin.DF78.rightBracket (bs.map genDF) (genDF y))).SmoothOn
            Set.univ :=
        bracket_smoothOn_univ hgDF_sm hBDF_sm
      have hW3_bar' :
          ((genW3 b).bracket (rightBracket (bs.map genW3) (genW3 y))).bar =
            ((genW3 b).bracket (rightBracket (bs.map genW3) (genW3 y))).hol :=
        Catlin.DF78.IsRealField.bracket hgW3_bar hBW3_bar
      have hDF_bar' :
          ((genDF b).bracket (Catlin.DF78.rightBracket (bs.map genDF) (genDF y))).bar =
            ((genDF b).bracket (Catlin.DF78.rightBracket (bs.map genDF) (genDF y))).hol :=
        Catlin.DF78.IsRealField.bracket hgDF_bar hBDF_bar
      have hhol' :=
        bracket_smul_real hBW3_sm hgW3_sm hgDF_bar hBDF_bar hgW3_bar hBW3_bar hhol₁ hhol₂
      exact ⟨hW3_sm', hDF_sm', hW3_bar', hDF_bar', c₁ * c₂, mul_ne_zero hc₁ hc₂, hhol'⟩
  have hlistW3 : ∀ Xs : _root_.List (CVField n),
      (∀ X ∈ Xs, X ∈ ({fieldX1 L_n, fieldX2 L_n} : Set (CVField n))) →
      ∃ bs : _root_.List Bool, Xs = bs.map genW3 := by
    intro Xs
    induction Xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons X Xs ih =>
      intro hXs
      obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      have hX : X = fieldX1 L_n ∨ X = fieldX2 L_n := hXs X _root_.List.mem_cons_self
      rcases hX with rfl | rfl
      · exact ⟨false :: bs, by simp [genW3, hbs]⟩
      · exact ⟨true :: bs, by simp [genW3, hbs]⟩
  have hlistDF : ∀ Xs : _root_.List (CVField n),
      (∀ X ∈ Xs, X ∈ ({Catlin.DF78.reField L_n, Catlin.DF78.imField L_n} : Set (CVField n))) →
      ∃ bs : _root_.List Bool, Xs = bs.map genDF := by
    intro Xs
    induction Xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons X Xs ih =>
      intro hXs
      obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      have hX : X = Catlin.DF78.reField L_n ∨ X = Catlin.DF78.imField L_n :=
        hXs X _root_.List.mem_cons_self
      rcases hX with rfl | rfl
      · exact ⟨false :: bs, by simp [genDF, hbs]⟩
      · exact ⟨true :: bs, by simp [genDF, hbs]⟩
  apply le_antisymm
  · rw [bracketSpanAt, Submodule.span_le]
    rintro _ ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
    obtain ⟨bs, rfl⟩ := hlistW3 Xs hXs
    obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = genW3 y := by
      rcases hY with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨_, _, _, _, c, hc, hhol⟩ := hpair bs y
    have hmemDF :
        Catlin.DF78.rightBracket (bs.map genDF) (genDF y) ∈
          Catlin.DF78.iteratedBrackets
            ({Catlin.DF78.reField L_n, Catlin.DF78.imField L_n} : Set (CVField n)) := by
      refine ⟨bs.map genDF, genDF y, ?_, ?_, rfl⟩
      · intro X hX
        rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩
        cases b <;> simp [genDF]
      · cases y <;> simp [genDF]
    have hBW3_eq :
        (rightBracket (bs.map genW3) (genW3 y)).hol z =
          c⁻¹ • (Catlin.DF78.rightBracket (bs.map genDF) (genDF y)).hol z := by
      rw [hhol z, smul_smul, inv_mul_cancel₀ hc, one_smul]
    dsimp only
    rw [hBW3_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hmemDF, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
    obtain ⟨bs, rfl⟩ := hlistDF Xs hXs
    obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = genDF y := by
      rcases hY with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨_, _, _, _, c, _, hhol⟩ := hpair bs y
    have hmemW3 :
        rightBracket (bs.map genW3) (genW3 y) ∈
          rightBrackets {fieldX1 L_n, fieldX2 L_n} := by
      refine ⟨bs.map genW3, genW3 y, ?_, ?_, rfl⟩
      · intro X hX
        rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩
        cases b <;> simp [genW3]
      · cases y <;> simp [genW3]
    dsimp only
    rw [hhol z]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hmemW3, rfl⟩)

private noncomputable def graphDataOfCodimOne {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n) (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n) (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    DF78.GraphData (orbitIdxJ Λ.recip L_n).card := by
  classical
  set J := orbitIdxJ Λ.recip L_n
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  have hJ_two : 2 ≤ J.card := by
    have hcard : J.card = orbitDim L_n - 1 := hIdx.2.2.2.1
    omega
  have hGE := graphEquations B Λ hT L_n hLn hm
  dsimp only at hGE
  let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
    orbitDefS B.toBoundaryData Λ.recip L_n
      (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
  let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
    if hk : k.val < J.card - 1 then
      (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
    else if k.val = J.card - 1 then
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
    else
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
  refine
    { two_le := hJ_two
      s := sSub
      t := tSub
      s_poly := fun a => let ⟨S, _, hS, _⟩ := hGE.1 a; ⟨S, hS⟩
      t_poly := fun k => by
        dsimp only [tSub]
        split_ifs
        · exact DF78.isRealPoly_im _
        · exact DF78.isRealPoly_re _
        · exact DF78.isRealPoly_im _
      g1 := hGE.2.1.1
      g2 := fun u => (hGE.2.1.2 u).2.2
      s_zero := hGE.2.2.2.2.1
      t_zero := hGE.2.2.2.2.2 }

private theorem isEmbeddedSubmanifold_preimage_biholomorphOn {n : ℕ}
    {Φ : Cn n → Cn n} (hBi : IsBiholomorphOn Φ Set.univ Set.univ)
    {M : Set (Cn n)} (hM : IsEmbeddedSubmanifold M) :
    IsEmbeddedSubmanifold (Φ ⁻¹' M) := by
  rcases hM with ⟨k, hk⟩
  refine ⟨k, fun z hz => ?_⟩
  obtain ⟨W, ρ, hW, hΦzW, hρ_sm, hρ_ind, hMW⟩ := hk (Φ z) hz
  have hΦ_cd : ContDiffOn ℝ ∞ Φ Set.univ :=
    hBi.differentiableOn.contDiffOn_real isOpen_univ le_rfl
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp hBi.differentiableOn.continuousOn
  let W' : Set (Cn n) := Φ ⁻¹' W
  let ρ' : Fin k → Cn n → ℝ := fun i => ρ i ∘ Φ
  refine ⟨W', ρ', hW.preimage hΦ_cont, hΦzW,
    fun i => (hρ_sm i).comp (hΦ_cd.mono (Set.subset_univ _)) (fun _ hw => hw),
    fun w hw => ?_, ?_⟩
  · have hΦw : DifferentiableAt ℂ Φ w :=
      hBi.differentiableOn.differentiableAt Filter.univ_mem
    have hfd_eq : ∀ i : Fin k,
        fderiv ℝ (ρ' i) w = (fderiv ℝ (ρ i) (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ) := by
      intro i
      have hρiw : DifferentiableAt ℝ (ρ i) (Φ w) :=
        ((hρ_sm i).contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
      exact (hρiw.hasFDerivAt.comp w (hΦw.hasFDerivAt.restrictScalars ℝ)).fderiv
    let e : Cn n ≃ₗ[ℝ] Cn n :=
      LinearEquiv.ofBijective ((fderiv ℂ Φ w).restrictScalars ℝ).toLinearMap
        (hBi.bijective_fderiv (Set.mem_univ w))
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin k, c i • fderiv ℝ (ρ i) (Φ w) = 0 := by
      ext v
      have hv := congrArg (fun L : Cn n →L[ℝ] ℝ => L (e.symm v)) hc
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, zero_apply] at hv ⊢
      have hterm : ∀ i : Fin k, fderiv ℝ (ρ' i) w (e.symm v) = fderiv ℝ (ρ i) (Φ w) v := by
        intro i
        rw [hfd_eq i, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (ρ i) (Φ w) (e (e.symm v)) = fderiv ℝ (ρ i) (Φ w) v
        rw [e.apply_symm_apply]
      simpa [hterm] using hv
    exact Fintype.linearIndependent_iff.mp (hρ_ind (Φ w) hw) c hc'
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, W', ρ', Function.comp_apply]
    have h1 := Set.ext_iff.mp hMW (Φ w)
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using h1

private theorem mem_realTangent_preimage_iff {n : ℕ}
    {Φ Ψ : Cn n → Cn n} (hBi : IsBiholomorphOn Φ Set.univ Set.univ)
    (hBiΨ : IsBiholomorphOn Ψ Set.univ Set.univ)
    (hL : ∀ w : Cn n, Ψ (Φ w) = w) (hR : ∀ z : Cn n, Φ (Ψ z) = z)
    {M : Set (Cn n)} {w : Cn n} (v : Cn n) :
    v ∈ realTangent (Φ ⁻¹' M) w ↔ fderiv ℂ Φ w v ∈ realTangent M (Φ w) := by
  have hΦ_at : DifferentiableAt ℂ Φ w :=
    hBi.differentiableOn.differentiableAt Filter.univ_mem
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp hBi.differentiableOn.continuousOn
  have hΦ_sm : ContDiffOn ℝ ∞ Φ Set.univ :=
    hBi.differentiableOn.contDiffOn_real isOpen_univ le_rfl
  have hΨ_cont : Continuous Ψ := continuousOn_univ.mp hBiΨ.differentiableOn.continuousOn
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ Set.univ :=
    hBiΨ.differentiableOn.contDiffOn_real isOpen_univ le_rfl
  constructor
  · intro hv φ ⟨W, hW, hΦwW, hφ_sm, hφ_van⟩
    let ψ : Cn n → ℝ := φ ∘ Φ
    have hψ_van : ψ ∈ localVanishingFns (Φ ⁻¹' M) w := by
      refine ⟨Φ ⁻¹' W, hW.preimage hΦ_cont, hΦwW, ?_, ?_⟩
      · exact hφ_sm.comp (hΦ_sm.mono (Set.subset_univ _)) (fun _ hz => hz)
      · rintro z ⟨hzM, hzW⟩
        exact hφ_van (Φ z) ⟨hzM, hzW⟩
    have hφ_at : DifferentiableAt ℝ φ (Φ w) :=
      (hφ_sm.contDiffAt (hW.mem_nhds hΦwW)).differentiableAt (by simp)
    have hcomp : fderiv ℝ ψ w v = fderiv ℝ φ (Φ w) (fderiv ℂ Φ w v) := by
      have hc := (hφ_at.hasFDerivAt.comp w (hΦ_at.hasFDerivAt.restrictScalars ℝ)).fderiv
      exact congrArg (fun T : Cn n →L[ℝ] ℝ => T v) hc
    rw [← hcomp]
    exact hv ψ hψ_van
  · intro hvM ψ ⟨W, hW, hwW, hψ_sm, hψ_van⟩
    let φ : Cn n → ℝ := ψ ∘ Ψ
    have hφ_van : φ ∈ localVanishingFns M (Φ w) := by
      refine ⟨Ψ ⁻¹' W, hW.preimage hΨ_cont, by simp [hL w, hwW], ?_, ?_⟩
      · exact hψ_sm.comp (hΨ_sm.mono (Set.subset_univ _)) (fun _ hz => hz)
      · rintro z ⟨hzM, hzW⟩
        exact hψ_van (Ψ z) ⟨by show Φ (Ψ z) ∈ M; rw [hR z]; exact hzM, hzW⟩
    have hφ_at : DifferentiableAt ℝ φ (Φ w) :=
      ((hψ_sm.comp (hΨ_sm.mono (Set.subset_univ _)) (fun _ hz => hz)).contDiffAt
        ((hW.preimage hΨ_cont).mem_nhds (by simp [hL w, hwW]))).differentiableAt (by simp)
    have hcomp_eq : φ ∘ Φ = ψ := funext fun y => by simp [φ, hL y]
    have hcomp : fderiv ℝ (φ ∘ Φ) w v = fderiv ℝ φ (Φ w) (fderiv ℂ Φ w v) := by
      have hc := (hφ_at.hasFDerivAt.comp w (hΦ_at.hasFDerivAt.restrictScalars ℝ)).fderiv
      exact congrArg (fun T : Cn n →L[ℝ] ℝ => T v) hc
    rw [← hcomp_eq, hcomp]
    exact hvM φ hφ_van

private theorem cvfield_pullback_reField {n : ℕ} (Φ : Cn n → Cn n) (L : VField n) :
    CVField.pullback Φ (DF78.reField L) = DF78.reField (VField.pullback Φ L) := by
  apply CVField.ext <;> funext w <;>
    simp [CVField.pullback, VField.pullback, DF78.reField, DF78.realField,
      ← Complex.coe_smul]

private theorem cvfield_pullback_imField {n : ℕ} (Φ : Cn n → Cn n) (L : VField n) :
    CVField.pullback Φ (DF78.imField L) = DF78.imField (VField.pullback Φ L) := by
  apply CVField.ext <;> funext w <;>
    simp [CVField.pullback, VField.pullback, DF78.imField, DF78.realField]

private theorem pullback_mem_iteratedBrackets {n : ℕ}
    {Φ : Cn n → Cn n} (hBi : IsBiholomorphOn Φ Set.univ Set.univ)
    {L L' : VField n} (hL : ContDiffOn ℝ ∞ L Set.univ)
    (hL' : L' = VField.pullback Φ L)
    {B : CVField n} (hB : B ∈ DF78.iteratedBrackets {DF78.reField L, DF78.imField L}) :
    B.SmoothOn Set.univ ∧
    CVField.pullback Φ B ∈ DF78.iteratedBrackets {DF78.reField L', DF78.imField L'} := by
  have hre_sm : (DF78.reField L).SmoothOn Set.univ := DF78.smoothOn_reField hL
  have him_sm : (DF78.imField L).SmoothOn Set.univ := DF78.smoothOn_imField hL
  refine DF78.iteratedBrackets_ind
    (P := fun B => B.SmoothOn Set.univ ∧
      CVField.pullback Φ B ∈ DF78.iteratedBrackets {DF78.reField L', DF78.imField L'})
    (fun Y hY => ?_) (fun X hX B' _ ih => ?_) B hB
  · rcases hY with rfl | rfl
    · refine ⟨hre_sm, DF78.mem_iteratedBrackets_of_mem ?_⟩
      rw [cvfield_pullback_reField, ← hL']
      exact Set.mem_insert _ _
    · refine ⟨him_sm, DF78.mem_iteratedBrackets_of_mem ?_⟩
      rw [cvfield_pullback_imField, ← hL']
      exact Set.mem_insert_of_mem _ rfl
  · obtain ⟨hB'_sm, hB'_mem⟩ := ih
    have hX_sm : X.SmoothOn Set.univ := by
      rcases hX with rfl | rfl
      · exact hre_sm
      · exact him_sm
    refine ⟨bracket_smoothOn_univ hX_sm hB'_sm, ?_⟩
    rw [CVField.pullback_bracket_univ hBi hX_sm hB'_sm]
    refine DF78.bracket_mem_iteratedBrackets ?_ hB'_mem
    rcases hX with rfl | rfl
    · rw [cvfield_pullback_reField, ← hL']; exact Set.mem_insert _ _
    · rw [cvfield_pullback_imField, ← hL']; exact Set.mem_insert_of_mem _ rfl

private theorem iteratedBrackets_hol_congr_on {n : ℕ} {M : Set (Cn n)}
    (hM : IsEmbeddedSubmanifold M)
    {L₁ L₂ : VField n} (hL₁ : ContDiffOn ℝ ∞ L₁ Set.univ) (hL₂ : ContDiffOn ℝ ∞ L₂ Set.univ)
    (hL₁_tan : ∀ w ∈ M, L₁ w ∈ crTangent M w)
    (hEq : ∀ w ∈ M, L₁ w = L₂ w) {z : Cn n} (hz : z ∈ M) :
    Submodule.span ℝ ((fun B : CVField n => B.hol z) ''
      DF78.iteratedBrackets ({DF78.reField L₁, DF78.imField L₁} : Set (CVField n))) =
    Submodule.span ℝ ((fun B : CVField n => B.hol z) ''
      DF78.iteratedBrackets ({DF78.reField L₂, DF78.imField L₂} : Set (CVField n))) := by
  let gen₁ : Bool → CVField n := fun b => if b then DF78.imField L₁ else DF78.reField L₁
  let gen₂ : Bool → CVField n := fun b => if b then DF78.imField L₂ else DF78.reField L₂
  have htan₁ : ∀ w ∈ M,
      (DF78.reField L₁).hol w ∈ realTangent M w ∧
      (DF78.imField L₁).hol w ∈ realTangent M w := fun w hw =>
    (Catlin.Cited.reField_imField_mem_realTangent_iff_mem_crTangent L₁).mpr (hL₁_tan w hw)
  have hgen_eq : ∀ b : Bool, ∀ w ∈ M, (gen₁ b).hol w = (gen₂ b).hol w := by
    intro b w hw
    cases b <;> simp [gen₁, gen₂, hEq w hw]
  have hgen₁_good : ∀ b : Bool,
      (gen₁ b).SmoothOn Set.univ ∧ DF78.IsRealOn Set.univ (gen₁ b) ∧
        ∀ w ∈ M, (gen₁ b).hol w ∈ realTangent M w := by
    intro b
    cases b
    · exact ⟨DF78.smoothOn_reField hL₁, DF78.isRealOn_realField _ Set.univ, fun w hw => (htan₁ w hw).1⟩
    · exact ⟨DF78.smoothOn_imField hL₁, DF78.isRealOn_realField _ Set.univ, fun w hw => (htan₁ w hw).2⟩
  have hgen₂_good : ∀ b : Bool,
      (gen₂ b).SmoothOn Set.univ ∧ DF78.IsRealOn Set.univ (gen₂ b) ∧
        ∀ w ∈ M, (gen₂ b).hol w ∈ realTangent M w := by
    intro b
    cases b
    · exact ⟨DF78.smoothOn_reField hL₂, DF78.isRealOn_realField _ Set.univ,
        fun w hw => by rw [← hgen_eq false w hw]; exact (htan₁ w hw).1⟩
    · exact ⟨DF78.smoothOn_imField hL₂, DF78.isRealOn_realField _ Set.univ,
        fun w hw => by rw [← hgen_eq true w hw]; exact (htan₁ w hw).2⟩
  have hpair : ∀ (bs : _root_.List Bool) (y : Bool),
      (DF78.rightBracket (bs.map gen₁) (gen₁ y)).hol z =
        (DF78.rightBracket (bs.map gen₂) (gen₂ y)).hol z := by
    intro bs y
    have hXs₁ : ∀ X ∈ bs.map gen₁,
        X.SmoothOn Set.univ ∧ DF78.IsRealOn Set.univ X ∧ ∀ w ∈ M, X.hol w ∈ realTangent M w := by
      intro X hX
      rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩
      exact hgen₁_good b
    have hXs₂ : ∀ X ∈ bs.map gen₂,
        X.SmoothOn Set.univ ∧ DF78.IsRealOn Set.univ X ∧ ∀ w ∈ M, X.hol w ∈ realTangent M w := by
      intro X hX
      rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩
      exact hgen₂_good b
    have hfor : _root_.List.Forall₂ (fun X X' => ∀ w ∈ M, X.hol w = X'.hol w)
        (bs.map gen₁) (bs.map gen₂) := by
      clear hXs₁ hXs₂
      induction bs with
      | nil => exact _root_.List.Forall₂.nil
      | cons b bs ih => exact _root_.List.Forall₂.cons (hgen_eq b) ih
    exact (Catlin.Standard.bracketRestriction isOpen_univ hM (Set.subset_univ M)).2
      hXs₁ hXs₂ (hgen₁_good y).1 (hgen₁_good y).2.1 (hgen₁_good y).2.2
      (hgen₂_good y).1 (hgen₂_good y).2.1 (hgen₂_good y).2.2 hfor (hgen_eq y) z hz
  have hlist₁ : ∀ Xs : _root_.List (CVField n),
      (∀ X ∈ Xs, X ∈ ({DF78.reField L₁, DF78.imField L₁} : Set (CVField n))) →
      ∃ bs : _root_.List Bool, Xs = bs.map gen₁ := by
    intro Xs
    induction Xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons X Xs ih =>
      intro hXs
      obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      rcases hXs X _root_.List.mem_cons_self with rfl | rfl
      · exact ⟨false :: bs, by simp [gen₁, hbs]⟩
      · exact ⟨true :: bs, by simp [gen₁, hbs]⟩
  have hlist₂ : ∀ Xs : _root_.List (CVField n),
      (∀ X ∈ Xs, X ∈ ({DF78.reField L₂, DF78.imField L₂} : Set (CVField n))) →
      ∃ bs : _root_.List Bool, Xs = bs.map gen₂ := by
    intro Xs
    induction Xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons X Xs ih =>
      intro hXs
      obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      rcases hXs X _root_.List.mem_cons_self with rfl | rfl
      · exact ⟨false :: bs, by simp [gen₂, hbs]⟩
      · exact ⟨true :: bs, by simp [gen₂, hbs]⟩
  congr 1
  ext v
  constructor
  · rintro ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
    obtain ⟨bs, rfl⟩ := hlist₁ Xs hXs
    obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = gen₁ y := by
      rcases hY with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine ⟨DF78.rightBracket (bs.map gen₂) (gen₂ y), ⟨bs.map gen₂, gen₂ y, ?_, ?_, rfl⟩, (hpair bs y).symm⟩
    · intro X hX; rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩; cases b <;> simp [gen₂]
    · cases y <;> simp [gen₂]
  · rintro ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
    obtain ⟨bs, rfl⟩ := hlist₂ Xs hXs
    obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = gen₂ y := by
      rcases hY with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine ⟨DF78.rightBracket (bs.map gen₁) (gen₁ y), ⟨bs.map gen₁, gen₁ y, ?_, ?_, rfl⟩, hpair bs y⟩
    · intro X hX; rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩; cases b <;> simp [gen₁]
    · cases y <;> simp [gen₁]

private noncomputable def liftCV {n : ℕ} (J : Finset (Fin n)) (A : CVField J.card) : CVField n where
  hol w := embedSubspace J (A.hol (restrictSubspace J w))
  bar w := embedSubspace J (A.bar (restrictSubspace J w))

private theorem liftCV_reField {n : ℕ} (J : Finset (Fin n)) (L : VField J.card) :
    liftCV J (DF78.reField L) =
      DF78.reField (fun w => embedSubspace J (L (restrictSubspace J w))) := by
  apply CVField.ext <;> funext w <;>
    simp [liftCV, DF78.reField, DF78.realField, ← Complex.coe_smul]

private theorem liftCV_imField {n : ℕ} (J : Finset (Fin n)) (L : VField J.card) :
    liftCV J (DF78.imField L) =
      DF78.imField (fun w => embedSubspace J (L (restrictSubspace J w))) := by
  apply CVField.ext <;> funext w <;>
    simp [liftCV, DF78.imField, DF78.realField]

private theorem liftCV_bracket {n : ℕ} (J : Finset (Fin n)) {A B : CVField J.card}
    (hA_sm : A.SmoothOn Set.univ) (hB_sm : B.SmoothOn Set.univ)
    (hA_real : A.bar = A.hol) (hB_real : B.bar = B.hol) :
    (liftCV J A).bracket (liftCV J B) = liftCV J (A.bracket B) := by
  have hA_lift_real : (liftCV J A).bar = (liftCV J A).hol := by
    funext w; simp [liftCV, hA_real]
  have hB_lift_real : (liftCV J B).bar = (liftCV J B).hol := by
    funext w; simp [liftCV, hB_real]
  have hAB_real : (A.bracket B).bar = (A.bracket B).hol :=
    DF78.IsRealField.bracket hA_real hB_real
  have hbr_lift_real : ((liftCV J A).bracket (liftCV J B)).bar =
      ((liftCV J A).bracket (liftCV J B)).hol :=
    DF78.IsRealField.bracket hA_lift_real hB_lift_real
  have hlift_AB_real : (liftCV J (A.bracket B)).bar = (liftCV J (A.bracket B)).hol := by
    funext w; simp [liftCV, hAB_real]
  have happly : ∀ (X Y : CVField J.card),
      X.bar = X.hol → Y.SmoothOn Set.univ → ∀ (w : Cn n) (k : Fin n),
      (liftCV J X).apply ((liftCV J Y).hol.coeff k) w =
        if hk : k ∈ J then
          X.apply (Y.hol.coeff ((J.orderIsoOfFin rfl).symm ⟨k, hk⟩)) (restrictSubspace J w)
        else 0 := by
    intro X Y hX_real hY_sm w k
    have hX_lift_real : (liftCV J X).bar = (liftCV J X).hol := by
      funext z; simp [liftCV, hX_real]
    by_cases hk : k ∈ J
    · simp only [hk, ↓reduceDIte]
      let r : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨k, hk⟩
      have hkr : J.orderEmbOfFin rfl r = k := orderEmbOfFin_orderIso_symm J hk
      have hcoeff_eq : (liftCV J Y).hol.coeff k = fun z => Y.hol.coeff r (restrictSubspace J z) := by
        funext z
        change embedSubspace J (Y.hol (restrictSubspace J z)) k = Y.hol (restrictSubspace J z) r
        rw [← hkr, embedSubspace_apply_orderEmb]
      have hY_diff : DifferentiableAt ℝ (Y.hol.coeff r) (restrictSubspace J w) :=
        (((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY_sm.1) r).contDiffAt
          Filter.univ_mem |>.differentiableAt (by simp)
      have hcomp := (hY_diff.hasFDerivAt.comp w
        ((restrictSubspace J).restrictScalars ℝ).hasFDerivAt).fderiv
      rw [apply_eq_fderiv_of_bar_eq_hol hX_lift_real, apply_eq_fderiv_of_bar_eq_hol hX_real, hcoeff_eq]
      change fderiv ℝ (Y.hol.coeff r ∘ ⇑(restrictSubspace J)) w ((liftCV J X).hol w) = _
      rw [hcomp]
      change (fderiv ℝ (Y.hol.coeff r) (restrictSubspace J w))
          (restrictSubspace J (embedSubspace J (X.hol (restrictSubspace J w)))) = _
      rw [restrictSubspace_embedSubspace]
    · simp only [hk, ↓reduceDIte]
      have hcoeff0 : (liftCV J Y).hol.coeff k = 0 := by
        funext z
        exact embedSubspace_apply_of_notMem J (Y.hol (restrictSubspace J z)) hk
      rw [hcoeff0]
      exact (liftCV J X).apply_const 0 w
  apply CVField.ext
  · funext w
    apply Cn.ext
    intro k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    rw [happly A B hA_real hB_sm w k, happly B A hB_real hA_sm w k]
    by_cases hk : k ∈ J
    · simp only [hk, ↓reduceDIte]
      let r : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨k, hk⟩
      have hkr : J.orderEmbOfFin rfl r = k := orderEmbOfFin_orderIso_symm J hk
      change A.apply (B.hol.coeff r) (restrictSubspace J w) -
          B.apply (A.hol.coeff r) (restrictSubspace J w) =
        embedSubspace J ((A.bracket B).hol (restrictSubspace J w)) k
      rw [← hkr, embedSubspace_apply_orderEmb]
      rfl
    · simp only [hk, ↓reduceDIte, sub_zero]
      exact (embedSubspace_apply_of_notMem J ((A.bracket B).hol (restrictSubspace J w)) hk).symm
  · funext w
    rw [hbr_lift_real, hlift_AB_real]
    apply Cn.ext
    intro k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    rw [happly A B hA_real hB_sm w k, happly B A hB_real hA_sm w k]
    by_cases hk : k ∈ J
    · simp only [hk, ↓reduceDIte]
      let r : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨k, hk⟩
      have hkr : J.orderEmbOfFin rfl r = k := orderEmbOfFin_orderIso_symm J hk
      change A.apply (B.hol.coeff r) (restrictSubspace J w) -
          B.apply (A.hol.coeff r) (restrictSubspace J w) =
        embedSubspace J ((A.bracket B).hol (restrictSubspace J w)) k
      rw [← hkr, embedSubspace_apply_orderEmb]
      rfl
    · simp only [hk, ↓reduceDIte, sub_zero]
      exact (embedSubspace_apply_of_notMem J ((A.bracket B).hol (restrictSubspace J w)) hk).symm

end Helpers

/-- [c84:aux:W3-V-in-boundary] Global vanishing of `ρ_1` on `V = {w : w_j = 0 (j ∉ J)}` and membership in `𝒩_w(ρ_1)` of all vectors supported on `J` (in particular `e_{j_1} ∈ 𝒩_w(ρ_1)` for `w ∈ R`). -/
theorem VinBoundary {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    (∀ w ∈ subspaceV Λ.recip L_n, ρ₁ w = 0) ∧
    (∀ w ∈ subspaceV Λ.recip L_n, ∀ A : Cn n,
      (∀ j ∉ orbitIdxJ Λ.recip L_n, A j = 0) → A ∈ DF78.nullSpace ρ₁ w) ∧
    (∀ w ∈ axisR Λ.recip L_n,
      Cn.e (orbitFirstIdx B.hn Λ.recip L_n) ∈ DF78.nullSpace ρ₁ w) := by
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  set ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
  set M' := orbitMPrime B.toBoundaryData Λ.recip L_n
  let G : DF78.GraphData J.card := graphDataOfCodimOne B Λ hT L_n hLn hm
  let ψ : Cn J.card → ℝ := fun u => ρ₁ (embedSubspace J u)
  have hBp := Bprime B Λ hT L_n hLn hm
  dsimp only at hBp
  obtain ⟨hBp1, ⟨hM'_eq, hL'_tan, hL'_E0⟩, _, ⟨_, hBp_on_M', _, _⟩⟩ := hBp
  -- Step 1: Generic graph data (s, t) on ℂ^J and M' = {s = 0} inside V.
  have step1 :
      (∀ u : Cn J.card, u ∈ G.M ↔ embedSubspace J u ∈ M') ∧
      (∀ w ∈ M', restrictSubspace J w ∈ G.M ∧ embedSubspace J (restrictSubspace J w) = w) := by
    have h1 : ∀ u : Cn J.card, u ∈ G.M ↔ embedSubspace J u ∈ M' := by
      intro u
      change u ∈ G.M ↔ embedSubspace J u ∈ orbitMPrime B.toBoundaryData Λ.recip L_n
      rw [hM'_eq]
      change (∀ a : Fin (J.card - 1), G.s a u = 0) ↔
        embedSubspace J u ∈ coordSubspace J ∧
          ∀ k ∈ orbitIdxJPrime Λ.recip L_n,
            orbitDefS B.toBoundaryData Λ.recip L_n k (embedSubspace J u) = 0
      constructor
      · intro hu
        refine ⟨embedSubspace_mem_coordSubspace J u, fun k hk => ?_⟩
        obtain ⟨a, rfl⟩ := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm k).mp hk
        exact hu a
      · rintro ⟨_, hk⟩ a
        exact hk _ ((mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm _).mpr ⟨a, rfl⟩)
    refine ⟨h1, fun w hw => ?_⟩
    have hwN : w ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n :=
      hM'_eq ▸ show w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n from hw
    have hwV : w ∈ coordSubspace J := hwN.1
    have hemb : embedSubspace J (restrictSubspace J w) = w :=
      (embedSubspace_restrictSubspace J w).trans (projSubspace_eq_self_of_mem hwV)
    exact ⟨(h1 (restrictSubspace J w)).mpr (hemb.symm ▸ hw), hemb⟩
  obtain ⟨B', hB'_data, _, hB'_psh, _, _⟩ := hBp1.1
  have hρ₁_eq_B' : ρ₁ = B'.r1 := by
    change rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩ = B'.toBoundaryData.r ⟨0, B'.hn⟩
    rw [hB'_data]
    rfl
  have hρ₁_psh : IsPshOn Set.univ ρ₁ := hρ₁_eq_B' ▸ hB'_psh
  have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ₁_eq_B' ▸ B'.r1_def.smooth
  -- Step 2: ψ := ρ₁|_V satisfies (H1)-(H4) of DF78 Proposition 4 on G.
  have step2 :
      DF78.IsRealPoly ψ ∧
      Catlin.C84.IsPshOn Set.univ ψ ∧
      (∀ u ∈ G.M, ψ u = 0) ∧
      (∀ u ∈ G.M, leviAt (cplx ψ) u (G.E0 u) (G.E0 u) = 0) ∧
      Catlin.C84.realTangent G.M 0 =
        Submodule.span ℝ
          ((fun B : CVField J.card => B.hol 0) ''
            DF78.iteratedBrackets
              ({DF78.reField G.E0, DF78.imField G.E0} : Set (CVField J.card))) := by
    have hψ_poly : DF78.IsRealPoly ψ := by
      have hHclass : cplx ρ₁ ∈ HclassFn Λ.recip (Λ.recip ⟨0, B.hn⟩) :=
        hBp1.2.1 ⟨0, B.hn⟩ (Or.inl rfl)
      obtain ⟨P, _, hP⟩ := hHclass
      refine ⟨restrictPoly J P, ?_⟩
      funext u
      change (ρ₁ (embedSubspace J u) : ℂ) = Poly.toFn (restrictPoly J P) u
      rw [toFn_restrictPoly]
      exact congrFun hP (embedSubspace J u)
    have hψ_psh : Catlin.C84.IsPshOn Set.univ ψ :=
      Catlin.Cited.w4PshRestriction_univ_comp_linearMap hρ₁_psh (embedSubspace J).toLinearMap
    have hψ_van : ∀ u ∈ G.M, ψ u = 0 := by
      intro u hu
      exact (hBp_on_M' (embedSubspace J u) ((step1.1 u).mp hu)).2.2.1
    have hψ_levi : ∀ u ∈ G.M, leviAt (cplx ψ) u (G.E0 u) (G.E0 u) = 0 := by
      intro u hu
      have hc2 : ContDiffAt ℝ 2 (cplx ρ₁) (embedSubspace J u) :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth).of_le (by simp)).contDiffAt
          Filter.univ_mem
      have hcomp : cplx ψ = cplx ρ₁ ∘ ⇑(embedSubspace J) := rfl
      rw [hcomp, leviAt_comp_holomorphic isOpen_univ (embedSubspace J).differentiable.differentiableOn
        (Set.mem_univ u) hc2 (G.E0 u) (G.E0 u), (embedSubspace J).fderiv]
      have huM' : embedSubspace J u ∈ M' := (step1.1 u).mp hu
      have hE0_eq : (embedSubspace J) (G.E0 u) =
          fieldLnPrime B.toBoundaryData Λ.recip L_n (embedSubspace J u) :=
        (hL'_E0 u huM').symm
      rw [hE0_eq]
      exact (hBp_on_M' (embedSubspace J u) huM').1
    have hψ_span : Catlin.C84.realTangent G.M 0 =
        Submodule.span ℝ
          ((fun B : CVField J.card => B.hol 0) ''
            DF78.iteratedBrackets
              ({DF78.reField G.E0, DF78.imField G.E0} : Set (CVField J.card))) := by
      let Φ := mapPhi B.toBoundaryData Λ.recip L_n
      let Ψ := mapPhiInv B.toBoundaryData Λ.recip L_n
      let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
      have hrecip_pos : ∀ j : Fin n, 0 < Λ.recip j :=
        Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite
      have hOrbit : Nonempty (OrbitData Λ.recip L_n) :=
        nonempty_orbitData_of_isCodimOneField hLn.toIsCodimOneField
      have hBi : IsBiholomorphOn Φ Set.univ Set.univ :=
        isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
      have hBiΨ : IsBiholomorphOn Ψ Set.univ Set.univ :=
        isBiholomorphOn_mapPhiInv B.toBoundaryData Λ.recip L_n
      have hΦ0 : Φ 0 = 0 := mapPhi_zero B.toBoundaryData hrecip_pos L_n
      have hΨ0 : Ψ 0 = 0 := mapPhiInv_zero B.toBoundaryData hrecip_pos L_n
      have hL_sm : ContDiffOn ℝ ∞ L_n Set.univ := hLn.toIsCodimOneField.contDiff_L.contDiffOn
      have hdim_le : orbitDim L_n ≤ 2 * n := orbitDim_le_two_mul L_n
      have hL'_sm : ContDiffOn ℝ ∞ L'_n Set.univ := by
        have hlast_ge : 1 ≤ (⟨n - 1, hT.hv⟩ : Fin n).val := by dsimp; omega
        have hmem := hBp1.2.2.1 ⟨n - 1, hT.hv⟩ hlast_ge
        rw [fieldLPrime_last B.hn B.toBoundaryData Λ.recip L_n] at hmem
        rw [VField.contDiffOn_iff_coeff]
        intro k
        obtain ⟨p, _, hp⟩ := hmem k
        rw [hp]
        exact (IsCodimOneField.contDiff_polyToFn p).contDiffOn
      have hL_pull : L_n = VField.pullback Ψ L'_n := by
        funext w
        exact (VField.pullback_inv_cancel isOpen_univ isOpen_univ
          hBiΨ.differentiableOn hBi.differentiableOn (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)
          (fun z _ => mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z)
          (fun y _ => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y) L_n (Set.mem_univ w)).symm
      have hRT_M : realTangent (orbitM Λ.recip L_n) 0 =
          Submodule.span ℝ ((fun B : CVField n => B.hol 0) ''
            DF78.iteratedBrackets ({DF78.reField L_n, DF78.imField L_n} : Set (CVField n))) :=
        (realTangent_orbitM_eq_bracketSpanAt hOrbit (zero_mem_orbitM Λ.recip L_n)).trans
          (bracketSpanAt_eq_df78_iteratedBrackets hLn.toIsCodimOneField 0)
      have hRT_M' : realTangent M' 0 =
          Submodule.span ℝ ((fun B : CVField n => B.hol 0) ''
            DF78.iteratedBrackets ({DF78.reField L'_n, DF78.imField L'_n} : Set (CVField n))) := by
        let T : Cn n →L[ℝ] Cn n := (fderiv ℂ Φ 0).restrictScalars ℝ
        have hBij0 : Function.Bijective T := hBi.bijective_fderiv (Set.mem_univ 0)
        have hΦ_at : DifferentiableAt ℂ Φ 0 := hBi.differentiableOn.differentiableAt Filter.univ_mem
        have hΨ_at : DifferentiableAt ℂ Ψ 0 := hBiΨ.differentiableOn.differentiableAt Filter.univ_mem
        have hcomp1 : (fderiv ℂ Φ 0).comp (fderiv ℂ Ψ 0) = ContinuousLinearMap.id ℂ (Cn n) := by
          have hΦ_hd : HasFDerivAt Φ (fderiv ℂ Φ 0) (Ψ 0) := by rw [hΨ0]; exact hΦ_at.hasFDerivAt
          have hcomp_hd := hΦ_hd.comp 0 hΨ_at.hasFDerivAt
          have hcomp_id : Φ ∘ Ψ = id := funext (mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n)
          rw [hcomp_id] at hcomp_hd
          exact hcomp_hd.unique (hasFDerivAt_id 0)
        have hcomp2 : (fderiv ℂ Ψ 0).comp (fderiv ℂ Φ 0) = ContinuousLinearMap.id ℂ (Cn n) := by
          have hΨ_hd : HasFDerivAt Ψ (fderiv ℂ Ψ 0) (Φ 0) := by rw [hΦ0]; exact hΨ_at.hasFDerivAt
          have hcomp_hd := hΨ_hd.comp 0 hΦ_at.hasFDerivAt
          have hcomp_id : Ψ ∘ Φ = id := funext (mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n)
          rw [hcomp_id] at hcomp_hd
          exact hcomp_hd.unique (hasFDerivAt_id 0)
        have hclm_Ψ : clmInv (fderiv ℂ Ψ 0) = fderiv ℂ Φ 0 :=
          (clmInv_eq_of_comp_eq_id hcomp1 hcomp2).2
        let S : Set (Cn n) := (fun B : CVField n => B.hol 0) ''
          DF78.iteratedBrackets ({DF78.reField L_n, DF78.imField L_n} : Set (CVField n))
        let S' : Set (Cn n) := (fun B : CVField n => B.hol 0) ''
          DF78.iteratedBrackets ({DF78.reField L'_n, DF78.imField L'_n} : Set (CVField n))
        have hTS' : T '' S' = S := by
          ext u
          constructor
          · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
            have hpb := (pullback_mem_iteratedBrackets hBiΨ hL'_sm hL_pull hB').2
            refine ⟨CVField.pullback Ψ B', hpb, ?_⟩
            change clmInv (fderiv ℂ Ψ 0) (B'.hol (Ψ 0)) = fderiv ℂ Φ 0 (B'.hol 0)
            rw [hΨ0, hclm_Ψ]
          · rintro ⟨B, hB, rfl⟩
            have hpb := (pullback_mem_iteratedBrackets hBi hL_sm rfl hB).2
            refine ⟨(CVField.pullback Φ B).hol 0, ⟨CVField.pullback Φ B, hpb, rfl⟩, ?_⟩
            change fderiv ℂ Φ 0 (clmInv (fderiv ℂ Φ 0) (B.hol (Φ 0))) = B.hol 0
            rw [hΦ0, apply_clmInv (hBi.bijective_fderiv (Set.mem_univ 0))]
        ext v
        have hmem_pre : v ∈ realTangent M' 0 ↔ T v ∈ realTangent (orbitM Λ.recip L_n) 0 := by
          have h1 := mem_realTangent_preimage_iff hBi hBiΨ
            (mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n)
            (mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n)
            (M := orbitM Λ.recip L_n) (w := 0) v
          simpa [M', orbitMPrime, hΦ0, T] using h1
        rw [hmem_pre, hRT_M]
        change T v ∈ Submodule.span ℝ S ↔ v ∈ Submodule.span ℝ S'
        rw [← hTS']
        change T.toLinearMap v ∈ Submodule.span ℝ (⇑T.toLinearMap '' S') ↔ v ∈ Submodule.span ℝ S'
        rw [← Submodule.map_span, Submodule.mem_map]
        exact ⟨fun ⟨w, hw, hweq⟩ => (hBij0.1 hweq) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
      have hM'_sub : IsEmbeddedSubmanifold M' :=
        isEmbeddedSubmanifold_preimage_biholomorphOn hBi (isEmbeddedSubmanifold_orbitM Λ.recip L_n)
      let Etilde : VField n := fun w => embedSubspace J (G.E0 (restrictSubspace J w))
      have hEtilde_sm : ContDiffOn ℝ ∞ Etilde Set.univ := by
        have hπ : ContDiffOn ℝ ∞ (restrictSubspace J : Cn n → Cn J.card) Set.univ :=
          ((restrictSubspace J).restrictScalars ℝ).contDiff.contDiffOn
        have hι : ContDiffOn ℝ ∞ (embedSubspace J : Cn J.card → Cn n) Set.univ :=
          ((embedSubspace J).restrictScalars ℝ).contDiff.contDiffOn
        exact hι.comp (G.contDiffOn_E0.comp hπ (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
      have hL'_eq_Etilde : ∀ w ∈ M', L'_n w = Etilde w := by
        intro w hw
        have hw_step := step1.2 w hw
        have hE0 := hL'_E0 (restrictSubspace J w) (by rw [hw_step.2]; exact hw)
        change L'_n (embedSubspace J (restrictSubspace J w)) =
          embedSubspace J (G.E0 (restrictSubspace J w)) at hE0
        rwa [hw_step.2] at hE0
      have h0M' : (0 : Cn n) ∈ M' :=
        zero_mem_orbitMPrime B.toBoundaryData hrecip_pos L_n
      have hcongr := iteratedBrackets_hol_congr_on hM'_sub hL'_sm hEtilde_sm hL'_tan hL'_eq_Etilde h0M'
      let genG : Bool → CVField J.card :=
        fun b => if b then DF78.imField G.E0 else DF78.reField G.E0
      let genV : Bool → CVField n :=
        fun b => if b then DF78.imField Etilde else DF78.reField Etilde
      have hlift_gen : ∀ (bs : _root_.List Bool) (y : Bool),
          (DF78.rightBracket (bs.map genG) (genG y)).SmoothOn Set.univ ∧
          DF78.IsRealField (DF78.rightBracket (bs.map genG) (genG y)) ∧
          DF78.rightBracket (bs.map genV) (genV y) =
            liftCV J (DF78.rightBracket (bs.map genG) (genG y)) := by
        intro bs y
        induction bs with
        | nil =>
          cases y
          · exact ⟨DF78.smoothOn_reField G.contDiffOn_E0, rfl, (liftCV_reField J G.E0).symm⟩
          · exact ⟨DF78.smoothOn_imField G.contDiffOn_E0, rfl, (liftCV_imField J G.E0).symm⟩
        | cons b bs ih =>
          obtain ⟨hB_sm, hB_real, hB_eq⟩ := ih
          have hg_sm : (genG b).SmoothOn Set.univ := by
            cases b
            · exact DF78.smoothOn_reField G.contDiffOn_E0
            · exact DF78.smoothOn_imField G.contDiffOn_E0
          have hg_real : DF78.IsRealField (genG b) := by cases b <;> rfl
          have hg_eq : genV b = liftCV J (genG b) := by
            cases b
            · exact (liftCV_reField J G.E0).symm
            · exact (liftCV_imField J G.E0).symm
          refine ⟨bracket_smoothOn_univ hg_sm hB_sm, DF78.IsRealField.bracket hg_real hB_real, ?_⟩
          simp only [_root_.List.map_cons, DF78.rightBracket_cons]
          rw [hg_eq, hB_eq, liftCV_bracket J hg_sm hB_sm hg_real hB_real]
      have hlistG : ∀ Xs : _root_.List (CVField J.card),
          (∀ X ∈ Xs, X ∈ ({DF78.reField G.E0, DF78.imField G.E0} : Set (CVField J.card))) →
          ∃ bs : _root_.List Bool, Xs = bs.map genG := by
        intro Xs
        induction Xs with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons X Xs ih =>
          intro hXs
          obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
          rcases hXs X _root_.List.mem_cons_self with rfl | rfl
          · exact ⟨false :: bs, by simp [genG, hbs]⟩
          · exact ⟨true :: bs, by simp [genG, hbs]⟩
      have hlistV : ∀ Xs : _root_.List (CVField n),
          (∀ X ∈ Xs, X ∈ ({DF78.reField Etilde, DF78.imField Etilde} : Set (CVField n))) →
          ∃ bs : _root_.List Bool, Xs = bs.map genV := by
        intro Xs
        induction Xs with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons X Xs ih =>
          intro hXs
          obtain ⟨bs, hbs⟩ := ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
          rcases hXs X _root_.List.mem_cons_self with rfl | rfl
          · exact ⟨false :: bs, by simp [genV, hbs]⟩
          · exact ⟨true :: bs, by simp [genV, hbs]⟩
      let S_G : Set (Cn J.card) := (fun B : CVField J.card => B.hol 0) ''
        DF78.iteratedBrackets ({DF78.reField G.E0, DF78.imField G.E0} : Set (CVField J.card))
      let S_V : Set (Cn n) := (fun B : CVField n => B.hol 0) ''
        DF78.iteratedBrackets ({DF78.reField Etilde, DF78.imField Etilde} : Set (CVField n))
      have hSV_eq : S_V = ⇑((embedSubspace J).toLinearMap.restrictScalars ℝ) '' S_G := by
        ext v
        constructor
        · rintro ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
          obtain ⟨bs, rfl⟩ := hlistV Xs hXs
          obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = genV y := by
            rcases hY with rfl | rfl
            · exact ⟨false, rfl⟩
            · exact ⟨true, rfl⟩
          have hbr := (hlift_gen bs y).2.2
          refine ⟨(DF78.rightBracket (bs.map genG) (genG y)).hol 0,
            ⟨DF78.rightBracket (bs.map genG) (genG y), ⟨bs.map genG, genG y, ?_, ?_, rfl⟩, rfl⟩, ?_⟩
          · intro X hX; rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩; cases b <;> simp [genG]
          · cases y <;> simp [genG]
          · change embedSubspace J ((DF78.rightBracket (bs.map genG) (genG y)).hol 0) = _
            rw [hbr]
            simp [liftCV]
        · rintro ⟨u, ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩, rfl⟩
          obtain ⟨bs, rfl⟩ := hlistG Xs hXs
          obtain ⟨y, rfl⟩ : ∃ y : Bool, Y = genG y := by
            rcases hY with rfl | rfl
            · exact ⟨false, rfl⟩
            · exact ⟨true, rfl⟩
          have hbr := (hlift_gen bs y).2.2
          refine ⟨DF78.rightBracket (bs.map genV) (genV y), ⟨bs.map genV, genV y, ?_, ?_, rfl⟩, ?_⟩
          · intro X hX; rcases _root_.List.mem_map.mp hX with ⟨b, _, rfl⟩; cases b <;> simp [genV]
          · cases y <;> simp [genV]
          · rw [hbr]
            simp [liftCV]
      have hRT_G_M' : ∀ v : Cn J.card,
          v ∈ realTangent G.M 0 ↔ embedSubspace J v ∈ realTangent M' 0 := by
        intro v
        have hemb0 : embedSubspace J (0 : Cn J.card) = 0 := map_zero _
        have hπ0 : restrictSubspace J (0 : Cn n) = 0 := map_zero _
        constructor
        · intro hv φ ⟨W, hW, h0W, hφ_sm, hφ_van⟩
          let φ' : Cn J.card → ℝ := φ ∘ ⇑(embedSubspace J)
          have hι_cont : Continuous (embedSubspace J : Cn J.card → Cn n) :=
            (embedSubspace J).continuous
          have hι_sm : ContDiffOn ℝ ∞ (embedSubspace J : Cn J.card → Cn n) Set.univ :=
            ((embedSubspace J).restrictScalars ℝ).contDiff.contDiffOn
          have hφ'_van : φ' ∈ localVanishingFns G.M 0 := by
            refine ⟨(embedSubspace J) ⁻¹' W, hW.preimage hι_cont, by simpa [hemb0] using h0W,
              hφ_sm.comp (hι_sm.mono (Set.subset_univ _)) (fun _ hz => hz), ?_⟩
            rintro u ⟨huG, huW⟩
            exact hφ_van (embedSubspace J u) ⟨(step1.1 u).mp huG, huW⟩
          have hφ_at : DifferentiableAt ℝ φ (embedSubspace J 0) := by
            rw [hemb0]
            exact (hφ_sm.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
          have hcomp : fderiv ℝ φ' 0 v = fderiv ℝ φ 0 (embedSubspace J v) := by
            have hc := (hφ_at.hasFDerivAt.comp 0
              ((embedSubspace J).restrictScalars ℝ).hasFDerivAt).fderiv
            rw [hemb0] at hc
            exact congrArg (fun T : Cn J.card →L[ℝ] ℝ => T v) hc
          rw [← hcomp]
          exact hv φ' hφ'_van
        · intro hv φ ⟨W, hW, h0W, hφ_sm, hφ_van⟩
          let φ' : Cn n → ℝ := φ ∘ ⇑(restrictSubspace J)
          have hπ_cont : Continuous (restrictSubspace J : Cn n → Cn J.card) :=
            (restrictSubspace J).continuous
          have hπ_sm : ContDiffOn ℝ ∞ (restrictSubspace J : Cn n → Cn J.card) Set.univ :=
            ((restrictSubspace J).restrictScalars ℝ).contDiff.contDiffOn
          have hφ'_van : φ' ∈ localVanishingFns M' 0 := by
            refine ⟨(restrictSubspace J) ⁻¹' W, hW.preimage hπ_cont, by simpa [hπ0] using h0W,
              hφ_sm.comp (hπ_sm.mono (Set.subset_univ _)) (fun _ hz => hz), ?_⟩
            rintro w ⟨hwM', hwW⟩
            exact hφ_van (restrictSubspace J w) ⟨(step1.2 w hwM').1, hwW⟩
          have hφ_at : DifferentiableAt ℝ φ (restrictSubspace J 0) := by
            rw [hπ0]
            exact (hφ_sm.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
          have hcomp : fderiv ℝ φ' 0 (embedSubspace J v) = fderiv ℝ φ 0 v := by
            have hc := (hφ_at.hasFDerivAt.comp 0
              ((restrictSubspace J).restrictScalars ℝ).hasFDerivAt).fderiv
            rw [hπ0] at hc
            have h1 := congrArg (fun T : Cn n →L[ℝ] ℝ => T (embedSubspace J v)) hc
            simpa [restrictSubspace_embedSubspace] using h1
          rw [← hcomp]
          exact hv φ' hφ'_van
      have hinj : Function.Injective ((embedSubspace J).toLinearMap.restrictScalars ℝ) := by
        intro u₁ u₂ h
        have := congrArg (restrictSubspace J) h
        simpa [restrictSubspace_embedSubspace] using this
      apply Submodule.map_injective_of_injective hinj
      rw [Submodule.map_span, ← hSV_eq, ← hcongr, ← hRT_M']
      ext w
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (hRT_G_M' u).mp hu
      · intro hw
        have hwV : w ∈ coordSubspace J := by
          intro j hj
          let φ₁ : Cn n → ℝ := fun z => (z j).re
          let φ₂ : Cn n → ℝ := fun z => (z j).im
          let L₁ : Cn n →L[ℝ] ℝ :=
            Complex.reCLM.comp ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
          let L₂ : Cn n →L[ℝ] ℝ :=
            Complex.imCLM.comp ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
          have hφ₁_van : φ₁ ∈ localVanishingFns M' 0 := by
            refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, L₁.contDiff.contDiffOn, fun z hz => ?_⟩
            have hzN : z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hz.1
            simp [φ₁, hzN.1 j hj]
          have hφ₂_van : φ₂ ∈ localVanishingFns M' 0 := by
            refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, L₂.contDiff.contDiffOn, fun z hz => ?_⟩
            have hzN : z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hz.1
            simp [φ₂, hzN.1 j hj]
          have hre0 : (w j).re = 0 := by
            have h0 := hw φ₁ hφ₁_van
            change fderiv ℝ L₁ 0 w = 0 at h0
            simpa [L₁.fderiv, L₁] using h0
          have him0 : (w j).im = 0 := by
            have h0 := hw φ₂ hφ₂_van
            change fderiv ℝ L₂ 0 w = 0 at h0
            simpa [L₂.fderiv, L₂] using h0
          exact Complex.ext hre0 him0
        have hemb : embedSubspace J (restrictSubspace J w) = w :=
          (embedSubspace_restrictSubspace J w).trans (projSubspace_eq_self_of_mem hwV)
        refine ⟨restrictSubspace J w, (hRT_G_M' _).mpr (hemb.symm ▸ hw), hemb⟩
    exact ⟨hψ_poly, hψ_psh, hψ_van, hψ_levi, hψ_span⟩
  -- Step 3: DF78 Prop. 4 gives ψ ≡ 0; DF78 null-diag concludes for V and R.
  have step3 : ∀ u : Cn J.card, ψ u = 0 :=
    DF78.prop4 G step2.1 step2.2.1 step2.2.2.1 step2.2.2.2.1 step2.2.2.2.2
  have h1_V : ∀ w ∈ subspaceV Λ.recip L_n, ρ₁ w = 0 := by
    intro w hw
    have hw_eq : embedSubspace J (restrictSubspace J w) = w :=
      (embedSubspace_restrictSubspace J w).trans (projSubspace_eq_self_of_mem hw)
    rw [← hw_eq]
    exact step3 (restrictSubspace J w)
  have h2_V : ∀ w ∈ subspaceV Λ.recip L_n, ∀ A : Cn n,
      (∀ j ∉ orbitIdxJ Λ.recip L_n, A j = 0) → A ∈ DF78.nullSpace ρ₁ w := by
    intro w hw A hA
    have hA_V : A ∈ coordSubspace J := hA
    have hw_eq : embedSubspace J (restrictSubspace J w) = w :=
      (embedSubspace_restrictSubspace J w).trans (projSubspace_eq_self_of_mem hw)
    have hA_eq : embedSubspace J (restrictSubspace J A) = A :=
      (embedSubspace_restrictSubspace J A).trans (projSubspace_eq_self_of_mem hA_V)
    let u : Cn J.card := restrictSubspace J w
    let v : Cn J.card := restrictSubspace J A
    have hψ_cplx0 : cplx ψ = (0 : Cn J.card → ℂ) := by
      funext y
      simp [cplx, step3 y]
    have hcomp : cplx ψ = cplx ρ₁ ∘ ⇑(embedSubspace J) := rfl
    have hρ₁_cplx_smooth : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth
    have hdAt : dAt (cplx ρ₁) w A = 0 := by
      have hdiff : DifferentiableAt ℝ (cplx ρ₁) (embedSubspace J u) :=
        (hρ₁_cplx_smooth.contDiffAt Filter.univ_mem).differentiableAt (by simp)
      have hchain := dAt_comp_holomorphic hdiff
        ((embedSubspace J).differentiable.differentiableAt) v
      rw [← hcomp, hψ_cplx0] at hchain
      have hd0 : dAt (0 : Cn J.card → ℂ) u v = 0 := by
        simp [dAt_def, dz, dzDir]
      rw [(embedSubspace J).fderiv, hw_eq, hA_eq] at hchain
      exact hchain.symm.trans hd0
    have hlevi : leviAt (cplx ρ₁) w A A = 0 := by
      have hc2 : ContDiffAt ℝ 2 (cplx ρ₁) (embedSubspace J u) :=
        (hρ₁_cplx_smooth.of_le (by simp)).contDiffAt Filter.univ_mem
      have hchain := leviAt_comp_holomorphic isOpen_univ
        (embedSubspace J).differentiable.differentiableOn (Set.mem_univ u) hc2 v v
      rw [← hcomp, hψ_cplx0] at hchain
      have hdzbar0 : ∀ k : Fin J.card, dzbar k (0 : Cn J.card → ℂ) = 0 := by
        intro k
        funext y
        simp [dzbar, dzbarDir]
      have hlevi0 : leviAt (0 : Cn J.card → ℂ) u v v = 0 := by
        simp [leviAt_def, hdzbar0, dz, dzDir]
      rw [(embedSubspace J).fderiv, hw_eq, hA_eq] at hchain
      exact hchain.symm.trans hlevi0
    exact ((DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ w) A).1).mpr
      ⟨hdAt, hlevi⟩
  have h3_R : ∀ w ∈ axisR Λ.recip L_n,
      Cn.e (orbitFirstIdx B.hn Λ.recip L_n) ∈ DF78.nullSpace ρ₁ w := by
    intro w hw
    refine h2_V w (axisR_subset_subspaceV Λ.recip L_n hw)
      (Cn.e (orbitFirstIdx B.hn Λ.recip L_n)) fun j hj => ?_
    have hj_ne : j ≠ orbitFirstIdx B.hn Λ.recip L_n :=
      fun heq => hj (heq ▸ orbitFirstIdx_mem B.hn Λ.recip L_n)
    simp [hj_ne]
  exact ⟨h1_V, h2_V, h3_R⟩

end Catlin.C84.W3
