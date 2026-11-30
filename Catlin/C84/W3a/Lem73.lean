import Mathlib
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W3a.Lem71
import Catlin.C84.W3a.Lem72
import Catlin.C84.W3a.WeightVars
import Catlin.Cited.LinearOdeUniqueness
import Catlin.Cited.TangentDerivative
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.Pullback
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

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
        (W3.contDiff_mvPolyEval p).contDiffAt.differentiableAt (by simp)
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (W3.contDiff_mvPolyEval q).contDiffAt.differentiableAt (by simp)
      rw [ha, fderiv_fun_add hdp hdq]
      simp only [add_apply, hp, hq, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X q j hq =>
      have hm : (fun y : Fin k → ℝ => MvPolynomial.eval y (q * MvPolynomial.X j)) =
          fun y => MvPolynomial.eval y q * y j :=
        funext fun y => by simp
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (W3.contDiff_mvPolyEval q).contDiffAt.differentiableAt (by simp)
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
    fderiv ℝ (W3.realPolyEval P) z v =
      ∑ r : Fin (2 * n), W3.realCoord r v * W3.realPolyEval (MvPolynomial.pderiv r P) z := by
  have heq : W3.realPolyEval P = (fun y : Fin (2 * n) → ℝ => MvPolynomial.eval y P) ∘
      ⇑(W3.realCoordsCLM (n := n)) :=
    funext fun u => by simp [W3.realPolyEval]
  have hd : DifferentiableAt ℝ (fun y : Fin (2 * n) → ℝ => MvPolynomial.eval y P)
      (W3.realCoordsCLM z) :=
    (W3.contDiff_mvPolyEval P).contDiffAt.differentiableAt (by simp)
  have hcomp := (hd.hasFDerivAt.comp z (W3.realCoordsCLM (n := n)).hasFDerivAt).fderiv
  rw [heq, hcomp]
  simp only [ContinuousLinearMap.comp_apply, W3.realCoordsCLM_apply]
  exact fderiv_mvPoly_eval P (W3.realCoords z) (W3.realCoords v)

private theorem bracket_realPoly {n : ℕ}
    {X Y : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ} {CX CY : CVField n}
    (hXbar : CX.bar = CX.hol) (hYbar : CY.bar = CY.hol)
    (hXeq : ∀ z q, W3.realCoord q (CX.hol z) = W3.realPolyEval (X q) z)
    (hYeq : ∀ z q, W3.realCoord q (CY.hol z) = W3.realPolyEval (Y q) z) :
    (CX.bracket CY).bar = (CX.bracket CY).hol ∧
      ∀ z q, W3.realCoord q ((CX.bracket CY).hol z) =
        W3.realPolyEval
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
  have hXhol : CX.hol = fun w => W3.ofRealCoords (fun r => W3.realPolyEval (X r) w) := by
    funext w
    apply W3.realCoord_ext
    intro r
    simp [hXeq w r]
  have hYhol : CY.hol = fun w => W3.ofRealCoords (fun r => W3.realPolyEval (Y r) w) := by
    funext w
    apply W3.realCoord_ext
    intro r
    simp [hYeq w r]
  have hXsm : ContDiff ℝ ∞ CX.hol := by
    rw [hXhol]
    exact W3.contDiff_ofRealCoords.comp (contDiff_pi.mpr fun r => W3.contDiff_realPolyEval (X r))
  have hYsm : ContDiff ℝ ∞ CY.hol := by
    rw [hYhol]
    exact W3.contDiff_ofRealCoords.comp (contDiff_pi.mpr fun r => W3.contDiff_realPolyEval (Y r))
  let k : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
  have hXcoeff_diff : DifferentiableAt ℝ (CX.coeff k) z :=
    (((VField.contDiffOn_iff_coeff CX.hol Set.univ).mp hXsm.contDiffOn) k).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ z)) |>.differentiableAt (by simp)
  have hYcoeff_diff : DifferentiableAt ℝ (CY.coeff k) z :=
    (((VField.contDiffOn_iff_coeff CY.hol Set.univ).mp hYsm.contDiffOn) k).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ z)) |>.differentiableAt (by simp)
  have hre_apply : ∀ (A B : CVField n) (Bpoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
      A.bar = A.hol → (∀ w r, W3.realCoord r (B.hol w) = W3.realPolyEval (Bpoly r) w) →
      DifferentiableAt ℝ (B.coeff k) z →
      (A.apply (B.coeff k) z).re =
        fderiv ℝ (W3.realPolyEval (Bpoly ⟨2 * k.val, by have := k.isLt; omega⟩)) z (A.hol z) := by
    intro A B Bpoly hAbar hBeq hBdiff
    rw [W3.apply_eq_fderiv_of_bar_eq_hol hAbar]
    have hcomp := (Complex.reCLM.hasFDerivAt.comp z hBdiff.hasFDerivAt).fderiv
    have hfun : (Complex.reCLM ∘ B.coeff k) =
        W3.realPolyEval (Bpoly ⟨2 * k.val, by have := k.isLt; omega⟩) := by
      funext w
      simpa [Function.comp_apply, CVField.coeff, VField.coeff, W3.realCoord_even] using
        hBeq w ⟨2 * k.val, by have := k.isLt; omega⟩
    rw [← hfun]
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (A.hol z)) hcomp.symm
  have him_apply : ∀ (A B : CVField n) (Bpoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
      A.bar = A.hol → (∀ w r, W3.realCoord r (B.hol w) = W3.realPolyEval (Bpoly r) w) →
      DifferentiableAt ℝ (B.coeff k) z →
      (A.apply (B.coeff k) z).im =
        fderiv ℝ (W3.realPolyEval (Bpoly ⟨2 * k.val + 1, by have := k.isLt; omega⟩)) z (A.hol z) := by
    intro A B Bpoly hAbar hBeq hBdiff
    rw [W3.apply_eq_fderiv_of_bar_eq_hol hAbar]
    have hcomp := (Complex.imCLM.hasFDerivAt.comp z hBdiff.hasFDerivAt).fderiv
    have hfun : (Complex.imCLM ∘ B.coeff k) =
        W3.realPolyEval (Bpoly ⟨2 * k.val + 1, by have := k.isLt; omega⟩) := by
      funext w
      simpa [Function.comp_apply, CVField.coeff, VField.coeff, W3.realCoord_odd] using
        hBeq w ⟨2 * k.val + 1, by have := k.isLt; omega⟩
    rw [← hfun]
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (A.hol z)) hcomp.symm
  have hqlt := q.isLt
  by_cases hpar : q.val % 2 = 0
  · have hq : q = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hq, W3.realCoord_even]
    change ((CX.bracket CY).coeff k z).re = _
    rw [CVField.bracket_coeff, Complex.sub_re,
      hre_apply CX CY Y hXbar hYeq hYcoeff_diff,
      hre_apply CY CX X hYbar hXeq hXcoeff_diff,
      fderiv_realPolyEval, fderiv_realPolyEval]
    simp only [hXeq, hYeq, ← hq, W3.realPolyEval, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]
  · have hq : q = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hq, W3.realCoord_odd]
    change ((CX.bracket CY).coeff k z).im = _
    rw [CVField.bracket_coeff, Complex.sub_im,
      him_apply CX CY Y hXbar hYeq hYcoeff_diff,
      him_apply CY CX X hYbar hXeq hXcoeff_diff,
      fderiv_realPolyEval, fderiv_realPolyEval]
    simp only [hXeq, hYeq, ← hq, W3.realPolyEval, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]

private theorem nonempty_orbitData_of_isCodimOneField {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) : Nonempty (W3.OrbitData μ L_n) := by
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
  let Λ' : Fin (2 * n) → ℝ := fun q => 1 / W3.doubledRecip μ q
  have hΛ'_pos : ∀ q : Fin (2 * n), 0 < Λ' q :=
    fun q => one_div_pos.mpr (W3.doubledRecip_pos h.μ_pos q)
  have hΛ'_mono : Monotone Λ' := fun q₁ q₂ hle =>
    one_div_le_one_div_of_le (W3.doubledRecip_pos h.μ_pos q₂) (W3.antitone_doubledRecip h.μ_anti hle)
  have hΛ'_top :
      Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 2, by omega⟩).1) =
        Λ' (((Finset.univ : Finset (Fin (2 * n))).orderIsoOfFin hcard ⟨2 * n - 1, by omega⟩).1) := by
    rw [hqp, hql]
    simp only [Λ']
    rw [W3.doubledRecip_penult_eq_last hn μ]
  have hrecip' : (fun r : Fin (2 * n) => 1 / Λ' r) = W3.doubledRecip μ :=
    funext fun r => one_div_one_div (W3.doubledRecip μ r)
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
  have hX₁_eval : ∀ z q, W3.realCoord q ((W3.fieldX1 L_n).hol z) = W3.realPolyEval (X₁ q) z := by
    intro z q
    by_cases h1 : q = qPenult
    · subst h1
      simp only [X₁, ↓reduceDIte, W3.realPolyEval, map_one]
      exact (hx1.1 z).1
    · by_cases h2 : q = qLast
      · subst h2
        simp only [X₁, hne_pl.symm, ↓reduceDIte, W3.realPolyEval, map_zero]
        exact (hx1.1 z).2
      · have hqlt : q.val < 2 * n - 2 := by
          have := q.isLt
          have hne1 : q.val ≠ 2 * n - 2 := fun hv => h1 (Fin.ext hv)
          have hne2 : q.val ≠ 2 * n - 1 := fun hv => h2 (Fin.ext hv)
          omega
        simp only [X₁, h1, h2, ↓reduceDIte]
        exact (Classical.choose_spec (hx1.2 q hqlt)).2 z
  have hX₂_eval : ∀ z q, W3.realCoord q ((W3.fieldX2 L_n).hol z) = W3.realPolyEval (X₂ q) z := by
    intro z q
    by_cases h1 : q = qPenult
    · subst h1
      simp only [X₂, ↓reduceDIte, W3.realPolyEval, map_zero]
      exact (hx2.1 z).1
    · by_cases h2 : q = qLast
      · subst h2
        simp only [X₂, hne_pl.symm, ↓reduceDIte, W3.realPolyEval, map_one]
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
  have hhomog : ∀ q, MvPolynomial.IsWeightedHomogeneous (W3.doubledRecip μ) (hPoly q)
      (W3.doubledRecip μ q) := fun q => by
    have := (hvars_homog q).2
    rwa [hrecip'] at this
  dsimp only at hrest
  rcases hrest with ⟨_, _, _, hZ_comb71, _, hZ_kron71, _, hspan71⟩
  let eReal : Cn n ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    { toLinearEquiv :=
        { toFun := fun z => (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm (W3.realCoords z)
          invFun := fun x => W3.ofRealCoords ((WithLp.equiv 2 (Fin (2 * n) → ℝ)) x)
          left_inv := fun z => W3.ofRealCoords_realCoords z
          right_inv := fun x => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            simp
          map_add' := fun z w => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            funext q
            simp [W3.realCoord_add]
          map_smul' := fun c z => by
            apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
            funext q
            simp [W3.realCoord_smul] }
      continuous_toFun :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n) => ℝ)).comp W3.contDiff_realCoords.continuous
      continuous_invFun :=
        W3.contDiff_ofRealCoords.continuous.comp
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
  have hM_eq : M71 = eReal '' Set.range (W3.polyRealMap hPoly) := by
    ext y
    constructor
    · rintro ⟨xI, rfl⟩
      refine ⟨W3.polyRealMap hPoly (embedI xI), ⟨embedI xI, rfl⟩, ?_⟩
      apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
      funext q
      simp [eReal, hMap]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      let xI : EuclideanSpace ℝ DomI := toVecI (fun i => x i.1)
      refine ⟨xI, ?_⟩
      apply (WithLp.equiv 2 (Fin (2 * n) → ℝ)).injective
      funext q
      have hem : embedI xI = W3.maskCoords I x := by
        funext r
        by_cases hr : r ∈ I <;> simp [embedI, coordsI, xI, toVecI, W3.maskCoords, hr]
      simp [eReal, hMap, hem, W3.eval_maskCoords_eq (hvars q)]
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
          B ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n} ∧
          B.bar = B.hol ∧
          ∀ z q, W3.realCoord q (B.hol z) =
            W3.realPolyEval (Xs.foldr polyBracket Y q) z := by
    intro Xs Y hXs hY
    induction Xs with
    | nil =>
        rcases hY with rfl | rfl
        · exact ⟨W3.fieldX1 L_n, W3.mem_rightBrackets_of_mem (by simp), rfl, hX₁_eval⟩
        · exact ⟨W3.fieldX2 L_n, W3.mem_rightBrackets_of_mem (by simp), rfl, hX₂_eval⟩
    | cons X Xs ih =>
        have hX : X = X₁ ∨ X = X₂ := hXs X _root_.List.mem_cons_self
        have hXs' : ∀ Z ∈ Xs, Z = X₁ ∨ Z = X₂ :=
          fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
        obtain ⟨B', hB'_mem, hB'_bar, hB'_eq⟩ := ih hXs'
        rcases hX with rfl | rfl
        · have hmem : (W3.fieldX1 L_n).bracket B' ∈
              W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n} :=
            W3.bracket_mem_rightBrackets (by simp) hB'_mem
          obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hB'_bar hX₁_eval hB'_eq
          exact ⟨(W3.fieldX1 L_n).bracket B', hmem, hbar, heq⟩
        · have hmem : (W3.fieldX2 L_n).bracket B' ∈
              W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n} :=
            W3.bracket_mem_rightBrackets (by simp) hB'_mem
          obtain ⟨hbar, heq⟩ := bracket_realPoly rfl hB'_bar hX₂_eval hB'_eq
          exact ⟨(W3.fieldX2 L_n).bracket B', hmem, hbar, heq⟩
  have hcv_to_poly :
      ∀ B ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n},
        ∃ (Xs : _root_.List (Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ))
          (Y : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ),
          (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ (Y = X₁ ∨ Y = X₂) ∧
          B.bar = B.hol ∧
          ∀ z q, W3.realCoord q (B.hol z) =
            W3.realPolyEval (Xs.foldr polyBracket Y q) z := by
    refine W3.rightBrackets_ind (fun Y hY => ?_) (fun X hX B hB ih => ?_)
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
  have hbtan : ∀ B ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n},
      ∀ z ∈ Set.range (W3.polyRealMap hPoly),
        B.hol z ∈ realTangent (Set.range (W3.polyRealMap hPoly)) z := by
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
      simpa [eReal, W3.realPolyEval] using hBeq z q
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
      { hol := fun z => W3.ofRealCoords (fun q => W3.realPolyEval (Z_poly i q) z)
        bar := fun z => W3.ofRealCoords (fun q => W3.realPolyEval (Z_poly i q) z) }
    else W3.zeroCVField
  have hZout : ∀ q ∉ I, Z_cv q = W3.zeroCVField := fun q hq => by simp [Z_cv, hq]
  have hZcomb : ∀ i ∈ I, W3.InRealPolyBracketModule {W3.fieldX1 L_n, W3.fieldX2 L_n} (Z_cv i) := by
    intro i hi
    obtain ⟨k, f, B_poly, hB_poly, hsum⟩ := hZ_comb71 i hi
    have hcv_each : ∀ r : Fin k, ∃ B_cv : CVField n,
        B_cv ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n} ∧
        B_cv.bar = B_cv.hol ∧
        ∀ z q, W3.realCoord q (B_cv.hol z) = W3.realPolyEval (B_poly r q) z := by
      intro r
      obtain ⟨Xs, Y, hXs, hY, hEq⟩ := hB_poly r
      rw [hEq]
      exact hpoly_to_cv Xs Y hXs hY
    let B_cv : Fin k → CVField n := fun r => Classical.choose (hcv_each r)
    refine ⟨k, f, B_cv, fun r => (Classical.choose_spec (hcv_each r)).1, fun z => ?_⟩
    have hhol : (Z_cv i).hol z = ∑ r : Fin k, W3.realPolyEval (f r) z • (B_cv r).hol z := by
      apply W3.realCoord_ext
      intro q
      simp only [Z_cv, hi, ↓reduceIte, W3.realCoord_ofRealCoords, W3.realPolyEval, hsum q,
        map_sum, map_mul]
      have hcoord_sum : ∀ (s : Finset (Fin k)) (v : Fin k → Cn n),
          W3.realCoord q (∑ r ∈ s, v r) = ∑ r ∈ s, W3.realCoord q (v r) := by
        intro s v
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, W3.realCoord_add, ih]
      rw [hcoord_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [W3.realCoord_smul, (Classical.choose_spec (hcv_each r)).2.2 z q]
      rfl
    have hbar : (Z_cv i).bar z = ∑ r : Fin k, W3.realPolyEval (f r) z • (B_cv r).bar z := by
      have heqZ : (Z_cv i).bar z = (Z_cv i).hol z := by simp [Z_cv, hi]
      rw [heqZ, hhol]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(Classical.choose_spec (hcv_each r)).2.1]
    exact ⟨hhol, hbar⟩
  have hZkron : ∀ i ∈ I, ∀ i' ∈ I, ∀ z ∈ Set.range (W3.polyRealMap hPoly),
      W3.realCoord i' ((Z_cv i).hol z) = if i = i' then 1 else 0 := by
    intro i hi i' hi' z hz
    have hz71 : eReal z ∈ M71 := by
      rw [hM_eq]
      exact ⟨z, hz, rfl⟩
    simp only [Z_cv, hi, ↓reduceIte, W3.realCoord_ofRealCoords, W3.realPolyEval]
    simpa [eReal] using hZ_kron71 i hi i' hi' (eReal z) hz71
  exact ⟨W3.OrbitData.ofPosRecip hn h.μ_pos I hpen hlast hPoly hvars hid hhomog hbtan
    Z_cv hZout hZcomb hZkron⟩

private theorem fieldX1_smoothOn {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) : (W3.fieldX1 L_n).SmoothOn Set.univ :=
  ⟨h.contDiff_L.contDiffOn, h.contDiff_L.contDiffOn⟩

private theorem fieldX2_smoothOn {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) : (W3.fieldX2 L_n).SmoothOn Set.univ := by
  have hsm : ContDiff ℝ ∞ (Complex.I • L_n) := contDiff_const.smul h.contDiff_L
  exact ⟨hsm.contDiffOn, hsm.contDiffOn⟩

private theorem rightBrackets_smoothOn {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) {B : CVField n}
    (hB : B ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n}) :
    B.SmoothOn Set.univ := by
  refine W3.rightBrackets_ind (P := fun Z => Z.SmoothOn Set.univ)
    (fun Y hY => ?_) (fun X hX B' _ ih => ?_) B hB
  · rcases hY with rfl | rfl
    · exact fieldX1_smoothOn h
    · exact fieldX2_smoothOn h
  · rcases hX with rfl | rfl
    · exact Catlin.Standard.Holomorphic.CVField.SmoothOn.bracket isOpen_univ (fieldX1_smoothOn h) ih
    · exact Catlin.Standard.Holomorphic.CVField.SmoothOn.bracket isOpen_univ (fieldX2_smoothOn h) ih

private theorem fieldX1_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) :
    W3.fieldX1 L_n ∈ HclassVF μ (μ ⟨n - 1, by have := h.hn; omega⟩) := by
  intro k
  rcases h.L_homog k with ⟨p, hp, hfn⟩
  refine ⟨⟨p, hp, hfn⟩, ⟨Poly.conjPoly p, Poly.IsHomog.conjPoly hp, ?_⟩⟩
  funext z
  simp only [W3.fieldX1, CVField.coeffBar, Poly.toFn_conjPoly]
  exact congrArg star (congrFun hfn z)

private theorem fieldX2_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) :
    W3.fieldX2 L_n ∈ HclassVF μ (μ ⟨n - 1, by have := h.hn; omega⟩) := by
  intro k
  rcases h.L_homog k with ⟨p, hp, hfn⟩
  refine ⟨⟨Complex.I • p, Hclass.smul Complex.I hp, ?_⟩,
    ⟨(-Complex.I) • Poly.conjPoly p, Hclass.smul (-Complex.I) (Poly.IsHomog.conjPoly hp), ?_⟩⟩
  · funext z
    change Complex.I * L_n.coeff k z = Poly.zeval (Complex.I • p) (fun j => z j)
    rw [hfn, Algebra.smul_def, Poly.zeval_mul]
    simp [Poly.toFn, Poly.zeval]
  · funext z
    change conj (Complex.I * L_n.coeff k z) =
      Poly.zeval ((-Complex.I) • Poly.conjPoly p) (fun j => z j)
    rw [map_mul, Complex.conj_I, hfn, ← Poly.toFn_conjPoly p z, Algebra.smul_def, Poly.zeval_mul]
    simp [Poly.toFn, Poly.zeval]

private theorem apply_mem_HclassFn_of_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ}
    {Z : CVField n} (hZ : Z ∈ HclassVF μ w) {s : ℝ} {f : Cn n → ℂ} (hf : f ∈ HclassFn μ s) :
    Z.apply f ∈ HclassFn μ (s - w) := by
  classical
  rcases hf with ⟨p, hp, rfl⟩
  let a : Fin n → Poly (Fin n) := fun j => Classical.choose (hZ j).1
  let b : Fin n → Poly (Fin n) := fun j => Classical.choose (hZ j).2
  have ha_mem : ∀ j : Fin n, a j ∈ Hclass μ (μ j - w) :=
    fun j => (Classical.choose_spec (hZ j).1).1
  have ha_fn : ∀ j : Fin n, Z.coeff j = Poly.toFn (a j) :=
    fun j => (Classical.choose_spec (hZ j).1).2
  have hb_mem : ∀ j : Fin n, b j ∈ Hclass μ (μ j - w) :=
    fun j => (Classical.choose_spec (hZ j).2).1
  have hb_fn : ∀ j : Fin n, Z.coeffBar j = Poly.toFn (b j) :=
    fun j => (Classical.choose_spec (hZ j).2).2
  let q : Poly (Fin n) :=
    ∑ j : Fin n, (a j * MvPolynomial.pderiv (Sum.inl j) p + b j * MvPolynomial.pderiv (Sum.inr j) p)
  refine ⟨q, ?_, ?_⟩
  · have hsum : ∀ u : Finset (Fin n),
        (∑ j ∈ u, (a j * MvPolynomial.pderiv (Sum.inl j) p +
          b j * MvPolynomial.pderiv (Sum.inr j) p)) ∈ Hclass μ (s - w) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using zero_mem_Hclass μ (s - w)
      | insert j u hju ih =>
          rw [Finset.sum_insert hju]
          have h1 : a j * MvPolynomial.pderiv (Sum.inl j) p ∈ Hclass μ (s - w) := by
            have hm := Hclass.mul (ha_mem j) (Poly.IsHomog.pderivZ hp j)
            rwa [show (μ j - w) + (s - μ j) = s - w by ring] at hm
          have h2 : b j * MvPolynomial.pderiv (Sum.inr j) p ∈ Hclass μ (s - w) := by
            have hm := Hclass.mul (hb_mem j) (Poly.IsHomog.pderivZbar hp j)
            rwa [show (μ j - w) + (s - μ j) = s - w by ring] at hm
          exact Hclass.add (Hclass.add h1 h2) ih
    exact hsum Finset.univ
  · funext z
    rw [CVField.apply_def]
    simp only [q, ha_fn, hb_fn, Poly.dz_toFn, Poly.dzbar_toFn]
    have heval_sum : ∀ (u : Finset (Fin n)) (F : Fin n → Poly (Fin n)),
        Poly.toFn (∑ j ∈ u, F j) z = ∑ j ∈ u, Poly.toFn (F j) z := by
      intro u F
      induction u using Finset.induction_on with
      | empty => simp [Poly.toFn, Poly.zeval]
      | insert j u hju ih =>
          rw [Finset.sum_insert hju, Finset.sum_insert hju]
          change Poly.zeval (F j + ∑ x ∈ u, F x) (fun k => z k) = _
          rw [Poly.zeval_add]
          exact congrArg (Poly.toFn (F j) z + ·) ih
    rw [heval_sum Finset.univ]
    simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_mul, Finset.sum_add_distrib]

private theorem applyList_mem_HclassFn_of_fieldX {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) :
    ∀ (Ps : _root_.List (CVField n)),
      (∀ X ∈ Ps, X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n) →
      ∀ {s : ℝ} {f : Cn n → ℂ}, f ∈ HclassFn μ s →
        CVField.applyList Ps f ∈ HclassFn μ (s - (Ps.length : ℝ) * μ ⟨n - 1, by have := h.hn; omega⟩) := by
  intro Ps
  induction Ps with
  | nil =>
      intro _ s f hf
      simpa using hf
  | cons X Ps ih =>
      intro hPs s f hf
      have hX : X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n := hPs X _root_.List.mem_cons_self
      have hPs' : ∀ Y ∈ Ps, Y = W3.fieldX1 L_n ∨ Y = W3.fieldX2 L_n :=
        fun Y hY => hPs Y (_root_.List.mem_cons_of_mem X hY)
      have hrest := ih hPs' hf
      have hXV : X ∈ HclassVF μ (μ ⟨n - 1, by have := h.hn; omega⟩) := by
        rcases hX with rfl | rfl
        · exact fieldX1_mem_HclassVF h
        · exact fieldX2_mem_HclassVF h
      have happ := apply_mem_HclassFn_of_mem_HclassVF hXV hrest
      simp only [CVField.applyList_cons, _root_.List.length_cons, Nat.cast_add, Nat.cast_one]
      rwa [show s - (Ps.length : ℝ) * μ ⟨n - 1, by have := h.hn; omega⟩ -
        μ ⟨n - 1, by have := h.hn; omega⟩ =
        s - ((Ps.length : ℝ) + 1) * μ ⟨n - 1, by have := h.hn; omega⟩ by ring] at happ

/-- [c84:lem:7.3] Vanishing on the orbit manifold `M` (Catlin 1984, Lemma 7.3, p. 561): in the
codimension-one setting, a polynomial `g ∈ ℂ[z, z̄]` vanishes identically on `M = orbitM μ L_n` if
and only if `(L¹ ⋯ L^l g)(0) = 0` for every `l ≥ 0` and every list `[L¹, …, L^l]` with
`L^i ∈ {L_n, L̄_n}`. -/
theorem lem73 {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : W3.IsCodimOneField μ L_n) (g : Poly (Fin n)) :
    (∀ z ∈ W3.orbitM μ L_n, Poly.toFn g z = 0) ↔
      ∀ Ls : _root_.List (CVField n),
        (∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) →
        CVField.applyList Ls (Poly.toFn g) 0 = 0 := by
  have hOrbit : Nonempty (W3.OrbitData μ L_n) := nonempty_orbitData_of_isCodimOneField h
  let spanL : Submodule ℂ (Cn n → ℂ) :=
    Submodule.span ℂ {f | ∃ Ls : _root_.List (CVField n),
      (∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) ∧
      f = CVField.applyList Ls (Poly.toFn g)}
  let W : Submodule ℂ (Cn n → ℂ) :=
    Submodule.span ℂ {f | ∃ Ps : _root_.List (CVField n),
      (∀ X ∈ Ps, X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n) ∧
      f = CVField.applyList Ps (Poly.toFn g)}
  have hL_sm : (CVField.ofHol L_n).SmoothOn Set.univ :=
    ⟨h.contDiff_L.contDiffOn, contDiffOn_const⟩
  have hLbar_sm : (CVField.ofBar L_n).SmoothOn Set.univ :=
    ⟨contDiffOn_const, h.contDiff_L.contDiffOn⟩
  have hX1_sm : (W3.fieldX1 L_n).SmoothOn Set.univ := fieldX1_smoothOn h
  have hX2_sm : (W3.fieldX2 L_n).SmoothOn Set.univ := fieldX2_smoothOn h
  have hspanL_cd : ∀ f ∈ spanL, ContDiff ℝ ∞ f := by
    intro f hf
    refine Submodule.span_induction (p := fun u _ => ContDiff ℝ ∞ u)
      (fun u hu => ?_) contDiff_const (fun _ _ _ _ ha hb => ha.add hb)
      (fun c _ _ ha => contDiff_const.smul ha) hf
    rcases hu with ⟨Ls, hLs, rfl⟩
    rw [← contDiffOn_univ]
    refine CVField.applyList_contDiffOn isOpen_univ (fun L hL => ?_)
      (W3.IsCodimOneField.contDiff_polyToFn g).contDiffOn
    rcases hLs L hL with rfl | rfl
    · exact hL_sm
    · exact hLbar_sm
  have hW_cd : ∀ f ∈ W, ContDiff ℝ ∞ f := by
    intro f hf
    refine Submodule.span_induction (p := fun u _ => ContDiff ℝ ∞ u)
      (fun u hu => ?_) contDiff_const (fun _ _ _ _ ha hb => ha.add hb)
      (fun c _ _ ha => contDiff_const.smul ha) hf
    rcases hu with ⟨Ps, hPs, rfl⟩
    rw [← contDiffOn_univ]
    refine CVField.applyList_contDiffOn isOpen_univ (fun X hX => ?_)
      (W3.IsCodimOneField.contDiff_polyToFn g).contDiffOn
    rcases hPs X hX with rfl | rfl
    · exact hX1_sm
    · exact hX2_sm
  have hspanL_inv : ∀ L : CVField n, (L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) →
      ∀ f ∈ spanL, L.apply f ∈ spanL := by
    intro L hL f hf
    refine Submodule.span_induction
      (p := fun u (hu : u ∈ spanL) => L.apply u ∈ spanL)
      (fun u hu => ?_) ?_ ?_ ?_ hf
    · rcases hu with ⟨Ls, hLs, rfl⟩
      refine Submodule.subset_span ⟨L :: Ls, fun L' hL' => ?_, rfl⟩
      rcases _root_.List.mem_cons.mp hL' with rfl | hL''
      · exact hL
      · exact hLs L' hL''
    · have h0 : L.apply (0 : Cn n → ℂ) = 0 := funext fun z => L.apply_const 0 z
      rw [h0]
      exact Submodule.zero_mem _
    · intro u v hu hv ihu ihv
      have heq : L.apply (u + v) = L.apply u + L.apply v := funext fun z =>
        L.apply_add ((hspanL_cd u hu).contDiffAt.differentiableAt (by simp))
          ((hspanL_cd v hv).contDiffAt.differentiableAt (by simp))
      rw [heq]
      exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu
      have heq : L.apply (c • u) = c • L.apply u := funext fun z => L.apply_smul c u z
      rw [heq]
      exact Submodule.smul_mem _ c ihu
  have hW_inv_X : ∀ X : CVField n, (X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n) →
      ∀ f ∈ W, X.apply f ∈ W := by
    intro X hX f hf
    refine Submodule.span_induction
      (p := fun u (hu : u ∈ W) => X.apply u ∈ W)
      (fun u hu => ?_) ?_ ?_ ?_ hf
    · rcases hu with ⟨Ps, hPs, rfl⟩
      refine Submodule.subset_span ⟨X :: Ps, fun X' hX' => ?_, rfl⟩
      rcases _root_.List.mem_cons.mp hX' with rfl | hX''
      · exact hX
      · exact hPs X' hX''
    · have h0 : X.apply (0 : Cn n → ℂ) = 0 := funext fun z => X.apply_const 0 z
      rw [h0]
      exact Submodule.zero_mem _
    · intro u v hu hv ihu ihv
      have heq : X.apply (u + v) = X.apply u + X.apply v := funext fun z =>
        X.apply_add ((hW_cd u hu).contDiffAt.differentiableAt (by simp))
          ((hW_cd v hv).contDiffAt.differentiableAt (by simp))
      rw [heq]
      exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu
      have heq : X.apply (c • u) = c • X.apply u := funext fun z => X.apply_smul c u z
      rw [heq]
      exact Submodule.smul_mem _ c ihu
  have step1 : spanL = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨Ls, hLs, rfl⟩
      induction Ls with
      | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
      | cons L Ls ih =>
          have hrest : CVField.applyList Ls (Poly.toFn g) ∈ W :=
            ih fun L' hL' => hLs L' (_root_.List.mem_cons_of_mem L hL')
          have h1 : (W3.fieldX1 L_n).apply (CVField.applyList Ls (Poly.toFn g)) ∈ W :=
            hW_inv_X _ (Or.inl rfl) _ hrest
          have h2 : (W3.fieldX2 L_n).apply (CVField.applyList Ls (Poly.toFn g)) ∈ W :=
            hW_inv_X _ (Or.inr rfl) _ hrest
          rcases hLs L _root_.List.mem_cons_self with rfl | rfl
          · have heq : (CVField.ofHol L_n).apply (CVField.applyList Ls (Poly.toFn g)) =
                (1 / 2 : ℂ) • ((W3.fieldX1 L_n).apply (CVField.applyList Ls (Poly.toFn g)) -
                  Complex.I • (W3.fieldX2 L_n).apply (CVField.applyList Ls (Poly.toFn g))) := by
              funext z
              simpa [smul_eq_mul] using
                W3.apply_eq_of_fieldX1_fieldX2 L_n (CVField.applyList Ls (Poly.toFn g)) z
            rw [CVField.applyList_cons, heq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2))
          · have heq : (CVField.ofBar L_n).apply (CVField.applyList Ls (Poly.toFn g)) =
                (1 / 2 : ℂ) • ((W3.fieldX1 L_n).apply (CVField.applyList Ls (Poly.toFn g)) +
                  Complex.I • (W3.fieldX2 L_n).apply (CVField.applyList Ls (Poly.toFn g))) := by
              funext z
              simpa [smul_eq_mul] using
                W3.applyBar_eq_of_fieldX1_fieldX2 L_n (CVField.applyList Ls (Poly.toFn g)) z
            rw [CVField.applyList_cons, heq]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
    · rw [Submodule.span_le]
      rintro _ ⟨Ps, hPs, rfl⟩
      induction Ps with
      | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
      | cons X Ps ih =>
          have hrest : CVField.applyList Ps (Poly.toFn g) ∈ spanL :=
            ih fun X' hX' => hPs X' (_root_.List.mem_cons_of_mem X hX')
          have h1 : (CVField.ofHol L_n).apply (CVField.applyList Ps (Poly.toFn g)) ∈ spanL :=
            hspanL_inv _ (Or.inl rfl) _ hrest
          have h2 : (CVField.ofBar L_n).apply (CVField.applyList Ps (Poly.toFn g)) ∈ spanL :=
            hspanL_inv _ (Or.inr rfl) _ hrest
          rcases hPs X _root_.List.mem_cons_self with rfl | rfl
          · have heq : (W3.fieldX1 L_n).apply (CVField.applyList Ps (Poly.toFn g)) =
                (CVField.ofHol L_n).apply (CVField.applyList Ps (Poly.toFn g)) +
                  (CVField.ofBar L_n).apply (CVField.applyList Ps (Poly.toFn g)) := by
              funext z
              simpa [CVField.apply_ofHol, CVField.apply_ofBar] using
                W3.fieldX1_apply L_n (CVField.applyList Ps (Poly.toFn g)) z
            rw [CVField.applyList_cons, heq]
            exact Submodule.add_mem _ h1 h2
          · have heq : (W3.fieldX2 L_n).apply (CVField.applyList Ps (Poly.toFn g)) =
                Complex.I • ((CVField.ofHol L_n).apply (CVField.applyList Ps (Poly.toFn g)) -
                  (CVField.ofBar L_n).apply (CVField.applyList Ps (Poly.toFn g))) := by
              funext z
              simpa [CVField.apply_ofHol, CVField.apply_ofBar, smul_eq_mul] using
                W3.fieldX2_apply L_n (CVField.applyList Ps (Poly.toFn g)) z
            rw [CVField.applyList_cons, heq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 h2)
  have step2 :
      (∀ z ∈ W3.orbitM μ L_n, Poly.toFn g z = 0) →
        ∀ Ls : _root_.List (CVField n),
          (∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n) →
          CVField.applyList Ls (Poly.toFn g) 0 = 0 := by
    intro hvan Ls hLs
    exact (W3.applyList_eq_zero_on_orbitM hOrbit h.contDiff_L Ls hLs
      (W3.IsCodimOneField.contDiff_polyToFn g) hvan).2 0 (W3.zero_mem_orbitM μ L_n)
  refine ⟨step2, fun hkill => ?_⟩
  have step3 :
      FiniteDimensional ℂ W ∧
      (∀ f ∈ W, ContDiff ℝ ∞ f) ∧
      (∀ B ∈ W3.rightBrackets {W3.fieldX1 L_n, W3.fieldX2 L_n}, ∀ f ∈ W, B.apply f ∈ W) ∧
      (∀ f ∈ W, f 0 = 0) ∧
      Poly.toFn g ∈ W := by
    refine ⟨?_, hW_cd, ?_, ?_, Submodule.subset_span ⟨[], by simp, rfl⟩⟩
    · classical
      let μ_n : ℝ := μ ⟨n - 1, by have := h.hn; omega⟩
      have hμn_pos : 0 < μ_n := h.μ_pos ⟨n - 1, by have := h.hn; omega⟩
      let W_max : ℝ := ∑ d ∈ g.support, Finsupp.weight (Sum.elim μ μ) d
      have hW_max_nn : 0 ≤ W_max := by
        refine Finset.sum_nonneg fun d _ => ?_
        rw [← Poly.biIdx_surj d, Poly.weight_biIdx]
        exact wt_nonneg (fun i => le_of_lt (h.μ_pos i)) _ _
      obtain ⟨Q, hQ⟩ := exists_nat_gt (W_max / μ_n)
      have hQ_gt : W_max < (Q : ℝ) * μ_n := (div_lt_iff₀ hμn_pos).mp hQ
      have hlong_zero : ∀ Ps : _root_.List (CVField n),
          (∀ X ∈ Ps, X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n) →
          Q ≤ Ps.length →
          CVField.applyList Ps (Poly.toFn g) = 0 := by
        intro Ps hPs hlen
        have hg_sum : Poly.toFn g =
            fun z => ∑ d ∈ g.support, Poly.toFn (MvPolynomial.monomial d (g.coeff d)) z := by
          funext z
          conv_lhs => rw [g.as_sum]
          change Poly.zeval (∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d)) (fun j => z j) = _
          clear hlen hQ hQ_gt hPs
          induction g.support using Finset.induction_on with
          | empty => simp [Poly.toFn, Poly.zeval]
          | insert d s hds ih =>
              rw [Finset.sum_insert hds, Finset.sum_insert hds, Poly.zeval_add]
              exact congrArg (_ + ·) ih
        have hPs_sm : ∀ X ∈ Ps, X.SmoothOn Set.univ := fun X hX => by
          rcases hPs X hX with rfl | rfl
          · exact hX1_sm
          · exact hX2_sm
        have hap_sum : ∀ (Ps' : _root_.List (CVField n)),
            (∀ X ∈ Ps', X.SmoothOn Set.univ) →
            ∀ (u : Finset ((Fin n ⊕ Fin n) →₀ ℕ))
              (F : ((Fin n ⊕ Fin n) →₀ ℕ) → Cn n → ℂ),
            (∀ d ∈ u, ContDiff ℝ ∞ (F d)) →
            CVField.applyList Ps' (fun z => ∑ d ∈ u, F d z) =
              fun z => ∑ d ∈ u, CVField.applyList Ps' (F d) z := by
          intro Ps' hPs' u F hF
          induction Ps' with
          | nil => rfl
          | cons X Ps' ih =>
              simp only [CVField.applyList_cons]
              rw [ih (fun Y hY => hPs' Y (_root_.List.mem_cons_of_mem X hY))]
              funext z
              refine X.apply_sum u fun d hd => ?_
              have hcd : ContDiffOn ℝ ∞ (CVField.applyList Ps' (F d)) Set.univ :=
                CVField.applyList_contDiffOn isOpen_univ
                  (fun Y hY => hPs' Y (_root_.List.mem_cons_of_mem X hY)) (hF d hd).contDiffOn
              exact (hcd.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt (by simp)
        rw [hg_sum, hap_sum Ps hPs_sm g.support
          (fun d => Poly.toFn (MvPolynomial.monomial d (g.coeff d)))
          (fun d _ => (W3.IsCodimOneField.contDiff_polyToFn _))]
        funext z
        refine Finset.sum_eq_zero fun d hd => ?_
        let wd : ℝ := Finsupp.weight (Sum.elim μ μ) d
        have hm_mem : (MvPolynomial.monomial d (g.coeff d) : Poly (Fin n)) ∈ Hclass μ wd :=
          MvPolynomial.isWeightedHomogeneous_monomial (Sum.elim μ μ) d (g.coeff d) rfl
        have hfn_mem : Poly.toFn (MvPolynomial.monomial d (g.coeff d)) ∈ HclassFn μ wd :=
          ⟨_, hm_mem, rfl⟩
        have happ_mem := applyList_mem_HclassFn_of_fieldX h Ps hPs hfn_mem
        rcases happ_mem with ⟨p, hp, hpfn⟩
        have hwd_le : wd ≤ W_max := by
          refine Finset.single_le_sum
            (f := fun d' => Finsupp.weight (Sum.elim μ μ) d') (fun d' _ => ?_) hd
          rw [← Poly.biIdx_surj d', Poly.weight_biIdx]
          exact wt_nonneg (fun i => le_of_lt (h.μ_pos i)) _ _
        have hlen_real : (Q : ℝ) ≤ (Ps.length : ℝ) := by exact_mod_cast hlen
        have hneg : wd - (Ps.length : ℝ) * μ_n < 0 := by
          have hmul : (Q : ℝ) * μ_n ≤ (Ps.length : ℝ) * μ_n :=
            mul_le_mul_of_nonneg_right hlen_real (le_of_lt hμn_pos)
          linarith
        let lam : Fin n → ℝ := fun i => 1 / μ i
        have hlam : ∀ i : Fin n, 0 < lam i := fun i => one_div_pos.mpr (h.μ_pos i)
        have hrecip_lam : (fun i : Fin n => 1 / lam i) = μ :=
          funext fun i => one_div_one_div (μ i)
        have hp_lam : p ∈ Hclass (fun i => 1 / lam i) (wd - (Ps.length : ℝ) * μ_n) := by
          rw [hrecip_lam]
          exact hp
        have hp0 : p = 0 := (W3.weightVars hlam hp_lam).1.1 hneg
        rw [hpfn, hp0]
        simp [Poly.toFn, Poly.zeval]
      let S_k : ℕ → Set (Cn n → ℂ) := fun k =>
        {f | ∃ Ps : _root_.List (CVField n),
          (∀ X ∈ Ps, X = W3.fieldX1 L_n ∨ X = W3.fieldX2 L_n) ∧
          Ps.length = k ∧ f = CVField.applyList Ps (Poly.toFn g)}
      have hSk_fin : ∀ k : ℕ, (S_k k).Finite := by
        intro k
        induction k with
        | zero =>
            refine Set.Finite.subset (Set.finite_singleton (Poly.toFn g)) ?_
            rintro f ⟨Ps, _, hlen, rfl⟩
            have hnil : Ps = [] := _root_.List.length_eq_zero_iff.mp hlen
            subst hnil
            simp
        | succ k ih =>
            refine Set.Finite.subset
              ((ih.image (W3.fieldX1 L_n).apply).union (ih.image (W3.fieldX2 L_n).apply)) ?_
            rintro f ⟨Ps, hPs, hlen, rfl⟩
            cases Ps with
            | nil => simp at hlen
            | cons X Ps =>
                have hlen' : Ps.length = k := by simpa using hlen
                have hPs' : ∀ Y ∈ Ps, Y = W3.fieldX1 L_n ∨ Y = W3.fieldX2 L_n :=
                  fun Y hY => hPs Y (_root_.List.mem_cons_of_mem X hY)
                have hf_mem : CVField.applyList Ps (Poly.toFn g) ∈ S_k k := ⟨Ps, hPs', hlen', rfl⟩
                rcases hPs X _root_.List.mem_cons_self with rfl | rfl
                · exact Or.inl ⟨_, hf_mem, rfl⟩
                · exact Or.inr ⟨_, hf_mem, rfl⟩
      let T : Set (Cn n → ℂ) := ⋃ k ∈ Finset.range Q, S_k k
      have hT_fin : T.Finite := (Finset.finite_toSet (Finset.range Q)).biUnion fun k _ => hSk_fin k
      have hW_eq : W = Submodule.span ℂ T := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro f ⟨Ps, hPs, rfl⟩
          by_cases hlt : Ps.length < Q
          · exact Submodule.subset_span
              (Set.mem_iUnion₂.mpr ⟨Ps.length, Finset.mem_range.mpr hlt, Ps, hPs, rfl, rfl⟩)
          · rw [hlong_zero Ps hPs (Nat.le_of_not_lt hlt)]
            exact Submodule.zero_mem _
        · rw [Submodule.span_le]
          rintro f hfT
          rcases Set.mem_iUnion₂.mp hfT with ⟨k, _, Ps, hPs, _, rfl⟩
          exact Submodule.subset_span ⟨Ps, hPs, rfl⟩
      rw [hW_eq]
      exact FiniteDimensional.span_of_finite ℂ hT_fin
    · refine W3.rightBrackets_ind
        (P := fun B => ∀ f ∈ W, B.apply f ∈ W)
        (fun Y hY f hf => hW_inv_X Y hY f hf)
        (fun X hX B hB ih f hf => ?_)
      have hcomm : (X.bracket B).apply f = X.apply (B.apply f) - B.apply (X.apply f) := by
        funext z
        have hXsm : X.SmoothOn Set.univ := by
          rcases hX with rfl | rfl
          · exact hX1_sm
          · exact hX2_sm
        exact CVField.SmoothOn.bracket_apply hXsm (rightBrackets_smoothOn h hB)
          (hW_cd f hf).contDiffOn isOpen_univ (Set.mem_univ z)
      rw [hcomm]
      exact Submodule.sub_mem _ (hW_inv_X X hX _ (ih f hf)) (ih _ (hW_inv_X X hX f hf))
    · intro f hf
      rw [← step1] at hf
      refine Submodule.span_induction (p := fun u _ => u 0 = 0)
        (fun _ hu => by rcases hu with ⟨Ls, hLs, rfl⟩; exact hkill Ls hLs) rfl
        (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun c _ _ ha => by simp [ha]) hf
  have : FiniteDimensional ℂ W := step3.1
  let K : ℕ := Module.finrank ℂ W
  let b : Module.Basis (Fin K) ℂ W := Module.finBasis ℂ W
  let φ : Fin K → Cn n → ℂ := fun a z => (b a).1 z
  have step4 :
      ∀ i ∈ W3.orbitIdx μ L_n, ∃ A : Cn n → Matrix (Fin K) (Fin K) ℂ,
        Continuous A ∧
        ∀ (a : Fin K) (z : Cn n),
          (W3.orbitField μ L_n i).apply (φ a) z = ∑ c : Fin K, A z a c * φ c z := by
    intro i hi
    obtain ⟨k, f, B, hB, hsum⟩ := W3.orbitField_inRealPolyBracketModule hOrbit hi
    let C : Fin k → Fin K → Fin K → ℂ := fun r a c =>
      let w : W := ⟨(B r).apply (φ a), step3.2.2.1 (B r) (hB r) (φ a) (b a).2⟩
      b.repr w c
    have hC_eq : ∀ (r : Fin k) (a : Fin K) (z : Cn n),
        (B r).apply (φ a) z = ∑ c : Fin K, C r a c * φ c z := by
      intro r a z
      let w : W := ⟨(B r).apply (φ a), step3.2.2.1 (B r) (hB r) (φ a) (b a).2⟩
      have hrep := b.sum_repr w
      have hcoe := congrArg (fun u : W => (u : Cn n → ℂ) z) hrep
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, C, φ, w] using hcoe.symm
    let A : Cn n → Matrix (Fin K) (Fin K) ℂ := fun z =>
      Matrix.of fun a c => ∑ r : Fin k, (W3.realPolyEval (f r) z : ℂ) * C r a c
    refine ⟨A, ?_, fun a z => ?_⟩
    · rw [Catlin.Cited.continuous_matrix_iff_entries]
      intro a c
      simp only [A, Matrix.of_apply]
      refine continuous_finsetSum Finset.univ fun r _ => ?_
      exact (Complex.continuous_ofReal.comp (W3.contDiff_realPolyEval (f r)).continuous).mul
        continuous_const
    · rw [W3.InRealPolyBracketModule.apply_eq_sum hsum]
      simp only [hC_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [A, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  have step5 :
      ∀ (i : Fin (2 * n)), i ∈ W3.orbitIdx μ L_n →
        ∀ (A : Cn n → Matrix (Fin K) (Fin K) ℂ),
          (∀ (a : Fin K) (z : Cn n),
            (W3.orbitField μ L_n i).apply (φ a) z = ∑ c : Fin K, A z a c * φ c z) →
          ∀ (y : Fin (2 * n) → ℝ) (τ : ℝ),
            HasDerivAt
              (fun s : ℝ => fun a : Fin K => φ a (W3.orbitMap μ L_n (W3.coordLine y i s)))
              ((A (W3.orbitMap μ L_n (W3.coordLine y i τ))).mulVec
                (fun a : Fin K => φ a (W3.orbitMap μ L_n (W3.coordLine y i τ)))) τ := by
    intro i hi A hA_eq y τ
    rw [hasDerivAt_pi]
    intro a
    let γ : ℝ → Cn n := fun s => W3.orbitMap μ L_n (W3.coordLine y i s)
    have hγ := W3.hasDerivAt_orbitMap_single hOrbit hi y τ
    have hφa_diff : DifferentiableAt ℝ (φ a) (γ τ) :=
      (step3.2.1 (φ a) (b a).2).contDiffAt.differentiableAt (by simp)
    have hcomp : HasDerivAt (fun s => φ a (γ s))
        (fderiv ℝ (φ a) (γ τ) ((W3.orbitField μ L_n i).hol (γ τ))) τ :=
      hφa_diff.hasFDerivAt.comp_hasDerivAt τ hγ
    have hZ_bar : (W3.orbitField μ L_n i).bar = (W3.orbitField μ L_n i).hol :=
      (W3.orbitField_inRealPolyBracketModule hOrbit hi).bar_eq_hol fun X hX => by
        rcases hX with rfl | rfl <;> rfl
    have heq_deriv :
        fderiv ℝ (φ a) (γ τ) ((W3.orbitField μ L_n i).hol (γ τ)) =
          (A (γ τ)).mulVec (fun c => φ c (γ τ)) a := by
      rw [← W3.apply_eq_fderiv_of_bar_eq_hol hZ_bar, hA_eq a (γ τ)]
      rfl
    simpa only [heq_deriv] using hcomp
  have step6 :
      ∀ (x : Fin (2 * n) → ℝ) (S : Finset (Fin (2 * n))),
        S ⊆ W3.orbitIdx μ L_n →
        ∀ a : Fin K, φ a (W3.orbitMap μ L_n (W3.maskCoords S x)) = 0 := by
    intro x S hS
    induction S using Finset.induction_on with
    | empty =>
        intro a
        have hm0 : W3.maskCoords ∅ x = 0 := funext fun q => by simp [W3.maskCoords]
        rw [hm0, W3.orbitMap_zero]
        exact step3.2.2.2.1 (φ a) (b a).2
    | insert i S hiS ih =>
        have hiI : i ∈ W3.orbitIdx μ L_n := hS (Finset.mem_insert_self i S)
        have hSI : S ⊆ W3.orbitIdx μ L_n := fun q hq => hS (Finset.mem_insert_of_mem hq)
        let y : Fin (2 * n) → ℝ := W3.maskCoords S x
        have hdecomp : W3.maskCoords (insert i S) x = W3.coordLine y i (x i) := by
          funext q
          by_cases hqi : q = i
          · subst hqi
            simp [y, W3.maskCoords, W3.coordLine, hiS]
          · simp [y, W3.maskCoords, W3.coordLine, hqi, Finset.mem_insert]
        obtain ⟨A, hA_cont, hA_eq⟩ := step4 i hiI
        let γ : ℝ → Cn n := fun s => W3.orbitMap μ L_n (W3.coordLine y i s)
        let u : ℝ → Fin K → ℂ := fun s a => φ a (γ s)
        have hu0 : u 0 = 0 := by
          funext a
          simp only [u, γ, W3.coordLine_zero, Pi.zero_apply]
          exact ih hSI a
        have hγ_cont : Continuous γ :=
          continuous_iff_continuousAt.mpr fun s =>
            (W3.hasDerivAt_orbitMap_single hOrbit hiI y s).continuousAt
        have hAγ_cont : ContinuousOn (fun s => A (γ s)) (Set.uIcc 0 (x i)) :=
          (hA_cont.comp hγ_cont).continuousOn
        have hu_deriv : ∀ τ ∈ Set.uIcc 0 (x i),
            HasDerivAt u ((A (γ τ)).mulVec (u τ)) τ :=
          fun τ _ => step5 i hiI A hA_eq y τ
        have hux : u (x i) = 0 :=
          Catlin.Cited.linearOdeUniqueness_hasDerivAt_at (x i) hAγ_cont hu_deriv hu0
        intro a
        rw [hdecomp]
        exact congrFun hux a
  rintro z ⟨x, rfl⟩
  have hmask : W3.orbitMap μ L_n (W3.maskCoords (W3.orbitIdx μ L_n) x) = W3.orbitMap μ L_n x :=
    W3.polyRealMap_congr_on_I (W3.orbitPoly_vars μ L_n) fun i hi => by simp [W3.maskCoords, hi]
  have hφ0 : ∀ a : Fin K, φ a (W3.orbitMap μ L_n x) = 0 := by
    rw [← hmask]
    exact step6 x (W3.orbitIdx μ L_n) Finset.Subset.rfl
  have hg_expand : Poly.toFn g = ∑ a : Fin K, b.repr ⟨Poly.toFn g, step3.2.2.2.2⟩ a • φ a := by
    have hsum := b.sum_repr ⟨Poly.toFn g, step3.2.2.2.2⟩
    have hcoe := congrArg (fun u : W => (u : Cn n → ℂ)) hsum
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe.symm
  rw [hg_expand]
  simp [hφ0]

end Catlin.C84
