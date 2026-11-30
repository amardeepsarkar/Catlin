import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.TangentAtZero
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W3a.Lem71

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

open scoped ContDiff ComplexConjugate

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

private theorem z_zcoeff_ne_zero {m : ℕ} {r₀ : Fin m} {α β : Fin m → ℕ}
    (hne : Poly.zcoeff (Poly.z r₀) α β ≠ 0) :
    (∀ r : Fin m, α r = if r = r₀ then 1 else 0) ∧ (∀ r : Fin m, β r = 0) := by
  classical
  simp only [Poly.z, Poly.zcoeff, MvPolynomial.coeff_X] at hne
  have hbi : Finsupp.single (Sum.inl r₀) 1 = Poly.biIdx α β := by
    by_contra h
    simp [h] at hne
  constructor
  · intro r
    have h1 := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inl r)) hbi.symm
    simpa [Poly.biIdx_inl, Finsupp.single_apply, eq_comm] using h1
  · intro r
    have h1 := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inr r)) hbi.symm
    simpa [Poly.biIdx_inr] using h1

private theorem z_mem_Hclass {m : ℕ} (μ : Fin m → ℝ) (r₀ : Fin m) :
    Poly.z r₀ ∈ Hclass μ (μ r₀) := by
  rw [mem_Hclass_iff]
  intro α β hne
  obtain ⟨hα, hβ⟩ := z_zcoeff_ne_zero hne
  simp only [wt]
  rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
  · simp [hα r₀, hβ r₀]
  · intro r _ hr
    simp [hα r, hβ r, hr]

private theorem zbar_mem_Hclass {m : ℕ} (μ : Fin m → ℝ) (r₀ : Fin m) :
    Poly.zbar r₀ ∈ Hclass μ (μ r₀) := by
  classical
  rw [mem_Hclass_iff]
  intro α β hne
  simp only [Poly.zbar, Poly.zcoeff, MvPolynomial.coeff_X] at hne
  have hbi : Finsupp.single (Sum.inr r₀) 1 = Poly.biIdx α β := by
    by_contra h
    simp [h] at hne
  have hα : ∀ r : Fin m, α r = 0 := fun r => by
    have h1 := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inl r)) hbi.symm
    simpa [Poly.biIdx_inl] using h1
  have hβ : ∀ r : Fin m, β r = if r = r₀ then 1 else 0 := fun r => by
    have h1 := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inr r)) hbi.symm
    simpa [Poly.biIdx_inr, Finsupp.single_apply, eq_comm] using h1
  simp only [wt]
  rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
  · simp [hα r₀, hβ r₀]
  · intro r _ hr
    simp [hα r, hβ r, hr]

private theorem z_dependsOnZ {m : ℕ} {S : Set (Fin m)} {r₀ : Fin m} (hr₀ : r₀ ∈ S) :
    W2.DependsOnZ S (Poly.z r₀) := by
  intro α β hne r hrS
  obtain ⟨hα, hβ⟩ := z_zcoeff_ne_zero hne
  have hne_r : r ≠ r₀ := fun heq => hrS (heq ▸ hr₀)
  exact ⟨by simp [hα r, hne_r], hβ r⟩

private theorem hclass_pow {m : ℕ} {μ : Fin m → ℝ} {s : ℝ} {p : Poly (Fin m)}
    (hp : p ∈ Hclass μ s) (k : ℕ) : p ^ k ∈ Hclass μ ((k : ℝ) * s) := by
  induction k with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μ μ)
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, right_distrib, one_mul]
      exact Hclass.mul ih hp

private theorem restrictPoly_mem_Hclass {n : ℕ} (J : Finset (Fin n)) {μ : Fin n → ℝ} {t : ℝ}
    {Q : Poly (Fin n)} (hQ : Q ∈ Hclass μ t) :
    restrictPoly J Q ∈ Hclass (fun r => μ (J.orderEmbOfFin rfl r)) t := by
  classical
  let μJ : Fin J.card → ℝ := fun r => μ (J.orderEmbOfFin rfl r)
  rw [Q.as_sum, map_sum]
  have hsum : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, Finsupp.weight (Sum.elim μ μ) d = t) →
      (∑ d ∈ s, restrictPoly J (MvPolynomial.monomial d (Q.coeff d))) ∈ Hclass μJ t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using zero_mem_Hclass μJ t
    | insert d s hds ih =>
        rw [Finset.sum_insert hds]
        refine Hclass.add ?_ (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
        have hmon_eq : MvPolynomial.monomial d (Q.coeff d) =
            MvPolynomial.C (Q.coeff d) * ∏ v ∈ d.support, (MvPolynomial.X v : Poly (Fin n)) ^ d v := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
        rw [hmon_eq, map_mul, map_prod]
        have hc : restrictPoly J (MvPolynomial.C (Q.coeff d) : Poly (Fin n)) =
            algebraMap ℂ (Poly (Fin J.card)) (Q.coeff d) := by
          simp [restrictPoly]
        rw [hc, ← Algebra.smul_def]
        by_cases hall : ∀ v ∈ d.support, Sum.elim (· ∈ J) (· ∈ J) v
        · have hprod : ∀ u : Finset (Fin n ⊕ Fin n),
              (∀ v ∈ u, Sum.elim (· ∈ J) (· ∈ J) v) →
              (∏ v ∈ u, restrictPoly J ((MvPolynomial.X v : Poly (Fin n)) ^ d v)) ∈
                Hclass μJ (∑ v ∈ u, (d v : ℝ) * Sum.elim μ μ v) := by
            intro u hu
            induction u using Finset.induction_on with
            | empty =>
                simp only [Finset.prod_empty, Finset.sum_empty]
                exact MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μJ μJ)
            | insert v u hvu ihu =>
                rw [Finset.prod_insert hvu, Finset.sum_insert hvu, map_pow]
                have hv_mem : Sum.elim (· ∈ J) (· ∈ J) v := hu v (Finset.mem_insert_self v u)
                have hbase : restrictPoly J (MvPolynomial.X v) ∈ Hclass μJ (Sum.elim μ μ v) := by
                  rcases v with k | k
                  · have hk : k ∈ J := hv_mem
                    simp only [restrictPoly, MvPolynomial.aeval_X, Sum.elim_inl, restrictPolyVar,
                      hk, ↓reduceDIte]
                    have hμk : μJ ((J.orderIsoOfFin rfl).symm ⟨k, hk⟩) = μ k := by
                      dsimp [μJ]
                      rw [orderEmbOfFin_orderIso_symm J hk]
                    rw [← hμk]
                    exact z_mem_Hclass μJ _
                  · have hk : k ∈ J := hv_mem
                    simp only [restrictPoly, MvPolynomial.aeval_X, Sum.elim_inr, restrictPolyVarBar,
                      hk, ↓reduceDIte]
                    have hμk : μJ ((J.orderIsoOfFin rfl).symm ⟨k, hk⟩) = μ k := by
                      dsimp [μJ]
                      rw [orderEmbOfFin_orderIso_symm J hk]
                    rw [← hμk]
                    exact zbar_mem_Hclass μJ _
                exact Hclass.mul (hclass_pow hbase (d v))
                  (ihu fun w hw => hu w (Finset.mem_insert_of_mem hw))
          have hwt_eq : (∑ v ∈ d.support, (d v : ℝ) * Sum.elim μ μ v) = t := by
            rw [← hs d (Finset.mem_insert_self d s)]
            simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
          have hm := hprod d.support hall
          rw [hwt_eq] at hm
          exact Hclass.smul (Q.coeff d) hm
        · simp only [not_forall] at hall
          rcases hall with ⟨v, hv_supp, hv_not⟩
          have hd_ne : d v ≠ 0 := Finsupp.mem_support_iff.mp hv_supp
          have hv_zero : restrictPoly J ((MvPolynomial.X v : Poly (Fin n)) ^ d v) = 0 := by
            rw [map_pow]
            have hX0 : restrictPoly J (MvPolynomial.X v) = 0 := by
              rcases v with k | k
              · have hk : k ∉ J := hv_not
                simp [restrictPoly, restrictPolyVar, hk]
              · have hk : k ∉ J := hv_not
                simp [restrictPoly, restrictPolyVarBar, hk]
            rw [hX0, zero_pow hd_ne]
          rw [Finset.prod_eq_zero hv_supp hv_zero, smul_zero]
          exact zero_mem_Hclass μJ t
  apply hsum Q.support
  intro d hd
  exact hQ (MvPolynomial.mem_support_iff.mp hd)

end Helpers

/-- [c84:aux:W3-J] Structure of the coordinate index sets `I`, `J`, `J'` (`p + 2 ≤ j_1 < ⋯ < j_{m-2} ≤ n - 1`, `I = {2j_1, …, 2j_{m-2}, 2n - 1, 2n}`) and weighted polynomial properties of the graph map `f : ℂ^J → ℂ^n` (`f_j ∈ ℋ(1/λ_j; λ_J)`, depending only on `z_i` with `λ_i ≥ λ_j`). -/
theorem indexJ {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let J' := orbitIdxJPrime Λ.recip L_n
    p + 3 ≤ n ∧
    J'.Nonempty ∧
    J'.card = orbitDim L_n - 2 ∧
    J.card = orbitDim L_n - 1 ∧
    J = insert ⟨n - 1, hT.hv⟩ J' ∧
    (∃ j : Fin (orbitDim L_n - 2) → Fin n,
      StrictMono j ∧
      (∀ r : Fin (orbitDim L_n - 2), p + 1 ≤ (j r).val ∧ (j r).val < n - 1) ∧
      J' = Finset.univ.image j ∧
      orbitIdx Λ.recip L_n =
        insert (evenCoordIdx ⟨n - 1, hT.hv⟩)
          (insert (oddCoordIdx ⟨n - 1, hT.hv⟩)
            (Finset.univ.image fun r => oddCoordIdx (j r)))) ∧
    (∀ j : Fin n,
      ∃ P : Poly (Fin J.card),
        P ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) ∧
        W2.DependsOnZ {r : Fin J.card | Λ j ≤ Λ (J.orderEmbOfFin rfl r)} P ∧
        ∀ u : Cn J.card,
          Poly.toFn P u = orbitGraphF Λ.recip L_n (embedSubspace J u) j) := by
  dsimp only
  set J : Finset (Fin n) := orbitIdxJ Λ.recip L_n
  set J' : Finset (Fin n) := orbitIdxJPrime Λ.recip L_n
  have hOrbit : Nonempty (OrbitData Λ.recip L_n) :=
    nonempty_orbitData_of_isCodimOneField hLn.toIsCodimOneField
  -- Step 1: Structure of `I`, `J`, `J'`, and `p + 3 ≤ n` via `tangentAtZero`.
  have step1 :
      p + 3 ≤ n ∧
      J'.Nonempty ∧
      J'.card = orbitDim L_n - 2 ∧
      J.card = orbitDim L_n - 1 ∧
      J = insert ⟨n - 1, hT.hv⟩ J' ∧
      (∃ j : Fin (orbitDim L_n - 2) → Fin n,
        StrictMono j ∧
        (∀ r : Fin (orbitDim L_n - 2), p + 1 ≤ (j r).val ∧ (j r).val < n - 1) ∧
        J' = Finset.univ.image j ∧
        orbitIdx Λ.recip L_n =
          insert (evenCoordIdx ⟨n - 1, hT.hv⟩)
            (insert (oddCoordIdx ⟨n - 1, hT.hv⟩)
              (Finset.univ.image fun r => oddCoordIdx (j r)))) := by
    have hTZ := tangentAtZero hT hLn
    dsimp only at hTZ
    rcases hTZ with ⟨_, hIK, hm_le⟩
    have hn3 : p + 3 ≤ n := by omega
    let lastIdx : Fin n := ⟨n - 1, hT.hv⟩
    have hJ_last : lastIdx ∈ J := mem_orbitIdxJ_last B.hn Λ.recip L_n
    have hJ'_eq_erase : J' = J.erase lastIdx := by
      simp only [J', J, orbitIdxJPrime, B.hn, ↓reduceDIte]
      rfl
    have hJ_eq_insert : J = insert lastIdx J' := by
      rw [hJ'_eq_erase, Finset.insert_erase hJ_last]
    have heven_last : evenCoordIdx lastIdx ∈ orbitIdx Λ.recip L_n := by
      have heq : evenCoordIdx lastIdx = ⟨2 * n - 2, by omega⟩ :=
        Fin.ext (by simp [evenCoordIdx, lastIdx]; omega)
      rw [heq]
      exact mem_orbitIdx_penult B.hn Λ.recip L_n
    have hodd_last : oddCoordIdx lastIdx ∈ orbitIdx Λ.recip L_n := by
      have heq : oddCoordIdx lastIdx = ⟨2 * n - 1, by omega⟩ :=
        Fin.ext (by simp [oddCoordIdx, lastIdx]; omega)
      rw [heq]
      exact mem_orbitIdx_last B.hn Λ.recip L_n
    have hJ'_bounds : ∀ k ∈ J', p + 1 ≤ k.val ∧ k.val < n - 1 := by
      intro k hk
      obtain ⟨hkJ, hklt⟩ := mem_orbitIdxJPrime_iff.mp hk
      have hkI : oddCoordIdx k ∈ orbitIdx Λ.recip L_n := mem_orbitIdxJ_iff.mp hkJ
      have hkK := hIK hkI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkK
      rcases hkK with ⟨j₀, hj1, hj2, hq⟩ | hq | hq
      · have hval : k.val = j₀.val := by
          have hodd : (oddCoordIdx k).val = 2 * k.val + 1 := rfl
          omega
        rw [hval]
        exact ⟨hj1, hj2⟩
      · have hodd : (oddCoordIdx k).val = 2 * k.val + 1 := rfl
        omega
      · have hodd : (oddCoordIdx k).val = 2 * k.val + 1 := rfl
        omega
    have hI_eq : orbitIdx Λ.recip L_n =
        insert (evenCoordIdx lastIdx)
          (insert (oddCoordIdx lastIdx) (J'.image oddCoordIdx)) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hqI
        have hqK := hIK hqI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqK
        rcases hqK with ⟨k, hk1, hk2, hqk⟩ | hq2 | hq1
        · right; right
          have hq_eq : oddCoordIdx k = q := Fin.ext (by simp [oddCoordIdx]; omega)
          have hkI : oddCoordIdx k ∈ orbitIdx Λ.recip L_n := hq_eq ▸ hqI
          have hkJ : k ∈ J := mem_orbitIdxJ_iff.mpr hkI
          have hkJ' : k ∈ J' := mem_orbitIdxJPrime_iff.mpr ⟨hkJ, hk2⟩
          exact ⟨k, hkJ', hq_eq⟩
        · left
          exact Fin.ext (by simp [evenCoordIdx, lastIdx]; omega)
        · right; left
          exact Fin.ext (by simp [oddCoordIdx, lastIdx]; omega)
      · rintro (rfl | rfl | ⟨k, hkJ', rfl⟩)
        · exact heven_last
        · exact hodd_last
        · exact mem_orbitIdxJ_iff.mp (mem_orbitIdxJPrime_iff.mp hkJ').1
    have hodd_inj : Function.Injective (oddCoordIdx (n := n)) := by
      intro a b hab
      have hval := congrArg Fin.val hab
      simp [oddCoordIdx] at hval
      exact Fin.ext (by omega)
    have hodd_notMem : oddCoordIdx lastIdx ∉ J'.image oddCoordIdx := by
      rw [Finset.mem_image]
      rintro ⟨k, hkJ', hkeq⟩
      have hval := congrArg Fin.val hkeq
      have hklt := (hJ'_bounds k hkJ').2
      simp [oddCoordIdx, lastIdx] at hval
      omega
    have heven_notMem :
        evenCoordIdx lastIdx ∉ insert (oddCoordIdx lastIdx) (J'.image oddCoordIdx) := by
      simp only [Finset.mem_insert, Finset.mem_image]
      rintro (heq | ⟨k, _, hkeq⟩)
      · have hval := congrArg Fin.val heq
        simp [evenCoordIdx, oddCoordIdx, lastIdx] at hval
      · have hval := congrArg Fin.val hkeq
        simp [evenCoordIdx, oddCoordIdx, lastIdx] at hval
        omega
    have hI_card : (orbitIdx Λ.recip L_n).card = J'.card + 2 := by
      rw [hI_eq, Finset.card_insert_of_notMem heven_notMem,
        Finset.card_insert_of_notMem hodd_notMem,
        Finset.card_image_of_injective J' hodd_inj]
    have hJ'_card : J'.card = orbitDim L_n - 2 := by
      have hdim := card_orbitIdx_eq_orbitDim hOrbit
      omega
    have hJ'_nonempty : J'.Nonempty :=
      Finset.card_pos.mp (by omega)
    have hJ_card : J.card = orbitDim L_n - 1 := by
      have hadd := card_orbitIdxJPrime_add_one B.hn Λ.recip L_n
      change J'.card + 1 = J.card at hadd
      omega
    let j : Fin (orbitDim L_n - 2) → Fin n := J'.orderEmbOfFin hJ'_card
    have hj_strict : StrictMono j := (J'.orderEmbOfFin hJ'_card).strictMono
    have hj_bounds : ∀ r : Fin (orbitDim L_n - 2), p + 1 ≤ (j r).val ∧ (j r).val < n - 1 :=
      fun r => hJ'_bounds (j r) (Finset.orderEmbOfFin_mem J' hJ'_card r)
    have hj_img : J' = Finset.univ.image j :=
      (Finset.image_orderEmbOfFin_univ J' hJ'_card).symm
    have hj_I : orbitIdx Λ.recip L_n =
        insert (evenCoordIdx lastIdx)
          (insert (oddCoordIdx lastIdx)
            (Finset.univ.image fun r => oddCoordIdx (j r))) := by
      rw [hI_eq, hj_img, Finset.image_image]
      rfl
    exact ⟨hn3, hJ'_nonempty, hJ'_card, hJ_card, hJ_eq_insert,
      ⟨j, hj_strict, hj_bounds, hj_img, hj_I⟩⟩
  -- Step 2: Weighted polynomial properties of `f_j` (`j ∈ J` and `j ∉ J`) via `lem71` and `weightVars`.
  have step2 :
      ∀ j : Fin n,
        ∃ P : Poly (Fin J.card),
          P ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) ∧
          W2.DependsOnZ {r : Fin J.card | Λ j ≤ Λ (J.orderEmbOfFin rfl r)} P ∧
          ∀ u : Cn J.card,
            Poly.toFn P u = orbitGraphF Λ.recip L_n (embedSubspace J u) j := by
    intro j
    by_cases hj : j ∈ J
    · have hj_mem : j ∈ Set.range (J.orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin]
      rcases hj_mem with ⟨r₀, hr₀⟩
      refine ⟨Poly.z r₀, ?_, ?_, ?_⟩
      · have hmem := z_mem_Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) r₀
        simpa [hr₀] using hmem
      · refine z_dependsOnZ ?_
        simp [hr₀]
      · intro u
        rw [orbitGraphF_of_mem hj]
        change Poly.zeval (Poly.z r₀) (fun r => u r) = embedSubspace J u j
        rw [Poly.zeval_z, ← hr₀, embedSubspace_apply_orderEmb]
    · let Pev := orbitPoly Λ.recip L_n (evenCoordIdx j)
      let Pod := orbitPoly Λ.recip L_n (oddCoordIdx j)
      have hPev_hom : MvPolynomial.IsWeightedHomogeneous (doubledRecip Λ.recip) Pev (Λ.recip j) := by
        simpa [Pev, doubledRecip_evenCoordIdx] using
          orbitPoly_isWeightedHomogeneous hOrbit (evenCoordIdx j)
      have hPod_hom : MvPolynomial.IsWeightedHomogeneous (doubledRecip Λ.recip) Pod (Λ.recip j) := by
        simpa [Pod, doubledRecip_oddCoordIdx] using
          orbitPoly_isWeightedHomogeneous hOrbit (oddCoordIdx j)
      let Q : Poly (Fin n) := realPolyToPoly Pev + Complex.I • realPolyToPoly Pod
      have hQ_hom : Q ∈ Hclass Λ.recip (Λ.recip j) :=
        Hclass.add (realPolyToPoly_mem_Hclass hPev_hom)
          (Hclass.smul Complex.I (realPolyToPoly_mem_Hclass hPod_hom))
      let P : Poly (Fin J.card) := restrictPoly J Q
      have hP_hom : P ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) :=
        restrictPoly_mem_Hclass J hQ_hom
      have hP_dep : W2.DependsOnZ {r : Fin J.card | Λ j ≤ Λ (J.orderEmbOfFin rfl r)} P := by
        let lam : Fin J.card → ℝ := fun r => (Λ.recip (J.orderEmbOfFin rfl r))⁻¹
        have hlam_pos : ∀ r : Fin J.card, 0 < lam r := fun r =>
          inv_pos.mpr (hLn.μ_pos (J.orderEmbOfFin rfl r))
        have hP_hom' : P ∈ Hclass (fun r => 1 / lam r) (Λ.recip j) := by
          have hfun : (fun r => 1 / lam r) = fun r => Λ.recip (J.orderEmbOfFin rfl r) := by
            funext r
            simp [lam]
          rwa [hfun]
        have hwv := (weightVars hlam_pos hP_hom').2.1.1
        have hset : {r : Fin J.card | 1 / lam r ≤ Λ.recip j} =
            {r : Fin J.card | Λ j ≤ Λ (J.orderEmbOfFin rfl r)} := by
          ext r
          change 1 / lam r ≤ Λ.recip j ↔ Λ j ≤ Λ (J.orderEmbOfFin rfl r)
          dsimp only [lam]
          rw [one_div, inv_inv]
          exact wtRecip_le_wtRecip_iff (Λ.one_le j) (Λ.one_le (J.orderEmbOfFin rfl r))
        rwa [← hset]
      refine ⟨P, hP_hom, hP_dep, ?_⟩
      intro u
      rw [orbitGraphF_of_notMem hj, toFn_restrictPoly]
      have hproj : projSubspace J (embedSubspace J u) = embedSubspace J u :=
        projSubspace_eq_self_of_mem (embedSubspace_mem_coordSubspace J u)
      rw [hproj]
      change Poly.zeval (realPolyToPoly Pev + Complex.I • realPolyToPoly Pod)
          (fun k => embedSubspace J u k) = _
      have hev : Poly.toFn (realPolyToPoly Pev) (embedSubspace J u) =
          (realPolyEval Pev (embedSubspace J u) : ℂ) := by
        rw [toFn_realPolyToPoly]
      have hod : Poly.toFn (realPolyToPoly Pod) (embedSubspace J u) =
          (realPolyEval Pod (embedSubspace J u) : ℂ) := by
        rw [toFn_realPolyToPoly]
      have hsm : Poly.zeval (Complex.I • realPolyToPoly Pod) (fun k => embedSubspace J u k) =
          Complex.I * Poly.toFn (realPolyToPoly Pod) (embedSubspace J u) := by
        rw [Algebra.smul_def, Poly.zeval_mul]
        simp [Poly.zeval, Poly.toFn]
      rw [Poly.zeval_add, hsm]
      change Poly.toFn (realPolyToPoly Pev) (embedSubspace J u) +
          Complex.I * Poly.toFn (realPolyToPoly Pod) (embedSubspace J u) = _
      rw [hev, hod]
  exact ⟨step1.1, step1.2.1, step1.2.2.1, step1.2.2.2.1, step1.2.2.2.2.1, step1.2.2.2.2.2, step2⟩

end Catlin.C84.W3
