import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W3a.Lem71
import Catlin.C84.W3a.LeviOnM
import Catlin.C84.W3a.NormalForm
import Catlin.DF78.W3b.Prop2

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

end Helpers

/-- [c84:aux:W3-T0M] Tangent space of the orbit manifold `M` at `0` (Catlin 1984, p. 562):
`T_0 M ⊆ span_ℝ {∂_{x_i} : i ≥ 2p + 3} ∩ ⋂_{k = p+2}^{n-1} ker dx_{2k-1}`, whence
`I ⊆ K := {2j : p + 2 ≤ j ≤ n - 1} ∪ {2n - 1, 2n}` and `m ≤ n - p`. -/
theorem tangentAtZero {n p : ℕ}
    {B : BoundarySystem n Set.univ 0 p (n - 1)} {Λ : Weight n}
    (h : W4.Thm61Hyp p (n - 1) Λ B)
    {L_n : VField n} (hL : IsCodimOneTField B.toBoundaryData p Λ L_n) :
    let M : Set (Cn n) := orbitMOfWeight Λ L_n
    let I : Finset (Fin (2 * n)) := orbitIdx Λ.recip L_n
    let K : Finset (Fin (2 * n)) :=
      Finset.univ.filter fun q : Fin (2 * n) =>
        (∃ j : Fin n, p + 1 ≤ j.val ∧ j.val < n - 1 ∧ q.val = 2 * j.val + 1) ∨
        q.val = 2 * n - 2 ∨ q.val = 2 * n - 1
    (∀ v ∈ realTangent M 0,
      v ∈ Submodule.span ℝ {w : Cn n | ∃ q : Fin (2 * n), 2 * p + 2 ≤ q.val ∧ w = realBasis q} ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 →
        realCoord ⟨2 * k.val, by have := k.isLt; omega⟩ v = 0) ∧
    I ⊆ K ∧
    orbitDim L_n ≤ n - p := by
  dsimp only
  set M : Set (Cn n) := orbitMOfWeight Λ L_n
  set I : Finset (Fin (2 * n)) := orbitIdx Λ.recip L_n
  set K : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun q : Fin (2 * n) =>
      (∃ j : Fin n, p + 1 ≤ j.val ∧ j.val < n - 1 ∧ q.val = 2 * j.val + 1) ∨
      q.val = 2 * n - 2 ∨ q.val = 2 * n - 1
  have hOrbit : Nonempty (OrbitData Λ.recip L_n) :=
    nonempty_orbitData_of_isCodimOneField hL.toIsCodimOneField
  -- Step 1: Apply DF78 Prop. 2(iii) with U = ℂⁿ, r = r_1, L = L_n using leviOnM and Lemma 7.1.
  have step1 : ∀ v ∈ realTangent M 0,
      v ∈ Catlin.DF78.nullSpace B.r1 0 ∧
        dAt (cplx B.r1) 0 v = 0 ∧
        leviAt (cplx B.r1) 0 v v = 0 := by
    have hlevi := leviOnM h hL
    have hprop2 := Catlin.DF78.prop2 isOpen_univ B.r1_def.smooth h.isPsh (Set.subset_univ M)
      (isEmbeddedSubmanifold_orbitM Λ.recip L_n)
    have him_coeff : (1 : ℂ) / (2 * Complex.I) = ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [div_eq_mul_inv]
    have hL_tan : ∀ z ∈ M,
        (Catlin.DF78.reField L_n).hol z ∈ realTangent M z ∧
          (Catlin.DF78.imField L_n).hol z ∈ realTangent M z := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have hre_eq : (Catlin.DF78.reField L_n).hol z = (1 / 2 : ℝ) • (fieldX1 L_n).hol z := rfl
        rw [hre_eq]
        exact Submodule.smul_mem _ _ (fieldX1_tangent_orbitM hOrbit hz)
      · have him_eq : (Catlin.DF78.imField L_n).hol z = (-1 / 2 : ℝ) • (fieldX2 L_n).hol z := by
          change (((1 : ℂ) / (2 * Complex.I)) • L_n) z = (-1 / 2 : ℝ) • (Complex.I • L_n z)
          rw [Pi.smul_apply, him_coeff, ← smul_smul, Complex.coe_smul]
        rw [him_eq]
        exact Submodule.smul_mem _ _ (fieldX2_tangent_orbitM hOrbit hz)
    have hL_r1 : ∀ z ∈ M, L_n.apply (cplx B.r1) z = 0 :=
      fun z _ => hL.satisfiesT.1 z (Set.mem_univ z)
    have hL_levi : ∀ z ∈ M, leviAt (cplx B.r1) z (L_n z) (L_n z) = 0 := by
      intro z hz
      rw [← CVField.ddbar_ofHol_ofBar]
      exact (hlevi.1 z hz).2
    exact
      (hprop2.2.2 L_n hL.toIsCodimOneField.contDiff_L.contDiffOn hL_tan hL_r1 hL_levi).2
        0 (zero_mem_orbitM Λ.recip L_n)
        ((realTangent_orbitM_eq_bracketSpanAt hOrbit (zero_mem_orbitM Λ.recip L_n)).trans
          (bracketSpanAt_eq_df78_iteratedBrackets hL.toIsCodimOneField 0))
  -- Step 2: Normal form of 𝒩_0(r_1) gives v_j = 0 for j ≤ p, hence dx_q(v) = 0 for q < 2p + 2.
  have step2 : ∀ v ∈ realTangent M 0,
      v ∈ Submodule.span ℝ {w : Cn n | ∃ q : Fin (2 * n), 2 * p + 2 ≤ q.val ∧ w = realBasis q} := by
    intro v hv
    obtain ⟨_, hd0, hlevi0⟩ := step1 v hv
    obtain ⟨_, _, _, _, _, hd_norm, _, _⟩ :=
      normalForm h.hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized
        h.commutator_eq h.isPsh
    have hv0 : v ⟨0, B.hn⟩ = 0 := by
      rw [← hd_norm.1 ⟨0, B.hn⟩ (Or.inl rfl) v]
      exact hd0
    have hvp : ∀ j : Fin p, v ⟨j.val + 1, by have := B.hpv; omega⟩ = 0 := by
      have hsum : leviAt (cplx B.r1) 0 v v =
          ∑ j : Fin p,
            v ⟨j.val + 1, by have := B.hpv; omega⟩ *
              starRingEnd ℂ (v ⟨j.val + 1, by have := B.hpv; omega⟩) :=
        hd_norm.2 v v
      rw [hlevi0] at hsum
      have hre_sum : (∑ j : Fin p, ‖v ⟨j.val + 1, by have := B.hpv; omega⟩‖ ^ 2) = 0 := by
        have hre := congrArg Complex.re hsum.symm
        simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum,
          ← Complex.ofReal_pow] using hre
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at hre_sum
      intro j
      have hnorm : ‖v ⟨j.val + 1, by have := B.hpv; omega⟩‖ = 0 :=
        sq_eq_zero_iff.mp (hre_sum j (Finset.mem_univ j))
      exact norm_eq_zero.mp hnorm
    have hv_le : ∀ j : Fin n, j.val ≤ p → v j = 0 := by
      intro j hj
      by_cases hj0 : j.val = 0
      · have heq : j = ⟨0, B.hn⟩ := Fin.ext hj0
        simpa [heq] using hv0
      · have heq : j = ⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [heq]
        exact hvp ⟨j.val - 1, by omega⟩
    have hcoord0 : ∀ q : Fin (2 * n), q.val < 2 * p + 2 → realCoord q v = 0 := by
      intro q hq
      have hqdiv : q.val / 2 ≤ p := by omega
      have hzq := hv_le ⟨q.val / 2, by have := q.isLt; omega⟩ hqdiv
      by_cases hpar : q.val % 2 = 0 <;> simp [realCoord, hpar, hzq]
    have hv_sum : v = ∑ q : Fin (2 * n), realCoord q v • realBasis q := by
      apply realCoord_ext
      intro q
      rw [← realCoordCLM_apply q (∑ q' : Fin (2 * n), realCoord q' v • realBasis q'), map_sum]
      simp only [map_smul, realCoordCLM_apply, smul_eq_mul, realCoord_realBasis, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : 2 * p + 2 ≤ q.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩)
    · have h0 : realCoord q v = 0 := hcoord0 q (by omega)
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  -- Step 3: r_k|_M = 0 (leviOnM) and normal form give 2 Re(v_k) = dr_k(0)(v) = 0 for p + 1 ≤ k < n - 1.
  have step3 : ∀ v ∈ realTangent M 0, ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 →
      realCoord ⟨2 * k.val, by have := k.isLt; omega⟩ v = 0 := by
    intro v hv k hk1 hk2
    have hlevi := leviOnM h hL
    have hk_act : W4.IsActiveSystemIdx p (n - 1) k := Or.inr ⟨hk1, hk2⟩
    have hvan : B.r k ∈ localVanishingFns M 0 :=
      ⟨Set.univ, isOpen_univ, Set.mem_univ 0, B.rk_smooth k hk1 hk2,
        fun w hw => hlevi.2.1 k hk_act w hw.1⟩
    have hfd0 : fderiv ℝ (B.r k) 0 v = 0 := hv (B.r k) hvan
    rw [fderiv_eq_two_re_dAt] at hfd0
    obtain ⟨_, _, _, _, _, hd_norm, _, _⟩ :=
      normalForm h.hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized
        h.commutator_eq h.isPsh
    have hd_eq : dAt (cplx (B.r k)) 0 v = v k := hd_norm.1 k hk_act v
    rw [hd_eq] at hfd0
    have hre : (v k).re = 0 := by linarith
    simpa [realCoord_even] using hre
  -- Step 4: Any q ∉ K has dx_q|_{T_0 M} = 0 by Steps 2–3, contradicting Lemma 7.1(i); so I ⊆ K and m ≤ n - p.
  have step4 : I ⊆ K ∧ orbitDim L_n ≤ n - p := by
    have hI_sub : I ⊆ K := by
      intro q hqI
      by_contra hqK
      have hcoord_zero : ∀ v ∈ realTangent M 0, realCoord q v = 0 := by
        intro v hv
        by_cases hlt : q.val < 2 * p + 2
        · have hv_span := step2 v hv
          have hker :
              Submodule.span ℝ
                {w : Cn n | ∃ q' : Fin (2 * n), 2 * p + 2 ≤ q'.val ∧ w = realBasis q'} ≤
                LinearMap.ker (realCoordCLM q).toLinearMap := by
            rw [Submodule.span_le]
            rintro _ ⟨q', hq', rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realCoordCLM_apply]
            have hne : q ≠ q' := fun hqq' => by subst hqq'; omega
            simp [realCoord_realBasis, hne]
          simpa [realCoordCLM_apply] using hker hv_span
        · have hge : 2 * p + 2 ≤ q.val := by omega
          have hqlt := q.isLt
          have hk_lt : q.val / 2 < n - 1 := by
            by_contra hk_ge
            have hge2 : 2 * n - 2 ≤ q.val := by omega
            have hor : q.val = 2 * n - 2 ∨ q.val = 2 * n - 1 := by omega
            apply hqK
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr hor
          let k : Fin n := ⟨q.val / 2, by omega⟩
          have hk1 : p + 1 ≤ k.val := by dsimp [k]; omega
          have hk2 : k.val < n - 1 := hk_lt
          have hpar : q.val % 2 = 0 := by
            by_contra hodd
            have hmod1 : q.val = 2 * k.val + 1 := by dsimp [k]; omega
            apply hqK
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨k, hk1, hk2, hmod1⟩
          have hq_eq : q = ⟨2 * k.val, by have := k.isLt; omega⟩ := by
            apply Fin.ext
            dsimp [k]
            omega
          rw [hq_eq]
          exact step3 v hv k hk1 hk2
      exact (not_mem_orbitIdx_of_realCoord_eq_zero_on_tangent hcoord_zero) hqI
    refine ⟨hI_sub, ?_⟩
    rw [← card_orbitIdx_eq_orbitDim hOrbit]
    let K_img : Finset (Fin (2 * n)) :=
      (Finset.univ : Finset (Fin (n - p - 2))).image
        fun i : Fin (n - p - 2) => (⟨2 * (p + 1 + i.val) + 1, by
          have := B.hpv; have := i.isLt; omega⟩ : Fin (2 * n))
    let K_pair : Finset (Fin (2 * n)) :=
      {⟨2 * n - 2, by have := B.hn; omega⟩, ⟨2 * n - 1, by have := B.hn; omega⟩}
    have hK_sub : K ⊆ K_img ∪ K_pair := by
      intro q hqK
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hqK
      rw [Finset.mem_union]
      rcases hqK with ⟨j, hj1, hj2, hjq⟩ | hq2 | hq1
      · left
        rw [Finset.mem_image]
        refine ⟨⟨j.val - (p + 1), by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp
        omega
      · right
        simp [K_pair, Fin.ext_iff, hq2]
      · right
        simp [K_pair, Fin.ext_iff, hq1]
    have himg_le : K_img.card ≤ n - p - 2 := by
      simpa using (Finset.card_image_le (f := fun i : Fin (n - p - 2) =>
        (⟨2 * (p + 1 + i.val) + 1, by have := B.hpv; have := i.isLt; omega⟩ : Fin (2 * n)))
        (s := Finset.univ))
    have hpair_le : K_pair.card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hcard_K : K.card ≤ n - p := by
      have h1 : K.card ≤ (K_img ∪ K_pair).card := Finset.card_le_card hK_sub
      have h2 : (K_img ∪ K_pair).card ≤ K_img.card + K_pair.card := Finset.card_union_le _ _
      have := B.hpv
      have := B.hvn
      omega
    exact (Finset.card_le_card hI_sub).trans hcard_K
  exact ⟨fun v hv => ⟨step2 v hv, step3 v hv⟩, step4.1, step4.2⟩

end Catlin.C84.W3
