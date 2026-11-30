import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W3c.IndexJ
import Catlin.C84.W3c.GraphEquations
import Catlin.C84.W3c.CrProperty
import Catlin.C84.W3c.Lem75
import Catlin.C84.W3a.LinearPullback
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W3a.LeviOnM
import Catlin.C84.W3a.Lem71
import Catlin.C84.W4a.LevelPredicate
import Catlin.DF78.W3b.GraphData
import Catlin.DF78.W3b.Frame
import Catlin.Standard.Holomorphic.Pullback
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem hclassVF10_pullback_kmaps {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 Λ.recip s) :
    VField.pullback Φ L ∈ HclassVF10 Λ.recip s := by
  let Ls : W2.ParamWeight n := W2.ParamWeight.ofWeight hfin zero_lt_one
  have hrec : Ls.recip = Λ.recip := W2.ParamWeight.recip_ofWeight hfin zero_lt_one
  let F : Cn n × Cn 0 → Cn n := fun x => Φ x.1
  have hF_slice : paramSlice F 0 = Φ := rfl
  have hF : F ∈ Ls.kmaps 0 :=
    (mem_KmapsParam_zero_iff Ls.base.recip_pos Ls.eps F).mpr
      (by rw [hF_slice]; change Φ ∈ Kmaps Ls.recip; rwa [hrec])
  have hLP : ∀ j : Fin n, (fun x : Cn n × Cn 0 => L x.1 j) ∈ Ls.hclassFn 0 (Ls.recip j - s) := by
    intro j
    refine (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip j - s) _).mpr ?_
    change L.coeff j ∈ HclassFn Ls.recip (Ls.recip j - s)
    rw [hrec]
    exact hL j
  obtain ⟨hb_eq, hb_mem⟩ := (W2.pullbackClasses Ls hF).2 s (fun x => L x.1) hLP
  intro l
  have hbl := (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip l - s) _).mp (hb_mem l)
  rw [hrec] at hbl
  convert hbl using 1
  funext w
  exact hb_eq 0 w l

private theorem satisfiesTOn_pullback_univ {n p μ : ℕ} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ Set.univ Set.univ)
    {D : BoundaryData n} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) Set.univ)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) Set.univ)
    {X : VField n} (hX : D.SatisfiesTOn p μ hn Set.univ X) :
    (D.pullback Φ).SatisfiesTOn p μ hn Set.univ (VField.pullback Φ X) := by
  have hr0_cplx : ContDiffOn ℝ ∞ (cplx (D.r ⟨0, hn⟩)) Set.univ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hr0
  refine ⟨fun w _ => ?_, fun j hj1 hjp w _ => ?_, fun k hk1 hkμ w _ => ?_⟩
  · have hr_diff : DifferentiableAt ℝ (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      (hr0_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r ⟨0, hn⟩) ∘ Φ) w = 0
    rw [VField.pullback_apply hBi X (Set.mem_univ w) hr_diff]
    exact hX.1 (Φ w) (Set.mem_univ _)
  · have hr_c2 : ContDiffAt ℝ 2 (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      (hr0_cplx.of_le (by simp)).contDiffAt Filter.univ_mem
    simp only [BoundaryData.pullback_L, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
    change CVField.ddbar (cplx (D.r ⟨0, hn⟩) ∘ Φ)
      (CVField.pullback Φ (CVField.ofHol X))
      (CVField.pullback Φ (CVField.ofBar (D.L j))) w = 0
    rw [CVField.pullback_ddbar hBi _ _ (Set.mem_univ w) hr_c2]
    exact hX.2.1 j hj1 hjp (Φ w) (Set.mem_univ _)
  · have hrk_cplx : ContDiffOn ℝ ∞ (cplx (D.r k)) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hrk k hk1 hkμ)
    have hr_diff : DifferentiableAt ℝ (cplx (D.r k)) (Φ w) :=
      (hrk_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r k) ∘ Φ) w = 0
    rw [VField.pullback_apply hBi X (Set.mem_univ w) hr_diff]
    exact hX.2.2 k hk1 hkμ (Φ w) (Set.mem_univ _)

private theorem dz_coord_apply {n : ℕ} (j i : Fin n) (w : Cn n) :
    dz j (fun u : Cn n => u i) w = if i = j then 1 else 0 := by
  let L : Cn n →L[ℂ] ℂ := EuclideanSpace.proj i
  have hfd : fderiv ℝ (fun u : Cn n => u i) w = L.restrictScalars ℝ :=
    (L.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ (fun u : Cn n => u i) w (Cn.e j) = (Cn.e j : Cn n) i := by
    rw [hfd]; rfl
  have h2 : fderiv ℝ (fun u : Cn n => u i) w (Complex.I • Cn.e j) = Complex.I * (Cn.e j : Cn n) i := by
    rw [hfd]
    change L (Complex.I • Cn.e j) = Complex.I * L (Cn.e j)
    exact map_smul L Complex.I (Cn.e j)
  rw [dz, dzDir, h1, h2]
  have he : ((Cn.e j : Cn n) i) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  rw [he]
  split_ifs <;> simp
  ring

private theorem dz_const_on_line {n : ℕ} {g : Cn n → ℂ} {j : Fin n} {w : Cn n}
    (hg : DifferentiableAt ℝ g w)
    (h1 : ∀ t : ℝ, g (w + t • (Cn.e j : Cn n)) = g w)
    (h2 : ∀ t : ℝ, g (w + t • (Complex.I • (Cn.e j : Cn n))) = g w) :
    dz j g w = 0 := by
  have hdir : ∀ v : Cn n, (∀ t : ℝ, g (w + t • v) = g w) → fderiv ℝ g w v = 0 := by
    intro v hv
    have hc : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hg0 : HasFDerivAt g (fderiv ℝ g w) (w + (0 : ℝ) • v) := by
      simpa using hg.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => g (w + t • v)) (fderiv ℝ g w v) 0 :=
      hg0.comp_hasDerivAt 0 hc
    have hconst : HasDerivAt (fun t : ℝ => g (w + t • v)) 0 0 := by
      have heq : (fun t : ℝ => g (w + t • v)) = fun _ => g w := funext hv
      rw [heq]
      exact hasDerivAt_const 0 (g w)
    exact hcomp.unique hconst
  rw [dz, dzDir, hdir _ h1, hdir _ h2]
  simp

private theorem projSubspace_add_smul_of_notMem {n : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (_hj : j ∉ J) (w v : Cn n) (hv : ∀ i ∈ J, v i = 0) (t : ℝ) :
    projSubspace J (w + t • v) = projSubspace J w := by
  apply Cn.ext
  intro i
  by_cases hi : i ∈ J
  · simp [projSubspace, hi, hv i hi]
  · simp [projSubspace, hi]

private theorem dz_mapPhi_of_notMem {n : ℕ} (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n) (i : Fin n) (w : Cn n) :
    dz j (fun u => mapPhi D μ L_n u i) w = if i = j then 1 else 0 := by
  by_cases hi : i ∈ orbitIdxJ μ L_n
  · have hfn : (fun u => mapPhi D μ L_n u i) = fun u => u i :=
      funext fun u => mapPhi_of_mem D μ L_n hi u
    rw [hfn, dz_coord_apply]
  · have hfn : (fun u => mapPhi D μ L_n u i) =
        (fun u => u i) + (fun u => Poly.toFn (mapPhiPoly D μ L_n i) (projSubspace (orbitIdxJ μ L_n) u)) :=
      funext fun u => mapPhi_of_notMem D μ L_n hi u
    rw [hfn]
    have hg_diff : DifferentiableAt ℝ
        (fun u => Poly.toFn (mapPhiPoly D μ L_n i) (projSubspace (orbitIdxJ μ L_n) u)) w := by
      have h1 : ContDiff ℝ ∞ (Poly.toFn (mapPhiPoly D μ L_n i)) :=
        IsCodimOneField.contDiff_polyToFn _
      have h2 : ContDiff ℝ ∞ (projSubspace (orbitIdxJ μ L_n)) := by
        have heq : projSubspace (orbitIdxJ μ L_n) =
            ⇑((projSubspaceCLM (orbitIdxJ μ L_n)).restrictScalars ℝ) :=
          funext fun u => (projSubspaceCLM_apply _ u).symm
        rw [heq]
        exact ((projSubspaceCLM (orbitIdxJ μ L_n)).restrictScalars ℝ).contDiff
      exact (h1.comp h2).contDiffAt.differentiableAt (by simp)
    have hcoord_diff : DifferentiableAt ℝ (fun u : Cn n => u i) w :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    rw [dz_add j hcoord_diff hg_diff, dz_coord_apply]
    have hev1 : ∀ t : ℝ,
        Poly.toFn (mapPhiPoly D μ L_n i) (projSubspace (orbitIdxJ μ L_n) (w + t • (Cn.e j : Cn n))) =
          Poly.toFn (mapPhiPoly D μ L_n i) (projSubspace (orbitIdxJ μ L_n) w) := by
      intro t
      rw [projSubspace_add_smul_of_notMem hj w (Cn.e j) (fun k hk => by
        have hne : k ≠ j := fun h => hj (h ▸ hk)
        simp [hne]) t]
    have hev2 : ∀ t : ℝ,
        Poly.toFn (mapPhiPoly D μ L_n i)
            (projSubspace (orbitIdxJ μ L_n) (w + t • (Complex.I • (Cn.e j : Cn n)))) =
          Poly.toFn (mapPhiPoly D μ L_n i) (projSubspace (orbitIdxJ μ L_n) w) := by
      intro t
      rw [projSubspace_add_smul_of_notMem hj w (Complex.I • (Cn.e j : Cn n)) (fun k hk => by
        have hne : k ≠ j := fun h => hj (h ▸ hk)
        simp [hne]) t]
    rw [dz_const_on_line hg_diff hev1 hev2, add_zero]

private theorem notMem_orbitIdxJ_of_le_p {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n) (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n) (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) {k : Fin n} (hk : k.val ≤ p) :
    k ∉ orbitIdxJ Λ.recip L_n := by
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  rcases hIdx with ⟨hp3, _, _, _, hJ_ins, ⟨jMap, _, hjMap_rng, hjMap_img, _⟩, _⟩
  intro hkJ
  have hk_ins : k ∈ insert (⟨n - 1, hT.hv⟩ : Fin n) (orbitIdxJPrime Λ.recip L_n) := by
    simpa only [← hJ_ins] using hkJ
  rcases Finset.mem_insert.mp hk_ins with rfl | hk'
  · dsimp at hk; omega
  · rw [hjMap_img] at hk'
    rcases Finset.mem_image.mp hk' with ⟨r, _, rfl⟩
    have := (hjMap_rng r).1
    omega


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

private theorem nonempty_phiData {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n) (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n) (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    Nonempty (PhiData B.toBoundaryData Λ.recip L_n) := by
  refine ⟨PhiData.ofSubspaceHolomorphicExt ?_⟩
  set J := orbitIdxJ Λ.recip L_n
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  have hJcard : J.card = orbitDim L_n - 1 := hIdx.2.2.2.1
  have hQ : 1 ≤ J.card := by omega
  let μJ : Fin J.card → ℝ := fun r => Λ.toRealTuple (J.orderEmbOfFin rfl r)
  have hfin : Λ.IsFinite := hT.isStandard.isFinite
  have hμJ_pos : ∀ r : Fin J.card, 0 < μJ r := fun r =>
    inv_pos.mpr ((Λ.isFinite_iff_recip_pos.mp hfin) (J.orderEmbOfFin rfl r))
  have hμJ_inv : (fun r : Fin J.card => (μJ r)⁻¹) = fun r => Λ.recip (J.orderEmbOfFin rfl r) := by
    funext r
    simp [μJ, Weight.toRealTuple]
  let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
    orbitDefS B.toBoundaryData Λ.recip L_n
      (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
  have hGE := graphEquations B Λ hT L_n hLn hm
  dsimp only at hGE
  have hs : ∀ a : Fin (J.card - 1),
      ∃ S σ : Poly (Fin J.card),
        cplx (sSub a) = Poly.toFn S ∧
        S ∈ Hclass (fun i => (μJ i)⁻¹) (μJ (a.castLE (Nat.sub_le J.card 1)))⁻¹ ∧
        W2.DependsOnZ {i : Fin J.card | μJ (a.castLE (Nat.sub_le J.card 1)) < μJ i} σ ∧
        ∀ z : Cn J.card,
          cplx (sSub a) z =
            ((2 * (z (a.castLE (Nat.sub_le J.card 1))).re : ℝ) : ℂ) + Poly.toFn σ z := by
    intro a
    obtain ⟨S, σ, hS1, hS2, hσ1, hσ2⟩ := hGE.1 a
    refine ⟨S, σ, hS1, ?_, ?_, hσ2⟩
    · have hpt := congrFun hμJ_inv (a.castLE (Nat.sub_le J.card 1))
      rw [hμJ_inv, hpt]
      exact hS2
    · have hset : {i : Fin J.card | μJ (a.castLE (Nat.sub_le J.card 1)) < μJ i} =
          {r : Fin J.card | Λ (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) <
            Λ (J.orderEmbOfFin rfl r)} := by
        ext r
        simp only [Set.mem_ofPred_eq, μJ]
        rw [← WithTop.coe_lt_coe (α := ℝ),
          Λ.coe_toRealTuple_of_ne_top (hfin _), Λ.coe_toRealTuple_of_ne_top (hfin _)]
      rwa [hset]
  let N_J : Set (Cn J.card) :=
    {u : Cn J.card | embedSubspace J u ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n}
  have hN_eq : N_J = {w : Cn J.card | ∀ a : Fin (J.card - 1), sSub a w = 0} := by
    ext u
    simp only [N_J, Set.mem_ofPred_eq, orbitSubmanifoldN]
    constructor
    · rintro ⟨_, hvan⟩ a
      have ha_mem := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm _).mpr ⟨a, rfl⟩
      exact hvan _ ha_mem
    · intro hs0
      refine ⟨embedSubspace_mem_coordSubspace J u, fun k hk => ?_⟩
      obtain ⟨a, rfl⟩ := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm k).mp hk
      exact hs0 a
  have hCR_sys := crProperty B Λ hT L_n hLn hm
  dsimp only at hCR_sys
  intro j _
  obtain ⟨P₀, hP₀_homog, _, hP₀_eq⟩ := hIdx.2.2.2.2.2.2 j
  have hP₀_homog' : P₀ ∈ Hclass (fun i => (μJ i)⁻¹) (Λ.recip j) := by
    simpa [hμJ_inv] using hP₀_homog
  have hCR : ∀ E : VField J.card,
      (∀ z ∈ {w : Cn J.card | ∀ a : Fin (J.card - 1), sSub a w = 0},
        E z ∈ crTangent {w : Cn J.card | ∀ a : Fin (J.card - 1), sSub a w = 0} z) →
      ∀ z ∈ {w : Cn J.card | ∀ a : Fin (J.card - 1), sSub a w = 0},
        E.applyBar (Poly.toFn P₀) z = 0 := by
    rw [← hN_eq]
    exact (hCR_sys.2 j P₀ hP₀_eq).2
  obtain ⟨Ftilde, hFt_hom, hFt_hol, hFt_eq⟩ :=
    lem75 hQ μJ hμJ_pos sSub hs hP₀_homog' hCR
  refine ⟨Ftilde, ?_, hFt_hol, fun u hu => ?_⟩
  · simpa [hμJ_inv] using hFt_hom
  · have hu' : u ∈ {w : Cn J.card | ∀ a : Fin (J.card - 1), sSub a w = 0} := by
      rwa [← hN_eq]
    rw [hFt_eq u hu', hP₀_eq u]

private theorem pullback_mem_crTangent {n : ℕ} {Φ Ψ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ Set.univ Set.univ)
    (hL : ∀ w : Cn n, Ψ (Φ w) = w) (hR : ∀ z : Cn n, Φ (Ψ z) = z)
    (hΨ_diff : Differentiable ℂ Ψ)
    {M : Set (Cn n)} {L_n : VField n} {w : Cn n}
    (hTan : L_n (Φ w) ∈ crTangent M (Φ w)) :
    VField.pullback Φ L_n w ∈ crTangent (Φ ⁻¹' M) w := by
  have hΦ_at : DifferentiableAt ℂ Φ w :=
    hBi.differentiableOn.differentiableAt Filter.univ_mem
  have hBij : Function.Bijective (fderiv ℂ Φ w) := hBi.bijective_fderiv (Set.mem_univ w)
  have hfd_pull : fderiv ℂ Φ w (VField.pullback Φ L_n w) = L_n (Φ w) :=
    apply_clmInv hBij (L_n (Φ w))
  have hΨ_cont : Continuous Ψ := hΨ_diff.continuous
  have hΨ_smoothOn : ContDiffOn ℝ ∞ Ψ Set.univ :=
    hΨ_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl
  have hMem : ∀ v : Cn n, fderiv ℂ Φ w v ∈ realTangent M (Φ w) →
      v ∈ realTangent (Φ ⁻¹' M) w := by
    intro v hvM φ hφ
    rcases hφ with ⟨W, hW, hwW, hφ_sm, hφ_van⟩
    let ψ : Cn n → ℝ := φ ∘ Ψ
    have hψ_van_fn : ψ ∈ localVanishingFns M (Φ w) := by
      refine ⟨Ψ ⁻¹' W, hW.preimage hΨ_cont, by simp [hL w, hwW], ?_, ?_⟩
      · exact hφ_sm.comp (hΨ_smoothOn.mono (Set.subset_univ _)) (fun _ hz => hz)
      · rintro z ⟨hzM, hzW⟩
        exact hφ_van (Ψ z) ⟨by show Φ (Ψ z) ∈ M; rw [hR z]; exact hzM, hzW⟩
    have hψ_at : DifferentiableAt ℝ ψ (Φ w) :=
      ((hφ_sm.comp (hΨ_smoothOn.mono (Set.subset_univ _)) (fun _ hz => hz)).contDiffAt
        ((hW.preimage hΨ_cont).mem_nhds (by simp [hL w, hwW]))).differentiableAt (by simp)
    have hcomp_eq : ψ ∘ Φ = φ := funext fun y => by simp [ψ, hL y]
    have hcomp_deriv : fderiv ℝ (ψ ∘ Φ) w v = fderiv ℝ ψ (Φ w) (fderiv ℂ Φ w v) := by
      have hc := (hψ_at.hasFDerivAt.comp w (hΦ_at.hasFDerivAt.restrictScalars ℝ)).fderiv
      exact congrArg (fun T : Cn n →L[ℝ] ℝ => T v) hc
    rw [← hcomp_eq, hcomp_deriv]
    exact hvM ψ hψ_van_fn
  refine ⟨hMem _ (by rw [hfd_pull]; exact hTan.1), hMem _ ?_⟩
  rw [map_smul, hfd_pull]
  exact hTan.2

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


private noncomputable def substInvPoly {n : ℕ} (Q : Fin n → Poly (Fin n)) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.aeval (Sum.elim Q (fun i => Poly.conjPoly (Q i)))

private theorem toFn_substInvPoly {n : ℕ} (Q : Fin n → Poly (Fin n))
    (g : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (substInvPoly Q g) z = Poly.toFn g (Cn.mk fun i => Poly.toFn (Q i) z) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [substInvPoly, Poly.toFn, Poly.zeval]
  | add p r hp hr =>
      simp only [map_add, Poly.toFn, Poly.zeval_add] at hp hr ⊢
      rw [hp, hr]
  | mul_X p s hp =>
      simp only [map_mul, Poly.toFn, Poly.zeval_mul] at hp ⊢
      rw [hp]
      congr 1
      rw [substInvPoly, MvPolynomial.aeval_X]
      cases s with
      | inl i => simp [Poly.zeval]
      | inr i =>
          rw [Sum.elim_inr]
          change Poly.toFn (Poly.conjPoly (Q i)) z =
            Poly.zeval (Poly.zbar i) fun j => Poly.toFn (Q j) z
          rw [Poly.zeval_zbar]
          exact Poly.toFn_conjPoly (Q i) z

end Helpers

/-- [c84:aux:W3-Bprime] Properties of the pulled-back system `ℬ'_{n-1} = Φ^* ℬ_{n-1}`, the fields `L'_k`, the orbit preimage `M' = Φ⁻¹(M)`, and the curve `T = M' ∩ R`. -/
theorem Bprime {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let D' := bPrimeData B.toBoundaryData Λ.recip L_n
    let ρ := rhoFn B.toBoundaryData Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
    let M' := orbitMPrime B.toBoundaryData Λ.recip L_n
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    ((∃ B' : BoundarySystem n Set.univ 0 p (n - 1),
        B'.toBoundaryData = D' ∧
        B' ∈ HomogeneousSystem p (n - 1) Λ ∧
        IsPshOn Set.univ B'.r1 ∧
        commutatorMultitypeV B' = Λ.prefixTuple (n - 1) ∧
        W4.AllHomogAdmissibleListsVanish p (n - 1) Λ B'.toBoundaryData) ∧
      (∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
        cplx (ρ k) ∈ HclassFn Λ.recip (Λ.recip k)) ∧
      (∀ k : Fin n, 1 ≤ k.val → L' k ∈ HclassVF10 Λ.recip (Λ.recip k)) ∧
      D'.SatisfiesTOn p (n - 1) B.hn Set.univ L'_n ∧
      (∀ w : Cn n, dz ⟨0, B.hn⟩ (cplx (ρ ⟨0, B.hn⟩)) w = 1) ∧
      (∀ (b : Fin n) (w : Cn n), dz ⟨0, B.hn⟩ (dzbar b (cplx (ρ ⟨0, B.hn⟩))) w = 0) ∧
      (∀ a b : Fin n, 1 ≤ a.val → a.val ≤ p → 1 ≤ b.val → b.val ≤ p →
        ∀ w : Cn n, dz a (dzbar b (cplx (ρ ⟨0, B.hn⟩))) w = if a = b then 1 else 0) ∧
      (∀ (j k : Fin n), (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
        ∀ w : Cn n,
          dz j (cplx (ρ k)) w =
            ∑ i : Fin n, dz i (cplx (B.r k)) (Φ w) * dz j (fun u => Φ u i) w) ∧
      (∀ j ∉ J, ∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
        ∀ w : Cn n, dz j (cplx (ρ k)) w = dz j (cplx (B.r k)) (Φ w))) ∧
    (M' = orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
      (∀ w ∈ M', L'_n w ∈ crTangent M' w) ∧
      (∀ u : Cn J.card, embedSubspace J u ∈ M' →
        L'_n (embedSubspace J u) = embedSubspace J (DF78.graphFieldE0 sSub u))) ∧
    (curveT B.toBoundaryData Λ.recip L_n =
      {w : Cn n | ∃ t : ℝ,
        w = ((Complex.I * (t : ℂ)) : ℂ) • Cn.e (orbitFirstIdx B.hn Λ.recip L_n)}) ∧
    ((∀ g : Poly (Fin n),
        (∀ w ∈ M', Poly.toFn g w = 0) ↔
          ∀ Ls : _root_.List (CVField n),
            (∀ X ∈ Ls, X = CVField.ofHol L'_n ∨ X = CVField.ofBar L'_n) →
            CVField.applyList Ls (Poly.toFn g) 0 = 0) ∧
      (∀ w ∈ M',
        leviAt (cplx (ρ ⟨0, B.hn⟩)) w (L'_n w) (L'_n w) = 0 ∧
        CVField.d (cplx (ρ ⟨0, B.hn⟩))
          ((CVField.ofHol L'_n).bracket (CVField.ofBar L'_n)) w = 0 ∧
        ρ ⟨0, B.hn⟩ w = 0 ∧
        ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ρ k w = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ w : Cn n,
        (L' k).apply (cplx (ρ ⟨0, B.hn⟩)) w = 0 ∧
        (L' k).applyBar (cplx (ρ ⟨0, B.hn⟩)) w = 0) ∧
      (∀ w_word : Word n,
        2 ≤ w_word.length →
        (∀ x ∈ w_word, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
        w_word.IsOrdered →
        w_word.weightVal Λ.recip < 1 →
        ∀ w ∈ M', evalListD (cplx (ρ ⟨0, B.hn⟩)) (Word.realize L' w_word) w = 0)) := by
  -- Step 1 (a): Properties of ℬ'_{n-1}, ρ_k, L'_k, (T1)-(T6) except (T3), and Wirtinger derivatives.
  have step1 :
      (∃ B' : BoundarySystem n Set.univ 0 p (n - 1),
          B'.toBoundaryData = bPrimeData B.toBoundaryData Λ.recip L_n ∧
          B' ∈ HomogeneousSystem p (n - 1) Λ ∧
          IsPshOn Set.univ B'.r1 ∧
          commutatorMultitypeV B' = Λ.prefixTuple (n - 1) ∧
          W4.AllHomogAdmissibleListsVanish p (n - 1) Λ B'.toBoundaryData) ∧
        (∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          cplx (rhoFn B.toBoundaryData Λ.recip L_n k) ∈ HclassFn Λ.recip (Λ.recip k)) ∧
        (∀ k : Fin n, 1 ≤ k.val → fieldLPrime B.toBoundaryData Λ.recip L_n k ∈ HclassVF10 Λ.recip (Λ.recip k)) ∧
        (bPrimeData B.toBoundaryData Λ.recip L_n).SatisfiesTOn p (n - 1) B.hn Set.univ
          (fieldLnPrime B.toBoundaryData Λ.recip L_n) ∧
        (∀ w : Cn n, dz ⟨0, B.hn⟩ (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩)) w = 1) ∧
        (∀ (b : Fin n) (w : Cn n),
          dz ⟨0, B.hn⟩ (dzbar b (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))) w = 0) ∧
        (∀ a b : Fin n, 1 ≤ a.val → a.val ≤ p → 1 ≤ b.val → b.val ≤ p →
          ∀ w : Cn n,
            dz a (dzbar b (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))) w =
              if a = b then 1 else 0) ∧
        (∀ (j k : Fin n), (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          ∀ w : Cn n,
            dz j (cplx (rhoFn B.toBoundaryData Λ.recip L_n k)) w =
              ∑ i : Fin n,
                dz i (cplx (B.r k)) (mapPhi B.toBoundaryData Λ.recip L_n w) *
                  dz j (fun u => mapPhi B.toBoundaryData Λ.recip L_n u i) w) ∧
        (∀ j ∉ orbitIdxJ Λ.recip L_n, ∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          ∀ w : Cn n,
            dz j (cplx (rhoFn B.toBoundaryData Λ.recip L_n k)) w =
              dz j (cplx (B.r k)) (mapPhi B.toBoundaryData Λ.recip L_n w)) := by
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let D' := bPrimeData B.toBoundaryData Λ.recip L_n
    let ρ := rhoFn B.toBoundaryData Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
    have hΦ : Φ ∈ Λ.kmaps := mapPhi_mem_Kmaps B.toBoundaryData Λ.recip L_n
    have hBi : IsBiholomorphOn Φ Set.univ Set.univ := isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    obtain ⟨B', hB'_data, hB'_homog, hB'_mt, _, hB'_psh⟩ :=
      (lem52 hT.isStandard.isFinite hT.isStandard.hasBaseWeights).1 B hT.isHomog Φ hΦ
    have hB'_data' : B'.toBoundaryData = D' := hB'_data
    have hB'_mtV : commutatorMultitypeV B' = Λ.prefixTuple (n - 1) := by
      rw [← hT.commutator_eq]
      apply WeightTuple.ext
      intro i
      have hi : i.val < n := lt_trans i.isLt hT.hv
      have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) hB'_mt
      simpa [commutatorMultitypeV_get, commutatorMultitype_get] using hget
    have hB'_psh' : IsPshOn Set.univ B'.r1 := hB'_psh hT.isPsh
    have hVanish : W4.AllHomogAdmissibleListsVanish p (n - 1) Λ B'.toBoundaryData := by
      intro hv w X hord hadm hX hTX
      have hVanishB :
          ∀ (w₀ : Word n) (X₀ : VField n),
            w₀.IsOrdered →
            w₀.IsAdmissible p ⟨n - 1, hv⟩ B.c →
            IsHomogStepField Λ.recip ⟨n - 1, hv⟩ X₀ →
            B.toBoundaryData.SatisfiesTOn p (n - 1) (Nat.zero_lt_of_lt hv) Set.univ X₀ →
            evalListD (cplx (B.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hv⟩))
              (Word.realizeWith B.toBoundaryData.L ⟨n - 1, hv⟩ X₀ w₀) 0 = 0 := by
        intro w₀ X₀ hord₀ hadm₀ hX₀ hT₀
        have hadm_std : w₀.IsAdmissible p ⟨n - 1, hv⟩ Λ.toRealTuple :=
          (W4.isAdmissible_c_iff_toRealTuple hv hT.isStandard.isFinite hT.commutator_eq w₀).mp hadm₀
        exact hT.lists_vanish hv w₀ X₀ hord₀ hadm_std hX₀ hT₀
      have hVanishPull :=
        W2.homListTransfer hv hT.isStandard.isFinite hT.inGammaNV hT.isHomog hΦ hVanishB
      have hadm' : w.IsAdmissible p ⟨n - 1, hv⟩ (B.toBoundaryData.pullback Φ).c := by
        rw [BoundaryData.pullback_c]
        exact (W4.isAdmissible_c_iff_toRealTuple hv hT.isStandard.isFinite hT.commutator_eq w).mpr hadm
      rw [hB'_data] at hTX ⊢
      exact hVanishPull w X hord hadm' hX hTX
    have hHomogB' := (isHomogRelativeTo_univ_iff Λ B').mp hB'_homog.2
    have hρ_homog :
        ∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          cplx (ρ k) ∈ HclassFn Λ.recip (Λ.recip k) := by
      intro k hk
      have hrk_eq : ρ k = B'.r k := by
        change D'.r k = B'.r k
        rw [← hB'_data']
      rw [hrk_eq]
      rcases hk with hk0 | ⟨hk1, hk2⟩
      · have hk_eq : k = ⟨0, B'.hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact hHomogB'.1
      · exact hHomogB'.2.1 k hk1 hk2
    have hL'_homog : ∀ k : Fin n, 1 ≤ k.val → L' k ∈ HclassVF10 Λ.recip (Λ.recip k) := by
      intro k hk1
      by_cases hkn : k.val + 1 = n
      · have hk_eq : k = ⟨n - 1, by have := hLn.hn; omega⟩ := Fin.ext (by dsimp; omega)
        have hLk : L' k = VField.pullback Φ L_n := by simp [L', fieldLPrime, hkn, fieldLnPrime, Φ]
        rw [hLk, hk_eq]
        exact hclassVF10_pullback_kmaps hT.isStandard.isFinite hΦ hLn.L_homog
      · have hk_lt : k.val < n - 1 := by have := k.isLt; omega
        have hLk : L' k = B'.L k := by
          change fieldLPrime B.toBoundaryData Λ.recip L_n k = B'.L k
          rw [fieldLPrime_of_lt _ _ _ (by omega)]
          exact congrFun (congrArg BoundaryData.L hB'_data).symm k
        rw [hLk]
        exact hHomogB'.2.2 k hk1 hk_lt
    have hSatT : D'.SatisfiesTOn p (n - 1) B.hn Set.univ L'_n :=
      satisfiesTOn_pullback_univ hBi B.hn B.r1_def.smooth
        (fun k hk1 hk2 => B.rk_smooth k hk1 hk2) hLn.satisfiesT
    have hrk_smooth : ∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
        ContDiffOn ℝ ∞ (cplx (B.r k)) Set.univ := by
      intro k hk
      rcases hk with hk0 | ⟨hk1, hk2⟩
      · have hk_eq : k = ⟨0, B.hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn B.r1_def.smooth
      · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (B.rk_smooth k hk1 hk2)
    have hdz_chain :
        ∀ (j k : Fin n), (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          ∀ w : Cn n,
            dz j (cplx (ρ k)) w =
              ∑ i : Fin n, dz i (cplx (B.r k)) (Φ w) * dz j (fun u => Φ u i) w := by
      intro j k hk w
      have hcomp : cplx (ρ k) = cplx (B.r k) ∘ Φ := rfl
      rw [hcomp]
      exact Catlin.Standard.Holomorphic.dz_comp_holomorphic_on isOpen_univ isOpen_univ
        hBi.differentiableOn (Set.mapsTo_univ Φ Set.univ)
        ((hrk_smooth k hk).of_le (by simp)) (Set.mem_univ w) j
    have hdz_notMem :
        ∀ j ∉ orbitIdxJ Λ.recip L_n, ∀ k : Fin n, (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < n - 1)) →
          ∀ w : Cn n,
            dz j (cplx (ρ k)) w = dz j (cplx (B.r k)) (Φ w) := by
      intro j hj k hk w
      rw [hdz_chain j k hk w]
      have hterm : ∀ i : Fin n,
          dz i (cplx (B.r k)) (Φ w) * dz j (fun u => Φ u i) w =
            if i = j then dz j (cplx (B.r k)) (Φ w) else 0 := by
        intro i
        rw [dz_mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hj i w]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq']
      simp
    obtain ⟨_, _, _, _, hNF_deriv, _, _, _⟩ :=
      normalForm hT.hv B Λ hT.inGammaNV hT.isStandard hT.isHomog hT.isNormalized
        hT.commutator_eq hT.isPsh
    have hdz_0 : ∀ w : Cn n, dz ⟨0, B.hn⟩ (cplx (ρ ⟨0, B.hn⟩)) w = 1 := by
      intro w
      have h0not : (⟨0, B.hn⟩ : Fin n) ∉ orbitIdxJ Λ.recip L_n :=
        notMem_orbitIdxJ_of_le_p B Λ hT L_n hLn hm (Nat.zero_le p)
      rw [hdz_notMem ⟨0, B.hn⟩ h0not ⟨0, B.hn⟩ (Or.inl rfl) w]
      exact hNF_deriv.1 (Φ w)
    have hdz_dzbar_0 : ∀ (b : Fin n) (w : Cn n),
        dz ⟨0, B.hn⟩ (dzbar b (cplx (ρ ⟨0, B.hn⟩))) w = 0 := by
      intro b w
      have h0not : (⟨0, B.hn⟩ : Fin n) ∉ orbitIdxJ Λ.recip L_n :=
        notMem_orbitIdxJ_of_le_p B Λ hT L_n hLn hm (Nat.zero_le p)
      have hr1_c2 : ContDiffOn ℝ 2 (cplx (B.r ⟨0, B.hn⟩)) Set.univ :=
        (hrk_smooth ⟨0, B.hn⟩ (Or.inl rfl)).of_le (by simp)
      have hcomp_c2 : ContDiffAt ℝ 2 (cplx (B.r ⟨0, B.hn⟩) ∘ Φ) w := by
        have hΦ2 : ContDiffOn ℝ 2 Φ Set.univ :=
          (hBi.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
        exact (hr1_c2.comp hΦ2 (Set.mapsTo_univ Φ Set.univ)).contDiffAt Filter.univ_mem
      have hcomp : cplx (ρ ⟨0, B.hn⟩) = cplx (B.r ⟨0, B.hn⟩) ∘ Φ := rfl
      rw [hcomp, dz_dzbar_comm hcomp_c2 ⟨0, B.hn⟩ b,
        Catlin.Standard.Holomorphic.dzbar_dz_comp_holomorphic_on isOpen_univ isOpen_univ
          hBi.differentiableOn (Set.mapsTo_univ Φ Set.univ) hr1_c2 (Set.mem_univ w) b ⟨0, B.hn⟩]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m' _ => ?_
      by_cases hk0 : k = ⟨0, B.hn⟩
      · subst hk0
        have h0 := hNF_deriv.2.1 m' (Φ w)
        change dz ⟨0, B.hn⟩ (dzbar m' (cplx (B.r ⟨0, B.hn⟩))) (Φ w) = 0 at h0
        rw [h0]
        simp
      · rw [dz_mapPhi_of_notMem B.toBoundaryData Λ.recip L_n h0not k w]
        simp [hk0]
    have hdz_dzbar_spec : ∀ a b : Fin n, 1 ≤ a.val → a.val ≤ p → 1 ≤ b.val → b.val ≤ p →
        ∀ w : Cn n,
          dz a (dzbar b (cplx (ρ ⟨0, B.hn⟩))) w = if a = b then 1 else 0 := by
      intro a b ha1 hap hb1 hbp w
      have hanot : a ∉ orbitIdxJ Λ.recip L_n :=
        notMem_orbitIdxJ_of_le_p B Λ hT L_n hLn hm hap
      have hbnot : b ∉ orbitIdxJ Λ.recip L_n :=
        notMem_orbitIdxJ_of_le_p B Λ hT L_n hLn hm hbp
      have hr1_c2 : ContDiffOn ℝ 2 (cplx (B.r ⟨0, B.hn⟩)) Set.univ :=
        (hrk_smooth ⟨0, B.hn⟩ (Or.inl rfl)).of_le (by simp)
      have hcomp_c2 : ContDiffAt ℝ 2 (cplx (B.r ⟨0, B.hn⟩) ∘ Φ) w := by
        have hΦ2 : ContDiffOn ℝ 2 Φ Set.univ :=
          (hBi.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
        exact (hr1_c2.comp hΦ2 (Set.mapsTo_univ Φ Set.univ)).contDiffAt Filter.univ_mem
      have hcomp : cplx (ρ ⟨0, B.hn⟩) = cplx (B.r ⟨0, B.hn⟩) ∘ Φ := rfl
      rw [hcomp, dz_dzbar_comm hcomp_c2 a b,
        Catlin.Standard.Holomorphic.dzbar_dz_comp_holomorphic_on isOpen_univ isOpen_univ
          hBi.differentiableOn (Set.mapsTo_univ Φ Set.univ) hr1_c2 (Set.mem_univ w) b a]
      have hinner : ∀ k : Fin n,
          (∑ m' : Fin n,
            dz k (dzbar m' (cplx (B.r ⟨0, B.hn⟩))) (Φ w) *
              dz a (fun y => Φ y k) w *
              conj (dz b (fun y => Φ y m') w)) =
            if k = a then dz a (dzbar b (cplx (B.r ⟨0, B.hn⟩))) (Φ w) else 0 := by
        intro k
        by_cases hka : k = a
        · rw [hka, dz_mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hanot a w]
          simp only [↓reduceIte, mul_one]
          have hterm : ∀ m' : Fin n,
              dz a (dzbar m' (cplx (B.r ⟨0, B.hn⟩))) (Φ w) *
                conj (dz b (fun y => Φ y m') w) =
                if m' = b then dz a (dzbar b (cplx (B.r ⟨0, B.hn⟩))) (Φ w) else 0 := by
            intro m'
            rw [dz_mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hbnot m' w]
            split_ifs with hm'b
            · rw [hm'b]; simp
            · simp
          rw [Finset.sum_congr rfl fun m' _ => hterm m', Finset.sum_ite_eq']
          simp
        · simp only [hka, ↓reduceIte]
          refine Finset.sum_eq_zero fun m' _ => ?_
          rw [dz_mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hanot k w]
          simp [hka]
      rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsp := hNF_deriv.2.2.1 a b ⟨ha1, hap⟩ ⟨hb1, hbp⟩ (Φ w)
      exact hsp
    exact ⟨⟨B', hB'_data', hB'_homog, hB'_psh', hB'_mtV, hVanish⟩,
      hρ_homog, hL'_homog, hSatT, hdz_0, hdz_dzbar_0, hdz_dzbar_spec, hdz_chain, hdz_notMem⟩
  -- Step 2 (b): M' = N, L'_n tangent to M', and L'_n = E_0 on M'.
  have step2 :
      orbitMPrime B.toBoundaryData Λ.recip L_n = orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
        (∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
          fieldLnPrime B.toBoundaryData Λ.recip L_n w ∈
            crTangent (orbitMPrime B.toBoundaryData Λ.recip L_n) w) ∧
        (∀ u : Cn (orbitIdxJ Λ.recip L_n).card,
          embedSubspace (orbitIdxJ Λ.recip L_n) u ∈ orbitMPrime B.toBoundaryData Λ.recip L_n →
          fieldLnPrime B.toBoundaryData Λ.recip L_n (embedSubspace (orbitIdxJ Λ.recip L_n) u) =
            embedSubspace (orbitIdxJ Λ.recip L_n)
              (DF78.graphFieldE0 (fun a u =>
                orbitDefS B.toBoundaryData Λ.recip L_n
                  ((orbitIdxJ Λ.recip L_n).orderEmbOfFin rfl
                    (a.castLE (Nat.sub_le (orbitIdxJ Λ.recip L_n).card 1)))
                  (embedSubspace (orbitIdxJ Λ.recip L_n) u)) u)) := by
    let J := orbitIdxJ Λ.recip L_n
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Ψ := mapPhiInv B.toBoundaryData Λ.recip L_n
    let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
    let M' := orbitMPrime B.toBoundaryData Λ.recip L_n
    have hPhiData : Nonempty (PhiData B.toBoundaryData Λ.recip L_n) :=
      nonempty_phiData B Λ hT L_n hLn hm
    have hGE := graphEquations B Λ hT L_n hLn hm
    dsimp only at hGE
    have hM'_eq : M' = orbitSubmanifoldN B.toBoundaryData Λ.recip L_n :=
      orbitMPrime_eq_orbitSubmanifoldN hPhiData hGE.2.2.1.2
    have hBi : IsBiholomorphOn Φ Set.univ Set.univ :=
      isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    have hΨ_diff : Differentiable ℂ Ψ :=
      differentiable_shearPhiInv (fun _ hj => mapPhiPoly_isHolomorphic B.toBoundaryData Λ.recip L_n hj)
    have hL'_tan : ∀ w ∈ M', L'_n w ∈ crTangent M' w := by
      intro w hw
      have hOrbit : Nonempty (OrbitData Λ.recip L_n) :=
        nonempty_orbitData_of_isCodimOneField hLn.toIsCodimOneField
      have hwM : Φ w ∈ orbitM Λ.recip L_n := hw
      have hLn_tan : L_n (Φ w) ∈ crTangent (orbitM Λ.recip L_n) (Φ w) :=
        ⟨fieldX1_tangent_orbitM hOrbit hwM, fieldX2_tangent_orbitM hOrbit hwM⟩
      exact pullback_mem_crTangent hBi
        (mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n)
        (mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n)
        hΨ_diff hLn_tan
    have hL'_E0 : ∀ u : Cn J.card,
        embedSubspace J u ∈ M' →
        L'_n (embedSubspace J u) =
          embedSubspace J (DF78.graphFieldE0 (fun a y =>
            orbitDefS B.toBoundaryData Λ.recip L_n
              (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1)))
              (embedSubspace J y)) u) := by
      intro u huM'
      let w : Cn n := embedSubspace J u
      have hwM' : w ∈ M' := huM'
      have hw_tan : L'_n w ∈ crTangent M' w := hL'_tan w hwM'
      have hw_V : L'_n w ∈ coordSubspace J := by
        intro j hj
        let φ₁ : Cn n → ℝ := fun z => (z j).re
        let φ₂ : Cn n → ℝ := fun z => (z j).im
        let L₁ : Cn n →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
        let L₂ : Cn n →L[ℝ] ℝ := Complex.imCLM.comp ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
        have hφ₁_van : φ₁ ∈ localVanishingFns M' w := by
          refine ⟨Set.univ, isOpen_univ, Set.mem_univ w, L₁.contDiff.contDiffOn, fun z hz => ?_⟩
          have hzN : z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hz.1
          simp [φ₁, hzN.1 j hj]
        have hφ₂_van : φ₂ ∈ localVanishingFns M' w := by
          refine ⟨Set.univ, isOpen_univ, Set.mem_univ w, L₂.contDiff.contDiffOn, fun z hz => ?_⟩
          have hzN : z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hz.1
          simp [φ₂, hzN.1 j hj]
        have h1 : (L'_n w j).re = 0 := by
          have := hw_tan.1 φ₁ hφ₁_van
          change fderiv ℝ (⇑L₁) w (L'_n w) = 0 at this
          rwa [L₁.fderiv] at this
        have h2 : (L'_n w j).im = 0 := by
          have := hw_tan.1 φ₂ hφ₂_van
          change fderiv ℝ (⇑L₂) w (L'_n w) = 0 at this
          rwa [L₂.fderiv] at this
        exact Complex.ext h1 h2
      have hL'_emb : embedSubspace J (restrictSubspace J (L'_n w)) = L'_n w :=
        (embedSubspace_restrictSubspace J (L'_n w)).trans (projSubspace_eq_self_of_mem hw_V)
      let G := graphDataOfCodimOne B Λ hT L_n hLn hm
      let v : Cn J.card := restrictSubspace J (L'_n w)
      have hv_M : u ∈ G.M := by
        rw [G.mem_M_iff]
        intro a
        have huN : w ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hwM'
        have ha_mem := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm _).mpr ⟨a, rfl⟩
        exact huN.2 _ ha_mem
      have hv_cr : v ∈ crTangent G.M u := by
        have hMem : ∀ ξ : Cn n, ξ ∈ realTangent M' w →
            restrictSubspace J ξ ∈ realTangent G.M u := by
          intro ξ hξ φ hφ
          rcases hφ with ⟨W, hW, huW, hφ_sm, hφ_van⟩
          let π := restrictSubspace J
          let ψ : Cn n → ℝ := φ ∘ π
          have hψ_van : ψ ∈ localVanishingFns M' w := by
            refine ⟨π ⁻¹' W, hW.preimage π.continuous, by simp [π, w, huW], ?_, ?_⟩
            · exact hφ_sm.comp (π.restrictScalars ℝ).contDiff.contDiffOn (fun _ hz => hz)
            · rintro z ⟨hzM', hzW⟩
              have hzN : z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := hM'_eq ▸ hzM'
              have hz_eq : embedSubspace J (π z) = z :=
                (embedSubspace_restrictSubspace J z).trans (projSubspace_eq_self_of_mem hzN.1)
              have hπz_M : π z ∈ G.M := by
                rw [G.mem_M_iff]
                intro a
                have ha_mem := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm _).mpr ⟨a, rfl⟩
                have := hzN.2 _ ha_mem
                change orbitDefS B.toBoundaryData Λ.recip L_n
                  (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J (π z)) = 0
                rwa [hz_eq]
              exact hφ_van (π z) ⟨hπz_M, hzW⟩
          have hφ_at : DifferentiableAt ℝ φ u :=
            (hφ_sm.contDiffAt (hW.mem_nhds huW)).differentiableAt (by simp)
          have hcomp : fderiv ℝ ψ w ξ = fderiv ℝ φ (π w) (π ξ) := by
            have hπw : π w = u := restrictSubspace_embedSubspace J u
            have hφ_at' : DifferentiableAt ℝ φ (π w) := by rwa [hπw]
            have hc := (hφ_at'.hasFDerivAt.comp w (π.restrictScalars ℝ).hasFDerivAt).fderiv
            exact congrArg (fun T : Cn n →L[ℝ] ℝ => T ξ) hc
          have hπw : π w = u := restrictSubspace_embedSubspace J u
          have h0 := hξ ψ hψ_van
          rw [hcomp, hπw] at h0
          exact h0
        refine ⟨hMem _ hw_tan.1, ?_⟩
        have hI : Complex.I • v = restrictSubspace J (Complex.I • L'_n w) := by
          simp [v, map_smul]
        rw [hI]
        exact hMem _ hw_tan.2
      have hdAt_s : ∀ a : Fin (J.card - 1), dAt (cplx (G.s a)) u v = 0 := by
        intro a
        rw [dAt_cplx_eq_zero_iff_fderiv]
        have hs_van : G.s a ∈ localVanishingFns G.M u :=
          ⟨Set.univ, isOpen_univ, Set.mem_univ u, (G.contDiff_s a).contDiffOn,
            fun y hy => (G.mem_M_iff y).mp hy.1 a⟩
        exact ⟨hv_cr.1 _ hs_van, hv_cr.2 _ hs_van⟩
      have hv_last : v G.lastIdx = 1 := by
        have hlast_emb : J.orderEmbOfFin rfl G.lastIdx = ⟨n - 1, hT.hv⟩ :=
          emb_last_eq B Λ hT L_n hLn hm
        have hv_eq : v G.lastIdx = L'_n w ⟨n - 1, hT.hv⟩ := by
          simp [v, hlast_emb]
        rw [hv_eq]
        have hΦ_at : DifferentiableAt ℂ Φ w :=
          hBi.differentiableOn.differentiableAt Filter.univ_mem
        have hfd_pull : fderiv ℂ Φ w (L'_n w) = L_n (Φ w) :=
          apply_clmInv (hBi.bijective_fderiv (Set.mem_univ w)) (L_n (Φ w))
        let proj : Cn n →L[ℂ] ℂ := EuclideanSpace.proj ⟨n - 1, hT.hv⟩
        have hcomp_proj : proj ∘ Φ = proj := by
          funext y
          exact mapPhi_last B.hn B.toBoundaryData Λ.recip L_n y
        have hfd_comp : fderiv ℂ (proj ∘ Φ) w = proj.comp (fderiv ℂ Φ w) :=
          (proj.hasFDerivAt.comp w hΦ_at.hasFDerivAt).fderiv
        have hfd_proj : fderiv ℂ (proj ∘ Φ) w = proj := by
          rw [hcomp_proj, proj.fderiv]
        have hcoord_eq : L'_n w ⟨n - 1, hT.hv⟩ = (fderiv ℂ Φ w (L'_n w)) ⟨n - 1, hT.hv⟩ := by
          have h1 := congrArg (fun T : Cn n →L[ℂ] ℂ => T (L'_n w)) (hfd_proj.symm.trans hfd_comp)
          exact h1
        rw [hcoord_eq, hfd_pull]
        have hlast_eq : (⟨n - 1, hT.hv⟩ : Fin n) = ⟨n - 1, by have := hLn.hn; omega⟩ := rfl
        rw [hlast_eq]
        exact IsCodimOneField.coeff_last_eq_one hLn.toIsCodimOneField (Φ w)
      have hFrame := DF78.frame G
      have hv_mem : v ∈ Submodule.span ℂ (Set.range fun i : Option (Fin (J.card - 1)) => G.frameByOption i u) := by
        rw [(hFrame.2.1 u).2]
        trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv_mem
      have hc_some : ∀ a : Fin (J.card - 1), c (some a) = 0 := by
        intro a
        have hd0 := hdAt_s a
        rw [← hc, ← Catlin.Cited.dAtCLM_apply, map_sum] at hd0
        simp only [map_smul, Catlin.Cited.dAtCLM_apply, smul_eq_mul] at hd0
        have hterm : ∀ i : Option (Fin (J.card - 1)),
            c i * dAt (cplx (G.s a)) u (G.frameByOption i u) =
              if i = some a then c (some a) else 0 := by
          intro i
          cases i with
          | none =>
              have h0 := hFrame.1.2 a u
              change dAt (cplx (G.s a)) u (G.frameByOption none u) = 0 at h0
              simp [h0]
          | some b =>
              have hb := hFrame.1.1 a b u
              change dAt (cplx (G.s a)) u (G.frameByOption (some b) u) = if a = b then 1 else 0 at hb
              rw [hb]
              by_cases hab : a = b
              · subst hab; simp
              · have hne : (some b : Option (Fin (J.card - 1))) ≠ some a := fun h => hab (Option.some.inj h).symm
                simp [hab, hne]
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq'] at hd0
        simpa using hd0
      have hv_eq_E0 : v = c none • G.E0 u := by
        rw [← hc, Fintype.sum_option]
        have hsum0 : (∑ b : Fin (J.card - 1), c (some b) • G.frameByOption (some b) u) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [hc_some b]
        rw [hsum0, add_zero]
        rfl
      have hc_none : c none = 1 := by
        have h1 := congrArg (fun z : Cn J.card => z G.lastIdx) hv_eq_E0
        rw [hv_last] at h1
        change 1 = c none * G.E0 u G.lastIdx at h1
        rw [G.E0_coord_lastIdx, mul_one] at h1
        exact h1.symm
      have hv_E0 : v = G.E0 u := by rw [hv_eq_E0, hc_none, one_smul]
      rw [← hL'_emb]
      change embedSubspace J v = embedSubspace J (DF78.graphFieldE0 G.s u)
      rw [hv_E0]
      rfl
    exact ⟨hM'_eq, hL'_tan, hL'_E0⟩
  -- Step 3 (c): T = {i t e_{j_1} : t ∈ ℝ}.
  have step3 :
      curveT B.toBoundaryData Λ.recip L_n =
        {w : Cn n | ∃ t : ℝ,
          w = ((Complex.I * (t : ℂ)) : ℂ) • Cn.e (orbitFirstIdx B.hn Λ.recip L_n)} := by
    let J := orbitIdxJ Λ.recip L_n
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    have hIdx := indexJ B Λ hT L_n hLn hm
    dsimp only at hIdx
    have hJcard : J.card = orbitDim L_n - 1 := hIdx.2.2.2.1
    have hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    have hJ_two : 2 ≤ J.card := by omega
    let r₀ : Fin J.card := ⟨0, hJpos⟩
    have hemb_zero : J.orderEmbOfFin rfl r₀ = j₁ := by
      have hmem : j₁ ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact orbitFirstIdx_mem B.hn Λ.recip L_n
      rcases hmem with ⟨r, hr⟩
      have hle : r ≤ r₀ := by
        have h1 : j₁ ≤ J.orderEmbOfFin rfl r₀ :=
          orbitFirstIdx_le B.hn Λ.recip L_n (Finset.orderEmbOfFin_mem J rfl r₀)
        rw [← hr, (J.orderEmbOfFin rfl).le_iff_le] at h1
        exact h1
      have hr_eq : r = r₀ := Fin.ext (Nat.eq_zero_of_le_zero hle)
      rw [← hr, hr_eq]
    have hrestrict_e : ∀ θ : ℂ, restrictSubspace J (θ • (Cn.e j₁ : Cn n)) = θ • (Cn.e r₀ : Cn J.card) := by
      intro θ
      apply Cn.ext
      intro r
      rw [restrictSubspace_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
      have heq_iff : J.orderEmbOfFin rfl r = j₁ ↔ r = r₀ := by
        rw [← hemb_zero]
        exact (J.orderEmbOfFin rfl).injective.eq_iff
      by_cases hrr₀ : r = r₀
      · subst hrr₀; simp [hemb_zero]
      · have hj : J.orderEmbOfFin rfl r ≠ j₁ := fun h => hrr₀ (heq_iff.mp h)
        simp [hrr₀, hj]
    have hGE := graphEquations B Λ hT L_n hLn hm
    dsimp only at hGE
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    have hs_eval : ∀ (a : Fin (J.card - 1)) (θ : ℂ),
        sSub a (θ • (Cn.e r₀ : Cn J.card)) =
          2 * ((θ • (Cn.e r₀ : Cn J.card)) (a.castLE (Nat.sub_le J.card 1))).re := by
      intro a θ
      obtain ⟨S, σ, _, _, hσ_dep, hσ_eq⟩ := hGE.1 a
      let j := J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))
      let Sset : Set (Fin J.card) := {r : Fin J.card | Λ j < Λ (J.orderEmbOfFin rfl r)}
      have hr₀_not : r₀ ∉ Sset := by
        intro hmem
        have hle : j₁ ≤ j := orbitFirstIdx_le B.hn Λ.recip L_n (Finset.orderEmbOfFin_mem J rfl _)
        have hΛ : Λ j₁ ≤ Λ j := Λ.mono hle
        rw [← hemb_zero] at hΛ
        exact not_lt_of_ge hΛ hmem
      have hproj0 : W2.projCoords Sset (θ • (Cn.e r₀ : Cn J.card)) = 0 := by
        classical
        apply Cn.ext
        intro r
        by_cases hr : r ∈ Sset
        · have hne : r ≠ r₀ := fun heq => hr₀_not (heq ▸ hr)
          simp [W2.projCoords, hr, hne]
        · simp [W2.projCoords, hr]
      have hσ_val : Poly.toFn σ (θ • (Cn.e r₀ : Cn J.card)) = Poly.toFn σ 0 := by
        classical
        rw [← hσ_dep.toFn_projCoords (θ • (Cn.e r₀ : Cn J.card)), hproj0]
      have hσ0 : Poly.toFn σ 0 = 0 := by
        have h0 := hσ_eq 0
        have hs0 : sSub a 0 = 0 := hGE.2.2.2.2.1 a
        have hc0 : cplx (sSub a) 0 = 0 := by simp [cplx, hs0]
        have hz0 : ((0 : Cn J.card) (a.castLE (Nat.sub_le J.card 1))).re = 0 := by simp
        rw [hc0, hz0] at h0
        simpa using h0.symm
      have heq := hσ_eq (θ • (Cn.e r₀ : Cn J.card))
      rw [hσ_val, hσ0, add_zero] at heq
      exact Complex.ofReal_inj.mp heq
    ext w
    simp only [curveT, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [step2.1]
    have hR_eq : axisR Λ.recip L_n = coordAxis j₁ := by simp [axisR, B.hn, j₁]
    rw [hR_eq, coordAxis_eq_range]
    constructor
    · rintro ⟨hwN, ⟨θ, rfl⟩⟩
      let a₀ : Fin (J.card - 1) := ⟨0, by omega⟩
      have ha₀_mem := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm _).mpr ⟨a₀, rfl⟩
      have hvan := hwN.2 _ ha₀_mem
      have hemb_w : embedSubspace J (restrictSubspace J (θ • (Cn.e j₁ : Cn n))) =
          θ • (Cn.e j₁ : Cn n) :=
        (embedSubspace_restrictSubspace J _).trans (projSubspace_eq_self_of_mem hwN.1)
      have hS0 : sSub a₀ (θ • (Cn.e r₀ : Cn J.card)) = 0 := by
        dsimp only [sSub]
        rw [← hrestrict_e θ, hemb_w]
        exact hvan
      rw [hs_eval a₀ θ] at hS0
      have ha₀_cast : a₀.castLE (Nat.sub_le J.card 1) = r₀ := Fin.ext rfl
      rw [ha₀_cast] at hS0
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte, mul_one] at hS0
      have hre0 : θ.re = 0 := by linarith
      refine ⟨θ.im, ?_⟩
      congr 1
      apply Complex.ext <;> simp [hre0]
    · rintro ⟨t, rfl⟩
      let θ : ℂ := Complex.I * (t : ℂ)
      have hwV : θ • (Cn.e j₁ : Cn n) ∈ coordSubspace J :=
        coordAxis_subset_coordSubspace (orbitFirstIdx_mem B.hn Λ.recip L_n)
          (smul_e_mem_coordAxis j₁ θ)
      have hemb_w : embedSubspace J (restrictSubspace J (θ • (Cn.e j₁ : Cn n))) =
          θ • (Cn.e j₁ : Cn n) :=
        (embedSubspace_restrictSubspace J _).trans (projSubspace_eq_self_of_mem hwV)
      refine ⟨⟨hwV, fun k hk => ?_⟩, ⟨θ, rfl⟩⟩
      obtain ⟨a, rfl⟩ := (mem_orbitIdxJPrime_iff_exists_castLE B Λ hT L_n hLn hm k).mp hk
      have hval : sSub a (θ • (Cn.e r₀ : Cn J.card)) = 0 := by
        rw [hs_eval a θ]
        by_cases ha0 : a.val = 0
        · have hac : a.castLE (Nat.sub_le J.card 1) = r₀ := Fin.ext ha0
          rw [hac]
          simp [θ]
        · have hac : a.castLE (Nat.sub_le J.card 1) ≠ r₀ := fun h => ha0 (congrArg Fin.val h)
          simp [hac]
      dsimp only [sSub] at hval
      rwa [← hrestrict_e θ, hemb_w] at hval
  -- Step 4 (d): Pulled-back Lemma 7.3 and Lemma leviOnM for (ℬ', L'_n, M').
  have step4 :
      (∀ g : Poly (Fin n),
          (∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n, Poly.toFn g w = 0) ↔
            ∀ Ls : _root_.List (CVField n),
              (∀ X ∈ Ls,
                X = CVField.ofHol (fieldLnPrime B.toBoundaryData Λ.recip L_n) ∨
                X = CVField.ofBar (fieldLnPrime B.toBoundaryData Λ.recip L_n)) →
              CVField.applyList Ls (Poly.toFn g) 0 = 0) ∧
        (∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
          leviAt (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩)) w
            (fieldLnPrime B.toBoundaryData Λ.recip L_n w)
            (fieldLnPrime B.toBoundaryData Λ.recip L_n w) = 0 ∧
          CVField.d (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))
            ((CVField.ofHol (fieldLnPrime B.toBoundaryData Λ.recip L_n)).bracket
              (CVField.ofBar (fieldLnPrime B.toBoundaryData Λ.recip L_n))) w = 0 ∧
          rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩ w = 0 ∧
          ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 →
            rhoFn B.toBoundaryData Λ.recip L_n k w = 0) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ w : Cn n,
          (fieldLPrime B.toBoundaryData Λ.recip L_n k).apply
            (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩)) w = 0 ∧
          (fieldLPrime B.toBoundaryData Λ.recip L_n k).applyBar
            (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩)) w = 0) ∧
        (∀ w_word : Word n,
          2 ≤ w_word.length →
          (∀ x ∈ w_word, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
          w_word.IsOrdered →
          w_word.weightVal Λ.recip < 1 →
          ∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
            evalListD (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))
              (Word.realize (fieldLPrime B.toBoundaryData Λ.recip L_n) w_word) w = 0) := by
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Ψ := mapPhiInv B.toBoundaryData Λ.recip L_n
    let ρ := rhoFn B.toBoundaryData Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let L'_n := fieldLnPrime B.toBoundaryData Λ.recip L_n
    let M' := orbitMPrime B.toBoundaryData Λ.recip L_n
    have hBi : IsBiholomorphOn Φ Set.univ Set.univ := isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    have hrecip_pos : ∀ j : Fin n, 0 < Λ.recip j :=
      (Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite)
    have hΦ0 : Φ 0 = 0 := mapPhi_zero B.toBoundaryData hrecip_pos L_n
    have hInv_kmaps : Ψ ∈ Kmaps Λ.recip := mapPhiInv_mem_Kmaps B.toBoundaryData Λ.recip L_n
    have hL_cd : ContDiff ℝ ∞ L_n := hLn.toIsCodimOneField.contDiff_L
    have hd1 : ∀ g : Poly (Fin n),
        (∀ w ∈ M', Poly.toFn g w = 0) ↔
          ∀ Ls : _root_.List (CVField n),
            (∀ X ∈ Ls, X = CVField.ofHol L'_n ∨ X = CVField.ofBar L'_n) →
            CVField.applyList Ls (Poly.toFn g) 0 = 0 := by
      intro g
      let Q : Fin n → Poly (Fin n) := fun i => Classical.choose (hInv_kmaps.1 i)
      have hQ : ∀ (i : Fin n) (z : Cn n), Poly.toFn (Q i) z = Ψ z i := fun i z =>
        (congrFun (Classical.choose_spec (hInv_kmaps.1 i)).2.2 z).symm
      let g' : Poly (Fin n) := substInvPoly Q g
      have hg'_eq : ∀ z : Cn n, Poly.toFn g' z = Poly.toFn g (Ψ z) := by
        intro z
        rw [toFn_substInvPoly]
        congr 1
        apply Cn.ext
        intro i
        exact hQ i z
      have hg_eq : ∀ w : Cn n, Poly.toFn g w = Poly.toFn g' (Φ w) := by
        intro w
        rw [hg'_eq (Φ w)]
        dsimp only [Ψ, Φ]
        rw [mapPhiInv_mapPhi]
      have hM_iff : (∀ w ∈ M', Poly.toFn g w = 0) ↔ ∀ z ∈ orbitM Λ.recip L_n, Poly.toFn g' z = 0 := by
        constructor
        · intro h z hz
          rw [hg'_eq]
          refine h (Ψ z) ?_
          show mapPhi B.toBoundaryData Λ.recip L_n (mapPhiInv B.toBoundaryData Λ.recip L_n z) ∈
            orbitM Λ.recip L_n
          rw [mapPhi_mapPhiInv]
          exact hz
        · intro h w hw
          rw [hg_eq]
          exact h (Φ w) hw
      have h73 := lem73 hLn.toIsCodimOneField g'
      have hpull_list : ∀ Ls₀ : _root_.List (CVField n),
          (∀ Y ∈ Ls₀, Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) →
          ContDiff ℝ ∞ (CVField.applyList Ls₀ (Poly.toFn g')) ∧
            ∀ w : Cn n,
              CVField.applyList (Ls₀.map (CVField.pullback Φ)) (Poly.toFn g) w =
                CVField.applyList Ls₀ (Poly.toFn g') (Φ w) := by
        intro Ls₀ hLs₀
        induction Ls₀ with
        | nil =>
            refine ⟨IsCodimOneField.contDiff_polyToFn g', fun w => ?_⟩
            simp [hg_eq w]
        | cons Y rest ih =>
            rcases ih (fun Z hZ => hLs₀ Z (_root_.List.mem_cons_of_mem Y hZ)) with
              ⟨hrest_sm, hrest_eq⟩
            have hL_coeff : ∀ k : Fin n, ContDiff ℝ ∞ (L_n.coeff k) := fun k => by
              rw [← contDiffOn_univ]
              exact ((VField.contDiffOn_iff_coeff L_n Set.univ).mp hL_cd.contDiffOn) k
            have hrest_fun : CVField.applyList (rest.map (CVField.pullback Φ)) (Poly.toFn g) =
                CVField.applyList rest (Poly.toFn g') ∘ Φ :=
              funext hrest_eq
            have hdiff_rest : ∀ z : Cn n,
                DifferentiableAt ℝ (CVField.applyList rest (Poly.toFn g')) z := fun z =>
              hrest_sm.contDiffAt.differentiableAt (by simp)
            refine ⟨?_, fun w => ?_⟩
            · rcases hLs₀ Y _root_.List.mem_cons_self with rfl | rfl
              · simp only [CVField.applyList_cons, CVField.apply_ofHol]
                change ContDiff ℝ ∞ (fun z => ∑ k : Fin n, L_n.coeff k z *
                  dz k (CVField.applyList rest (Poly.toFn g')) z)
                refine ContDiff.sum fun k _ => (hL_coeff k).mul ?_
                rw [← contDiffOn_univ]
                exact hrest_sm.contDiffOn.dz isOpen_univ k
              · simp only [CVField.applyList_cons, CVField.apply_ofBar]
                change ContDiff ℝ ∞ (fun z => ∑ k : Fin n, conj (L_n.coeff k z) *
                  dzbar k (CVField.applyList rest (Poly.toFn g')) z)
                refine ContDiff.sum fun k _ => (Complex.conjCLE.contDiff.comp (hL_coeff k)).mul ?_
                rw [← contDiffOn_univ]
                exact hrest_sm.contDiffOn.dzbar isOpen_univ k
            · simp only [_root_.List.map_cons, CVField.applyList_cons, hrest_fun]
              exact CVField.pullback_apply hBi Y (Set.mem_univ w) (hdiff_rest (Φ w))
      have hlist_exists : ∀ Ls : _root_.List (CVField n),
          (∀ X ∈ Ls, X = CVField.ofHol L'_n ∨ X = CVField.ofBar L'_n) →
          ∃ Ls₀ : _root_.List (CVField n),
            (∀ Y ∈ Ls₀, Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) ∧
            Ls = Ls₀.map (CVField.pullback Φ) := by
        intro Ls hLs
        induction Ls with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons X rest ih =>
            obtain ⟨rest₀, hrest₀, heq_rest⟩ :=
              ih (fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem X hZ))
            rcases hLs X _root_.List.mem_cons_self with rfl | rfl
            · refine ⟨CVField.ofHol L_n :: rest₀, fun Y hY => ?_, ?_⟩
              · rcases _root_.List.mem_cons.mp hY with rfl | hY'
                · exact Or.inl rfl
                · exact hrest₀ Y hY'
              · simp [heq_rest, CVField.pullback_ofHol, L'_n, fieldLnPrime, Φ]
            · refine ⟨CVField.ofBar L_n :: rest₀, fun Y hY => ?_, ?_⟩
              · rcases _root_.List.mem_cons.mp hY with rfl | hY'
                · exact Or.inr rfl
                · exact hrest₀ Y hY'
              · simp [heq_rest, CVField.pullback_ofBar, L'_n, fieldLnPrime, Φ]
      rw [hM_iff, h73]
      constructor
      · intro h0 Ls hLs
        obtain ⟨Ls₀, hLs₀, rfl⟩ := hlist_exists Ls hLs
        rw [(hpull_list Ls₀ hLs₀).2 0, hΦ0]
        exact h0 Ls₀ hLs₀
      · intro h0 Ls₀ hLs₀
        have hmap : ∀ X ∈ Ls₀.map (CVField.pullback Φ),
            X = CVField.ofHol L'_n ∨ X = CVField.ofBar L'_n := by
          intro X hX
          rcases _root_.List.mem_map.mp hX with ⟨Y, hY, rfl⟩
          rcases hLs₀ Y hY with rfl | rfl
          · exact Or.inl (by simp [CVField.pullback_ofHol, L'_n, fieldLnPrime, Φ])
          · exact Or.inr (by simp [CVField.pullback_ofBar, L'_n, fieldLnPrime, Φ])
        rw [← hΦ0, ← (hpull_list Ls₀ hLs₀).2 0]
        exact h0 (Ls₀.map (CVField.pullback Φ)) hmap
    have hLevi := leviOnM hT hLn
    dsimp only at hLevi
    have hr1_cplx : ContDiffOn ℝ ∞ (cplx B.r1) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn B.r1_def.smooth
    have hd2 : ∀ w ∈ M',
        leviAt (cplx (ρ ⟨0, B.hn⟩)) w (L'_n w) (L'_n w) = 0 ∧
        CVField.d (cplx (ρ ⟨0, B.hn⟩))
          ((CVField.ofHol L'_n).bracket (CVField.ofBar L'_n)) w = 0 ∧
        ρ ⟨0, B.hn⟩ w = 0 ∧
        ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ρ k w = 0 := by
      intro w hw
      have hwM : Φ w ∈ orbitMOfWeight Λ L_n := hw
      have hr1_c2 : ContDiffAt ℝ 2 (cplx B.r1) (Φ w) :=
        (hr1_cplx.of_le (by simp)).contDiffAt Filter.univ_mem
      have hdd : leviAt (cplx (ρ ⟨0, B.hn⟩)) w (L'_n w) (L'_n w) = 0 := by
        calc leviAt (cplx (ρ ⟨0, B.hn⟩)) w (L'_n w) (L'_n w)
            = CVField.ddbar (cplx B.r1 ∘ Φ)
                (CVField.pullback Φ (CVField.ofHol L_n))
                (CVField.pullback Φ (CVField.ofBar L_n)) w := by
                rw [CVField.pullback_ofHol, CVField.pullback_ofBar, CVField.ddbar_ofHol_ofBar]
                rfl
          _ = CVField.ddbar (cplx B.r1) (CVField.ofHol L_n) (CVField.ofBar L_n) (Φ w) :=
                CVField.pullback_ddbar hBi _ _ (Set.mem_univ w) hr1_c2
          _ = 0 := (hLevi.1 (Φ w) hwM).2
      have hbr : CVField.d (cplx (ρ ⟨0, B.hn⟩))
          ((CVField.ofHol L'_n).bracket (CVField.ofBar L'_n)) w = 0 := by
        have hL_hol_sm : (CVField.ofHol L_n).SmoothOn Set.univ := ⟨hL_cd.contDiffOn, contDiffOn_const⟩
        have hL_bar_sm : (CVField.ofBar L_n).SmoothOn Set.univ := ⟨contDiffOn_const, hL_cd.contDiffOn⟩
        have hbr_eq := (CVField.pullback_bracket hBi hL_hol_sm hL_bar_sm (Set.mem_univ w)).1
        have hbr_d : CVField.d (cplx (ρ ⟨0, B.hn⟩))
            ((CVField.ofHol L'_n).bracket (CVField.ofBar L'_n)) w =
            CVField.d (cplx B.r1 ∘ Φ)
              (CVField.pullback Φ ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))) w := by
          have hL'_eq : L'_n = VField.pullback Φ L_n := rfl
          have hρ_eq : cplx (ρ ⟨0, B.hn⟩) = cplx B.r1 ∘ Φ := rfl
          rw [hL'_eq, hρ_eq]
          simp only [CVField.d, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar, hbr_eq]
        rw [hbr_d, CVField.pullback_d hBi _ (Set.mem_univ w) (hr1_c2.differentiableAt (by simp))]
        rw [← (hLevi.1 (Φ w) hwM).1, (hLevi.1 (Φ w) hwM).2]
      have hr0 : ρ ⟨0, B.hn⟩ w = 0 := hLevi.2.1 ⟨0, B.hn⟩ (Or.inl rfl) (Φ w) hwM
      have hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ρ k w = 0 := fun k hk1 hk2 =>
        hLevi.2.1 k (Or.inr ⟨hk1, hk2⟩) (Φ w) hwM
      exact ⟨hdd, hbr, hr0, hrk⟩
    have hd3 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < n - 1 → ∀ w : Cn n,
        (L' k).apply (cplx (ρ ⟨0, B.hn⟩)) w = 0 ∧
        (L' k).applyBar (cplx (ρ ⟨0, B.hn⟩)) w = 0 := by
      intro k hk1 hk2 w
      have hLk : L' k = VField.pullback Φ (B.L k) :=
        fieldLPrime_of_lt B.toBoundaryData Λ.recip L_n (by omega)
      have hr1_diff : DifferentiableAt ℝ (cplx B.r1) (Φ w) :=
        (hr1_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
      have happ : (L' k).apply (cplx (ρ ⟨0, B.hn⟩)) w = 0 := by
        rw [hLk]
        change (VField.pullback Φ (B.L k)).apply (cplx B.r1 ∘ Φ) w = 0
        rw [VField.pullback_apply hBi (B.L k) (Set.mem_univ w) hr1_diff]
        exact (B.bs2_a k hk1 hk2).1 (Φ w) (Set.mem_univ _)
      have hbar : (L' k).applyBar (cplx (ρ ⟨0, B.hn⟩)) w = 0 := by
        have hc := (L' k).conj_apply (cplx (ρ ⟨0, B.hn⟩)) w
        have hreal : (fun y : Cn n => conj (cplx (ρ ⟨0, B.hn⟩) y)) = cplx (ρ ⟨0, B.hn⟩) := by
          funext y; simp [cplx]
        rw [hreal, happ, map_zero] at hc
        exact hc.symm
      exact ⟨happ, hbar⟩
    have hd4 : ∀ w_word : Word n,
        2 ≤ w_word.length →
        (∀ x ∈ w_word, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
        w_word.IsOrdered →
        w_word.weightVal Λ.recip < 1 →
        ∀ w ∈ M', evalListD (cplx (ρ ⟨0, B.hn⟩)) (Word.realize L' w_word) w = 0 := by
      intro w_word hlen hrng hord hwt w hw
      have hwM : Φ w ∈ orbitMOfWeight Λ L_n := hw
      have hwt_lower : w_word.lowerWeightSum p ⟨n - 1, hT.hv⟩ Λ.toRealTuple < 1 := by
        have heq_wt : w_word.lowerWeightSum p ⟨n - 1, hT.hv⟩ Λ.toRealTuple = w_word.weightVal Λ.recip := by
          unfold Word.lowerWeightSum Word.weightVal
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : p + 1 ≤ j.val ∧ j.val < n - 1
          · simp [hj, Weight.toRealTuple, div_inv_eq_mul]
          · simp only [hj, ↓reduceIte]
            have hcnt0 : w_word.countIdx j = 0 := by
              rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
              intro x hx
              simp only [decide_eq_true_eq]
              intro hj_eq
              exact hj (hj_eq ▸ hrng x hx)
            simp [hcnt0]
        rwa [heq_wt]
      have hreal_aux : ∀ u : Word n,
          (∀ x ∈ u, p + 1 ≤ x.1.val ∧ x.1.val < n - 1) →
          Word.realize L' u = (Word.realize B.L u).map (CVField.pullback Φ) := by
        intro u
        induction u with
        | nil => intro _; rfl
        | cons xb rest ih =>
            intro hu
            have hxb := hu xb _root_.List.mem_cons_self
            have hLxb : L' xb.1 = VField.pullback Φ (B.L xb.1) :=
              fieldLPrime_of_lt B.toBoundaryData Λ.recip L_n (by omega)
            have ih' := ih (fun x hx => hu x (_root_.List.mem_cons_of_mem xb hx))
            rcases xb with ⟨j, b⟩
            cases b
            · simp only [Word.realize_cons, _root_.List.map_cons, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
              rw [hLxb, CVField.pullback_ofHol, ih']
            · simp only [Word.realize_cons, _root_.List.map_cons, ↓reduceIte] at ih' ⊢
              rw [hLxb, CVField.pullback_ofBar, ih']
      have hreal := hreal_aux w_word hrng
      have hPure : IsPureFieldList Set.univ (Word.realize B.L w_word) := by
        refine ⟨by simpa [Word.length_realize] using hlen, fun K hK => ?_⟩
        refine ⟨?_, Word.isPure_of_mem_realize _ hK⟩
        rcases _root_.List.mem_map.mp hK with ⟨⟨j, b⟩, hmem, rfl⟩
        have hj := hrng (j, b) hmem
        dsimp only at hj
        have hLj := B.Lj_smooth j (by omega) hj.2
        cases b
        · exact ⟨hLj, contDiffOn_const⟩
        · exact ⟨contDiffOn_const, hLj⟩
      have heval := (BoundarySystem.pullback B hBi (Set.mem_univ (0 : Cn n)) hΦ0).1
        (Word.realize B.L w_word) hPure w (Set.mem_univ w)
      change evalListD (cplx (B.r1 ∘ Φ)) (Word.realize L' w_word) w = 0
      rw [hreal, heval]
      exact hLevi.2.2.2 w_word hlen hrng hord hwt_lower (Φ w) hwM
    exact ⟨hd1, hd2, hd3, hd4⟩
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C84.W3
