import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.BidegreeParameter
import Catlin.C83.W9a.FrameDbar
import Catlin.C83.W9a.GreenScalar
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Calculus.FundamentalLemma

set_option autoImplicit false

open scoped ContDiff ComplexConjugate BigOperators Topology
open Catlin

namespace Catlin.C83.W9

section FrameThetaHelpers

variable {n p q : ℕ}

private lemma ft_det_ne_zero {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private lemma ft_coeff_sum {α : Type*} (s : Finset α) (F : α → FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (∑ x ∈ s, F x) I J = ∑ x ∈ s, FormFiber.coeff (F x) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

private lemma ft_frameCoeff_sum {α : Type*} (Lv : Fin n → Cn n) (s : Finset α)
    (F : α → FormFiber n p q) :
    C87.frameCoeff Lv (∑ x ∈ s, F x) = ∑ x ∈ s, C87.frameCoeff Lv (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, C87.frameCoeff_add, ih, Finset.sum_insert ha]

private lemma ft_coeffIJ_ofCoeff {S : Setting n} (sys : AdmissibleSystem S)
    (c : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) {z : Cn n} (hz : z ∈ sys.Uc) :
    sys.coeffIJ (sys.ofCoeff c) I J z = PQForm.coeff c I J z := by
  change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))) I J = FormFiber.coeff (c z) I J
  rw [C87.frameCoeff_ofFrameCoeff (ft_det_ne_zero sys hz)]

private lemma ft_e1Adj_ptwise_succ {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (ϕ : PQForm n p r) (u : PQForm n p (r + 1)) {z : Cn n} (hz : z ∈ sys.Uc) :
    let basisForm (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1 (ψ : PQForm n p r) : PQForm n p (r + 1) :=
      fun w => ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        (sys.coeffIJ ψ I K w) • S.dbar (basisForm I K) w
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisForm I K)) I' J' w) * sys.coeffIJ v I' J' w)
    S.fiberInner z (E1 ϕ z) (u z) = S.fiberInner z (ϕ z) (E1Star u z) := by
  intro basisForm E1 E1Star
  rw [sys.fiberInner_eq_orthoInner _ _ hz, sys.fiberInner_eq_orthoInner _ _ hz]
  have hLHS_coeff : ∀ (I' : MultiIdx n p) (J' : MultiIdx n (r + 1)),
      FormFiber.coeff (sys.formCoeff (E1 ϕ) z) I' J' =
        ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z := by
    intro I' J'
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        (sys.coeffIJ ϕ I K z) • S.dbar (basisForm I K) z)) I' J' = _
    rw [ft_frameCoeff_sum, ft_coeff_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [ft_frameCoeff_sum, ft_coeff_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
    rfl
  have hRHS_coeff : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
      FormFiber.coeff (sys.formCoeff (E1Star u) z) I K =
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisForm I K)) I' J' z) * sys.coeffIJ u I' J' z :=
    fun I K => ft_coeffIJ_ofCoeff sys _ I K hz
  have hu_eq : ∀ I' J', FormFiber.coeff (sys.formCoeff u z) I' J' = sys.coeffIJ u I' J' z :=
    fun _ _ => rfl
  have hϕ_eq : ∀ I K, FormFiber.coeff (sys.formCoeff ϕ z) I K = sys.coeffIJ ϕ I K z :=
    fun _ _ => rfl
  simp only [C87.orthoInner, hLHS_coeff, hRHS_coeff, hu_eq, hϕ_eq, map_sum, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hL : (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z) *
        conj (sys.coeffIJ u I' J' z)) =
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1), ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z) := by
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_mul]
  have hR : (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
      sys.coeffIJ ϕ I K z *
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
            conj (sys.coeffIJ u I' J' z)) =
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z) := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' _ => ?_
    ring
  rw [hL, hR]
  have hswap1 : ∀ I' : MultiIdx n p,
      (∑ J' : MultiIdx n (r + 1), ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z)) =
      ∑ I : MultiIdx n p, ∑ J' : MultiIdx n (r + 1), ∑ K : MultiIdx n r,
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z) := fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hswap2 : ∀ I' : MultiIdx n p,
      (∑ J' : MultiIdx n (r + 1), ∑ K : MultiIdx n r,
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z)) =
      ∑ K : MultiIdx n r, ∑ J' : MultiIdx n (r + 1),
        sys.coeffIJ ϕ I K z * sys.coeffIJ (S.dbar (basisForm I K)) I' J' z *
          conj (sys.coeffIJ u I' J' z) := fun _ => Finset.sum_comm
  simp_rw [hswap2]
  exact Finset.sum_comm

private lemma ft_e1Adj_ptwise (S : Setting n) (sys : AdmissibleSystem S)
    (ϕ : PQForm n p (q - 1)) (u : PQForm n p q) {z : Cn n} (hz : z ∈ sys.Uc) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (q - 1)) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Pred (ψ : PQForm n p (q - 1)) : PQForm n p q :=
      fun w => ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        (sys.coeffIJ ψ I K w) • S.dbarPred (basisPred I K) w
    let E1Star (v : PQForm n p q) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    S.fiberInner z (E1Pred ϕ z) (u z) = S.fiberInner z (ϕ z) (E1Star u z) := by
  cases q with
  | zero =>
    intro basisPred E1Pred E1Star
    have hE1 : E1Pred ϕ z = 0 := by
      dsimp only [E1Pred]
      refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun K _ => ?_
      rw [S.dbarPred_zero_deg]
      simp
    have hE1S : E1Star u z = 0 := by
      have hc : (PQForm.ofCoeff fun I K w =>
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n 0,
            conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' w) *
              sys.coeffIJ u I' J' w) z = 0 := by
        apply FormFiber.ext
        intro I K
        simp only [PQForm.ofCoeff, FormFiber.coeff_zero]
        change ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n 0,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z = 0
        refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
        have hJ' : J' = default := Subsingleton.elim J' default
        subst hJ'
        rw [S.dbarPred_zero_deg]
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff]
      change C87.ofFrameCoeff (fun a => sys.L a z) _ = 0
      rw [hc]
      apply FormFiber.ext
      intro I K
      simp [C87.ofFrameCoeff, C87.exteriorMap]
    rw [hE1, hE1S]
    simp [Setting.fiberInner]
  | succ r =>
    exact ft_e1Adj_ptwise_succ S sys ϕ u hz

private lemma ft_sum_dbar_reidx {r : ℕ} (f : Fin n → MultiIdx n r → ℂ)
    (u_coeff : MultiIdx n (r + 1) → ℂ) :
    (∑ L : MultiIdx n (r + 1),
      (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 * f j.1 (MultiIdx.erase L j.1 j.2)) *
        conj (u_coeff L)) =
    ∑ K : MultiIdx n r, ∑ j : Fin n,
      f j K * conj (prependCoeff u_coeff j K) := by
  have h1 : (∑ L : MultiIdx n (r + 1),
      (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 * f j.1 (MultiIdx.erase L j.1 j.2)) *
        conj (u_coeff L)) =
      ∑ L : MultiIdx n (r + 1), ∑ j ∈ L.1.attach,
        wedgeSign L.1 j.1 * f j.1 (MultiIdx.erase L j.1 j.2) * conj (u_coeff L) := by
    refine Finset.sum_congr rfl fun L _ => Finset.sum_mul _ _ _
  rw [h1, MultiIdx.sum_attach_eq_sum_insert
    (fun j L hj => wedgeSign L.1 j * f j (MultiIdx.erase L j hj) * conj (u_coeff L))]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ K.1
  · simp [hj]
  · simp only [hj, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert, MultiIdx.coe_insert,
      wedgeSign_insert_self, prependCoeff_succ, formCoeffExt_of_notMem _ hj, map_mul,
      conj_wedgeSign]
    ring

private lemma ft_dbar_frame_inner_ptwise {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p (r + 1)) {V : Set (Cn n)} (hV : IsOpen V)
    (hV_sub : V ⊆ sys.Uc) (ϕ : PQForm n p r) (hϕ : ContDiffOn ℝ ∞ ϕ V)
    (u : PQForm n p (r + 1)) {z : Cn n} (hz : z ∈ V) :
    let basisForm (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisForm I K)) I' J' w) * sys.coeffIJ v I' J' w)
    S.fiberInner z (S.dbar ϕ z) (u z) =
      koszulSign p *
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n,
          (sys.L j).applyBar (sys.coeffIJ ϕ I K) z *
            conj (C87.formFrameCoeffPrependBar sys.L u I j K z)) +
        S.fiberInner z (ϕ z) (E1Star u z) := by
  intro basisForm E1Star
  let E1 (ψ : PQForm n p r) : PQForm n p (r + 1) :=
    fun w => ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
      (sys.coeffIJ ψ I K w) • S.dbar (basisForm I K) w
  have hzUc : z ∈ sys.Uc := hV_sub hz
  have hbp : bidegreeParameter n p r := hbideg.pred
  have hfd := ((frameDbar S sys hbp hV hV_sub ϕ).1 hϕ z hz).2
  rw [sys.fiberInner_eq_orthoInner _ _ hzUc]
  change C87.orthoInner (sys.formCoeff (S.dbar ϕ) z) (sys.formCoeff u z) = _
  unfold C87.orthoInner
  have hcoeff : ∀ (I : MultiIdx n p) (L : MultiIdx n (r + 1)),
      FormFiber.coeff (sys.formCoeff (S.dbar ϕ) z) I L =
        koszulSign p *
          (∑ j ∈ L.1.attach,
            wedgeSign L.1 j.1 *
              (sys.L j.1).applyBar (sys.coeffIJ ϕ I (MultiIdx.erase L j.1 j.2)) z) +
          FormFiber.coeff (sys.formCoeff (E1 ϕ) z) I L :=
    fun I L => hfd I L
  simp_rw [hcoeff, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ I : MultiIdx n p, ∑ L : MultiIdx n (r + 1),
      (koszulSign p * ∑ j ∈ L.1.attach,
        wedgeSign L.1 j.1 * (sys.L j.1).applyBar (sys.coeffIJ ϕ I (MultiIdx.erase L j.1 j.2)) z) *
        conj (FormFiber.coeff (sys.formCoeff u z) I L)) =
      koszulSign p *
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n,
          (sys.L j).applyBar (sys.coeffIJ ϕ I K) z *
            conj (C87.formFrameCoeffPrependBar sys.L u I j K z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hL : (∑ L : MultiIdx n (r + 1),
        (koszulSign p * ∑ j ∈ L.1.attach,
          wedgeSign L.1 j.1 * (sys.L j.1).applyBar (sys.coeffIJ ϕ I (MultiIdx.erase L j.1 j.2)) z) *
          conj (FormFiber.coeff (sys.formCoeff u z) I L)) =
        koszulSign p * ∑ L : MultiIdx n (r + 1),
          (∑ j ∈ L.1.attach,
            wedgeSign L.1 j.1 *
              (sys.L j.1).applyBar (sys.coeffIJ ϕ I (MultiIdx.erase L j.1 j.2)) z) *
            conj (FormFiber.coeff (sys.formCoeff u z) I L) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => mul_assoc (koszulSign p) _ _
    rw [hL]
    congr 1
    exact ft_sum_dbar_reidx (fun j K => (sys.L j).applyBar (sys.coeffIJ ϕ I K) z)
      (fun L => FormFiber.coeff (sys.formCoeff u z) I L)
  have h2 : (∑ I : MultiIdx n p, ∑ L : MultiIdx n (r + 1),
      FormFiber.coeff (sys.formCoeff (E1 ϕ) z) I L *
        conj (FormFiber.coeff (sys.formCoeff u z) I L)) =
      S.fiberInner z (ϕ z) (E1Star u z) := by
    change C87.orthoInner (sys.formCoeff (E1 ϕ) z) (sys.formCoeff u z) = _
    rw [← sys.fiberInner_eq_orthoInner (E1 ϕ) u hzUc]
    exact ft_e1Adj_ptwise_succ S sys ϕ u hzUc
  rw [h1, h2]
private lemma ft_isOpen_image_of_subset {S : Setting n} (sys : AdmissibleSystem S)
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

private lemma ft_sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma ft_cnToChart_norm_sq (hn : 1 ≤ n) (v : Cn n) :
    ‖(C87.cnToChartCLE hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  set g : ℕ → ℝ := fun m => if h : m / 2 < n then
      (if m % 2 = 0 then (v ⟨m / 2, h⟩).re ^ 2 else (v ⟨m / 2, h⟩).im ^ 2) else 0 with hg
  have h1 : ‖(C87.cnToChartCLE hn v).1‖ ^ 2 = ∑ m ∈ Finset.range (2 * n - 1), g m := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : α.val / 2 < n := by have := α.isLt; omega
    simp only [hg, hα, ↓reduceDIte]
    by_cases hm : α.val % 2 = 0
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
  have h2 : ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : (2 * n - 1) / 2 < n := by omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simp only [hg, hlt, ↓reduceDIte, hodd, ↓reduceIte, hk]
    simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, sq_abs]
  have h3 : ‖v‖ ^ 2 = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => g (2 * k) + g (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : (2 * k.val) / 2 < n := by have := k.isLt; omega
    have hk2 : (2 * k.val + 1) / 2 < n := by have := k.isLt; omega
    have he1 : (⟨(2 * k.val) / 2, hk1⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have he2 : (⟨(2 * k.val + 1) / 2, hk2⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have hm1 : (2 * k.val) % 2 = 0 := by omega
    have hm2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    simp only [hg, hk1, hk2, ↓reduceDIte, he1, he2, hm1, hm2, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2, h3, ← Finset.sum_range_succ, show 2 * n - 1 + 1 = 2 * n by omega,
    ft_sum_range_two_mul_eq]

private lemma ft_integral_set_eq_chart {S : Setting n} (sys : AdmissibleSystem S)
    {A : Set (Cn n)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ sys.Uc)
    (I : Cn n → ℂ) :
    (∫ z in A, I z ∂S.dVg) =
      ∫ y in sys.Ψ '' A, I (sys.Ψinv y) * (sys.tildeKappa y : ℂ) := by
  have hmp : MeasureTheory.MeasurePreserving (C87.cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (ft_cnToChart_norm_sq S.hn)
  have hκmeas : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict A) := by
    have hc : ContinuousOn S.kappa A :=
      S.contDiffOn_kappa.continuousOn.mono (hA_sub.trans sys.Uc_sub_Nhd)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hA_meas
  have hκnn : ∀ x ∈ A, 0 ≤ S.kappa x := fun x hx =>
    (S.kappa_pos (sys.Uc_sub_Nhd (hA_sub hx))).le
  have : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)
  exact Catlin.Cited.changeOfVariables_withDensity_equiv_complex
    (μE := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
    (μF := (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (C87.cnToChartCLE S.hn) hmp sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    sys.mapsTo_Ψ sys.mapsTo_Ψinv sys.left_inv (fun y hy => sys.right_inv hy)
    hA_meas hA_sub hκmeas hκnn I

private lemma ft_integrableOn_set_iff_chart {S : Setting n} (sys : AdmissibleSystem S)
    {A : Set (Cn n)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ sys.Uc)
    (I : Cn n → ℂ) :
    MeasureTheory.IntegrableOn I A S.dVg ↔
      MeasureTheory.IntegrableOn (fun y => I (sys.Ψinv y) * (sys.tildeKappa y : ℂ))
        (sys.Ψ '' A) := by
  have hmp : MeasureTheory.MeasurePreserving (C87.cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (ft_cnToChart_norm_sq S.hn)
  have hκmeas : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict A) := by
    have hc : ContinuousOn S.kappa A :=
      S.contDiffOn_kappa.continuousOn.mono (hA_sub.trans sys.Uc_sub_Nhd)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hA_meas
  have hκnn : ∀ x ∈ A, 0 ≤ S.kappa x := fun x hx =>
    (S.kappa_pos (sys.Uc_sub_Nhd (hA_sub hx))).le
  have : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)
  have hiff := Catlin.Cited.changeOfVariables_withDensity_equiv_integrableOn_iff
    (μE := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
    (μF := (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (C87.cnToChartCLE S.hn) hmp sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    sys.mapsTo_Ψ sys.mapsTo_Ψinv sys.left_inv (fun y hy => sys.right_inv hy)
    hA_meas hA_sub hκmeas hκnn I
  refine hiff.trans ?_
  have hfun : (fun y =>
      (S.kappa (sys.Ψinv y) *
        |LinearMap.det (((C87.cnToChartCLE S.hn : Cn n →L[ℝ] C87.ChartSpace n)).comp
          (fderiv ℝ sys.Ψinv y)).toLinearMap|) • I (sys.Ψinv y)) =
      fun y => I (sys.Ψinv y) * (sys.tildeKappa y : ℂ) := by
    funext y
    rw [Complex.real_smul, mul_comm]
    rfl
  rw [hfun]

private lemma ft_chartBasis_sum_coord (hn : 1 ≤ n) (v : C87.ChartSpace n) :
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

private lemma ft_bCoeff_pushforward_applyBar {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc)
    {g : C87.ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    (sys.L j).applyBar (fun w => g (sys.Ψ w)) (sys.Ψinv y) =
      ∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i g y := by
  set z := sys.Ψinv y
  have hz : z ∈ sys.Uc := sys.mapsTo_Ψinv hy
  have hy_eq : sys.Ψ z = y := sys.right_inv hy
  have hdiffΨ : DifferentiableAt ℝ sys.Ψ z :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hz)
  have hgd : DifferentiableAt ℝ g (sys.Ψ z) := hy_eq.symm ▸ hg
  have hfcomp : ∀ u : Cn n,
      fderiv ℝ (fun w => g (sys.Ψ w)) z u = fderiv ℝ g y (fderiv ℝ sys.Ψ z u) := by
    intro u
    have hc : fderiv ℝ (g ∘ sys.Ψ) z = (fderiv ℝ g (sys.Ψ z)).comp (fderiv ℝ sys.Ψ z) :=
      fderiv_comp z hgd hdiffΨ
    have hcu : fderiv ℝ (fun w => g (sys.Ψ w)) z u =
        fderiv ℝ g (sys.Ψ z) (fderiv ℝ sys.Ψ z u) :=
      congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hc
    rwa [hy_eq] at hcu
  have hexp : ∀ v : C87.ChartSpace n,
      fderiv ℝ g y v = ∑ i : Fin (2 * n), (C87.chartCoordCLM n i v : ℂ) * C87.partialChart i g y := by
    intro v
    conv_lhs => rw [ft_chartBasis_sum_coord S.hn v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(fderiv ℝ g y).map_smul, Complex.real_smul]
    rfl
  rw [VField.applyBar_eq_dzbarDir, dzbarDir, hfcomp, hfcomp, hexp, hexp]
  simp only [AdmissibleSystem.bCoeff, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [z]
  ring

private lemma ft_bCoeff_pushforward_conj_apply {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc)
    {g : C87.ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    (sys.L j).apply (fun w => g (sys.Ψ w)) (sys.Ψinv y) =
      ∑ i : Fin (2 * n), conj (sys.bCoeff j i y) * C87.partialChart i g y := by
  have hg_conj : DifferentiableAt ℝ (fun y' => conj (g y')) y :=
    Complex.conjCLE.differentiableAt.comp y hg
  have hbar := ft_bCoeff_pushforward_applyBar sys j hy hg_conj
  have hc := congrArg conj hbar
  have hlhs : conj ((sys.L j).applyBar (fun w => conj (g (sys.Ψ w))) (sys.Ψinv y)) =
      (sys.L j).apply (fun w => g (sys.Ψ w)) (sys.Ψinv y) := by
    rw [← VField.conj_apply (sys.L j) (fun w => g (sys.Ψ w)) (sys.Ψinv y), Complex.conj_conj]
  rw [hlhs, map_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  have hfc : fderiv ℝ (fun y' => conj (g y')) y =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) :=
    (Complex.conjCLE.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
  rw [C87.partialChart, hfc]
  simp [C87.partialChart]

private lemma ft_closure_halfSpaceOpen (d : ℕ) :
    closure (C87.halfSpaceOpen d) = C87.halfSpaceClosed d := by
  have hprod : C87.halfSpaceOpen d =
      (Set.univ : Set (C87.TangentialSpace d)) ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  rw [hprod, closure_prod_eq, closure_univ, closure_Iio]
  ext y; simp [C87.halfSpaceClosed]

private lemma ft_ckInterClosureW9_one_congr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f g : E → F}
    (hf : CkInterClosureW9 1 I O f) (heq : Set.EqOn g f (O ∩ closure I)) :
    CkInterClosureW9 1 I O g := by
  obtain ⟨hcd, hcont, hder⟩ := hf
  have hOI : O ∩ I ⊆ O ∩ closure I := Set.inter_subset_inter_right O subset_closure
  have heq_int : Set.EqOn g f (O ∩ I) := heq.mono hOI
  refine ⟨hcd.congr heq_int, hcont.congr heq, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  rw [hDm_eq x hx]
  have hloc : g =ᶠ[𝓝 x] f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun y hy => heq_int hy⟩
  exact ((hloc.iteratedFDeriv ℝ m).self_of_nhds).symm

private lemma ft_ckInterClosureW9_one_linear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    (T : F →L[ℝ] G) {f : E → F} (hf : CkInterClosureW9 1 I O f) :
    CkInterClosureW9 1 I O (fun x => T (f x)) := by
  obtain ⟨hcd, hcont, hder⟩ := hf
  refine ⟨T.contDiff.comp_contDiffOn hcd, T.continuous.comp_continuousOn hcont, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hder 1 le_rfl le_rfl
  let Dl : E → (E →L[ℝ] F) := fun x => continuousMultilinearCurryFin1 ℝ E F (D1 x)
  have hDl_cont : ContinuousOn Dl (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD1_cont
  let compT : E → (E →L[ℝ] G) := fun x => T.comp (Dl x)
  have hcompT_cont : ContinuousOn compT (O ∩ closure I) :=
    ((ContinuousLinearMap.compL ℝ E F G T).continuous).comp_continuousOn hDl_cont
  refine ⟨fun x => (continuousMultilinearCurryFin1 ℝ E G).symm (compT x), ?_, ?_⟩
  · exact (continuousMultilinearCurryFin1 ℝ E G).symm.continuous.comp_continuousOn hcompT_cont
  · intro x hx
    have hdiff : DifferentiableAt ℝ f x :=
      (hcd.differentiableOn one_ne_zero x hx).differentiableAt ((hO.inter hI).mem_nhds hx)
    have hDl_eq : Dl x = fderiv ℝ f x := by
      ext1 v
      rw [continuousMultilinearCurryFin1_apply, hD1_eq x hx, iteratedFDeriv_one_apply]
      rfl
    ext v
    have hlhs : (continuousMultilinearCurryFin1 ℝ E G).symm (compT x) v =
        T (fderiv ℝ f x (v 0)) := by
      simp [compT, hDl_eq, continuousMultilinearCurryFin1_symm_apply]
    have hrhs : iteratedFDeriv ℝ 1 (fun z => T (f z)) x v =
        T (fderiv ℝ f x (v 0)) := by
      rw [iteratedFDeriv_one_apply, show (fun z => T (f z)) = T ∘ f from rfl,
        (T.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
      simp
    rw [hlhs, hrhs]

private lemma ft_ckUpToBoundaryW9_linear {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (T : F →L[ℝ] G) {f : Cn n → F} (hf : CkUpToBoundaryW9 1 Ω O f) :
    CkUpToBoundaryW9 1 Ω O (fun x => T (f x)) :=
  ft_ckInterClosureW9_one_linear hΩ hO T hf

private lemma ft_ckUpToBoundaryW9_mul {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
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

private lemma ft_ckUpToBoundaryW9_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

private lemma ft_ckUpToBoundaryW9_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) (s : Finset ι)
    {Ffn : ι → Cn n → F} (hF : ∀ i ∈ s, CkUpToBoundaryW9 1 Ω O (Ffn i)) :
    CkUpToBoundaryW9 1 Ω O (fun x => ∑ i ∈ s, Ffn i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact CkInterClosureW9.zero 1 Ω O
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, Ffn i x) =
        fun x => Ffn a x + ∑ i ∈ s, Ffn i x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact ft_ckUpToBoundaryW9_add hΩ hO (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma ft_ckUpToBoundaryW9_of_contDiffOn {F : Type*}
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

private lemma ft_ckUpToBoundaryW9_coeffIJ {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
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
    exact ft_ckUpToBoundaryW9_linear S.isOpen_Ω hO Pr hu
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
    refine ft_ckUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc hOcl_sub ?_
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
    refine ft_ckUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc hOcl_sub ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n r, ∑ J' : MultiIdx n s,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine ft_ckUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
    ft_ckUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun J' _ => ?_
  exact ft_ckUpToBoundaryW9_mul S.isOpen_Ω hO
    (ft_ckUpToBoundaryW9_mul S.isOpen_Ω hO (huIJ I' J') (hdet1 I')) (hdet2 J')

private lemma ft_ckUpToBoundaryW9_prependBar {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n r s} (hu : CkUpToBoundaryW9 1 S.Ω O u)
    (I : MultiIdx n r) (j : Fin n) (K : MultiIdx n (s - 1)) :
    CkUpToBoundaryW9 1 S.Ω O (C87.formFrameCoeffPrependBar sys.L u I j K) := by
  classical
  by_cases hs : 1 ≤ s
  · by_cases hj : j ∈ K.1
    · have heq : C87.formFrameCoeffPrependBar sys.L u I j K = (0 : Cn n → ℂ) := by
        funext z
        exact prependCoeff_of_mem _ hj
      rw [heq]
      exact CkInterClosureW9.zero 1 S.Ω O
    · have heq : C87.formFrameCoeffPrependBar sys.L u I j K =
          fun z => wedgeSign K.1 j * sys.coeffIJ u I (MultiIdx.insertPred hs j K hj) z := by
        funext z
        exact prependCoeff_of_notMem hs _ hj
      rw [heq]
      have hc : CkUpToBoundaryW9 1 S.Ω O (fun _ : Cn n => wedgeSign K.1 j) :=
        ft_ckUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc (fun _ hx => hO_sub hx.1) contDiffOn_const
      exact ft_ckUpToBoundaryW9_mul S.isOpen_Ω hO hc
        (ft_ckUpToBoundaryW9_coeffIJ S sys hO hO_sub hu I (MultiIdx.insertPred hs j K hj))
  · have hs0 : s = 0 := by omega
    subst hs0
    have heq : C87.formFrameCoeffPrependBar sys.L u I j K = (0 : Cn n → ℂ) := rfl
    rw [heq]
    exact CkInterClosureW9.zero 1 S.Ω O

private lemma ft_ckOnHalfSpaceW9_of_ckUpToBoundaryW9 {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {g : Cn n → F} (hg : CkUpToBoundaryW9 1 S.Ω O g) :
    CkOnHalfSpaceW9 1 (sys.Ψ '' O) (fun y => g (sys.Ψinv y)) := by
  let U := sys.Ψ '' O
  let H := C87.halfSpaceOpen (2 * n - 1)
  have hU_open : IsOpen U := ft_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hmaps_cl : Set.MapsTo sys.Ψinv (U ∩ closure H) (O ∩ closure S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hycl⟩
    rw [ft_closure_halfSpaceOpen] at hycl
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hycl
  have hmaps_op : Set.MapsTo sys.Ψinv (U ∩ H) (O ∩ S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hyH⟩
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hyH
  obtain ⟨hg_cd, hg_cont, hg_der⟩ := hg
  have hΨinv_cd : ContDiffOn ℝ 1 sys.Ψinv (U ∩ H) :=
    (sys.smooth_Ψinv.of_le (by simp)).mono (Set.inter_subset_left.trans hU_sub)
  have hΨinv_cont : ContinuousOn sys.Ψinv (U ∩ closure H) :=
    sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  refine ⟨hg_cd.comp hΨinv_cd hmaps_op, hg_cont.comp hΨinv_cont hmaps_cl, fun m hm1 hmk => ?_⟩
  have hm : m = 1 := le_antisymm hmk hm1
  subst hm
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hg_der 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] F) := fun z => continuousMultilinearCurryFin1 ℝ (Cn n) F (D1 z)
  have hDl_cont : ContinuousOn Dl (O ∩ closure S.Ω) :=
    (continuousMultilinearCurryFin1 ℝ (Cn n) F).continuous.comp_continuousOn hD1_cont
  have hDl_comp : ContinuousOn (fun y => Dl (sys.Ψinv y)) (U ∩ closure H) :=
    hDl_cont.comp hΨinv_cont hmaps_cl
  have hPsiInv'_cont : ContinuousOn (fderiv ℝ sys.Ψinv) (U ∩ closure H) :=
    (sys.smooth_Ψinv.continuousOn_fderiv_of_isOpen sys.isOpen_image (by simp)).mono
      (Set.inter_subset_left.trans hU_sub)
  let Dtilde : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] F) :=
    fun y => (Dl (sys.Ψinv y)).comp (fderiv ℝ sys.Ψinv y)
  have hDtilde_cont : ContinuousOn Dtilde (U ∩ closure H) :=
    (((ContinuousLinearMap.compL ℝ (C87.ChartSpace n) (Cn n) F).continuous.comp_continuousOn
      hDl_comp).clm_apply hPsiInv'_cont)
  refine ⟨fun y => (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm (Dtilde y), ?_, ?_⟩
  · exact (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm.continuous.comp_continuousOn
      hDtilde_cont
  · intro y hy
    have hdiff_g : DifferentiableAt ℝ g (sys.Ψinv y) :=
      (hg_cd.differentiableOn one_ne_zero (sys.Ψinv y) (hmaps_op hy)).differentiableAt
        ((hO.inter S.isOpen_Ω).mem_nhds (hmaps_op hy))
    have hdiff_Ψinv : DifferentiableAt ℝ sys.Ψinv y :=
      (sys.smooth_Ψinv.differentiableOn (by simp) y (hU_sub hy.1)).differentiableAt
        (sys.isOpen_image.mem_nhds (hU_sub hy.1))
    have hDl_eq : Dl (sys.Ψinv y) = fderiv ℝ g (sys.Ψinv y) := by
      ext1 v
      rw [continuousMultilinearCurryFin1_apply, hD1_eq (sys.Ψinv y) (hmaps_op hy),
        iteratedFDeriv_one_apply]
      rfl
    ext v
    change (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm (Dtilde y) v =
      iteratedFDeriv ℝ 1 (fun w => g (sys.Ψinv w)) y v
    have hlhs : (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm (Dtilde y) v =
        (fderiv ℝ g (sys.Ψinv y)).comp (fderiv ℝ sys.Ψinv y) (v 0) := by
      simp [Dtilde, hDl_eq, continuousMultilinearCurryFin1_symm_apply]
    have hrhs : iteratedFDeriv ℝ 1 (fun w => g (sys.Ψinv w)) y v =
        (fderiv ℝ g (sys.Ψinv y)).comp (fderiv ℝ sys.Ψinv y) (v 0) := by
      rw [iteratedFDeriv_one_apply, show (fun w => g (sys.Ψinv w)) = g ∘ sys.Ψinv from rfl,
        (hdiff_g.hasFDerivAt.comp y hdiff_Ψinv.hasFDerivAt).fderiv]
    rw [hlhs, hrhs]

private lemma ft_ofFrameCoeff_zero (Lv : Fin n → Cn n) :
    C87.ofFrameCoeff Lv (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [C87.ofFrameCoeff, C87.exteriorMap]

private lemma ft_ofCoeff_eq_zero_at {S : Setting n} (sys : AdmissibleSystem S)
    (c : PQForm n p q) {z : Cn n} (hc : c z = 0) :
    sys.ofCoeff c z = 0 := by
  change C87.ofFrameCoeff (fun a => sys.L a z) (c z) = 0
  rw [hc]
  exact ft_ofFrameCoeff_zero _

private lemma ft_image_inter_Ω {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) :
    sys.Ψ '' (O ∩ S.Ω) = sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1) := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzO, hzΩ⟩, rfl⟩
    refine ⟨⟨z, hzO, rfl⟩, ?_⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hO_sub hzO)]
    exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mp hzΩ
  · rintro ⟨⟨z, hzO, rfl⟩, hy⟩
    refine ⟨z, ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_⟩, rfl⟩
    change (sys.Ψ z).2 < 0 at hy
    rwa [sys.last_eq_r z (hO_sub hzO)] at hy

private lemma ft_ckOnHalfSpaceW9_conj {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : CkOnHalfSpaceW9 1 U g) :
    CkOnHalfSpaceW9 1 U (fun y => conj (g y)) :=
  ft_ckInterClosureW9_one_linear (C87.isOpen_halfSpaceOpen _) hU (Complex.conjCLE : ℂ →L[ℝ] ℂ) hg

private lemma ft_ckOnHalfSpaceW9_tildeCoeff {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {ϕ : PQForm n r s} (hϕ : CkUpToBoundaryW9 1 S.Ω O ϕ)
    (I : MultiIdx n r) (K : MultiIdx n s) :
    CkOnHalfSpaceW9 1 (sys.Ψ '' O) (tildeCoeff sys ϕ I K) := by
  have hU_open : IsOpen (sys.Ψ '' O) := ft_isOpen_image_of_subset sys hO hO_sub
  have hraw := ft_ckOnHalfSpaceW9_of_ckUpToBoundaryW9 S sys hO hO_sub
    (ft_ckUpToBoundaryW9_coeffIJ S sys hO hO_sub hϕ I K)
  refine ft_ckInterClosureW9_one_congr (C87.isOpen_halfSpaceOpen _) hU_open hraw ?_
  rintro y ⟨hyO, hycl⟩
  rw [ft_closure_halfSpaceOpen] at hycl
  have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hyO
  have hy_le : y.2 ≤ 0 := hycl
  classical
  simp only [tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]

private lemma ft_ckOnHalfSpaceW9_tildePrepend {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n r s} (hu : CkUpToBoundaryW9 1 S.Ω O u)
    (I : MultiIdx n r) (j : Fin n) (K : MultiIdx n (s - 1)) :
    CkOnHalfSpaceW9 1 (sys.Ψ '' O)
      (fun y =>
        open Classical in
        if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
          C87.formFrameCoeffPrependBar sys.L u I j K (sys.Ψinv y)
        else 0) := by
  have hU_open : IsOpen (sys.Ψ '' O) := ft_isOpen_image_of_subset sys hO hO_sub
  have hraw := ft_ckOnHalfSpaceW9_of_ckUpToBoundaryW9 S sys hO hO_sub
    (ft_ckUpToBoundaryW9_prependBar S sys hO hO_sub hu I j K)
  refine ft_ckInterClosureW9_one_congr (C87.isOpen_halfSpaceOpen _) hU_open hraw ?_
  rintro y ⟨hyO, hycl⟩
  rw [ft_closure_halfSpaceOpen] at hycl
  have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hyO
  have hy_le : y.2 ≤ 0 := hycl
  classical
  simp only [hyUc, hy_le, and_self, ↓reduceIte]

private lemma ft_dbar_eq_zero_of_notMem {r : ℕ} (S : Setting n) {K : Set (Cn n)} (hK : IsClosed K)
    {ϕ : PQForm n p r} (hzero : ∀ z ∈ closure S.Ω, z ∉ K → ϕ z = 0)
    {z : Cn n} (hzΩ : z ∈ S.Ω) (hzK : z ∉ K) :
    S.dbar ϕ z = 0 := by
  have hopen : IsOpen (S.Ω ∩ Kᶜ) := S.isOpen_Ω.inter hK.isOpen_compl
  have hzU : z ∈ S.Ω ∩ Kᶜ := ⟨hzΩ, hzK⟩
  apply FormFiber.ext
  intro I L
  simp only [FormFiber.coeff_zero]
  change koszulSign p * ∑ k ∈ L.1.attach,
    wedgeSign L.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff ϕ I (MultiIdx.erase L k.1 k.2)) z = 0
  have hterm : ∀ k ∈ L.1.attach,
      dzbarLim S.Ω k.1 (PQForm.coeff ϕ I (MultiIdx.erase L k.1 k.2)) z = 0 := by
    intro k _
    rw [dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ hzΩ]
    have hev : PQForm.coeff ϕ I (MultiIdx.erase L k.1 k.2) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hzU] with w hw
      have hw0 : ϕ w = 0 := hzero w (subset_closure hw.1) hw.2
      simp [PQForm.coeff, hw0]
    simp [dzbar, dzbarDir, hev.fderiv_eq]
  rw [Finset.sum_eq_zero fun k hk => by rw [hterm k hk, mul_zero], mul_zero]

private lemma ft_e1Star_zero_at {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (u : PQForm n p (r + 1)) {z : Cn n} (hu : u z = 0) :
    let basisForm (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    sys.ofCoeff (PQForm.ofCoeff fun I K w =>
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
        conj (sys.coeffIJ (S.dbar (basisForm I K)) I' J' w) * sys.coeffIJ u I' J' w) z = 0 := by
  intro basisForm
  refine ft_ofCoeff_eq_zero_at sys _ ?_
  apply FormFiber.ext
  intro I K
  rw [FormFiber.coeff_zero]
  change ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
    conj (sys.coeffIJ (S.dbar (basisForm I K)) I' J' z) * sys.coeffIJ u I' J' z = 0
  refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
  have hc : sys.coeffIJ u I' J' z = 0 := by
    simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, hu,
      C87.frameCoeff_zero]
  rw [hc, mul_zero]

private lemma ft_thetaFormula_eq_zero_of_notMem {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {K : Set (Cn n)} (hK : IsClosed K)
    {u : PQForm n p (r + 1)} (hzero : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0)
    {z : Cn n} (hzΩ : z ∈ S.Ω) (hzK : z ∉ K) :
    let basisForm (I : MultiIdx n p) (K' : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K'' _ => if I' = I ∧ K'' = K' then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K' w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisForm I K')) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K' : MultiIdx n r) w =>
      (-1 : ℂ) ^ (p + 1) *
        ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I j K' w)) z : FormFiber n p r) +
      E1Star u z = 0 := by
  intro basisForm E1Star divLBar Lhol
  have hopen : IsOpen (S.Ω ∩ Kᶜ) := S.isOpen_Ω.inter hK.isOpen_compl
  have hzU : z ∈ S.Ω ∩ Kᶜ := ⟨hzΩ, hzK⟩
  have huz : u z = 0 := hzero z (subset_closure hzΩ) hzK
  have he1 : E1Star u z = 0 := ft_e1Star_zero_at S sys u huz
  have hmain : (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K' : MultiIdx n r) w =>
      (-1 : ℂ) ^ (p + 1) *
        ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I j K' w)) z : FormFiber n p r) = 0 := by
    refine ft_ofCoeff_eq_zero_at sys _ ?_
    apply FormFiber.ext
    intro I K'
    rw [FormFiber.coeff_zero]
    change (-1 : ℂ) ^ (p + 1) *
      ∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') z +
          conj (divLBar j (sys.Ψ z)) *
            C87.formFrameCoeffPrependBar sys.L u I j K' z) = 0
    have hsum : (∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') z +
          conj (divLBar j (sys.Ψ z)) *
            C87.formFrameCoeffPrependBar sys.L u I j K' z)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : C87.formFrameCoeffPrependBar sys.L u I j K' =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hzU] with w hw
        have hw0 : u w = 0 := hzero w (subset_closure hw.1) hw.2
        have hfc : C87.formFrameCoeff sys.L u w = 0 := by
          simp [C87.formFrameCoeff, hw0, C87.frameCoeff_zero]
        show C87.formFrameCoeffPrependBar sys.L u I j K' w = 0
        simp only [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar, hfc]
        have h0 : FormFiber.coeff (0 : FormFiber n p (r + 1)) I = 0 := rfl
        rw [h0, prependCoeff_zero_fn]
      have hz0 : C87.formFrameCoeffPrependBar sys.L u I j K' z = 0 := hev.self_of_nhds
      have hdz0 : ∀ k : Fin n,
          dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K') z = 0 := by
        intro k
        rw [dzLim_eq_of_mem_open S.isOpen_Ω _ _ hzΩ]
        simp [dz, dzDir, hev.fderiv_eq]
      have hL0 : Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') z = 0 := by
        simp [Lhol, hdz0]
      rw [hL0, hz0, mul_zero, add_zero]
    rw [hsum, mul_zero]
  rw [hmain, he1, add_zero]

private lemma ft_thetaFormula_zero_deg (S : Setting n) (sys : AdmissibleSystem S)
    (u : PQForm n p 0) (z : Cn n) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (0 - 1)) : PQForm n p (0 - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p 0) : PQForm n p (0 - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n 0,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    sys.ofCoeff (PQForm.ofCoeff fun I K w =>
      (-1 : ℂ) ^ (p + 1) *
        ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
      E1Star u z = 0 := by
  intro basisPred E1Star divLBar Lhol
  have hmain : sys.ofCoeff (PQForm.ofCoeff fun I K w =>
      (-1 : ℂ) ^ (p + 1) *
        ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I j K w)) z = 0 := by
    refine ft_ofCoeff_eq_zero_at sys _ ?_
    apply FormFiber.ext
    intro I K
    rw [FormFiber.coeff_zero]
    change (-1 : ℂ) ^ (p + 1) *
      ∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) z +
          conj (divLBar j (sys.Ψ z)) *
            C87.formFrameCoeffPrependBar sys.L u I j K z) = 0
    have hsum : (∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) z +
          conj (divLBar j (sys.Ψ z)) *
            C87.formFrameCoeffPrependBar sys.L u I j K z)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : C87.formFrameCoeffPrependBar sys.L u I j K = (0 : Cn n → ℂ) := rfl
      rw [h0]
      have hL0 : Lhol j (0 : Cn n → ℂ) z = 0 := by
        simp [Lhol, dzLim_zero S.isOpen_Ω]
      simp [hL0]
    rw [hsum, mul_zero]
  have he1 : E1Star u z = 0 := by
    refine ft_ofCoeff_eq_zero_at sys _ ?_
    apply FormFiber.ext
    intro I K
    rw [FormFiber.coeff_zero]
    change ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n 0,
      conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z = 0
    refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
    have hJ' : J' = default := Subsingleton.elim J' default
    subst hJ'
    rw [S.dbarPred_zero_deg]
    simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff,
      C87.frameCoeff_zero]
  rw [hmain, he1, add_zero]

private lemma ft_compact_support_in_chart {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p (r + 1)) (ϕ : PQForm n p r)
    (hsupp : VanishesOutsideCompactInClosure S.Ω O u ∨
      VanishesOutsideCompactInClosure S.Ω O ϕ) :
    ∃ (K₀ : Set (Cn n)) (K : Set (C87.ChartSpace n)),
      IsCompact K₀ ∧ K₀ ⊆ O ∩ closure S.Ω ∧
      IsCompact K ∧ K ⊆ sys.Ψ '' O ∧ K = sys.Ψ '' K₀ ∧
      ((∀ z ∈ closure S.Ω, z ∉ K₀ → u z = 0) ∨ (∀ z ∈ closure S.Ω, z ∉ K₀ → ϕ z = 0)) ∧
      ((∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K →
          ∀ (I : MultiIdx n p) (j : Fin n) (K' : MultiIdx n r),
            (open Classical in
              if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
                C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y)
              else 0) = 0) ∨
        (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K →
          ∀ (I : MultiIdx n p) (K' : MultiIdx n r), tildeCoeff sys ϕ I K' y = 0)) := by
  have hextract : ∃ K₀ : Set (Cn n), IsCompact K₀ ∧ K₀ ⊆ O ∩ closure S.Ω ∧
      ((∀ z ∈ closure S.Ω, z ∉ K₀ → u z = 0) ∨ (∀ z ∈ closure S.Ω, z ∉ K₀ → ϕ z = 0)) := by
    rcases hsupp with ⟨K₀, hK₀, hsub, hzero⟩ | ⟨K₀, hK₀, hsub, hzero⟩
    · exact ⟨K₀, hK₀, hsub, Or.inl hzero⟩
    · exact ⟨K₀, hK₀, hsub, Or.inr hzero⟩
  obtain ⟨K₀, hK₀, hK₀_sub, hzero⟩ := hextract
  let K : Set (C87.ChartSpace n) := sys.Ψ '' K₀
  have hK₀_Uc : K₀ ⊆ sys.Uc := hK₀_sub.trans (fun _ hz => hO_sub hz.1)
  have hK : IsCompact K :=
    hK₀.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK₀_Uc)
  have hKO : K ⊆ sys.Ψ '' O := Set.image_mono (hK₀_sub.trans Set.inter_subset_left)
  refine ⟨K₀, K, hK₀, hK₀_sub, hK, hKO, rfl, hzero, ?_⟩
  rcases hzero with hzu | hzϕ
  · refine Or.inl fun y hycl hyK I j K' => ?_
    classical
    by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · simp only [hy, and_self, ↓reduceIte]
      let z := sys.Ψinv y
      have hzUc : z ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
      have hzcl : z ∈ closure S.Ω := by
        refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [sys.r_Ψinv hy.1]
        exact hy.2
      have hzK₀ : z ∉ K₀ := fun h => hyK ⟨z, h, sys.right_inv hy.1⟩
      have huz : u z = 0 := hzu z hzcl hzK₀
      have hfc : C87.formFrameCoeff sys.L u z = 0 := by
        simp [C87.formFrameCoeff, huz, C87.frameCoeff_zero]
      change C87.formFrameCoeffPrependBar sys.L u I j K' z = 0
      simp only [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar, hfc]
      have h0 : FormFiber.coeff (0 : FormFiber n p (r + 1)) I = 0 := rfl
      rw [h0, prependCoeff_zero_fn]
    · simp only [hy, ↓reduceIte]
  · refine Or.inr fun y hycl hyK I K' => ?_
    classical
    by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · simp only [tildeCoeff, hy, and_self, ↓reduceIte]
      let z := sys.Ψinv y
      have hzUc : z ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
      have hzcl : z ∈ closure S.Ω := by
        refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [sys.r_Ψinv hy.1]
        exact hy.2
      have hzK₀ : z ∉ K₀ := fun h => hyK ⟨z, h, sys.right_inv hy.1⟩
      have hϕz : ϕ z = 0 := hzϕ z hzcl hzK₀
      simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff,
        hϕz, C87.frameCoeff_zero, z]
    · simp only [tildeCoeff, hy, ↓reduceIte]

private lemma ft_integrableOn_halfSpace_of_compact {U K : Set (C87.ChartSpace n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {F G : C87.ChartSpace n → ℂ}
    (hG_cont : ContinuousOn G (U ∩ C87.halfSpaceClosed (2 * n - 1)))
    (hFG : ∀ y ∈ U ∩ C87.halfSpaceOpen (2 * n - 1), F y = G y)
    (hF_zero : ∀ y ∈ C87.halfSpaceOpen (2 * n - 1), y ∉ K → F y = 0) :
    MeasureTheory.IntegrableOn F (C87.halfSpaceOpen (2 * n - 1)) ∧
      MeasureTheory.IntegrableOn F (U ∩ C87.halfSpaceOpen (2 * n - 1)) := by
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let T := K ∩ Hcl
  have hT_comp : IsCompact T := hK.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hT_sub : T ⊆ U ∩ Hcl := fun _ hy => ⟨hKU hy.1, hy.2⟩
  have hT_meas : MeasurableSet T := hT_comp.measurableSet
  have hint_T : MeasureTheory.IntegrableOn G T :=
    (hG_cont.mono hT_sub).integrableOn_compact' hT_comp hT_meas
  have hint_ind : MeasureTheory.Integrable (T.indicator G) :=
    (MeasureTheory.integrable_indicator_iff hT_meas).mpr hint_T
  have hcongr_H : ∀ y ∈ H, F y = T.indicator G y := by
    intro y hyH
    by_cases hyT : y ∈ T
    · rw [Set.indicator_of_mem hyT]
      exact hFG y ⟨hKU hyT.1, hyH⟩
    · rw [Set.indicator_of_notMem hyT]
      have hyK : y ∉ K := fun h => hyT ⟨h, le_of_lt (show y.2 < 0 from hyH)⟩
      exact hF_zero y hyH hyK
  have hcongr_UH : ∀ y ∈ U ∩ H, F y = T.indicator G y :=
    fun y hy => hcongr_H y hy.2
  refine ⟨hint_ind.integrableOn.congr_fun (fun y hy => (hcongr_H y hy).symm)
      (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet, ?_⟩
  exact hint_ind.integrableOn.congr_fun (fun y hy => (hcongr_UH y hy).symm)
    (hU.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).measurableSet

private lemma ft_contDiffOn_basisForm {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (K : MultiIdx n r) :
    ContDiffOn ℝ ∞
      (sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then (1 : ℂ) else 0))
      sys.Uc := by
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix fun a => sys.L a z
  have hA : ∀ i a : Fin n, ContDiffOn ℝ ∞ (fun z => A z i a) sys.Uc := fun i a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i
  have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) sys.Uc := by
    have heq : (fun z => (A z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, A z (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA _ _)
  have hinv_entry : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ a b) sys.Uc := by
    intro a b
    have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate a b) sys.Uc := by
      have hdet' : (fun z => (A z).adjugate a b) =
          fun z => ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ c : Fin n, Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c := by
        funext z
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet']
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
      by_cases hσ : σ c = b
      · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c) =
            fun _ => (Pi.single a (1 : ℂ) : Fin n → ℂ) c :=
          funext fun z => by rw [hσ, Matrix.updateRow_self]
        rw [hfn]
        exact contDiffOn_const
      · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c) =
            fun z => A z (σ c) c :=
          funext fun z => congrFun (Matrix.updateRow_ne hσ) c
        rw [hfn]
        exact hA (σ c) c
    have hinv : (fun z => (A z)⁻¹ a b) = fun z => ((A z).det)⁻¹ * (A z).adjugate a b := by
      funext z
      simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hinv]
    exact (hdet.inv fun z hz => ft_det_ne_zero sys hz).mul hadj
  rw [PQForm.contDiffOn_iff_coeff]
  intro I' K'
  have hdet1 : ContDiffOn ℝ ∞ (fun z => (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det)
      sys.Uc := by
    have heq : (fun z => (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, (A z)⁻¹ (I.toTuple (σ k)) (I'.toTuple k) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinv_entry _ _)
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det) sys.Uc := by
    have heq : (fun z => ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, conj ((A z)⁻¹ (K.toTuple (σ k)) (K'.toTuple k)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hinv_entry _ _))
  have hcoeff : PQForm.coeff
      (sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)) I' K' =
      fun z =>
        (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det *
          ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det := by
    funext z
    change FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
      (FormFiber.ofCoeff fun I₁ K₁ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)) I' K' = _
    simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, A]
    rw [Fintype.sum_eq_single I (fun I₁ hI₁ => Finset.sum_eq_zero fun K₁ _ => by simp [hI₁])]
    rw [Fintype.sum_eq_single K (fun K₁ hK₁ => by simp [hK₁])]
    simp
  rw [hcoeff]
  exact hdet1.mul hdet2

private lemma ft_contDiffOn_dbar_basisForm {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (K : MultiIdx n r) (I' : MultiIdx n p) (J' : MultiIdx n (r + 1)) :
    ContDiffOn ℝ ∞
      (sys.coeffIJ (S.dbar
        (sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)))
        I' J') sys.Uc := by
  let b := sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)
  have hb : ContDiffOn ℝ ∞ b sys.Uc := ft_contDiffOn_basisForm S sys I K
  have hdbar : ContDiffOn ℝ ∞ (S.dbar b) sys.Uc := by
    rw [PQForm.contDiffOn_iff_coeff]
    intro I₀ L₀
    have hcoeff : PQForm.coeff (S.dbar b) I₀ L₀ =
        fun z => koszulSign p * ∑ k ∈ L₀.1.attach,
          wedgeSign L₀.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2)) z :=
      rfl
    rw [hcoeff]
    have hdzbar : ∀ k ∈ L₀.1.attach, ContDiffOn ℝ ∞
        (fun z => dzbarLim S.Ω k.1 (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2)) z) sys.Uc := by
      intro k _
      have hf : ContDiffOn ℝ ∞ (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2)) sys.Uc :=
        (PQForm.contDiffOn_iff_coeff b sys.Uc).mp hb _ _
      have hdz : ContDiffOn ℝ ∞ (dzbar k.1 (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc := by
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc :=
          hf.fderiv_of_isOpen sys.isOpen_Uc le_rfl
        have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2)) z (Cn.e k.1)) sys.Uc :=
          hfd.clm_apply contDiffOn_const
        have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (PQForm.coeff b I₀ (MultiIdx.erase L₀ k.1 k.2)) z (Complex.I • Cn.e k.1)) sys.Uc :=
          hfd.clm_apply contDiffOn_const
        exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul h2))
      refine hdz.congr fun z hz => ?_
      exact dzbarLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc (hf.of_le (by simp)) k.1 hz
    exact contDiffOn_const.mul (ContDiffOn.sum fun k hk => contDiffOn_const.mul (hdzbar k hk))
  exact (PQForm.contDiffOn_iff_coeff _ _).mp
    (C87.contDiffOn_formFrameCoeff sys.smooth_L hdbar) I' J'

private lemma ft_continuousOn_divLBar (S : Setting n) (sys : AdmissibleSystem S) (j : Fin n) :
    ContinuousOn
      (fun y => ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y)
      (sys.Ψ '' sys.Uc) := by
  have hk : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa
  have hkinv : ContinuousOn (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) (sys.Ψ '' sys.Uc) := by
    have hr : ContinuousOn (fun y => (sys.tildeKappa y)⁻¹) (sys.Ψ '' sys.Uc) :=
      sys.contDiffOn_tildeKappa.continuousOn.inv₀ fun y hy => (sys.tildeKappa_pos hy).ne'
    simpa [Function.comp_def] using Complex.ofRealCLM.continuous.comp_continuousOn hr
  have hsum : ContinuousOn
      (fun y => ∑ i : Fin (2 * n),
        C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y)
      (sys.Ψ '' sys.Uc) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hprod : ContDiffOn ℝ ∞ (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ))
        (sys.Ψ '' sys.Uc) := (sys.contDiffOn_bCoeff j i).mul hk
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)))
        (sys.Ψ '' sys.Uc) := hprod.fderiv_of_isOpen sys.isOpen_image le_rfl
    exact (hfd.clm_apply contDiffOn_const).continuousOn
  exact hkinv.mul hsum

private lemma ft_green_zero (S : Setting n) (sys : AdmissibleSystem S)
    (u : PQForm n p 0) (ϕ : PQForm n p (0 - 1)) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (0 - 1)) : PQForm n p (0 - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p 0) : PQForm n p (0 - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n 0,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    let thetaFormula (v : PQForm n p 0) : PQForm n p (0 - 1) :=
      fun z =>
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L v I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L v I j K w)) z +
          E1Star v z
    let tildePrependNormal (v : PQForm n p 0) (I : MultiIdx n p) (K : MultiIdx n (0 - 1))
        (y : C87.ChartSpace n) : ℂ :=
      open Classical in
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        C87.formFrameCoeffPrependBar sys.L v I S.normalIdx K (sys.Ψinv y)
      else 0
    S.l2Inner (S.dbarPred ϕ) u =
      S.l2Inner ϕ (thetaFormula u) +
        koszulSign p *
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (0 - 1),
            ∫ x' : C87.TangentialSpace (2 * n - 1),
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                tildeCoeff sys ϕ I K (x', 0) *
                conj (tildePrependNormal u I K (x', 0)) := by
  intro basisPred E1Star divLBar Lhol thetaFormula tildePrependNormal
  rw [S.dbarPred_zero_deg, S.l2Inner_zero_left]
  have htheta : thetaFormula u = 0 := by
    funext z
    exact ft_thetaFormula_zero_deg S sys u z
  rw [htheta, S.l2Inner_zero_right]
  have hbdry : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (0 - 1),
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
          tildeCoeff sys ϕ I K (x', 0) *
          conj (tildePrependNormal u I K (x', 0))) = 0 := by
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun K _ => ?_
    have hz : ∀ x' : C87.TangentialSpace (2 * n - 1), tildePrependNormal u I K (x', 0) = 0 := by
      intro x'
      have h0 : C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K = (0 : Cn n → ℂ) := rfl
      dsimp only [tildePrependNormal]
      split_ifs <;> simp [h0]
    simp [hz]
  rw [hbdry, mul_zero, add_zero]

private lemma ft_green_succ {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p (r + 1))
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p (r + 1)) (ϕ : PQForm n p r)
    (hu : SmoothUpToBoundaryW9 S.Ω O u) (hϕ : SmoothUpToBoundaryW9 S.Ω O ϕ)
    (hsupp : VanishesOutsideCompactInClosure S.Ω O u ∨
      VanishesOutsideCompactInClosure S.Ω O ϕ) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    let thetaFormula (v : PQForm n p (r + 1)) : PQForm n p r :=
      fun z =>
        (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L v I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L v I j K w)) z : FormFiber n p r) +
          E1Star v z
    let tildePrependNormal (v : PQForm n p (r + 1)) (I : MultiIdx n p) (K : MultiIdx n r)
        (y : C87.ChartSpace n) : ℂ :=
      open Classical in
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        C87.formFrameCoeffPrependBar sys.L v I S.normalIdx K (sys.Ψinv y)
      else 0
    S.l2Inner (S.dbar ϕ) u =
      S.l2Inner ϕ (thetaFormula u) +
        koszulSign p *
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
            ∫ x' : C87.TangentialSpace (2 * n - 1),
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                tildeCoeff sys ϕ I K (x', 0) *
                conj (tildePrependNormal u I K (x', 0)) := by
  classical
  intro basisPred E1Star divLBar Lhol thetaFormula tildePrependNormal
  obtain ⟨K₀, K, hK₀, hK₀_sub, hK, hKO, hKeq, hzero_z, hzero_y⟩ :=
    ft_compact_support_in_chart S sys hO_sub u ϕ hsupp
  let U := sys.Ψ '' O
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  have hU_open : IsOpen U := ft_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hOΩ_open : IsOpen (O ∩ S.Ω) := hO.inter S.isOpen_Ω
  have hOΩ_sub : O ∩ S.Ω ⊆ sys.Uc := fun _ hz => hO_sub hz.1
  have himg : sys.Ψ '' (O ∩ S.Ω) = U ∩ H := ft_image_inter_Ω sys hO_sub
  let tildePrepend (I : MultiIdx n p) (j : Fin n) (K' : MultiIdx n r)
      (y : C87.ChartSpace n) : ℂ :=
    if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
      C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y)
    else 0
  have hf_ck : ∀ I K', CkOnHalfSpaceW9 1 U (tildeCoeff sys ϕ I K') := fun I K' =>
    ft_ckOnHalfSpaceW9_tildeCoeff S sys hO hO_sub (hϕ 1) I K'
  have hu_ck : ∀ I j K', CkOnHalfSpaceW9 1 U (tildePrepend I j K') := fun I j K' =>
    ft_ckOnHalfSpaceW9_tildePrepend S sys hO hO_sub (hu 1) I j K'
  have hh_ck : ∀ I j K', CkOnHalfSpaceW9 1 U (fun y => conj (tildePrepend I j K' y)) :=
    fun I j K' => ft_ckOnHalfSpaceW9_conj hU_open (hu_ck I j K')
  have hf_cont : ∀ I K', ContinuousOn (tildeCoeff sys ϕ I K') (U ∩ Hcl) := fun I K' => by
    have hc := (hf_ck I K').2.1
    rwa [ft_closure_halfSpaceOpen] at hc
  have hh_cont : ∀ I j K', ContinuousOn (fun y => conj (tildePrepend I j K' y)) (U ∩ Hcl) :=
    fun I j K' => by
    have hc := (hh_ck I j K').2.1
    rwa [ft_closure_halfSpaceOpen] at hc
  have hk_cont : ContinuousOn (fun y => (sys.tildeKappa y : ℂ)) (U ∩ Hcl) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_tildeKappa.continuousOn).mono
      (Set.inter_subset_left.trans hU_sub)
  have hb_cont : ∀ j i, ContinuousOn (sys.bCoeff j i) (U ∩ Hcl) := fun j i =>
    (sys.contDiffOn_bCoeff j i).continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  have hdiv_cont : ∀ j, ContinuousOn (divLBar j) (U ∩ Hcl) := fun j =>
    (ft_continuousOn_divLBar S sys j).mono (Set.inter_subset_left.trans hU_sub)
  have he1_coeff_cont : ∀ I K' I' J',
      ContinuousOn (fun y => sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) (U ∩ Hcl) := by
    intro I K' I' J'
    have hc := (ft_contDiffOn_dbar_basisForm S sys I K' I' J').continuousOn
    refine hc.comp (sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_left.trans hU_sub)) ?_
    rintro y ⟨hyU, _⟩
    exact sys.mapsTo_Ψinv (hU_sub hyU)
  -- Step 1: Restrict `l2Inner` on both sides to `O ∩ S.Ω` and pull back to `U ∩ H`.
  have hlhs_restr : S.l2Inner (S.dbar ϕ) u =
      ∫ z in O ∩ S.Ω, S.fiberInner z (S.dbar ϕ z) (u z) ∂S.dVg := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero S.isOpen_Ω.measurableSet
      Set.inter_subset_right fun z hz => ?_
    have hzK₀ : z ∉ K₀ := fun h => hz.2 ⟨(hK₀_sub h).1, hz.1⟩
    rcases hzero_z with hzu | hzϕ
    · simp [Setting.fiberInner, hzu z (subset_closure hz.1) hzK₀]
    · have hd0 : S.dbar ϕ z = 0 := ft_dbar_eq_zero_of_notMem S hK₀.isClosed hzϕ hz.1 hzK₀
      simp [Setting.fiberInner, hd0]
  have hrhs_restr : S.l2Inner ϕ (thetaFormula u) =
      ∫ z in O ∩ S.Ω, S.fiberInner z (ϕ z) (thetaFormula u z) ∂S.dVg := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero S.isOpen_Ω.measurableSet
      Set.inter_subset_right fun z hz => ?_
    have hzK₀ : z ∉ K₀ := fun h => hz.2 ⟨(hK₀_sub h).1, hz.1⟩
    rcases hzero_z with hzu | hzϕ
    · have ht0 : thetaFormula u z = 0 :=
        ft_thetaFormula_eq_zero_of_notMem S sys hK₀.isClosed hzu hz.1 hzK₀
      simp [Setting.fiberInner, ht0]
    · simp [Setting.fiberInner, hzϕ z (subset_closure hz.1) hzK₀]
  rw [hlhs_restr, hrhs_restr, ft_integral_set_eq_chart sys hOΩ_open.measurableSet hOΩ_sub,
    ft_integral_set_eq_chart sys hOΩ_open.measurableSet hOΩ_sub, himg]
  let lhsTerm : MultiIdx n p → MultiIdx n r → Fin n → C87.ChartSpace n → ℂ :=
    fun I K' j y =>
      (∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (tildeCoeff sys ϕ I K') y) *
        conj (tildePrepend I j K' y) * (sys.tildeKappa y : ℂ)
  let rhsTerm : MultiIdx n p → MultiIdx n r → Fin n → C87.ChartSpace n → ℂ :=
    fun I K' j y =>
      tildeCoeff sys ϕ I K' y *
        (∑ i : Fin (2 * n),
          sys.bCoeff j i y * C87.partialChart i (fun w => conj (tildePrepend I j K' w)) y +
            divLBar j y * conj (tildePrepend I j K' y)) *
        (sys.tildeKappa y : ℂ)
  let e1Term : C87.ChartSpace n → ℂ := fun y =>
    S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (E1Star u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)
  have hmaps_UH : ∀ y ∈ U ∩ H, sys.Ψinv y ∈ O ∩ S.Ω := by
    rintro y hy
    rw [← himg] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [sys.left_inv z (hOΩ_sub hz)]
    exact hz
  have hlhs_int : ∀ I K' j,
      MeasureTheory.IntegrableOn (lhsTerm I K' j) H ∧
      MeasureTheory.IntegrableOn (lhsTerm I K' j) (U ∩ H) := by
    intro I K' j
    obtain ⟨Df1, hDf1_cont, hDf1_eq⟩ := (hf_ck I K').2.2 1 le_rfl le_rfl
    rw [ft_closure_halfSpaceOpen] at hDf1_cont
    let G : C87.ChartSpace n → ℂ := fun y =>
      (∑ i : Fin (2 * n), sys.bCoeff j i y * Df1 y (fun _ => C87.chartBasisVec n i)) *
        conj (tildePrepend I j K' y) * (sys.tildeKappa y : ℂ)
    have hG_cont : ContinuousOn G (U ∩ Hcl) := by
      have hsum : ContinuousOn (fun y => ∑ i : Fin (2 * n),
          sys.bCoeff j i y * Df1 y (fun _ => C87.chartBasisVec n i)) (U ∩ Hcl) := by
        refine continuousOn_finsetSum Finset.univ fun i _ => (hb_cont j i).mul ?_
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => C87.ChartSpace n) ℂ
          (fun _ => C87.chartBasisVec n i)).continuous.comp_continuousOn hDf1_cont)
      exact (hsum.mul (hh_cont I j K')).mul hk_cont
    have hFG : ∀ y ∈ U ∩ H, lhsTerm I K' j y = G y := by
      intro y hy
      dsimp only [lhsTerm, G]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [C87.partialChart, hDf1_eq y hy, iteratedFDeriv_one_apply]
    have hF_zero : ∀ y ∈ H, y ∉ K → lhsTerm I K' j y = 0 := by
      intro y hyH hyK
      have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
      rcases hzero_y with hzu | hzϕ
      · have h0 := hzu y hycl hyK I j K'
        change tildePrepend I j K' y = 0 at h0
        simp [lhsTerm, h0]
      · have hUH : IsOpen (H ∩ Kᶜ) := (C87.isOpen_halfSpaceOpen _).inter hK.isClosed.isOpen_compl
        have hev : tildeCoeff sys ϕ I K' =ᶠ[𝓝 y] 0 := by
          filter_upwards [hUH.mem_nhds ⟨hyH, hyK⟩] with w hw
          exact hzϕ w (le_of_lt (show w.2 < 0 from hw.1)) hw.2 I K'
        simp [lhsTerm, C87.partialChart, hev.fderiv_eq]
    exact ft_integrableOn_halfSpace_of_compact hU_open hK hKO hG_cont hFG hF_zero
  have hrhs_int : ∀ I K' j,
      MeasureTheory.IntegrableOn (rhsTerm I K' j) H ∧
      MeasureTheory.IntegrableOn (rhsTerm I K' j) (U ∩ H) := by
    intro I K' j
    obtain ⟨Dh1, hDh1_cont, hDh1_eq⟩ := (hh_ck I j K').2.2 1 le_rfl le_rfl
    rw [ft_closure_halfSpaceOpen] at hDh1_cont
    let G : C87.ChartSpace n → ℂ := fun y =>
      tildeCoeff sys ϕ I K' y *
        (∑ i : Fin (2 * n), sys.bCoeff j i y * Dh1 y (fun _ => C87.chartBasisVec n i) +
          divLBar j y * conj (tildePrepend I j K' y)) *
        (sys.tildeKappa y : ℂ)
    have hG_cont : ContinuousOn G (U ∩ Hcl) := by
      have hsum : ContinuousOn (fun y => ∑ i : Fin (2 * n),
          sys.bCoeff j i y * Dh1 y (fun _ => C87.chartBasisVec n i)) (U ∩ Hcl) := by
        refine continuousOn_finsetSum Finset.univ fun i _ => (hb_cont j i).mul ?_
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => C87.ChartSpace n) ℂ
          (fun _ => C87.chartBasisVec n i)).continuous.comp_continuousOn hDh1_cont)
      exact ((hf_cont I K').mul (hsum.add ((hdiv_cont j).mul (hh_cont I j K')))).mul hk_cont
    have hFG : ∀ y ∈ U ∩ H, rhsTerm I K' j y = G y := by
      intro y hy
      dsimp only [rhsTerm, G]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [C87.partialChart, hDh1_eq y hy, iteratedFDeriv_one_apply]
    have hF_zero : ∀ y ∈ H, y ∉ K → rhsTerm I K' j y = 0 := by
      intro y hyH hyK
      have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
      rcases hzero_y with hzu | hzϕ
      · have hUH : IsOpen (H ∩ Kᶜ) := (C87.isOpen_halfSpaceOpen _).inter hK.isClosed.isOpen_compl
        have hev : (fun w => conj (tildePrepend I j K' w)) =ᶠ[𝓝 y] 0 := by
          filter_upwards [hUH.mem_nhds ⟨hyH, hyK⟩] with w hw
          have h0 := hzu w (le_of_lt (show w.2 < 0 from hw.1)) hw.2 I j K'
          change tildePrepend I j K' w = 0 at h0
          simp [h0]
        have hy0 : conj (tildePrepend I j K' y) = 0 := hev.self_of_nhds
        simp [rhsTerm, C87.partialChart, hev.fderiv_eq, hy0]
      · simp [rhsTerm, hzϕ y hycl hyK I K']
    exact ft_integrableOn_halfSpace_of_compact hU_open hK hKO hG_cont hFG hF_zero
  have he1_int : MeasureTheory.IntegrableOn e1Term (U ∩ H) := by
    let G : C87.ChartSpace n → ℂ := fun y =>
      (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r,
        tildeCoeff sys ϕ I K' y *
          conj (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            conj (sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) *
              sys.coeffIJ u I' J' (sys.Ψinv y))) * (sys.tildeKappa y : ℂ)
    have hu_coeff_cont : ∀ I' J',
        ContinuousOn (fun y => sys.coeffIJ u I' J' (sys.Ψinv y)) (U ∩ Hcl) := fun I' J' => by
      have hc := (ft_ckOnHalfSpaceW9_of_ckUpToBoundaryW9 S sys hO hO_sub
        (ft_ckUpToBoundaryW9_coeffIJ S sys hO hO_sub (hu 1) I' J')).2.1
      rwa [ft_closure_halfSpaceOpen] at hc
    have hG_cont : ContinuousOn G (U ∩ Hcl) := by
      refine (continuousOn_finsetSum Finset.univ fun I _ =>
        continuousOn_finsetSum Finset.univ fun K' _ => (hf_cont I K').mul ?_).mul hk_cont
      refine Complex.continuous_conj.comp_continuousOn
        (continuousOn_finsetSum Finset.univ fun I' _ =>
          continuousOn_finsetSum Finset.univ fun J' _ => ?_)
      exact (Complex.continuous_conj.comp_continuousOn (he1_coeff_cont I K' I' J')).mul
        (hu_coeff_cont I' J')
    have hFG : ∀ y ∈ U ∩ H, e1Term y = G y := by
      intro y hy
      have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy.1
      have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
      dsimp only [e1Term, G]
      rw [sys.fiberInner_eq_orthoInner _ _ hzUc]
      congr 1
      unfold C87.orthoInner
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K' _ => ?_
      have hϕc : FormFiber.coeff (sys.formCoeff ϕ (sys.Ψinv y)) I K' = tildeCoeff sys ϕ I K' y := by
        have hycl : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hy.2)
        simp [tildeCoeff, hyUc, hycl, AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
          AdmissibleSystem.formCoeff]
      have hec : FormFiber.coeff (sys.formCoeff (E1Star u) (sys.Ψinv y)) I K' =
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            conj (sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) *
              sys.coeffIJ u I' J' (sys.Ψinv y) :=
        ft_coeffIJ_ofCoeff sys _ I K' hzUc
      rw [hϕc, hec]
    let e1U := (U ∩ H).indicator e1Term
    have hFG_U : ∀ y ∈ U ∩ H, e1U y = G y := fun y hy => by
      dsimp only [e1U]
      rw [Set.indicator_of_mem hy]
      exact hFG y hy
    have hF_zero_U : ∀ y ∈ H, y ∉ K → e1U y = 0 := by
      intro y hyH hyK
      by_cases hyU : y ∈ U
      · dsimp only [e1U]
        have hyUH : y ∈ U ∩ H := ⟨hyU, hyH⟩
        rw [Set.indicator_of_mem hyUH]
        have hz := hmaps_UH y hyUH
        have hzK₀ : sys.Ψinv y ∉ K₀ := fun h => by
          rw [hKeq] at hyK
          exact hyK ⟨sys.Ψinv y, h, sys.right_inv (hU_sub hyU)⟩
        rcases hzero_z with hzu | hzϕ
        · have hu0 := hzu (sys.Ψinv y) (subset_closure hz.2) hzK₀
          have he10 : E1Star u (sys.Ψinv y) = 0 := ft_e1Star_zero_at S sys u hu0
          simp [e1Term, Setting.fiberInner, he10]
        · simp [e1Term, Setting.fiberInner, hzϕ (sys.Ψinv y) (subset_closure hz.2) hzK₀]
      · dsimp only [e1U]
        exact Set.indicator_of_notMem (fun h => hyU h.1) _
    have hint_U := (ft_integrableOn_halfSpace_of_compact hU_open hK hKO hG_cont hFG_U hF_zero_U).2
    exact hint_U.congr_fun (fun y hy => Set.indicator_of_mem hy _)
      (hU_open.inter (C87.isOpen_halfSpaceOpen _)).measurableSet
  -- Step 2 & 3: Pointwise expansion on `U ∩ H` and integration
  have hpt_lhs : ∀ y ∈ U ∩ H,
      S.fiberInner (sys.Ψinv y) (S.dbar ϕ (sys.Ψinv y)) (u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ) =
        koszulSign p * (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, lhsTerm I K' j y) +
          e1Term y := by
    intro y hy
    have hz := hmaps_UH y hy
    have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy.1
    have hpt := ft_dbar_frame_inner_ptwise S sys hbideg hOΩ_open hOΩ_sub ϕ hϕ.contDiffOn_inter u hz
    dsimp only at hpt
    rw [hpt, add_mul]
    congr 1
    have happly : ∀ I K' j,
        (sys.L j).applyBar (sys.coeffIJ ϕ I K') (sys.Ψinv y) =
          ∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (tildeCoeff sys ϕ I K') y := by
      intro I K' j
      have hf_diff : DifferentiableAt ℝ (tildeCoeff sys ϕ I K') y :=
        ((hf_ck I K').1.differentiableOn one_ne_zero y hy).differentiableAt
          ((hU_open.inter (C87.isOpen_halfSpaceOpen _)).mem_nhds hy)
      have hev : sys.coeffIJ ϕ I K' =ᶠ[𝓝 (sys.Ψinv y)] fun w => tildeCoeff sys ϕ I K' (sys.Ψ w) := by
        filter_upwards [hOΩ_open.mem_nhds hz] with w hw
        have hwim : sys.Ψ w ∈ U ∩ H := by
          rw [← himg]
          exact ⟨w, hw, rfl⟩
        have hwUc : sys.Ψ w ∈ sys.Ψ '' sys.Uc := hU_sub hwim.1
        have hwle : (sys.Ψ w).2 ≤ 0 := le_of_lt (show (sys.Ψ w).2 < 0 from hwim.2)
        simp only [tildeCoeff, hwUc, hwle, and_self, ↓reduceIte, sys.left_inv w (hOΩ_sub hw)]
      rw [VField.applyBar_eq_dzbarDir, dzbarDir, hev.fderiv_eq, ← dzbarDir, ← VField.applyBar_eq_dzbarDir]
      exact ft_bCoeff_pushforward_applyBar sys j hyUc hf_diff
    have hu_eq : ∀ I j K',
        C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y) = tildePrepend I j K' y := by
      intro I j K'
      have hycl : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hy.2)
      simp only [tildePrepend, hyUc, hycl, and_self, ↓reduceIte]
    have hsum_eq : (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n,
          (sys.L j).applyBar (sys.coeffIJ ϕ I K') (sys.Ψinv y) *
            conj (C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y))) *
          (sys.tildeKappa y : ℂ) =
        ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, lhsTerm I K' j y := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K' _ =>
        Finset.sum_congr rfl fun j _ => ?_
      dsimp only [lhsTerm]
      rw [happly I K' j, hu_eq I j K']
    rw [mul_assoc, hsum_eq]
  have hsum_lhs_int : MeasureTheory.IntegrableOn
      (fun y => koszulSign p * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, lhsTerm I K' j y)
      (U ∩ H) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine MeasureTheory.integrable_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hlhs_int I K' j).2
  have hlhs_split :
      (∫ y in U ∩ H,
        S.fiberInner (sys.Ψinv y) (S.dbar ϕ (sys.Ψinv y)) (u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)) =
      koszulSign p * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n,
          (∫ y in H, lhsTerm I K' j y) +
        ∫ y in U ∩ H, e1Term y := by
    rw [MeasureTheory.setIntegral_congr_fun (hU_open.inter (C87.isOpen_halfSpaceOpen _)).measurableSet
      fun y hy => hpt_lhs y hy]
    rw [MeasureTheory.integral_add hsum_lhs_int he1_int]
    congr 1
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hlhs_int I K' j).2]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hlhs_int I K' j).2]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hlhs_int I K' j).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (C87.isOpen_halfSpaceOpen _).measurableSet Set.inter_subset_right fun y hy => ?_
    have hyK : y ∉ K := fun h => hy.2 ⟨hKO h, hy.1⟩
    have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hy.1)
    rcases hzero_y with hzu | hzϕ
    · have h0 := hzu y hycl hyK I j K'
      change tildePrepend I j K' y = 0 at h0
      simp [lhsTerm, h0]
    · have hUH : IsOpen (H ∩ Kᶜ) := (C87.isOpen_halfSpaceOpen _).inter hK.isClosed.isOpen_compl
      have hev : tildeCoeff sys ϕ I K' =ᶠ[𝓝 y] 0 := by
        filter_upwards [hUH.mem_nhds ⟨hy.1, hyK⟩] with w hw
        exact hzϕ w (le_of_lt (show w.2 < 0 from hw.1)) hw.2 I K'
      simp [lhsTerm, C87.partialChart, hev.fderiv_eq]
  -- Step 4: Apply `greenScalar` to every `(I, K', j)` and analyze the boundary term
  have hgs : ∀ I K' j,
      (∫ y in H, lhsTerm I K' j y) =
        -(∫ y in H, rhsTerm I K' j y) +
          ∫ x' : C87.TangentialSpace (2 * n - 1),
            sys.bCoeff j (C87.chartNormalIdx S.hn) (x', 0) * tildeCoeff sys ϕ I K' (x', 0) *
              conj (tildePrepend I j K' (x', 0)) * (sys.tildeKappa (x', 0) : ℂ) := by
    intro I K' j
    have hsupp_fh :
        (∃ K's : Set (C87.ChartSpace n), IsCompact K's ∧ K's ⊆ U ∧
            ∀ y ∈ Hcl, y ∉ K's → tildeCoeff sys ϕ I K' y = 0) ∨
        (∃ K's : Set (C87.ChartSpace n), IsCompact K's ∧ K's ⊆ U ∧
            ∀ y ∈ Hcl, y ∉ K's → conj (tildePrepend I j K' y) = 0) := by
      rcases hzero_y with hzu | hzϕ
      · refine Or.inr ⟨K, hK, hKO, fun y hycl hyK => ?_⟩
        have h0 := hzu y hycl hyK I j K'
        change tildePrepend I j K' y = 0 at h0
        simp [h0]
      · exact Or.inl ⟨K, hK, hKO, fun y hycl hyK => hzϕ y hycl hyK I K'⟩
    exact greenScalar S sys (sys.bCoeff j) (sys.contDiffOn_bCoeff j) hO hO_sub
      (tildeCoeff sys ϕ I K') (fun y => conj (tildePrepend I j K' y))
      (hf_ck I K') (hh_ck I j K') hsupp_fh
  have hbdry_term : ∀ I K',
      (∑ j : Fin n,
        ∫ x' : C87.TangentialSpace (2 * n - 1),
          sys.bCoeff j (C87.chartNormalIdx S.hn) (x', 0) * tildeCoeff sys ϕ I K' (x', 0) *
            conj (tildePrepend I j K' (x', 0)) * (sys.tildeKappa (x', 0) : ℂ)) =
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
          tildeCoeff sys ϕ I K' (x', 0) * conj (tildePrependNormal u I K' (x', 0)) := by
    intro I K'
    rw [Fintype.sum_eq_single S.normalIdx]
    · congr 1
      funext x'
      by_cases hxU : (x', (0 : ℝ)) ∈ U
      · rw [sys.bCoeff_normal_eq_aFn (hU_sub hxU)]
        simp only [tildePrepend, tildePrependNormal, Complex.ofReal_mul]
        ring
      · have hxK : (x', (0 : ℝ)) ∉ K := fun h => hxU (hKO h)
        have hxcl : (x', (0 : ℝ)) ∈ Hcl := by simp [Hcl, C87.halfSpaceClosed]
        rcases hzero_y with hzu | hzϕ
        · have h0 := hzu (x', 0) hxcl hxK I S.normalIdx K'
          have h0' : tildePrependNormal u I K' (x', 0) = 0 := h0
          change tildePrepend I S.normalIdx K' (x', 0) = 0 at h0
          simp [h0, h0']
        · have h0 := hzϕ (x', 0) hxcl hxK I K'
          simp [h0]
    · intro j hj
      have hzero_fn : (fun x' : C87.TangentialSpace (2 * n - 1) =>
          sys.bCoeff j (C87.chartNormalIdx S.hn) (x', 0) * tildeCoeff sys ϕ I K' (x', 0) *
            conj (tildePrepend I j K' (x', 0)) * (sys.tildeKappa (x', 0) : ℂ)) = 0 := by
        funext x'
        by_cases hxU : (x', (0 : ℝ)) ∈ U
        · rw [sys.bCoeff_normal_tangential hj (hU_sub hxU)]
          simp
        · have hxK : (x', (0 : ℝ)) ∉ K := fun h => hxU (hKO h)
          have hxcl : (x', (0 : ℝ)) ∈ Hcl := by simp [Hcl, C87.halfSpaceClosed]
          rcases hzero_y with hzu | hzϕ
          · have h0 := hzu (x', 0) hxcl hxK I j K'
            change tildePrepend I j K' (x', 0) = 0 at h0
            simp [h0]
          · simp [hzϕ (x', 0) hxcl hxK I K']
      simp [hzero_fn]
  -- Step 5: Rewrite RHS volume integral `(ϕ, thetaFormula u)_g` on `U ∩ H`
  have hpt_rhs : ∀ y ∈ U ∩ H,
      S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (thetaFormula u (sys.Ψinv y)) *
          (sys.tildeKappa y : ℂ) =
        (-koszulSign p) * (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, rhsTerm I K' j y) +
          e1Term y := by
    intro y hy
    have hz := hmaps_UH y hy
    have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy.1
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    dsimp only [thetaFormula, Setting.fiberInner]
    rw [C87.fiberMetricInner_eq_orthoInner_frameCoeff (sys.orthonormal_L hzUc)]
    change C87.orthoInner (sys.formCoeff ϕ (sys.Ψinv y))
        (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (_ + _)) * (sys.tildeKappa y : ℂ) =
      (-koszulSign p) * (∑ I, ∑ K', ∑ j, rhsTerm I K' j y) +
        S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (E1Star u (sys.Ψinv y)) *
          (sys.tildeKappa y : ℂ)
    rw [sys.fiberInner_eq_orthoInner ϕ (E1Star u) hzUc, C87.frameCoeff_add]
    have hortho_add : ∀ A B C : FormFiber n p r,
        C87.orthoInner A (B + C) = C87.orthoInner A B + C87.orthoInner A C := by
      intro A B C
      simp [C87.orthoInner, mul_add, Finset.sum_add_distrib]
    rw [hortho_add, add_mul]
    congr 1
    have hcoeff_main : ∀ I K', FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        (sys.ofCoeff (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
              conj (divLBar j (sys.Ψ w)) *
                C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)) (sys.Ψinv y))) I K' =
        (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) +
            conj (divLBar j y) * tildePrepend I j K' y) := by
      intro I K'
      have h1 := ft_coeffIJ_ofCoeff sys (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
        (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)) I K' hzUc
      change sys.coeffIJ _ I K' (sys.Ψinv y) = _
      rw [h1]
      have hrhs : (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
              conj (divLBar j (sys.Ψ w)) *
                C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)).coeff I K' (sys.Ψinv y) =
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) +
              conj (divLBar j (sys.Ψ (sys.Ψinv y))) *
                C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y)) := rfl
      rw [hrhs, sys.right_inv hyUc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hycl : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hy.2)
      simp only [tildePrepend, hyUc, hycl, and_self, ↓reduceIte]
    have hLconj : ∀ (I : MultiIdx n p) (K' : MultiIdx n r) (j : Fin n),
        conj (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y)) =
          ∑ i : Fin (2 * n),
            sys.bCoeff j i y * C87.partialChart i (fun w => conj (tildePrepend I j K' w)) y := by
      intro I K' j
      have hu_diff : DifferentiableAt ℝ (tildePrepend I j K') y :=
        ((hu_ck I j K').1.differentiableOn one_ne_zero y hy).differentiableAt
          ((hU_open.inter (C87.isOpen_halfSpaceOpen _)).mem_nhds hy)
      have hev : C87.formFrameCoeffPrependBar sys.L u I j K' =ᶠ[𝓝 (sys.Ψinv y)]
          fun w => tildePrepend I j K' (sys.Ψ w) := by
        filter_upwards [hOΩ_open.mem_nhds hz] with w hw
        have hwim : sys.Ψ w ∈ U ∩ H := by
          rw [← himg]
          exact ⟨w, hw, rfl⟩
        have hwUc : sys.Ψ w ∈ sys.Ψ '' sys.Uc := hU_sub hwim.1
        have hwle : (sys.Ψ w).2 ≤ 0 := le_of_lt (show (sys.Ψ w).2 < 0 from hwim.2)
        simp only [tildePrepend, hwUc, hwle, and_self, ↓reduceIte, sys.left_inv w (hOΩ_sub hw)]
      have hLhol_eq : Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) =
          (sys.L j).apply (fun w => tildePrepend I j K' (sys.Ψ w)) (sys.Ψinv y) := by
        simp only [Lhol, VField.apply_def]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [dzLim_eq_of_mem_open S.isOpen_Ω _ _ hz.2, dz, dzDir, hev.fderiv_eq, ← dzDir]
        rfl
      rw [hLhol_eq, ft_bCoeff_pushforward_conj_apply sys j hyUc hu_diff, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_conj]
      congr 1
      have hfc : fderiv ℝ (fun w => conj (tildePrepend I j K' w)) y =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (tildePrepend I j K') y) :=
        (Complex.conjCLE.hasFDerivAt.comp y hu_diff.hasFDerivAt).fderiv
      dsimp only [C87.partialChart]
      rw [hfc]
      rfl
    unfold C87.orthoInner
    have hsign : conj ((-1 : ℂ) ^ (p + 1)) = -koszulSign p := by
      rw [← koszulSign, koszulSign_succ, map_neg, conj_koszulSign]
    simp_rw [hcoeff_main, map_mul, hsign, map_sum, map_add, map_mul, Complex.conj_conj, hLconj]
    have hϕ_eq : ∀ I K', FormFiber.coeff (sys.formCoeff ϕ (sys.Ψinv y)) I K' = tildeCoeff sys ϕ I K' y := by
      intro I K'
      have hycl : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hy.2)
      simp only [tildeCoeff, hyUc, hycl, and_self, ↓reduceIte, AdmissibleSystem.coeffIJ,
        C87.formFrameCoeffIJ, AdmissibleSystem.formCoeff]
      rfl
    simp_rw [hϕ_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [Finset.mul_sum (a := -koszulSign p)]
    rw [Finset.mul_sum (a := -koszulSign p), Finset.mul_sum (a := tildeCoeff sys ϕ I K' y),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [rhsTerm]
    ring
  have hsum_rhs_int : MeasureTheory.IntegrableOn
      (fun y => (-koszulSign p) * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, rhsTerm I K' j y)
      (U ∩ H) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine MeasureTheory.integrable_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hrhs_int I K' j).2
  have hrhs_split :
      (∫ y in U ∩ H,
        S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (thetaFormula u (sys.Ψinv y)) *
          (sys.tildeKappa y : ℂ)) =
      (-koszulSign p) * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n,
          (∫ y in H, rhsTerm I K' j y) +
        ∫ y in U ∩ H, e1Term y := by
    rw [MeasureTheory.setIntegral_congr_fun (hU_open.inter (C87.isOpen_halfSpaceOpen _)).measurableSet
      fun y hy => hpt_rhs y hy]
    rw [MeasureTheory.integral_add hsum_rhs_int he1_int]
    congr 1
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hrhs_int I K' j).2]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hrhs_int I K' j).2]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hrhs_int I K' j).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (C87.isOpen_halfSpaceOpen _).measurableSet Set.inter_subset_right fun y hy => ?_
    have hyK : y ∉ K := fun h => hy.2 ⟨hKO h, hy.1⟩
    have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hy.1)
    rcases hzero_y with hzu | hzϕ
    · have hUH : IsOpen (H ∩ Kᶜ) := (C87.isOpen_halfSpaceOpen _).inter hK.isClosed.isOpen_compl
      have hev : (fun w => conj (tildePrepend I j K' w)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hUH.mem_nhds ⟨hy.1, hyK⟩] with w hw
        have h0 := hzu w (le_of_lt (show w.2 < 0 from hw.1)) hw.2 I j K'
        change tildePrepend I j K' w = 0 at h0
        simp [h0]
      have hy0 : conj (tildePrepend I j K' y) = 0 := hev.self_of_nhds
      simp [rhsTerm, C87.partialChart, hev.fderiv_eq, hy0]
    · simp [rhsTerm, hzϕ y hycl hyK I K']
  rw [hlhs_split, hrhs_split]
  have hsum_step :
      (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∫ y in H, lhsTerm I K' j y) =
        -(∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∫ y in H, rhsTerm I K' j y) +
          ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r,
            ∫ x' : C87.TangentialSpace (2 * n - 1),
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                tildeCoeff sys ϕ I K' (x', 0) * conj (tildePrependNormal u I K' (x', 0)) := by
    simp_rw [hgs, Finset.sum_add_distrib, Finset.sum_neg_distrib, hbdry_term]
  rw [hsum_step]
  ring

private lemma ft_green (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (q - 1)) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (u : PQForm n p q) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j z k * dzLim S.Ω k f z
    let thetaFormula (u : PQForm n p q) : PQForm n p (q - 1) :=
      fun z =>
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
          E1Star u z
    let tildePrependNormal (u : PQForm n p q) (I : MultiIdx n p) (K : MultiIdx n (q - 1))
        (y : C87.ChartSpace n) : ℂ :=
      open Classical in
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv y)
      else 0
    ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ (u : PQForm n p q) (ϕ : PQForm n p (q - 1)),
        SmoothUpToBoundaryW9 S.Ω O u →
        SmoothUpToBoundaryW9 S.Ω O ϕ →
        (VanishesOutsideCompactInClosure S.Ω O u ∨
          VanishesOutsideCompactInClosure S.Ω O ϕ) →
        S.l2Inner (S.dbarPred ϕ) u =
          S.l2Inner ϕ (thetaFormula u) +
            koszulSign p *
              ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                ∫ x' : C87.TangentialSpace (2 * n - 1),
                  ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                    tildeCoeff sys ϕ I K (x', 0) *
                    conj (tildePrependNormal u I K (x', 0)) := by
  cases q with
  | zero =>
    intro basisPred E1Star divLBar Lhol thetaFormula tildePrependNormal O hO hO_sub u ϕ _ _ _
    exact ft_green_zero S sys u ϕ
  | succ r =>
    intro basisPred E1Star divLBar Lhol thetaFormula tildePrependNormal O hO hO_sub u ϕ hu hϕ hsupp
    exact ft_green_succ S sys hbideg hO hO_sub u ϕ hu hϕ hsupp

private lemma ft_exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨L₂, hL₂c, hKL₂, hL₂U⟩ := exists_compact_between hK hU hKU
  obtain ⟨L₁, hL₁c, hKL₁, hL₁L₂⟩ := exists_compact_between hK isOpen_interior hKL₂
  obtain ⟨χ, hχ_sm, _, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := L₂)) hL₁c.isClosed hL₁L₂
  have hts : tsupport χ ⊆ L₂ :=
    closure_minimal (hχ_supp.symm ▸ interior_subset) hL₂c.isClosed
  refine ⟨χ, hχ_sm, hL₂c.of_isClosed_subset (isClosed_tsupport χ) hts, hts.trans hL₂U,
    interior L₁, isOpen_interior, hKL₁, fun x hx => (hχ_one x).mp (interior_subset hx)⟩

private lemma ft_cutoff_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (F : E → ℂ) (V : Set E),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V, F x = f x := by
  classical
  obtain ⟨χ, hχ_sm, hχ_cs, hχ_ts, V₀, hV₀, hKV₀, hχ_one⟩ := ft_exists_cutoff hK hU hKU
  let F : E → ℂ := fun x => if x ∈ U then (χ x : ℂ) * f x else 0
  have hF_U : Set.EqOn F (fun x => (χ x : ℂ) * f x) U := fun x hx => by
    simp only [F, hx, ↓reduceIte]
  have hF_ext : ∀ x ∉ tsupport χ, F x = 0 := by
    intro x hx
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxU : x ∈ U <;> simp [F, hxU, hχ0]
  have hF_ts : tsupport F ⊆ tsupport χ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
    by_contra hxn
    exact hx (hF_ext x hxn)
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have h1 : ContDiffAt ℝ ∞ (fun y => (χ y : ℂ) * f y) x :=
        ((Complex.ofRealCLM.contDiff.comp hχ_sm).contDiffAt).mul
          (hf.contDiffAt (hU.mem_nhds hxU))
      exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) hF_U)
    · have hxn : x ∉ tsupport χ := fun hm => hxU (hχ_ts hm)
      have ho : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (ho.mem_nhds hxn) fun y hy => hF_ext y hy)
  refine ⟨F, V₀ ∩ U, hF_cd, hχ_cs.of_isClosed_subset (isClosed_tsupport F) hF_ts,
    hF_ts.trans hχ_ts, hV₀.inter hU, Set.subset_inter hKV₀ hKU, Set.inter_subset_right,
    fun x hx => ?_⟩
  simp only [F, hx.2, ↓reduceIte, hχ_one x hx.1, Complex.ofReal_one, one_mul]

private lemma ft_integral_fderiv_mul_eq_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {a b : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hcs : HasCompactSupport a ∨ HasCompactSupport b) (v : E) :
    (∫ x, fderiv ℝ a x v * b x ∂μ) = -(∫ x, a x * fderiv ℝ b x v ∂μ) := by
  have hts : ∀ (f : E → ℂ) (hf : HasCompactSupport f),
      HasCompactSupport (fun x => fderiv ℝ f x v) := fun f hf => by
    refine HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx => ?_
    by_contra hxn
    apply hx
    have hf0 : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hxn (tsupport_fderiv_subset ℝ hm))
    simp [hf0]
  have hcs_ab : HasCompactSupport (fun x => a x * b x) := by
    rcases hcs with h | h
    · exact h.mul_right
    · exact h.mul_left
  have hcs_a'b : HasCompactSupport (fun x => fderiv ℝ a x v * b x) := by
    rcases hcs with h | h
    · exact (hts a h).mul_right
    · exact h.mul_left
  have hcs_ab' : HasCompactSupport (fun x => a x * fderiv ℝ b x v) := by
    rcases hcs with h | h
    · exact h.mul_right
    · exact (hts b h).mul_left
  have hint_ab : MeasureTheory.Integrable (fun x => (ContinuousLinearMap.mul ℝ ℂ) (a x) (b x)) μ :=
    (ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hcs_ab
  have hint_a'b : MeasureTheory.Integrable
      (fun x => (ContinuousLinearMap.mul ℝ ℂ) (fderiv ℝ a x v) (b x)) μ :=
    (((ha.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hb.continuous).integrable_of_hasCompactSupport hcs_a'b
  have hint_ab' : MeasureTheory.Integrable
      (fun x => (ContinuousLinearMap.mul ℝ ℂ) (a x) (fderiv ℝ b x v)) μ :=
    (ha.continuous.mul
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hcs_ab'
  have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := v) hint_a'b hint_ab' hint_ab
    (fun x _ => (ha.differentiable (by simp) x).hasFDerivAt)
    (fun x _ => (hb.differentiable (by simp) x).hasFDerivAt)
  have key' : (∫ x, a x * fderiv ℝ b x v ∂μ) = -(∫ x, fderiv ℝ a x v * b x ∂μ) := key
  rw [key', neg_neg]

private lemma ft_open_ibp_piece {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f m : E → ℂ} (hf : ContDiff ℝ ∞ f) (hf_ts : tsupport f ⊆ K)
    (hm : ContDiffOn ℝ ∞ m U) (v : E) :
    MeasureTheory.IntegrableOn (fun x => fderiv ℝ f x v * m x) U μ ∧
      MeasureTheory.IntegrableOn (fun x => f x * fderiv ℝ m x v) U μ ∧
      (∫ x in U, fderiv ℝ f x v * m x ∂μ) = -(∫ x in U, f x * fderiv ℝ m x v ∂μ) := by
  obtain ⟨M, V, hM_cd, hM_cs, _, hV_open, hKV, _, hM_eq⟩ := ft_cutoff_extend hK hU hKU hm
  have hf_cs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hf_ts
  have hts_f : HasCompactSupport (fun x => fderiv ℝ f x v) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
    by_contra hxn
    apply hx
    have hf0 : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hxn (tsupport_fderiv_subset ℝ hm))
    simp [hf0]
  have hf0_notV : ∀ x ∉ V, f x = 0 ∧ fderiv ℝ f x = 0 := by
    intro x hxV
    have hxK : x ∉ K := fun hm => hxV (hKV hm)
    have hxts : x ∉ tsupport f := fun hm => hxK (hf_ts hm)
    refine ⟨image_eq_zero_of_notMem_tsupport hxts, ?_⟩
    exact image_eq_zero_of_notMem_tsupport (fun hm => hxts (tsupport_fderiv_subset ℝ hm))
  have hf0_notU : ∀ x ∉ U, f x = 0 ∧ fderiv ℝ f x = 0 := by
    intro x hxU
    have hxK : x ∉ K := fun hm => hxU (hKU hm)
    have hxts : x ∉ tsupport f := fun hm => hxK (hf_ts hm)
    refine ⟨image_eq_zero_of_notMem_tsupport hxts, ?_⟩
    exact image_eq_zero_of_notMem_tsupport (fun hm => hxts (tsupport_fderiv_subset ℝ hm))
  have hint_gl_l : MeasureTheory.Integrable (fun x => fderiv ℝ f x v * M x) μ :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hM_cd.continuous).integrable_of_hasCompactSupport (hM_cs.mul_left)
  have hint_gl_r : MeasureTheory.Integrable (fun x => f x * fderiv ℝ M x v) μ :=
    (hf.continuous.mul
      ((hM_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hf_cs.mul_right)
  have hcongr_l : ∀ x ∈ U, fderiv ℝ f x v * m x = fderiv ℝ f x v * M x := by
    intro x _
    by_cases hxV : x ∈ V
    · rw [hM_eq x hxV]
    · simp [(hf0_notV x hxV).2]
  have hcongr_r : ∀ x ∈ U, f x * fderiv ℝ m x v = f x * fderiv ℝ M x v := by
    intro x _
    by_cases hxV : x ∈ V
    · have hev : M =ᶠ[𝓝 x] m := Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxV) hM_eq
      rw [hev.fderiv_eq]
    · simp [(hf0_notV x hxV).1]
  have hint_l : MeasureTheory.IntegrableOn (fun x => fderiv ℝ f x v * m x) U μ :=
    hint_gl_l.integrableOn.congr_fun (fun x hx => (hcongr_l x hx).symm) hU.measurableSet
  have hint_r : MeasureTheory.IntegrableOn (fun x => f x * fderiv ℝ m x v) U μ :=
    hint_gl_r.integrableOn.congr_fun (fun x hx => (hcongr_r x hx).symm) hU.measurableSet
  refine ⟨hint_l, hint_r, ?_⟩
  have heq_l : (∫ x in U, fderiv ℝ f x v * m x ∂μ) = ∫ x, fderiv ℝ f x v * M x ∂μ := by
    rw [MeasureTheory.setIntegral_congr_fun hU.measurableSet hcongr_l,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hxU
    simp [(hf0_notU x hxU).2]
  have heq_r : (∫ x in U, f x * fderiv ℝ m x v ∂μ) = ∫ x, f x * fderiv ℝ M x v ∂μ := by
    rw [MeasureTheory.setIntegral_congr_fun hU.measurableSet hcongr_r,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hxU
    simp [(hf0_notU x hxU).1]
  rw [heq_l, heq_r]
  exact ft_integral_fderiv_mul_eq_neg hf hM_cd (Or.inr hM_cs) v

private lemma ft_chartSpace_isAddHaar (n : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
  inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)

private lemma ft_continuousOn_formFiber_of_coeff {r s : ℕ} {V : Set (Cn n)}
    {v : Cn n → FormFiber n r s}
    (h : ∀ I K, ContinuousOn (fun z => FormFiber.coeff (v z) I K) V) :
    ContinuousOn v V := by
  have hv : v = fun z => WithLp.toLp 2 (fun IJ : FormIdx n r s => FormFiber.coeff (v z) IJ.1 IJ.2) := by
    funext z; rfl
  rw [hv]
  exact (PiLp.continuous_toLp 2 (fun _ : FormIdx n r s => ℂ)).comp_continuousOn
    (continuousOn_pi.mpr fun IJ => h IJ.1 IJ.2)

private lemma ft_c87_exteriorMap_sum {α : Type*} (A B : Matrix (Fin n) (Fin n) ℂ) (s : Finset α)
    (g : α → FormFiber n p q) :
    C87.exteriorMap A B (∑ x ∈ s, g x) = ∑ x ∈ s, C87.exteriorMap A B (g x) := by
  apply FormFiber.ext
  intro I J
  simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, ft_coeff_sum]
  simp_rw [Finset.sum_mul]
  trans ∑ I' : MultiIdx n p, ∑ x ∈ s, ∑ J' : MultiIdx n q,
      FormFiber.coeff (g x) I' J' *
        (A.submatrix I'.toTuple I.toTuple).det *
        (B.submatrix J'.toTuple J.toTuple).det
  · refine Finset.sum_congr rfl fun I' _ => Finset.sum_comm
  · exact Finset.sum_comm

private lemma ft_c87_exteriorMap_smul (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f : FormFiber n p q) :
    C87.exteriorMap A B (c • f) = c • C87.exteriorMap A B f := by
  apply FormFiber.ext
  intro I J
  simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

private lemma ft_ofCoeff_eq_sum_basis {r s : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (c : PQForm n r s) (w : Cn n) :
    sys.ofCoeff c w = ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
      PQForm.coeff c I' K' w •
        sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
          if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) w := by
  have hcw : c w = ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
      PQForm.coeff c I' K' w • (EuclideanSpace.single (I', K') 1 : FormFiber n r s) :=
    Catlin.Standard.Algebra.formFiber_eq_sum_single (c w)
  dsimp only [AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff, C87.ofFrameCoeff]
  conv_lhs => rw [hcw]
  rw [ft_c87_exteriorMap_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [ft_c87_exteriorMap_sum]
  refine Finset.sum_congr rfl fun K' _ => ?_
  rw [ft_c87_exteriorMap_smul]
  congr 2
  apply FormFiber.ext
  intro I₁ K₁
  by_cases h1 : I₁ = I' <;> by_cases h2 : K₁ = K' <;>
    simp [FormFiber.coeff, PQForm.ofCoeff, h1, h2]

private lemma ft_continuousOn_ofCoeff {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {V : Set (Cn n)} (hV_sub : V ⊆ sys.Uc) {c : PQForm n r s} (hc : ContinuousOn c V) :
    ContinuousOn (sys.ofCoeff c) V := by
  have hbase : ∀ (I' : MultiIdx n r) (K' : MultiIdx n s),
      ContinuousOn (fun z => sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
        if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) z) V := fun I' K' =>
    ((ft_contDiffOn_basisForm S sys I' K').continuousOn).mono hV_sub
  have heq : sys.ofCoeff c =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff c I' K' z •
          sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
            if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) z :=
    funext fun z => ft_ofCoeff_eq_sum_basis sys c z
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun K' _ => ?_
  have hcI'K' : ContinuousOn (PQForm.coeff c I' K') V :=
    (EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.comp_continuousOn hc
  exact hcI'K'.smul (hbase I' K')

private lemma ft_contDiffOn_metricSharp {r s : ℕ} (S : Setting n)
    {U : Set (Cn n)} (hU_sub : U ⊆ S.Nhd) {u : PQForm n r s} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun z => metricSharp (S.G z) (u z)) U := by
  have hinvG : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ a b) U := fun a b =>
    (S.contDiffOn_inv_G a b).mono hU_sub
  rw [PQForm.contDiffOn_iff_coeff]
  intro I K
  have hcoeff : PQForm.coeff (fun z => metricSharp (S.G z) (u z)) I K =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff u I' K' z *
          ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [PQForm.coeff_apply, metricSharp, C87.exteriorMap, FormFiber.ofLp_ofCoeff, FormFiber.coeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K' _ => ?_
  have huI'K' : ContDiffOn ℝ ∞ (PQForm.coeff u I' K') U := (PQForm.contDiffOn_iff_coeff u U).mp hu I' K'
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) U := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
  have hdet2 : ContDiffOn ℝ ∞ (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) U := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, (S.G z)⁻¹ (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
  exact huI'K'.mul (hdet1.mul hdet2)

private lemma ft_continuousOn_metricSharp {r s : ℕ} (S : Setting n)
    {V : Set (Cn n)} (hV_sub : V ⊆ S.Nhd) {c : PQForm n r s} (hc : ContinuousOn c V) :
    ContinuousOn (fun z => metricSharp (S.G z) (c z)) V := by
  have hinvG : ∀ a b : Fin n, ContinuousOn (fun z => (S.G z)⁻¹ a b) V := fun a b =>
    ((S.contDiffOn_inv_G a b).continuousOn).mono hV_sub
  refine ft_continuousOn_formFiber_of_coeff fun I K => ?_
  have hcoeff : (fun z => FormFiber.coeff (metricSharp (S.G z) (c z)) I K) =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff c I' K' z *
          ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [metricSharp, C87.exteriorMap, FormFiber.coeff, PQForm.coeff_apply, FormFiber.ofLp_ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun K' _ => ?_
  have hcI'K' : ContinuousOn (PQForm.coeff c I' K') V :=
    (EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.comp_continuousOn hc
  have hdet1 : ContinuousOn (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) V := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hinvG _ _)
  have hdet2 : ContinuousOn (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) V := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, (S.G z)⁻¹ (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hinvG _ _)
  exact hcI'K'.mul (hdet1.mul hdet2)

private lemma ft_continuousOn_metricFlat {r s : ℕ} (S : Setting n)
    {V : Set (Cn n)} (hV_sub : V ⊆ S.Nhd) {c : PQForm n r s} (hc : ContinuousOn c V) :
    ContinuousOn (fun z => metricFlat (S.G z) (c z)) V := by
  have hG : ∀ a b : Fin n, ContinuousOn (fun z => S.G z a b) V := fun a b =>
    ((S.smooth_G a b).continuousOn).mono hV_sub
  refine ft_continuousOn_formFiber_of_coeff fun I K => ?_
  have hcoeff : (fun z => FormFiber.coeff (metricFlat (S.G z) (c z)) I K) =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff c I' K' z *
          (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [metricFlat, C87.exteriorMap, FormFiber.coeff, PQForm.coeff_apply, FormFiber.ofLp_ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun K' _ => ?_
  have hcI'K' : ContinuousOn (PQForm.coeff c I' K') V :=
    (EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.comp_continuousOn hc
  have hdet1 : ContinuousOn (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) V := by
    have heq : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hG _ _)
  have hdet2 : ContinuousOn (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) V := by
    have heq : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hG _ _)
  exact hcI'K'.mul (hdet1.mul hdet2)

private lemma ft_contDiffOn_tildeH {r : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO_sub : O ⊆ S.Nhd) {u : PQForm n p (r + 1)} (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)) O := by
  have hk : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) O :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa).mono hO_sub
  exact hk.smul (ft_contDiffOn_metricSharp S hO_sub hu)

private lemma ft_contDiffOn_prependBar {r : ℕ}
    {U : Set (Cn n)} {v : PQForm n p (r + 1)} (hv : ContDiffOn ℝ ∞ v U)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    ContDiffOn ℝ ∞ (PQForm.prependBar v I k K) U := by
  by_cases hk : k ∈ K.1
  · have heq : PQForm.prependBar v I k K = (0 : Cn n → ℂ) := by
      funext z
      simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    rw [heq]
    exact contDiffOn_const
  · have heq : PQForm.prependBar v I k K =
        fun z => wedgeSign K.1 k * PQForm.coeff v I (MultiIdx.insert k K hk) z := by
      funext z
      simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk]
    rw [heq]
    exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff v U).mp hv I (MultiIdx.insert k K hk))

private lemma ft_continuousOn_vartheta_open {r : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ S.Nhd)
    {u : PQForm n p (r + 1)} (hu : ContDiffOn ℝ ∞ u O) :
    ContinuousOn (S.vartheta u) O := by
  let tildeH : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
  have htH : ContDiffOn ℝ ∞ tildeH O := ft_contDiffOn_tildeH S hO_sub hu
  have hkinv : ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ)) O := by
    have hr : ContinuousOn (fun z => (S.kappa z)⁻¹) O :=
      (S.contDiffOn_kappa.continuousOn.mono hO_sub).inv₀ fun z hz => (S.kappa_pos (hO_sub hz)).ne'
    simpa [Function.comp_def] using Complex.ofRealCLM.continuous.comp_continuousOn hr
  let innerForm : PQForm n p r := fun z =>
    FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z
  have hinner : ContinuousOn innerForm O := by
    refine ft_continuousOn_formFiber_of_coeff fun I K => ?_
    have heq : (fun z => FormFiber.coeff (innerForm z) I K) =
        fun z => -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z :=
      funext fun z => FormFiber.coeff_ofCoeff _ I K
    rw [heq]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ => ?_)
    have hpk := ft_contDiffOn_prependBar htH I k K
    have hdz : ContDiffOn ℝ ∞ (dz k (PQForm.prependBar tildeH I k K)) O := by
      have hfd := hpk.fderiv_of_isOpen hO (m := ∞) (by simp)
      exact contDiffOn_const.mul
        ((hfd.clm_apply contDiffOn_const).sub (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
    refine hdz.continuousOn.congr fun z hz => ?_
    exact dzLim_eq_of_contDiffOn S.isOpen_Ω hO (hpk.of_le (by simp)) k hz
  exact hkinv.smul (ft_continuousOn_metricFlat S hO_sub hinner)

private lemma ft_continuousOn_thetaFormula_open {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p (r + 1)} (hu : ContDiffOn ℝ ∞ u O) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    ContinuousOn (fun z =>
      (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
        (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
              conj (divLBar j (sys.Ψ w)) *
                C87.formFrameCoeffPrependBar sys.L u I j K w)) z : FormFiber n p r) +
        E1Star u z) O := by
  intro basisPred E1Star divLBar Lhol
  have hfc : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L u) O :=
    C87.contDiffOn_formFrameCoeff (fun a => (sys.smooth_L a).mono hO_sub) hu
  have hpre : ∀ I j K, ContDiffOn ℝ ∞ (C87.formFrameCoeffPrependBar sys.L u I j K) O :=
    fun I j K => ft_contDiffOn_prependBar hfc I j K
  have hc1 : ContinuousOn (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
      (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
          conj (divLBar j (sys.Ψ w)) *
            C87.formFrameCoeffPrependBar sys.L u I j K w)) O := by
    refine ft_continuousOn_formFiber_of_coeff fun I K => ?_
    change ContinuousOn (fun w => (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
          conj (divLBar j (sys.Ψ w)) *
            C87.formFrameCoeffPrependBar sys.L u I j K w)) O
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ => ContinuousOn.add ?_ ?_)
    · refine continuousOn_finsetSum Finset.univ fun k _ => ?_
      have hLj : ContinuousOn (fun w => sys.L j w k) O :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) k).comp_continuousOn
          (sys.smooth_L j).continuousOn).mono hO_sub
      have hdz : ContinuousOn (fun w => dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) w) O := by
        have hdz0 : ContDiffOn ℝ ∞ (dz k (C87.formFrameCoeffPrependBar sys.L u I j K)) O := by
          have hfd := (hpre I j K).fderiv_of_isOpen hO (m := ∞) (by simp)
          exact contDiffOn_const.mul
            ((hfd.clm_apply contDiffOn_const).sub
              (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
        refine hdz0.continuousOn.congr fun w hw => ?_
        exact dzLim_eq_of_contDiffOn S.isOpen_Ω hO ((hpre I j K).of_le (by simp)) k hw
      exact hLj.mul hdz
    · have hdiv : ContinuousOn (fun w => conj (divLBar j (sys.Ψ w))) O :=
        Complex.continuous_conj.comp_continuousOn
          ((ft_continuousOn_divLBar S sys j).comp (sys.smooth_Ψ.continuousOn.mono hO_sub)
            (fun w hw => sys.mapsTo_Ψ (hO_sub hw)))
      exact hdiv.mul (hpre I j K).continuousOn
  have hc2 : ContinuousOn (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
        conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ u I' J' w) O := by
    refine ft_continuousOn_formFiber_of_coeff fun I K => ?_
    change ContinuousOn (fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
        conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ u I' J' w) O
    refine continuousOn_finsetSum Finset.univ fun I' _ =>
      continuousOn_finsetSum Finset.univ fun J' _ => ?_
    have hb := ((ft_contDiffOn_dbar_basisForm S sys I K I' J').continuousOn).mono hO_sub
    have hu_c : ContinuousOn (sys.coeffIJ u I' J') O :=
      ((PQForm.contDiffOn_iff_coeff _ O).mp hfc I' J').continuousOn
    exact (Complex.continuous_conj.comp_continuousOn hb).mul hu_c
  exact (ft_continuousOn_ofCoeff S sys hO_sub hc1).add (ft_continuousOn_ofCoeff S sys hO_sub hc2)

private lemma ft_open_ibp_vartheta {r : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ S.Nhd)
    (u : PQForm n p (r + 1)) (hu : ContDiffOn ℝ ∞ u O)
    (I₀ : MultiIdx n p) (K₀ : MultiIdx n r)
    {g : Cn n → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) (hg_ts : tsupport g ⊆ O) :
    let ϕ : PQForm n p r := fun z => (g z : ℂ) • (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r)
    (∫ z in O, S.fiberInner z (S.dbar ϕ z) (u z) ∂S.dVg) =
      ∫ z in O, S.fiberInner z (ϕ z) (S.vartheta u z) ∂S.dVg := by
  intro ϕ
  let e₀ : FormFiber n p r := EuclideanSpace.single (I₀, K₀) 1
  have hk_cont : ContinuousOn S.kappa O := S.contDiffOn_kappa.continuousOn.mono hO_sub
  have hk_pos : ∀ z ∈ O, 0 < S.kappa z := fun z hz => S.kappa_pos (hO_sub hz)
  have hk_ne : ∀ z ∈ O, S.kappa z ≠ 0 := fun z hz => (hk_pos z hz).ne'
  have hk_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict O) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hk_cont).aemeasurable hO.measurableSet
  have hk_top : ∀ᵐ z ∂((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict O),
      ENNReal.ofReal (S.kappa z) < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let tildeH : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
  have htH_cd : ContDiffOn ℝ ∞ tildeH O := ft_contDiffOn_tildeH S hO_sub hu
  have hϕ_cd : ContDiff ℝ ∞ ϕ := (Complex.ofRealCLM.contDiff.comp hg_cd).smul contDiff_const
  rw [Setting.dVg, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hk_meas hk_top _
      hO.measurableSet,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hk_meas hk_top _
      hO.measurableSet]
  have hcongr_l : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberInner z (S.dbar ϕ z) (u z)) =
      ∫ z in O, koszulSign p * ∑ k : Fin n,
        dzbar k (Catlin.cplx g) z * conj (PQForm.prependBar tildeH I₀ k K₀ z) := by
    refine MeasureTheory.setIntegral_congr_fun hO.measurableSet fun z hz => ?_
    rw [ENNReal.toReal_ofReal (hk_pos z hz).le, Complex.real_smul, mul_comm]
    rw [Setting.fiberInner, fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (hO_sub hz))]
    have hsm_sharp : tildeH z = (S.kappa z : ℂ) • metricSharp (S.G z) (u z) := rfl
    have hortho_mul : C87.orthoInner (S.dbar ϕ z) (metricSharp (S.G z) (u z)) * (S.kappa z : ℂ) =
        C87.orthoInner (S.dbar ϕ z) (tildeH z) := by
      simp only [C87.orthoInner, hsm_sharp, FormFiber.coeff_smul, map_mul,
        Complex.conj_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
    rw [hortho_mul]
    have hdbar_c : ∀ I' J', FormFiber.coeff (S.dbar ϕ z) I' J' =
        koszulSign p * ∑ k ∈ J'.1.attach,
          wedgeSign J'.1 k.1 * dzbar k.1 (PQForm.coeff ϕ I' (MultiIdx.erase J' k.1 k.2)) z := by
      intro I' J'
      change koszulSign p * ∑ k ∈ J'.1.attach,
          wedgeSign J'.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff ϕ I' (MultiIdx.erase J' k.1 k.2)) z = _
      refine congrArg (koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
      rw [dzbarLim_eq_of_contDiffOn S.isOpen_Ω isOpen_univ
        (((PQForm.contDiffOn_iff_coeff ϕ Set.univ).mp hϕ_cd.contDiffOn _ _).of_le (by simp))
        k.1 (Set.mem_univ z)]
    unfold C87.orthoInner
    simp_rw [hdbar_c]
    have hre : ∀ I' : MultiIdx n p,
        (∑ J' : MultiIdx n (r + 1),
          (koszulSign p * ∑ k ∈ J'.1.attach,
            wedgeSign J'.1 k.1 * dzbar k.1 (PQForm.coeff ϕ I' (MultiIdx.erase J' k.1 k.2)) z) *
            conj (FormFiber.coeff (tildeH z) I' J')) =
          koszulSign p * ∑ K' : MultiIdx n r, ∑ k : Fin n,
            dzbar k (PQForm.coeff ϕ I' K') z * conj (PQForm.prependBar tildeH I' k K' z) := by
      intro I'
      have h1 : (∑ J' : MultiIdx n (r + 1),
          (koszulSign p * ∑ k ∈ J'.1.attach,
            wedgeSign J'.1 k.1 * dzbar k.1 (PQForm.coeff ϕ I' (MultiIdx.erase J' k.1 k.2)) z) *
            conj (FormFiber.coeff (tildeH z) I' J')) =
          koszulSign p * ∑ J' : MultiIdx n (r + 1),
            (∑ k ∈ J'.1.attach,
              wedgeSign J'.1 k.1 * dzbar k.1 (PQForm.coeff ϕ I' (MultiIdx.erase J' k.1 k.2)) z) *
              conj (FormFiber.coeff (tildeH z) I' J') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J' _ => mul_assoc (koszulSign p) _ _
      rw [h1]
      congr 1
      exact ft_sum_dbar_reidx (fun k K' => dzbar k (PQForm.coeff ϕ I' K') z)
        (fun J' => FormFiber.coeff (tildeH z) I' J')
    simp_rw [hre, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_eq_single I₀ (fun I' hI' => Finset.sum_eq_zero fun K' _ =>
      Finset.sum_eq_zero fun k _ => by
        have hc0 : PQForm.coeff ϕ I' K' = 0 := by
          funext w; simp [ϕ, PQForm.coeff_apply, hI']
        simp [hc0, dzbar, dzbarDir])]
    rw [Fintype.sum_eq_single K₀ (fun K' hK' => Finset.sum_eq_zero fun k _ => by
      have hc0 : PQForm.coeff ϕ I₀ K' = 0 := by
        funext w; simp [ϕ, PQForm.coeff_apply, hK']
      simp [hc0, dzbar, dzbarDir])]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc_eq : PQForm.coeff ϕ I₀ K₀ = Catlin.cplx g := by
      funext w; simp [ϕ, PQForm.coeff_apply, Catlin.cplx]
    rw [hc_eq]
  have hcongr_r : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberInner z (ϕ z) (S.vartheta u z)) =
      ∫ z in O, (-koszulSign p) * ∑ k : Fin n,
        Catlin.cplx g z * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z) := by
    refine MeasureTheory.setIntegral_congr_fun hO.measurableSet fun z hz => ?_
    rw [ENNReal.toReal_ofReal (hk_pos z hz).le, Complex.real_smul, mul_comm]
    rw [Setting.fiberInner, fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (hO_sub hz))]
    have hv_sharp : metricSharp (S.G z) (S.vartheta u z) =
        ((S.kappa z)⁻¹ : ℂ) •
          (FormFiber.ofCoeff fun I K =>
            -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) := by
      unfold Setting.vartheta metricSharp
      rw [ft_c87_exteriorMap_smul]
      exact congrArg (((S.kappa z)⁻¹ : ℂ) • ·) (metricSharp_metricFlat (S.isUnit_det_G (hO_sub hz)) _)
    unfold C87.orthoInner
    rw [hv_sharp, Fintype.sum_eq_single I₀ (fun I' hI' => Finset.sum_eq_zero fun K' _ => by
      simp [ϕ, hI'])]
    rw [Fintype.sum_eq_single K₀ (fun K' hK' => by
      simp [ϕ, hK'])]
    have he0_coeff : FormFiber.coeff (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r) I₀ K₀ = 1 := by
      simp [FormFiber.coeff]
    simp only [ϕ, FormFiber.coeff_smul, he0_coeff, mul_one, FormFiber.coeff_ofCoeff,
      map_mul, Complex.conj_ofReal, Complex.conj_inv]
    have hκ : (S.kappa z : ℂ)⁻¹ * (S.kappa z : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hk_ne z hz))
    simp_rw [map_neg, conj_koszulSign, map_sum]
    have hdz_eq : ∀ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I₀ k K₀) z =
        dz k (PQForm.prependBar tildeH I₀ k K₀) z := fun k =>
      dzLim_eq_of_contDiffOn S.isOpen_Ω hO ((ft_contDiffOn_prependBar htH_cd I₀ k K₀).of_le (by simp)) k hz
    simp_rw [hdz_eq, Catlin.cplx_apply]
    calc (g z : ℂ) * ((S.kappa z : ℂ)⁻¹ *
            (-koszulSign p * ∑ k : Fin n, conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z))) *
            (S.kappa z : ℂ)
        = (g z : ℂ) * (-koszulSign p * ∑ k : Fin n, conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z)) *
            ((S.kappa z : ℂ)⁻¹ * (S.kappa z : ℂ)) := by ring
      _ = -koszulSign p * ∑ k : Fin n, (g z : ℂ) * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z) := by
          rw [hκ, mul_one]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hpiece : ∀ k : Fin n,
      MeasureTheory.IntegrableOn
          (fun z => dzbar k (Catlin.cplx g) z * conj (PQForm.prependBar tildeH I₀ k K₀ z)) O ∧
        MeasureTheory.IntegrableOn
          (fun z => Catlin.cplx g z * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z)) O ∧
        (∫ z in O, dzbar k (Catlin.cplx g) z * conj (PQForm.prependBar tildeH I₀ k K₀ z)) =
          -(∫ z in O, Catlin.cplx g z * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z)) := by
    intro k
    have hcplx_ts : tsupport (Catlin.cplx g) ⊆ tsupport g :=
      tsupport_comp_subset Complex.ofReal_zero g
    have hp1 := ft_open_ibp_piece (μ := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
      hg_cs.isCompact hO hg_ts (Complex.ofRealCLM.contDiff.comp hg_cd)
      (hcplx_ts.trans (subset_refl _))
      (Complex.conjCLE.contDiff.comp_contDiffOn (ft_contDiffOn_prependBar htH_cd I₀ k K₀)) (Cn.e k)
    have hp2 := ft_open_ibp_piece (μ := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
      hg_cs.isCompact hO hg_ts (Complex.ofRealCLM.contDiff.comp hg_cd)
      (hcplx_ts.trans (subset_refl _))
      (Complex.conjCLE.contDiff.comp_contDiffOn (ft_contDiffOn_prependBar htH_cd I₀ k K₀))
      (Complex.I • Cn.e k)
    have hcf1 : (Complex.ofRealCLM ∘ g) = Catlin.cplx g := rfl
    have hcf2 : (Complex.conjCLE ∘ PQForm.prependBar tildeH I₀ k K₀) =
        fun w => conj (PQForm.prependBar tildeH I₀ k K₀ w) := rfl
    have heq_l : (fun z => dzbar k (Catlin.cplx g) z * conj (PQForm.prependBar tildeH I₀ k K₀ z)) =
        fun z => (1 / 2 : ℂ) *
          (fderiv ℝ (Complex.ofRealCLM ∘ g) z (Cn.e k) *
              (Complex.conjCLE ∘ PQForm.prependBar tildeH I₀ k K₀) z +
            Complex.I * (fderiv ℝ (Complex.ofRealCLM ∘ g) z (Complex.I • Cn.e k) *
              (Complex.conjCLE ∘ PQForm.prependBar tildeH I₀ k K₀) z)) := by
      funext z; rw [hcf1, hcf2, dzbar, dzbarDir]; ring
    have heq_r : (fun z => Catlin.cplx g z * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z)) =
        fun z => (1 / 2 : ℂ) *
          ((Complex.ofRealCLM ∘ g) z *
              fderiv ℝ (Complex.conjCLE ∘ PQForm.prependBar tildeH I₀ k K₀) z (Cn.e k) +
            Complex.I * ((Complex.ofRealCLM ∘ g) z *
              fderiv ℝ (Complex.conjCLE ∘ PQForm.prependBar tildeH I₀ k K₀) z (Complex.I • Cn.e k))) := by
      funext z; rw [hcf1, hcf2, conj_dz, dzbar, dzbarDir]; ring
    rw [heq_l, heq_r]
    refine ⟨?_, ?_, ?_⟩
    · exact (hp1.1.add (hp2.1.const_mul _)).const_mul _
    · exact (hp1.2.1.add (hp2.2.1.const_mul _)).const_mul _
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hp1.1 (hp2.1.const_mul _),
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_add hp1.2.1 (hp2.2.1.const_mul _),
        MeasureTheory.integral_const_mul, hp1.2.2, hp2.2.2]
      ring
  rw [hcongr_l, hcongr_r, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_finsetSum _ fun k _ => (hpiece k).1,
    MeasureTheory.integral_finsetSum _ fun k _ => (hpiece k).2.1]
  have hsum_neg : (∑ k : Fin n, ∫ z in O,
        dzbar k (Catlin.cplx g) z * conj (PQForm.prependBar tildeH I₀ k K₀ z)) =
      -(∑ k : Fin n, ∫ z in O,
        Catlin.cplx g z * conj (dz k (PQForm.prependBar tildeH I₀ k K₀) z)) := by
    simp_rw [fun k => (hpiece k).2.2, Finset.sum_neg_distrib]
  rw [hsum_neg]
  ring

private lemma ft_open_ibp_thetaFormula {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p (r + 1))
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p (r + 1)) (hu : ContDiffOn ℝ ∞ u O)
    (I₀ : MultiIdx n p) (K₀ : MultiIdx n r)
    {g : Cn n → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) (hg_ts : tsupport g ⊆ O) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    let thetaFormula (v : PQForm n p (r + 1)) : PQForm n p r :=
      fun z =>
        (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L v I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L v I j K w)) z : FormFiber n p r) +
          E1Star v z
    let ϕ : PQForm n p r := fun z => (g z : ℂ) • (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r)
    (∫ z in O, S.fiberInner z (S.dbar ϕ z) (u z) ∂S.dVg) =
      ∫ z in O, S.fiberInner z (ϕ z) (thetaFormula u z) ∂S.dVg := by
  classical
  intro basisPred E1Star divLBar Lhol thetaFormula ϕ
  let U := sys.Ψ '' O
  let K := sys.Ψ '' (tsupport g)
  have hU_open : IsOpen U := ft_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hK_comp : IsCompact K :=
    hg_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hg_ts.trans hO_sub))
  have hKU : K ⊆ U := Set.image_mono hg_ts
  have hϕ_cd : ContDiff ℝ ∞ ϕ := (Complex.ofRealCLM.contDiff.comp hg_cd).smul contDiff_const
  have hϕ_O : ContDiffOn ℝ ∞ ϕ O := hϕ_cd.contDiffOn
  have hmaps_U : ∀ y ∈ U, sys.Ψinv y ∈ O := by
    rintro y ⟨z, hzO, rfl⟩
    rw [sys.left_inv z (hO_sub hzO)]
    exact hzO
  have hΨinv_cd : ContDiffOn ℝ ∞ sys.Ψinv U := sys.smooth_Ψinv.mono hU_sub
  have hfc_ϕ : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L ϕ) O :=
    C87.contDiffOn_formFrameCoeff (fun a => (sys.smooth_L a).mono hO_sub) hϕ_O
  have hfc_u : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L u) O :=
    C87.contDiffOn_formFrameCoeff (fun a => (sys.smooth_L a).mono hO_sub) hu
  let fChart : MultiIdx n p → MultiIdx n r → C87.ChartSpace n → ℂ := fun I K' y =>
    if y ∈ U then sys.coeffIJ ϕ I K' (sys.Ψinv y) else 0
  have hf_ts : ∀ I K', tsupport (fChart I K') ⊆ K := by
    intro I K'
    refine closure_minimal (fun y hy => ?_) hK_comp.isClosed
    by_contra hyK
    apply hy
    by_cases hyU : y ∈ U
    · simp only [fChart, hyU, ↓reduceIte]
      have hz_not : sys.Ψinv y ∉ tsupport g := fun h =>
        hyK ⟨sys.Ψinv y, h, sys.right_inv (hU_sub hyU)⟩
      have hg0 : g (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
      have hϕ0 : ϕ (sys.Ψinv y) = 0 := by simp [ϕ, hg0]
      simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff,
        hϕ0, C87.frameCoeff_zero]
    · simp [fChart, hyU]
  have hf_cd : ∀ I K', ContDiff ℝ ∞ (fChart I K') := by
    intro I K'
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have hc : ContDiffOn ℝ ∞ (fun w => sys.coeffIJ ϕ I K' (sys.Ψinv w)) U :=
        ((PQForm.contDiffOn_iff_coeff _ O).mp hfc_ϕ I K').comp hΨinv_cd hmaps_U
      have hev : fChart I K' =ᶠ[𝓝 y] fun w => sys.coeffIJ ϕ I K' (sys.Ψinv w) :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hyU) fun w hw => by
          simp only [fChart, hw, ↓reduceIte]
      exact (hc.contDiffAt (hU_open.mem_nhds hyU)).congr_of_eventuallyEq hev
    · have hyK : y ∉ K := fun h => hyU (hKU h)
      have hyts : y ∉ tsupport (fChart I K') := fun h => hyK (hf_ts I K' h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hyts)
          fun w hw => image_eq_zero_of_notMem_tsupport hw)
  let upre : MultiIdx n p → Fin n → MultiIdx n r → C87.ChartSpace n → ℂ := fun I j K' y =>
    C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y)
  have hupre_cd : ∀ I j K', ContDiffOn ℝ ∞ (upre I j K') U := fun I j K' =>
    (ft_contDiffOn_prependBar hfc_u I j K').comp hΨinv_cd hmaps_U
  have hk_cd : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub
  have hb_cd : ∀ j i, ContDiffOn ℝ ∞ (sys.bCoeff j i) U := fun j i =>
    (sys.contDiffOn_bCoeff j i).mono hU_sub
  let mChart : MultiIdx n p → Fin n → MultiIdx n r → Fin (2 * n) → C87.ChartSpace n → ℂ :=
    fun I j K' i y => sys.bCoeff j i y * conj (upre I j K' y) * (sys.tildeKappa y : ℂ)
  have hm_cd : ∀ I j K' i, ContDiffOn ℝ ∞ (mChart I j K' i) U := fun I j K' i =>
    ((hb_cd j i).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hupre_cd I j K'))).mul hk_cd
  have : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    ft_chartSpace_isAddHaar n
  have hpiece : ∀ I K' j i,
      MeasureTheory.IntegrableOn
          (fun y => C87.partialChart i (fChart I K') y * mChart I j K' i y) U ∧
        MeasureTheory.IntegrableOn
          (fun y => fChart I K' y * C87.partialChart i (mChart I j K' i) y) U ∧
        (∫ y in U, C87.partialChart i (fChart I K') y * mChart I j K' i y) =
          -(∫ y in U, fChart I K' y * C87.partialChart i (mChart I j K' i) y) :=
    fun I K' j i =>
      ft_open_ibp_piece hK_comp hU_open hKU (hf_cd I K') (hf_ts I K') (hm_cd I j K' i)
        (C87.chartBasisVec n i)
  let e1Term : C87.ChartSpace n → ℂ := fun y =>
    S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (E1Star u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)
  have he1_int : MeasureTheory.IntegrableOn e1Term U := by
    let G : C87.ChartSpace n → ℂ := fun y =>
      (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r,
        sys.coeffIJ ϕ I K' (sys.Ψinv y) *
          conj (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            conj (sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) *
              sys.coeffIJ u I' J' (sys.Ψinv y))) * (sys.tildeKappa y : ℂ)
    have hG_cd : ContinuousOn G U := by
      refine (continuousOn_finsetSum Finset.univ fun I _ =>
        continuousOn_finsetSum Finset.univ fun K' _ => ?_).mul hk_cd.continuousOn
      have hc1 : ContinuousOn (fun y => sys.coeffIJ ϕ I K' (sys.Ψinv y)) U :=
        ((PQForm.contDiffOn_iff_coeff _ O).mp hfc_ϕ I K').continuousOn.comp
          hΨinv_cd.continuousOn hmaps_U
      have hc2 : ContinuousOn (fun y => conj (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) *
            sys.coeffIJ u I' J' (sys.Ψinv y))) U := by
        refine Complex.continuous_conj.comp_continuousOn
          (continuousOn_finsetSum Finset.univ fun I' _ =>
            continuousOn_finsetSum Finset.univ fun J' _ => ?_)
        have hb := ((ft_contDiffOn_dbar_basisForm S sys I K' I' J').continuousOn).comp
          hΨinv_cd.continuousOn (fun y hy => sys.mapsTo_Ψinv (hU_sub hy))
        have hu_c := ((PQForm.contDiffOn_iff_coeff _ O).mp hfc_u I' J').continuousOn.comp
          hΨinv_cd.continuousOn hmaps_U
        exact (Complex.continuous_conj.comp_continuousOn hb).mul hu_c
      exact hc1.mul hc2
    have hFG : ∀ y ∈ U, e1Term y = G y := by
      intro y hy
      have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy
      have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
      dsimp only [e1Term, G]
      rw [sys.fiberInner_eq_orthoInner ϕ (E1Star u) hzUc]
      refine congrArg (· * (sys.tildeKappa y : ℂ)) ?_
      unfold C87.orthoInner
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K' _ => ?_
      have hec : FormFiber.coeff (sys.formCoeff (E1Star u) (sys.Ψinv y)) I K' =
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            conj (sys.coeffIJ (S.dbar (basisPred I K')) I' J' (sys.Ψinv y)) *
              sys.coeffIJ u I' J' (sys.Ψinv y) :=
        ft_coeffIJ_ofCoeff sys _ I K' hzUc
      rw [hec]
      rfl
    have he1_cont : ContinuousOn e1Term U := hG_cd.congr hFG
    have hint_K : MeasureTheory.IntegrableOn e1Term K :=
      (he1_cont.mono hKU).integrableOn_compact' hK_comp hK_comp.isClosed.measurableSet
    have hind : MeasureTheory.Integrable (K.indicator e1Term) :=
      (MeasureTheory.integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr hint_K
    refine hind.integrableOn.congr_fun (fun y hy => ?_) hU_open.measurableSet
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
    · rw [Set.indicator_of_notMem hyK]
      have hz_not : sys.Ψinv y ∉ tsupport g := fun h =>
        hyK ⟨sys.Ψinv y, h, sys.right_inv (hU_sub hy)⟩
      have hg0 : g (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
      have hϕ0 : ϕ (sys.Ψinv y) = 0 := by simp [ϕ, hg0]
      simp [e1Term, Setting.fiberInner, hϕ0]
  rw [ft_integral_set_eq_chart sys hO.measurableSet hO_sub,
    ft_integral_set_eq_chart sys hO.measurableSet hO_sub]
  have hpt_l : ∀ y ∈ U,
      S.fiberInner (sys.Ψinv y) (S.dbar ϕ (sys.Ψinv y)) (u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ) =
        koszulSign p * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
            (C87.partialChart i (fChart I K') y * mChart I j K' i y) +
          e1Term y := by
    intro y hy
    have hz := hmaps_U y hy
    have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy
    have hpt := ft_dbar_frame_inner_ptwise S sys hbideg hO hO_sub ϕ hϕ_O u hz
    dsimp only at hpt
    rw [hpt, add_mul]
    refine congrArg (· + e1Term y) ?_
    have happly : ∀ I K' j,
        (sys.L j).applyBar (sys.coeffIJ ϕ I K') (sys.Ψinv y) =
          ∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (fChart I K') y := by
      intro I K' j
      have hf_diff : DifferentiableAt ℝ (fChart I K') y :=
        (hf_cd I K').differentiable (by simp) y
      have hev : sys.coeffIJ ϕ I K' =ᶠ[𝓝 (sys.Ψinv y)] fun w => fChart I K' (sys.Ψ w) := by
        filter_upwards [hO.mem_nhds hz] with w hw
        have hwU : sys.Ψ w ∈ U := ⟨w, hw, rfl⟩
        simp only [fChart, hwU, ↓reduceIte, sys.left_inv w (hO_sub hw)]
      rw [VField.applyBar_eq_dzbarDir, dzbarDir, hev.fderiv_eq, ← dzbarDir, ← VField.applyBar_eq_dzbarDir]
      exact ft_bCoeff_pushforward_applyBar sys j hyUc hf_diff
    have hsum_eq : (∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n,
          (sys.L j).applyBar (sys.coeffIJ ϕ I K') (sys.Ψinv y) *
            conj (C87.formFrameCoeffPrependBar sys.L u I j K' (sys.Ψinv y))) *
          (sys.tildeKappa y : ℂ) =
        ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
          (C87.partialChart i (fChart I K') y * mChart I j K' i y) := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K' _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [happly I K' j, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [mChart, upre]
      ring
    rw [mul_assoc, hsum_eq]
  have hpt_r : ∀ y ∈ U,
      S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (thetaFormula u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ) =
        (-koszulSign p) * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
            (fChart I K' y * C87.partialChart i (mChart I j K' i) y) +
          e1Term y := by
    intro y hy
    have hz := hmaps_U y hy
    have hyUc : y ∈ sys.Ψ '' sys.Uc := hU_sub hy
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    dsimp only [thetaFormula, Setting.fiberInner]
    rw [C87.fiberMetricInner_eq_orthoInner_frameCoeff (sys.orthonormal_L hzUc)]
    change C87.orthoInner (sys.formCoeff ϕ (sys.Ψinv y))
        (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (_ + _)) * (sys.tildeKappa y : ℂ) =
      (-koszulSign p) * ∑ I, ∑ K', ∑ j, ∑ i, (fChart I K' y * C87.partialChart i (mChart I j K' i) y) +
        S.fiberInner (sys.Ψinv y) (ϕ (sys.Ψinv y)) (E1Star u (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)
    rw [sys.fiberInner_eq_orthoInner ϕ (E1Star u) hzUc, C87.frameCoeff_add]
    have hortho_add : ∀ A B C : FormFiber n p r,
        C87.orthoInner A (B + C) = C87.orthoInner A B + C87.orthoInner A C := by
      intro A B C
      simp [C87.orthoInner, mul_add, Finset.sum_add_distrib]
    rw [hortho_add, add_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    have hcoeff_main : ∀ I K',
        FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
          (sys.ofCoeff (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
            (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)) (sys.Ψinv y))) I K' =
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) +
              conj (divLBar j y) * upre I j K' y) := by
      intro I K'
      have h1 := ft_coeffIJ_ofCoeff sys (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
        (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
            conj (divLBar j (sys.Ψ w)) *
              C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)) I K' hzUc
      change sys.coeffIJ _ I K' (sys.Ψinv y) = _
      rw [h1]
      have hrhs : (PQForm.ofCoeff fun (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I₀ j K₀) w +
              conj (divLBar j (sys.Ψ w)) *
                C87.formFrameCoeffPrependBar sys.L u I₀ j K₀ w)).coeff I K' (sys.Ψinv y) =
          (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
            (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) +
              conj (divLBar j (sys.Ψ (sys.Ψinv y))) * upre I j K' y) := rfl
      rw [hrhs, sys.right_inv hyUc]
    have hLconj : ∀ (I : MultiIdx n p) (K' : MultiIdx n r) (j : Fin n),
        conj (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y)) =
          ∑ i : Fin (2 * n),
            sys.bCoeff j i y * C87.partialChart i (fun w => conj (upre I j K' w)) y := by
      intro I K' j
      have hu_diff : DifferentiableAt ℝ (upre I j K') y :=
        ((hupre_cd I j K').differentiableOn (by simp) y hy).differentiableAt (hU_open.mem_nhds hy)
      have hev : C87.formFrameCoeffPrependBar sys.L u I j K' =ᶠ[𝓝 (sys.Ψinv y)]
          fun w => upre I j K' (sys.Ψ w) := by
        filter_upwards [hO.mem_nhds hz] with w hw
        simp only [upre, sys.left_inv w (hO_sub hw)]
      have hLhol_eq : Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) =
          (sys.L j).apply (fun w => upre I j K' (sys.Ψ w)) (sys.Ψinv y) := by
        simp only [Lhol, VField.apply_def]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hdz_eq := dzLim_eq_of_contDiffOn S.isOpen_Ω hO
          ((ft_contDiffOn_prependBar hfc_u I j K').of_le (by simp)) k hz
        change dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K') (sys.Ψinv y) = _ at hdz_eq
        have hev_f : fderiv ℝ ((C87.formFrameCoeff sys.L u).prependBar I j K') (sys.Ψinv y) =
            fderiv ℝ (fun w => upre I j K' (sys.Ψ w)) (sys.Ψinv y) := hev.fderiv_eq
        rw [hdz_eq, dz, dzDir, hev_f, ← dzDir]
        rfl
      rw [hLhol_eq, ft_bCoeff_pushforward_conj_apply sys j hyUc hu_diff, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_conj]
      congr 1
      have hfc : fderiv ℝ (fun w => conj (upre I j K' w)) y =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (upre I j K') y) :=
        (Complex.conjCLE.hasFDerivAt.comp y hu_diff.hasFDerivAt).fderiv
      dsimp only [C87.partialChart]
      rw [hfc]
      rfl
    have hdiv_prod : ∀ I j K',
        (∑ i : Fin (2 * n), C87.partialChart i (mChart I j K' i) y) =
          (∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (fun w => conj (upre I j K' w)) y +
            divLBar j y * conj (upre I j K' y)) * (sys.tildeKappa y : ℂ) := by
      intro I j K'
      have hdiff_b : ∀ i, DifferentiableAt ℝ (sys.bCoeff j i) y := fun i =>
        ((hb_cd j i).differentiableOn (by simp) y hy).differentiableAt (hU_open.mem_nhds hy)
      have hdiff_u : DifferentiableAt ℝ (fun w => conj (upre I j K' w)) y :=
        (Complex.conjCLE.differentiableAt).comp y
          (((hupre_cd I j K').differentiableOn (by simp) y hy).differentiableAt (hU_open.mem_nhds hy))
      have hdiff_k : DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ)) y :=
        (hk_cd.differentiableOn (by simp) y hy).differentiableAt (hU_open.mem_nhds hy)
      have hterm : ∀ i : Fin (2 * n),
          C87.partialChart i (mChart I j K' i) y =
            C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y *
                conj (upre I j K' y) +
              sys.bCoeff j i y * (sys.tildeKappa y : ℂ) *
                C87.partialChart i (fun w => conj (upre I j K' w)) y := by
        intro i
        have hm_eq : mChart I j K' i =
            fun w => (fun v => sys.bCoeff j i v * (sys.tildeKappa v : ℂ)) w * conj (upre I j K' w) := by
          funext w; dsimp only [mChart]; ring
        rw [hm_eq, C87.partialChart, fderiv_fun_mul ((hdiff_b i).fun_mul hdiff_k) hdiff_u]
        simp only [add_apply, smul_apply, smul_eq_mul, C87.partialChart]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyUc).ne'
      have hdiv_mul : divLBar j y * (sys.tildeKappa y : ℂ) =
          ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y := by
        dsimp only [divLBar]
        rw [mul_assoc,
          mul_comm (∑ i : Fin (2 * n),
            C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y) (sys.tildeKappa y : ℂ),
          ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
      have hs : (∑ i : Fin (2 * n), sys.bCoeff j i y * (sys.tildeKappa y : ℂ) *
            C87.partialChart i (fun w => conj (upre I j K' w)) y) =
          (∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (fun w => conj (upre I j K' w)) y) *
            (sys.tildeKappa y : ℂ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hdiv_mul, hs]
      ring
    unfold C87.orthoInner
    have hsign : conj ((-1 : ℂ) ^ (p + 1)) = -koszulSign p := by
      rw [← koszulSign, koszulSign_succ, map_neg, conj_koszulSign]
    simp_rw [hcoeff_main, map_mul, hsign, map_sum, map_add, map_mul, Complex.conj_conj, hLconj]
    have hϕ_eq : ∀ I K', FormFiber.coeff (sys.formCoeff ϕ (sys.Ψinv y)) I K' = fChart I K' y := by
      intro I K'
      simp only [fChart, hy, ↓reduceIte]
      rfl
    simp_rw [hϕ_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [Finset.mul_sum (a := -koszulSign p), Finset.mul_sum (a := -koszulSign p),
      Finset.mul_sum (a := fChart I K' y), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : fChart I K' y * (-koszulSign p *
          (∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (fun w => conj (upre I j K' w)) y +
            divLBar j y * conj (upre I j K' y))) * (sys.tildeKappa y : ℂ) =
        -koszulSign p * (fChart I K' y *
          ((∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i (fun w => conj (upre I j K' w)) y +
            divLBar j y * conj (upre I j K' y)) * (sys.tildeKappa y : ℂ))) := by ring
    rw [hstep, ← hdiv_prod I j K', Finset.mul_sum, Finset.mul_sum]
  rw [MeasureTheory.setIntegral_congr_fun hU_open.measurableSet hpt_l,
    MeasureTheory.setIntegral_congr_fun hU_open.measurableSet hpt_r]
  have hint_all_l : MeasureTheory.IntegrableOn
      (fun y => koszulSign p * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
        C87.partialChart i (fChart I K') y * mChart I j K' i y) U :=
    (MeasureTheory.integrable_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ =>
      MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).1).const_mul _
  have hint_all_r : MeasureTheory.IntegrableOn
      (fun y => (-koszulSign p) * ∑ I : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
        fChart I K' y * C87.partialChart i (mChart I j K' i) y) U :=
    (MeasureTheory.integrable_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum _ fun K' _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ =>
      MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).2.1).const_mul _
  rw [MeasureTheory.integral_add hint_all_l he1_int,
    MeasureTheory.integral_add hint_all_r he1_int,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  refine congrArg (· + ∫ y in U, e1Term y) ?_
  rw [MeasureTheory.integral_finsetSum _ fun I _ =>
        MeasureTheory.integrable_finsetSum _ fun K' _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).1,
      MeasureTheory.integral_finsetSum _ fun I _ =>
        MeasureTheory.integrable_finsetSum _ fun K' _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).2.1]
  have hsum_neg : (∑ I : MultiIdx n p, ∫ y in U,
        ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
          C87.partialChart i (fChart I K') y * mChart I j K' i y) =
      -(∑ I : MultiIdx n p, ∫ y in U,
        ∑ K' : MultiIdx n r, ∑ j : Fin n, ∑ i : Fin (2 * n),
          fChart I K' y * C87.partialChart i (mChart I j K' i) y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun K' _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).1,
        MeasureTheory.integral_finsetSum _ fun K' _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).2.1,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).1,
        MeasureTheory.integral_finsetSum _ fun j _ =>
          MeasureTheory.integrable_finsetSum _ fun i _ => (hpiece I K' j i).2.1,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hpiece I K' j i).1,
        MeasureTheory.integral_finsetSum _ fun i _ => (hpiece I K' j i).2.1,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => (hpiece I K' j i).2.2
  rw [hsum_neg]
  ring

private lemma ft_fiberInner_single_left {r : ℕ} (S : Setting n) {z : Cn n} (hz : z ∈ S.Nhd)
    (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) (x : FormFiber n p r) :
    S.fiberInner z (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r) x =
      conj (FormFiber.coeff (metricSharp (S.G z) x) I₀ K₀) := by
  rw [Setting.fiberInner, fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G hz)]
  unfold C87.orthoInner
  rw [Fintype.sum_eq_single I₀ (fun I hI => Finset.sum_eq_zero fun K _ => by simp [hI])]
  rw [Fintype.sum_eq_single K₀ (fun K hK => by simp [hK])]
  simp

private lemma ft_open_integrableOn_fiberInner {r : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_Nhd : O ⊆ S.Nhd)
    (I₀ : MultiIdx n p) (K₀ : MultiIdx n r)
    {g : Cn n → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) (hg_ts : tsupport g ⊆ O)
    (h : PQForm n p r) (hh_cont : ContinuousOn h O) :
    MeasureTheory.IntegrableOn
      (fun z => (S.kappa z : ℂ) * S.fiberInner z
        ((g z : ℂ) • (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r)) (h z)) O := by
  let e₀ : FormFiber n p r := EuclideanSpace.single (I₀, K₀) 1
  let ϕ : PQForm n p r := fun z => (g z : ℂ) • e₀
  let I_fn : Cn n → ℂ := fun z => (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (h z)
  have hk_cont : ContinuousOn S.kappa O := S.contDiffOn_kappa.continuousOn.mono hO_Nhd
  have hsharp_h := ft_continuousOn_metricSharp S hO_Nhd hh_cont
  have hcont_I : ContinuousOn I_fn O := by
    have hGcont : ContinuousOn (fun z => (S.kappa z : ℂ) *
        ((g z : ℂ) * conj (FormFiber.coeff (metricSharp (S.G z) (h z)) I₀ K₀))) O :=
      ((Complex.ofRealCLM.continuous.comp_continuousOn hk_cont)).mul
        ((Complex.ofRealCLM.continuous.comp_continuousOn hg_cd.continuous.continuousOn).mul
          (Complex.continuous_conj.comp_continuousOn
            ((EuclideanSpace.proj ((I₀, K₀) : FormIdx n p r) : FormFiber n p r →L[ℂ] ℂ).continuous.comp_continuousOn hsharp_h)))
    refine hGcont.congr fun z hz => ?_
    dsimp only [I_fn, ϕ]
    rw [Setting.fiberInner, C87.fiberMetricInner_smul_left]
    change (S.kappa z : ℂ) * ((g z : ℂ) * S.fiberInner z e₀ (h z)) =
      (S.kappa z : ℂ) * ((g z : ℂ) * conj (FormFiber.coeff (metricSharp (S.G z) (h z)) I₀ K₀))
    rw [ft_fiberInner_single_left S (hO_Nhd hz) I₀ K₀ (h z)]
  have hK_int : MeasureTheory.IntegrableOn I_fn (tsupport g) :=
    (hcont_I.mono hg_ts).integrableOn_compact' hg_cs.isCompact (isClosed_tsupport g).measurableSet
  have hind : MeasureTheory.Integrable ((tsupport g).indicator I_fn) :=
    (MeasureTheory.integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr hK_int
  refine hind.integrableOn.congr_fun (fun z _ => ?_) hO.measurableSet
  by_cases hzg : z ∈ tsupport g
  · rw [Set.indicator_of_mem hzg]
  · rw [Set.indicator_of_notMem hzg]
    have hg0 : g z = 0 := image_eq_zero_of_notMem_tsupport hzg
    simp [hg0, Setting.fiberInner]

private lemma ft_eq_zero_of_fiberInner_single_eq_zero {r : ℕ} (S : Setting n) {z : Cn n}
    (hz : z ∈ S.Nhd) (x : FormFiber n p r)
    (hx : ∀ (I₀ : MultiIdx n p) (K₀ : MultiIdx n r),
      S.fiberInner z (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r) x = 0) :
    x = 0 := by
  have hsharp0 : metricSharp (S.G z) x = 0 := by
    apply FormFiber.ext
    intro I₀ K₀
    rw [FormFiber.coeff_zero]
    have hz0 := hx I₀ K₀
    rw [ft_fiberInner_single_left S hz I₀ K₀ x] at hz0
    have hc := congrArg conj hz0
    simpa using hc
  rw [← metricFlat_metricSharp (S.isUnit_det_G hz) x, hsharp0, metricFlat_zero]

private lemma ft_vartheta_eq_thetaFormula_open_succ {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p (r + 1))
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p (r + 1)) (hu : ContDiffOn ℝ ∞ u O) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    let thetaFormula (v : PQForm n p (r + 1)) : PQForm n p r :=
      fun z =>
        (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L v I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L v I j K w)) z : FormFiber n p r) +
          E1Star v z
    ∀ z ∈ O, S.vartheta u z = thetaFormula u z := by
  intro basisPred E1Star divLBar Lhol thetaFormula
  let vFun : PQForm n p r := S.vartheta u
  have hO_Nhd : O ⊆ S.Nhd := hO_sub.trans sys.Uc_sub_Nhd
  have hcont_v : ContinuousOn vFun O := ft_continuousOn_vartheta_open S hO hO_Nhd hu
  have hcont_th : ContinuousOn (thetaFormula u) O := ft_continuousOn_thetaFormula_open S sys hO hO_sub hu
  have hdiff_cont : ContinuousOn (fun z => vFun z - thetaFormula u z) O := hcont_v.sub hcont_th
  have hk_cont : ContinuousOn S.kappa O := S.contDiffOn_kappa.continuousOn.mono hO_Nhd
  have hk_pos : ∀ z ∈ O, 0 < S.kappa z := fun z hz => S.kappa_pos (hO_Nhd hz)
  have hk_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict O) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hk_cont).aemeasurable hO.measurableSet
  have hk_top : ∀ᵐ z ∂((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict O),
      ENNReal.ofReal (S.kappa z) < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF_zero : ∀ (I₀ : MultiIdx n p) (K₀ : MultiIdx n r) (z : Cn n), z ∈ O →
      S.fiberInner z (EuclideanSpace.single (I₀, K₀) 1 : FormFiber n p r)
        (vFun z - thetaFormula u z) = 0 := by
    intro I₀ K₀
    let e₀ : FormFiber n p r := EuclideanSpace.single (I₀, K₀) 1
    let w : Cn n → FormFiber n p r := fun z => vFun z - thetaFormula u z
    let F : Cn n → ℂ := fun z => S.fiberInner z e₀ (w z)
    have hsharp : ContinuousOn (fun z => metricSharp (S.G z) (w z)) O :=
      ft_continuousOn_metricSharp S hO_Nhd hdiff_cont
    have hF_cont : ContinuousOn F O := by
      have hGcont : ContinuousOn (fun z => conj (FormFiber.coeff (metricSharp (S.G z) (w z)) I₀ K₀)) O :=
        Complex.continuous_conj.comp_continuousOn
          ((EuclideanSpace.proj ((I₀, K₀) : FormIdx n p r) : FormFiber n p r →L[ℂ] ℂ).continuous.comp_continuousOn hsharp)
      refine hGcont.congr fun z hz => ?_
      exact ft_fiberInner_single_left S (hO_Nhd hz) I₀ K₀ (w z)
    refine Catlin.Standard.Calculus.FundamentalLemma.eqOn_zero_of_setIntegral_withDensity_contDiff_smul_eq_zero
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
      hO hk_cont hk_pos hF_cont fun g hg_cd hg_cs hg_ts => ?_
    let ϕ : PQForm n p r := fun z => (g z : ℂ) • e₀
    have hv := ft_open_ibp_vartheta S hO hO_Nhd u hu I₀ K₀ hg_cd hg_cs hg_ts
    have hth := ft_open_ibp_thetaFormula S sys hbideg hO hO_sub u hu I₀ K₀ hg_cd hg_cs hg_ts
    have heq_int : (∫ z in O, S.fiberInner z (ϕ z) (vFun z) ∂S.dVg) =
        ∫ z in O, S.fiberInner z (ϕ z) (thetaFormula u z) ∂S.dVg :=
      hv.symm.trans hth
    have hint_v := ft_open_integrableOn_fiberInner S hO hO_Nhd I₀ K₀ hg_cd hg_cs hg_ts vFun hcont_v
    have hint_th := ft_open_integrableOn_fiberInner S hO hO_Nhd I₀ K₀ hg_cd hg_cs hg_ts (thetaFormula u) hcont_th
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hk_meas hk_top _
      hO.measurableSet]
    rw [Setting.dVg, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hk_meas hk_top _
        hO.measurableSet,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hk_meas hk_top _
        hO.measurableSet] at heq_int
    have hcongr_diff : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • (g z • F z)) =
        (∫ z in O, (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (vFun z)) -
          ∫ z in O, (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (thetaFormula u z) := by
      have h1 : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • (g z • F z)) =
          ∫ z in O, ((S.kappa z : ℂ) * S.fiberInner z (ϕ z) (vFun z) -
            (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (thetaFormula u z)) := by
        refine MeasureTheory.setIntegral_congr_fun hO.measurableSet fun z hz => ?_
        rw [ENNReal.toReal_ofReal (hk_pos z hz).le, Complex.real_smul, Complex.real_smul]
        have hsub : S.fiberInner z (ϕ z) (vFun z - thetaFormula u z) =
            S.fiberInner z (ϕ z) (vFun z) - S.fiberInner z (ϕ z) (thetaFormula u z) := by
          simp only [Setting.fiberInner, C87.fiberMetricInner_sub_right]
        have hsm : (g z : ℂ) * F z = S.fiberInner z (ϕ z) (w z) := by
          dsimp only [F, ϕ, Setting.fiberInner]
          rw [C87.fiberMetricInner_smul_left]
        rw [hsm]
        change (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (vFun z - thetaFormula u z) = _
        rw [hsub, mul_sub]
      rw [h1, MeasureTheory.integral_sub hint_v hint_th]
    rw [hcongr_diff]
    have hl : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberInner z (ϕ z) (vFun z)) =
        ∫ z in O, (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (vFun z) :=
      MeasureTheory.setIntegral_congr_fun hO.measurableSet fun z hz => by
        rw [ENNReal.toReal_ofReal (hk_pos z hz).le, Complex.real_smul]
    have hr : (∫ z in O, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberInner z (ϕ z) (thetaFormula u z)) =
        ∫ z in O, (S.kappa z : ℂ) * S.fiberInner z (ϕ z) (thetaFormula u z) :=
      MeasureTheory.setIntegral_congr_fun hO.measurableSet fun z hz => by
        rw [ENNReal.toReal_ofReal (hk_pos z hz).le, Complex.real_smul]
    rw [← hl, ← hr, heq_int, sub_self]
  intro z hz
  exact sub_eq_zero.mp (ft_eq_zero_of_fiberInner_single_eq_zero S (hO_Nhd hz)
    (vFun z - thetaFormula u z) fun I₀ K₀ => hF_zero I₀ K₀ z hz)

private lemma ft_vartheta_eq_thetaFormula_open (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (q - 1)) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (u : PQForm n p q) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j z k * dzLim S.Ω k f z
    let thetaFormula (u : PQForm n p q) : PQForm n p (q - 1) :=
      fun z =>
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
          E1Star u z
    ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, ContDiffOn ℝ ∞ u O → ∀ z ∈ O, S.vartheta u z = thetaFormula u z := by
  cases q with
  | zero =>
    intro basisPred E1Star divLBar Lhol thetaFormula O _ _ u _ z _
    rw [S.vartheta_zero_deg u]
    exact (ft_thetaFormula_zero_deg S sys u z).symm
  | succ r =>
    intro basisPred E1Star divLBar Lhol thetaFormula O hO hO_sub u hu z hz
    exact ft_vartheta_eq_thetaFormula_open_succ S sys hbideg hO hO_sub u hu z hz

private def FtGood (V : Set (Cn n)) (z : Cn n) (f : Cn n → ℂ) : Prop :=
  (∀ w ∈ V, DifferentiableAt ℝ f w) ∧ Filter.Tendsto f (𝓝[V] z) (𝓝 (f z)) ∧
    ∃ D : Cn n →L[ℝ] ℂ, Filter.Tendsto (fderiv ℝ f) (𝓝[V] z) (𝓝 D)

private lemma ft_gd_of_contDiffOn {V U : Set (Cn n)} {z : Cn n} (hU : IsOpen U) (hVU : V ⊆ U)
    (hz : z ∈ U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) : FtGood V z f := by
  have hfc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  refine ⟨fun w hw => (hf.differentiableOn (by simp) w (hVU hw)).differentiableAt
      (hU.mem_nhds (hVU hw)), ?_, fderiv ℝ f z, ?_⟩
  · exact ((hf.continuousOn.continuousAt (hU.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds
  · exact ((hfc.continuousAt (hU.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds

private lemma ft_gd_zero (V : Set (Cn n)) (z : Cn n) : FtGood V z (0 : Cn n → ℂ) := by
  refine ⟨fun _ _ => differentiableAt_const 0, tendsto_const_nhds, 0, ?_⟩
  have h0 : fderiv ℝ (0 : Cn n → ℂ) = fun _ => 0 := by
    funext w; exact fderiv_const_apply 0
  rw [h0]
  exact tendsto_const_nhds

private lemma ft_gd_mul {V : Set (Cn n)} {z : Cn n} {f g : Cn n → ℂ}
    (hf : FtGood V z f) (hg : FtGood V z g) : FtGood V z (fun w => f w * g w) := by
  obtain ⟨hfd, hfc, Df, hDf⟩ := hf
  obtain ⟨hgd, hgc, Dg, hDg⟩ := hg
  refine ⟨fun w hw => (hfd w hw).mul (hgd w hw), hfc.mul hgc, f z • Dg + g z • Df, ?_⟩
  have hev : (fun w => f w • fderiv ℝ g w + g w • fderiv ℝ f w) =ᶠ[𝓝[V] z]
      fderiv ℝ (fun w => f w * g w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (((hfd w hw).hasFDerivAt.mul (hgd w hw).hasFDerivAt).fderiv).symm
  exact ((hfc.smul hDg).add (hgc.smul hDf)).congr' hev

private lemma ft_gd_sum {V : Set (Cn n)} {z : Cn n} {ι : Type*} (s : Finset ι)
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, FtGood V z (F i)) :
    FtGood V z (fun w => ∑ i ∈ s, F i w) := by
  classical
  choose hd hc D hD using hF
  refine ⟨fun w hw => ?_, ?_, ∑ i ∈ s.attach, D i.1 i.2, ?_⟩
  · exact DifferentiableAt.fun_sum fun i hi => hd i hi w hw
  · exact tendsto_finsetSum s fun i hi => hc i hi
  · have hev : (fun w => ∑ i ∈ s.attach, fderiv ℝ (F i.1) w) =ᶠ[𝓝[V] z]
        fderiv ℝ (fun w => ∑ i ∈ s, F i w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [fderiv_fun_sum (fun i hi => hd i hi w hw)]
      exact Finset.sum_attach s (fun i => fderiv ℝ (F i) w)
    exact (tendsto_finsetSum s.attach fun i _ => hD i.1 i.2).congr' hev

private lemma ft_tendsto_dzLim {Ω V : Set (Cn n)} (hΩ : IsOpen Ω) (hVΩ : V ⊆ Ω) {z : Cn n}
    (hzcl : z ∈ closure Ω) (hΩV : 𝓝[V] z = 𝓝[Ω] z) {f : Cn n → ℂ} {D : Cn n →L[ℝ] ℂ}
    (ht : Filter.Tendsto (fderiv ℝ f) (𝓝[V] z) (𝓝 D)) (k : Fin n) :
    Filter.Tendsto (fun w => dzLim Ω k f w) (𝓝[V] z) (𝓝 (dzLim Ω k f z)) := by
  have hD : fderivLim Ω f z = D := fderivLim_eq_of_tendsto hzcl (hΩV ▸ ht)
  have hev : (fun w => (1 / 2 : ℂ) * (fderiv ℝ f w (Cn.e k) -
      Complex.I * fderiv ℝ f w (Complex.I • Cn.e k))) =ᶠ[𝓝[V] z]
      fun w => dzLim Ω k f w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [dzLim, fderivLim_eq_of_mem_open hΩ f (hVΩ hw)]
  have hval : dzLim Ω k f z =
      (1 / 2 : ℂ) * (D (Cn.e k) - Complex.I * D (Complex.I • Cn.e k)) := by
    simp only [dzLim, hD]
  rw [hval]
  refine Filter.Tendsto.congr' hev ?_
  have h1 : Filter.Tendsto (fun w => fderiv ℝ f w (Cn.e k)) (𝓝[V] z) (𝓝 (D (Cn.e k))) :=
    ((ContinuousLinearMap.apply ℝ ℂ (Cn.e k)).continuous.tendsto D).comp ht
  have h2 : Filter.Tendsto (fun w => fderiv ℝ f w (Complex.I • Cn.e k)) (𝓝[V] z)
      (𝓝 (D (Complex.I • Cn.e k))) :=
    ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k)).continuous.tendsto D).comp ht
  exact (h1.sub (h2.const_mul Complex.I)).const_mul _

private lemma ft_gd_coeff {r s : ℕ} {Ω O : Set (Cn n)} (hO : IsOpen O) (hΩ : IsOpen Ω)
    {u : PQForm n r s} (hu : SmoothUpToBoundaryW9 Ω O u) {z : Cn n} (hz : z ∈ O ∩ closure Ω)
    (I : MultiIdx n r) (J : MultiIdx n s) : FtGood (O ∩ Ω) z (PQForm.coeff u I J) := by
  let Pr : FormFiber n r s →L[ℝ] ℂ :=
    (EuclideanSpace.proj ((I, J) : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).restrictScalars ℝ
  have hPr : PQForm.coeff u I J = fun w => Pr (u w) := rfl
  have hVsub : O ∩ Ω ⊆ O ∩ closure Ω := Set.inter_subset_inter_right O subset_closure
  have hV : IsOpen (O ∩ Ω) := hO.inter hΩ
  have hsm : ContDiffOn ℝ ∞ u (O ∩ Ω) := hu.contDiffOn_inter
  have hdiff : ∀ w ∈ O ∩ Ω, DifferentiableAt ℝ u w := fun w hw =>
    (hsm.differentiableOn (by simp) w hw).differentiableAt (hV.mem_nhds hw)
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := (hu 1).2.2 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] FormFiber n r s) := fun x =>
    continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n r s) (Dm x)
  have hDl : ∀ w ∈ O ∩ Ω, Dl w = fderiv ℝ u w := by
    intro w hw
    ext1 v
    simp only [Dl, continuousMultilinearCurryFin1_apply, hDm_eq w hw, iteratedFDeriv_one_apply]
    rfl
  have hDl_t : Filter.Tendsto Dl (𝓝[O ∩ Ω] z) (𝓝 (Dl z)) := by
    have h0 : Filter.Tendsto Dm (𝓝[O ∩ Ω] z) (𝓝 (Dm z)) :=
      ((hDm_cont z hz).mono hVsub).tendsto
    exact ((continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n r s)).continuous.tendsto
      (Dm z)).comp h0
  rw [hPr]
  refine ⟨fun w hw => Pr.differentiableAt.comp w (hdiff w hw), ?_, Pr.comp (Dl z), ?_⟩
  · exact (Pr.continuous.tendsto (u z)).comp ((hu.continuousOn z hz).mono hVsub).tendsto
  · have hev : (fun w => Pr.comp (Dl w)) =ᶠ[𝓝[O ∩ Ω] z] fderiv ℝ (fun w => Pr (u w)) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hDl w hw]
      exact ((Pr.hasFDerivAt.comp w (hdiff w hw).hasFDerivAt).fderiv).symm
    exact (((ContinuousLinearMap.compL ℝ (Cn n) (FormFiber n r s) ℂ Pr).continuous.tendsto
      (Dl z)).comp hDl_t).congr' hev

private lemma ft_tendsto_formFiber_of_coeff {r s : ℕ} {l : Filter (Cn n)}
    {v : Cn n → FormFiber n r s} {L : FormFiber n r s}
    (h : ∀ I J, Filter.Tendsto (fun w => FormFiber.coeff (v w) I J) l (𝓝 (FormFiber.coeff L I J))) :
    Filter.Tendsto v l (𝓝 L) := by
  have hv : v = fun w => ∑ I : MultiIdx n r, ∑ J : MultiIdx n s,
      FormFiber.coeff (v w) I J • (EuclideanSpace.single (I, J) 1 : FormFiber n r s) :=
    funext fun w => Catlin.Standard.Algebra.formFiber_eq_sum_single (v w)
  have hL : L = ∑ I : MultiIdx n r, ∑ J : MultiIdx n s,
      FormFiber.coeff L I J • (EuclideanSpace.single (I, J) 1 : FormFiber n r s) :=
    Catlin.Standard.Algebra.formFiber_eq_sum_single L
  rw [hv, hL]
  exact tendsto_finsetSum Finset.univ fun I _ => tendsto_finsetSum Finset.univ fun J _ =>
    (h I J).smul tendsto_const_nhds

private lemma ft_tendsto_ofCoeff {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {z : Cn n} (hzUc : z ∈ sys.Uc) {V : Set (Cn n)} {c : PQForm n r s}
    (hc : Filter.Tendsto c (𝓝[V] z) (𝓝 (c z))) :
    Filter.Tendsto (sys.ofCoeff c) (𝓝[V] z) (𝓝 (sys.ofCoeff c z)) := by
  have hbase : ∀ (I' : MultiIdx n r) (K' : MultiIdx n s),
      Filter.Tendsto (fun w => sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
        if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) w) (𝓝[V] z)
        (𝓝 (sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
          if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) z)) := fun I' K' =>
    (((ft_contDiffOn_basisForm S sys I' K').continuousOn.continuousAt
      (sys.isOpen_Uc.mem_nhds hzUc)).tendsto).mono_left nhdsWithin_le_nhds
  have heq : sys.ofCoeff c = fun w => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
      PQForm.coeff c I' K' w •
        sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ =>
          if I₁ = I' ∧ K₁ = K' then (1 : ℂ) else 0) w :=
    funext fun w => ft_ofCoeff_eq_sum_basis sys c w
  rw [heq]
  refine tendsto_finsetSum Finset.univ fun I' _ =>
    tendsto_finsetSum Finset.univ fun K' _ => ?_
  have hc_c : Filter.Tendsto (PQForm.coeff c I' K') (𝓝[V] z)
      (𝓝 (PQForm.coeff c I' K' z)) :=
    ((EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.tendsto
      _).comp hc
  exact hc_c.smul (hbase I' K')

private lemma ft_tendsto_metricFlat {r s : ℕ} (S : Setting n) {l : Filter (Cn n)} {z : Cn n}
    (hzNhd : z ∈ S.Nhd) (hl : l ≤ 𝓝 z) {v : Cn n → FormFiber n r s} {L : FormFiber n r s}
    (hv : Filter.Tendsto v l (𝓝 L)) :
    Filter.Tendsto (fun w => metricFlat (S.G w) (v w)) l (𝓝 (metricFlat (S.G z) L)) := by
  refine ft_tendsto_formFiber_of_coeff fun I K => ?_
  have hG_t : ∀ a b : Fin n, Filter.Tendsto (fun w => S.G w a b) l (𝓝 (S.G z a b)) := fun a b =>
    (((S.smooth_G a b).continuousOn.continuousAt (S.isOpen_Nhd.mem_nhds hzNhd)).tendsto).mono_left hl
  have hc : ∀ I' K', Filter.Tendsto (fun w => FormFiber.coeff (v w) I' K') l
      (𝓝 (FormFiber.coeff L I' K')) := fun I' K' =>
    ((EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.tendsto
      _).comp hv
  have hcoeff : ∀ (w : Cn n) (x : FormFiber n r s),
      FormFiber.coeff (metricFlat (S.G w) x) I K =
        ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
          FormFiber.coeff x I' K' *
            (((∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin r, S.G w (I.toTuple k) (I'.toTuple (σ k)))) *
              (∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin s, S.G w (K'.toTuple (σ k)) (K.toTuple k))) := by
    intro w x
    simp only [metricFlat, C87.exteriorMap, FormFiber.coeff, FormFiber.ofLp_ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => ?_
    rw [Matrix.det_apply, Matrix.det_apply]
    have hs1 : (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ k : Fin r,
          (S.G w).transpose.submatrix I'.toTuple I.toTuple (σ k) k) =
        ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin r, S.G w (I.toTuple k) (I'.toTuple (σ k)) :=
      Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    have hs2 : (∑ σ : Equiv.Perm (Fin s), Equiv.Perm.sign σ • ∏ k : Fin s,
          (S.G w).submatrix K'.toTuple K.toTuple (σ k) k) =
        ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin s, S.G w (K'.toTuple (σ k)) (K.toTuple k) :=
      Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hs1, hs2, mul_assoc]
  simp_rw [hcoeff]
  refine tendsto_finsetSum Finset.univ fun I' _ => tendsto_finsetSum Finset.univ fun K' _ => ?_
  have hd1 : Filter.Tendsto (fun w => ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ k : Fin r, S.G w (I.toTuple k) (I'.toTuple (σ k))) l
      (𝓝 (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin r, S.G z (I.toTuple k) (I'.toTuple (σ k)))) :=
    tendsto_finsetSum Finset.univ fun σ _ =>
      (tendsto_finsetProd Finset.univ fun k _ => hG_t (I.toTuple k) (I'.toTuple (σ k))).const_mul _
  have hd2 : Filter.Tendsto (fun w => ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ k : Fin s, S.G w (K'.toTuple (σ k)) (K.toTuple k)) l
      (𝓝 (∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin s, S.G z (K'.toTuple (σ k)) (K.toTuple k))) :=
    tendsto_finsetSum Finset.univ fun σ _ =>
      (tendsto_finsetProd Finset.univ fun k _ => hG_t (K'.toTuple (σ k)) (K.toTuple k)).const_mul _
  exact (hc I' K').mul (hd1.mul hd2)

private lemma ft_vartheta_eq_thetaFormula_bdry_succ {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p (r + 1))
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (u : PQForm n p (r + 1)) (hu : SmoothUpToBoundaryW9 S.Ω O u) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n r) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (v : PQForm n p (r + 1)) : PQForm n p r :=
      sys.ofCoeff (PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ v I' J' w)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (w : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j w k * dzLim S.Ω k f w
    let thetaFormula (v : PQForm n p (r + 1)) : PQForm n p r :=
      fun z =>
        (sys.ofCoeff (PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L v I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L v I j K w)) z : FormFiber n p r) +
          E1Star v z
    ∀ z ∈ O ∩ closure S.Ω, S.vartheta u z = thetaFormula u z := by
  intro basisPred E1Star divLBar Lhol thetaFormula z hz
  have hV : IsOpen (O ∩ S.Ω) := hO.inter S.isOpen_Ω
  have hV_sub : O ∩ S.Ω ⊆ sys.Uc := fun _ hw => hO_sub hw.1
  have hV_Nhd : O ∩ S.Ω ⊆ S.Nhd := hV_sub.trans sys.Uc_sub_Nhd
  have hzUc : z ∈ sys.Uc := hO_sub hz.1
  have hzNhd : z ∈ S.Nhd := sys.Uc_sub_Nhd hzUc
  have hΩV : 𝓝[O ∩ S.Ω] z = 𝓝[S.Ω] z :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1))
  have hne : (𝓝[O ∩ S.Ω] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hO.inter_closure hz)
  have heq_open : (S.vartheta u) =ᶠ[𝓝[O ∩ S.Ω] z] thetaFormula u := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ft_vartheta_eq_thetaFormula_open_succ S sys hbideg hV hV_sub u hu.contDiffOn_inter w hw
  have ht_v : Filter.Tendsto (S.vartheta u) (𝓝[O ∩ S.Ω] z) (𝓝 (S.vartheta u z)) := by
    let tildeH : PQForm n p (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    have hinvG : ∀ a b : Fin n, FtGood (O ∩ S.Ω) z (fun w => (S.G w)⁻¹ a b) := fun a b =>
      ft_gd_of_contDiffOn S.isOpen_Nhd hV_Nhd hzNhd (S.contDiffOn_inv_G a b)
    have hk_gd : FtGood (O ∩ S.Ω) z (fun w => (S.kappa w : ℂ)) :=
      ft_gd_of_contDiffOn S.isOpen_Nhd hV_Nhd hzNhd
        (Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa)
    have htH_gd : ∀ I J, FtGood (O ∩ S.Ω) z (PQForm.coeff tildeH I J) := by
      intro I J
      have hcoeff : PQForm.coeff tildeH I J =
          fun w => (S.kappa w : ℂ) * ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            PQForm.coeff u I' J' w *
              ((((S.G w)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
                (((S.G w)⁻¹).submatrix J'.toTuple J.toTuple).det) := by
        funext w
        simp only [tildeH, PQForm.coeff_apply, PiLp.smul_apply, smul_eq_mul,
          metricSharp, C87.exteriorMap, FormFiber.ofLp_ofCoeff, FormFiber.coeff]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
      rw [hcoeff]
      refine ft_gd_mul hk_gd (ft_gd_sum Finset.univ fun I' _ =>
        ft_gd_sum Finset.univ fun J' _ => ?_)
      have hdet1 : FtGood (O ∩ S.Ω) z
          (fun w => (((S.G w)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) := by
        have heq : (fun w => (((S.G w)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun w => ∑ σ : Equiv.Perm (Fin p),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin p, (S.G w)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
          funext w; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        refine ft_gd_of_contDiffOn S.isOpen_Nhd hV_Nhd hzNhd ?_
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
          (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
      have hdet2 : FtGood (O ∩ S.Ω) z
          (fun w => (((S.G w)⁻¹).submatrix J'.toTuple J.toTuple).det) := by
        have heq : (fun w => (((S.G w)⁻¹).submatrix J'.toTuple J.toTuple).det) =
            fun w => ∑ σ : Equiv.Perm (Fin (r + 1)),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin (r + 1), (S.G w)⁻¹ (J'.toTuple (σ k)) (J.toTuple k) := by
          funext w; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        refine ft_gd_of_contDiffOn S.isOpen_Nhd hV_Nhd hzNhd ?_
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
          (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
      exact ft_gd_mul (ft_gd_coeff hO S.isOpen_Ω hu hz I' J') (ft_gd_mul hdet1 hdet2)
    have hpre_gd : ∀ I k K, FtGood (O ∩ S.Ω) z (PQForm.prependBar tildeH I k K) := by
      intro I k K
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar tildeH I k K = 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [heq]
        exact ft_gd_zero _ _
      · have heq : PQForm.prependBar tildeH I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff tildeH I (MultiIdx.insert k K hk) w := by
          funext w
          simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk]
        rw [heq]
        exact ft_gd_mul (ft_gd_of_contDiffOn isOpen_univ (Set.subset_univ _) (Set.mem_univ z) contDiffOn_const)
          (htH_gd I (MultiIdx.insert k K hk))
    let innerForm : PQForm n p r := fun w =>
      FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) w
    have hinner_t : Filter.Tendsto innerForm (𝓝[O ∩ S.Ω] z) (𝓝 (innerForm z)) := by
      refine ft_tendsto_formFiber_of_coeff fun I K => ?_
      change Filter.Tendsto (fun w => -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) w)
        (𝓝[O ∩ S.Ω] z) (𝓝 (-koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z))
      refine Filter.Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun k _ => ?_)
      obtain ⟨_, _, D, hD⟩ := hpre_gd I k K
      exact ft_tendsto_dzLim S.isOpen_Ω Set.inter_subset_right hz.2 hΩV hD k
    have hflat_t : Filter.Tendsto (fun w => metricFlat (S.G w) (innerForm w)) (𝓝[O ∩ S.Ω] z)
        (𝓝 (metricFlat (S.G z) (innerForm z))) :=
      ft_tendsto_metricFlat S hzNhd nhdsWithin_le_nhds hinner_t
    have hkinv_t : Filter.Tendsto (fun w => ((S.kappa w)⁻¹ : ℂ)) (𝓝[O ∩ S.Ω] z)
        (𝓝 (((S.kappa z)⁻¹ : ℂ))) := by
      have hr : ContinuousOn (fun w => (S.kappa w)⁻¹) S.Nhd :=
        S.contDiffOn_kappa.continuousOn.inv₀ fun w hw => (S.kappa_pos hw).ne'
      have hr_c : ContinuousOn (fun w => ((S.kappa w)⁻¹ : ℂ)) S.Nhd := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.comp_continuousOn hr
      exact ((hr_c.continuousAt (S.isOpen_Nhd.mem_nhds hzNhd)).tendsto).mono_left nhdsWithin_le_nhds
    exact hkinv_t.smul hflat_t
  have ht_th : Filter.Tendsto (thetaFormula u) (𝓝[O ∩ S.Ω] z) (𝓝 (thetaFormula u z)) := by
    have hm : ∀ (I' I₀ : MultiIdx n p) (J' L₀ : MultiIdx n (r + 1)), FtGood (O ∩ S.Ω) z
        (fun w => FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w)
          (EuclideanSpace.single (I', J') 1 : FormFiber n p (r + 1))) I₀ L₀) := by
      intro I' I₀ J' L₀
      have hcd : ContDiffOn ℝ ∞ (fun w => FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w)
          (EuclideanSpace.single (I', J') 1 : FormFiber n p (r + 1))) I₀ L₀) sys.Uc :=
        (PQForm.contDiffOn_iff_coeff _ _).mp
          (C87.contDiffOn_formFrameCoeff (L := sys.L) sys.smooth_L
            (g := fun _ => (EuclideanSpace.single (I', J') 1 : FormFiber n p (r + 1)))
            contDiffOn_const) I₀ L₀
      exact ft_gd_of_contDiffOn sys.isOpen_Uc hV_sub hzUc hcd
    have hc : ∀ (I₀ : MultiIdx n p) (K₀ : MultiIdx n (r + 1)), FtGood (O ∩ S.Ω) z (sys.coeffIJ u I₀ K₀) := by
      intro I₀ K₀
      have heq : sys.coeffIJ u I₀ K₀ = fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          PQForm.coeff u I' J' w * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w)
            (EuclideanSpace.single (I', J') 1 : FormFiber n p (r + 1))) I₀ K₀ := by
        funext w
        change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) (u w)) I₀ K₀ = _
        have hw : u w = ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            PQForm.coeff u I' J' w • (EuclideanSpace.single (I', J') 1 : FormFiber n p (r + 1)) :=
          Catlin.Standard.Algebra.formFiber_eq_sum_single (u w)
        conv_lhs => rw [hw]
        rw [C87.frameCoeff, ft_c87_exteriorMap_sum, ft_coeff_sum]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [ft_c87_exteriorMap_sum, ft_coeff_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [ft_c87_exteriorMap_smul, FormFiber.coeff_smul]
        rfl
      rw [heq]
      exact ft_gd_sum Finset.univ fun I' _ => ft_gd_sum Finset.univ fun J' _ =>
        ft_gd_mul (ft_gd_coeff hO S.isOpen_Ω hu hz I' J') (hm I' I₀ J' K₀)
    have hpre_gd : ∀ I j K, FtGood (O ∩ S.Ω) z (C87.formFrameCoeffPrependBar sys.L u I j K) := by
      intro I j K
      by_cases hj : j ∈ K.1
      · have heq : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := by
          funext w; exact prependCoeff_of_mem _ hj
        rw [heq]
        exact ft_gd_zero _ _
      · have heq : C87.formFrameCoeffPrependBar sys.L u I j K =
            fun w => wedgeSign K.1 j * sys.coeffIJ u I (MultiIdx.insert j K hj) w := by
          funext w
          change prependCoeff (q := r + 1) _ j K = _
          rw [prependCoeff_succ, formCoeffExt_of_notMem _ hj]
          rfl
        rw [heq]
        exact ft_gd_mul (ft_gd_of_contDiffOn isOpen_univ (Set.subset_univ _) (Set.mem_univ z) contDiffOn_const)
          (hc I (MultiIdx.insert j K hj))
    let c1 : PQForm n p r := PQForm.ofCoeff fun (I : MultiIdx n p) (K : MultiIdx n r) w =>
      (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
        (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
          conj (divLBar j (sys.Ψ w)) * C87.formFrameCoeffPrependBar sys.L u I j K w)
    have hc1_t : Filter.Tendsto c1 (𝓝[O ∩ S.Ω] z) (𝓝 (c1 z)) := by
      refine ft_tendsto_formFiber_of_coeff fun I K => ?_
      change Filter.Tendsto (fun w => (-1 : ℂ) ^ (p + 1) * ∑ j : Fin n,
          (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
            conj (divLBar j (sys.Ψ w)) * C87.formFrameCoeffPrependBar sys.L u I j K w))
        (𝓝[O ∩ S.Ω] z) (𝓝 _)
      refine Filter.Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun j _ => Filter.Tendsto.add ?_ ?_)
      · refine tendsto_finsetSum Finset.univ fun k _ => ?_
        have hLk : Filter.Tendsto (fun w => sys.L j w k) (𝓝[O ∩ S.Ω] z) (𝓝 (sys.L j z k)) :=
          ((((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) k).comp_continuousOn
            (sys.smooth_L j).continuousOn).continuousAt
            (sys.isOpen_Uc.mem_nhds hzUc)).tendsto).mono_left nhdsWithin_le_nhds
        obtain ⟨_, _, D, hD⟩ := hpre_gd I j K
        exact hLk.mul (ft_tendsto_dzLim S.isOpen_Ω Set.inter_subset_right hz.2 hΩV hD k)
      · have hdiv_c : ContinuousAt (fun w => conj (divLBar j (sys.Ψ w))) z := by
          have hc : ContinuousOn (fun w => conj (divLBar j (sys.Ψ w))) sys.Uc :=
            Complex.continuous_conj.comp_continuousOn
              ((ft_continuousOn_divLBar S sys j).comp sys.smooth_Ψ.continuousOn sys.mapsTo_Ψ)
          exact hc.continuousAt (sys.isOpen_Uc.mem_nhds hzUc)
        have hpre_c : Filter.Tendsto (C87.formFrameCoeffPrependBar sys.L u I j K) (𝓝[O ∩ S.Ω] z)
            (𝓝 (C87.formFrameCoeffPrependBar sys.L u I j K z)) :=
          (hpre_gd I j K).2.1
        exact (hdiv_c.tendsto.mono_left nhdsWithin_le_nhds).mul hpre_c
    have hof_c1_t : Filter.Tendsto (sys.ofCoeff c1) (𝓝[O ∩ S.Ω] z) (𝓝 (sys.ofCoeff c1 z)) :=
      ft_tendsto_ofCoeff S sys hzUc hc1_t
    have he1_t : Filter.Tendsto (E1Star u) (𝓝[O ∩ S.Ω] z) (𝓝 (E1Star u z)) := by
      let c2 : PQForm n p r := PQForm.ofCoeff fun I K w =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ u I' J' w
      have hc2_t : Filter.Tendsto c2 (𝓝[O ∩ S.Ω] z) (𝓝 (c2 z)) := by
        refine ft_tendsto_formFiber_of_coeff fun I K => ?_
        change Filter.Tendsto (fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
            conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w) * sys.coeffIJ u I' J' w)
          (𝓝[O ∩ S.Ω] z) (𝓝 _)
        refine tendsto_finsetSum Finset.univ fun I' _ => tendsto_finsetSum Finset.univ fun J' _ => ?_
        have hbc : ContinuousAt (fun w => conj (sys.coeffIJ (S.dbar (basisPred I K)) I' J' w)) z :=
          (Complex.continuous_conj.comp_continuousOn
            (ft_contDiffOn_dbar_basisForm S sys I K I' J').continuousOn).continuousAt
            (sys.isOpen_Uc.mem_nhds hzUc)
        exact (hbc.tendsto.mono_left nhdsWithin_le_nhds).mul (hc I' J').2.1
      exact ft_tendsto_ofCoeff S sys hzUc hc2_t
    exact hof_c1_t.add he1_t
  exact tendsto_nhds_unique (ht_v.congr' heq_open) ht_th

private lemma ft_vartheta_eq_thetaFormula_bdry (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (q - 1)) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Star (u : PQForm n p q) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j z k * dzLim S.Ω k f z
    let thetaFormula (u : PQForm n p q) : PQForm n p (q - 1) :=
      fun z =>
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
          E1Star u z
    ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
        ∀ z ∈ O ∩ closure S.Ω, S.vartheta u z = thetaFormula u z := by
  cases q with
  | zero =>
    intro basisPred E1Star divLBar Lhol thetaFormula O _ _ u _ z _
    rw [S.vartheta_zero_deg u]
    exact (ft_thetaFormula_zero_deg S sys u z).symm
  | succ r =>
    intro basisPred E1Star divLBar Lhol thetaFormula O hO hO_sub u hu z hz
    exact ft_vartheta_eq_thetaFormula_bdry_succ S sys hbideg hO hO_sub u hu z hz

end FrameThetaHelpers

/-- [c83:aux:W9-green] Orthonormal-frame expression for the formal adjoint `ϑ_g u` and Green's identity `(∂̄ ϕ, u)_g = (ϕ, ϑ u)_g + (-1)^p ∑'_{I,K} ∫_{ℝ^{2n-1}} (a κ̃ ϕ̃_{IK} conj(ũ_{I,nK}))(x', 0) dx'` on open subsets `O ⊆ U_c`. -/
theorem frameTheta {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    let basisPred (I : MultiIdx n p) (K : MultiIdx n (q - 1)) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then 1 else 0)
    let E1Pred (ϕ : PQForm n p (q - 1)) : PQForm n p q :=
      fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        (sys.coeffIJ ϕ I K z) • S.dbarPred (basisPred I K) z
    let E1Star (u : PQForm n p q) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (basisPred I K)) I' J' z) * sys.coeffIJ u I' J' z)
    let divLBar (j : Fin n) (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => sys.bCoeff j i w * (sys.tildeKappa w : ℂ)) y
    let Lhol (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
      ∑ k : Fin n, sys.L j z k * dzLim S.Ω k f z
    let thetaFormula (u : PQForm n p q) : PQForm n p (q - 1) :=
      fun z =>
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              (Lhol j (C87.formFrameCoeffPrependBar sys.L u I j K) w +
                conj (divLBar j (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
          E1Star u z
    let tildePrependNormal (u : PQForm n p q) (I : MultiIdx n p) (K : MultiIdx n (q - 1))
        (y : C87.ChartSpace n) : ℂ :=
      open Classical in
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv y)
      else 0
    (∀ (ϕ : PQForm n p (q - 1)) (u : PQForm n p q), ∀ z ∈ sys.Uc,
      S.fiberInner z (E1Pred ϕ z) (u z) = S.fiberInner z (ϕ z) (E1Star u z)) ∧
    (∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ (u : PQForm n p q) (ϕ : PQForm n p (q - 1)),
        SmoothUpToBoundaryW9 S.Ω O u →
        SmoothUpToBoundaryW9 S.Ω O ϕ →
        (VanishesOutsideCompactInClosure S.Ω O u ∨
          VanishesOutsideCompactInClosure S.Ω O ϕ) →
        S.l2Inner (S.dbarPred ϕ) u =
          S.l2Inner ϕ (thetaFormula u) +
            koszulSign p *
              ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                ∫ x' : C87.TangentialSpace (2 * n - 1),
                  ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                    tildeCoeff sys ϕ I K (x', 0) *
                    conj (tildePrependNormal u I K (x', 0))) ∧
    (∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q,
        (ContDiffOn ℝ ∞ u O → ∀ z ∈ O, S.vartheta u z = thetaFormula u z) ∧
        (SmoothUpToBoundaryW9 S.Ω O u →
          ∀ z ∈ O ∩ closure S.Ω, S.vartheta u z = thetaFormula u z)) := by
  intro basisPred E1Pred E1Star divLBar Lhol thetaFormula tildePrependNormal
  have hE1_adj : ∀ (ϕ : PQForm n p (q - 1)) (u : PQForm n p q), ∀ z ∈ sys.Uc,
      S.fiberInner z (E1Pred ϕ z) (u z) = S.fiberInner z (ϕ z) (E1Star u z) :=
    fun ϕ u z hz => ft_e1Adj_ptwise S sys ϕ u hz
  have hgreen : ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ (u : PQForm n p q) (ϕ : PQForm n p (q - 1)),
        SmoothUpToBoundaryW9 S.Ω O u →
        SmoothUpToBoundaryW9 S.Ω O ϕ →
        (VanishesOutsideCompactInClosure S.Ω O u ∨
          VanishesOutsideCompactInClosure S.Ω O ϕ) →
        S.l2Inner (S.dbarPred ϕ) u =
          S.l2Inner ϕ (thetaFormula u) +
            koszulSign p *
              ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                ∫ x' : C87.TangentialSpace (2 * n - 1),
                  ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                    tildeCoeff sys ϕ I K (x', 0) *
                    conj (tildePrependNormal u I K (x', 0)) :=
    ft_green S sys hbideg
  have step6_open : ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, ContDiffOn ℝ ∞ u O → ∀ z ∈ O, S.vartheta u z = thetaFormula u z :=
    ft_vartheta_eq_thetaFormula_open S sys hbideg
  have step6_bdry : ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
        ∀ z ∈ O ∩ closure S.Ω, S.vartheta u z = thetaFormula u z :=
    ft_vartheta_eq_thetaFormula_bdry S sys hbideg
  exact ⟨hE1_adj, hgreen, fun {O} hO hO_sub u => ⟨step6_open hO hO_sub u, step6_bdry hO hO_sub u⟩⟩

end Catlin.C83.W9
