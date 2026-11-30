import Mathlib
import Catlin.C87.W5a.Forms

/-!
# Catlin.C87.W5a.Dbar

The classical `∂̄` operator on `(p,q)`-forms (Definition 15.5, Catlin 1987, p. 134):
* `dbarCoord u`: coordinate `∂̄` using ambient Wirtinger derivatives `dzbar`.
* `dbar S u`: boundary-aware `∂̄` on `S.Ω` (`[c87:def:W5-dbar]`), using `dzbarClosure S.Ω` so that
  for `u ∈ C^1(U ∩ Ω̄, Λ^{p,q})` (`u` possibly rough outside `Ω̄`), `dbar S u` agrees on `U ∩ Ω̄`
  with `dbarCoord` of any local `C^1` extension and lies in `C^0(U ∩ Ω̄, Λ^{p,q+1})`, while agreeing
  with `dbarCoord u` unconditionally on `S.Ω` and on any open set where `u` is `C^1`.
* `dbarPred S v`, `dbarCoordPred v`: degree `(p, q - 1) → (p, q)` companions that are definitionally
  (`rfl`) equal to `dbar S v` and `dbarCoord v` at `q = r + 1` and vanish at `q = 0`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section DbarOperators

variable {n p q : ℕ}

/-- Coordinate `∂̄` operator on `(p,q)`-forms using ambient `dzbar`:
`(dbarCoord u)^E_{I,J}(z) = (-1)^p ∑_{k ∈ J} ε(J; k) ∂̄_k u^E_{I, J \ {k}}(z)`.
At `q ≥ n`, `PQForm n p (q + 1)` is `{0}`, so `dbarCoord u = 0` automatically. -/
noncomputable def dbarCoord (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

/-- [c87:def:W5-dbar] Classical `∂̄` operator on `(p,q)`-forms on `Ω̄`:
for `u ∈ C^1(U ∩ Ω̄, Λ^{p,q})`,
`(∂̄ u)^E_{I,J} = (-1)^p ∑_{k ∈ J} ε(J; k) ∂̄_k u^E_{I, J \ {k}} ∈ C^0(U ∩ Ω̄)` for `q < n`,
and `∂̄ u = 0` for `q = n`. Derivatives on `bΩ` are evaluated via `dzbarClosure S.Ω`. -/
noncomputable def dbar (S : Setting n) (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

/-- Degree `(p, q - 1) → (p, q)` coordinate `∂̄`, definitionally equal to `dbarCoord` at `q = r + 1`
and `0` at `q = 0`. -/
noncomputable def dbarCoordPred (v : PQForm n p (q - 1)) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2)) z

/-- Degree `(p, q - 1) → (p, q)` boundary-aware `∂̄`, definitionally equal to `dbar` at `q = r + 1`
and `0` at `q = 0` (avoiding degree casts in `formalAdjoint` and `Dpq`). -/
noncomputable def dbarPred (S : Setting n) (v : PQForm n p (q - 1)) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbarClosure S.Ω k.1 (PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2)) z

@[simp] theorem dbarCoord_coeff (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n (q + 1))
    (z : Cn n) :
    PQForm.coeff (dbarCoord u) I J z =
      koszulSign p *
        ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z := rfl

@[simp] theorem dbar_coeff (S : Setting n) (u : PQForm n p q) (I : MultiIdx n p)
    (J : MultiIdx n (q + 1)) (z : Cn n) :
    PQForm.coeff (dbar S u) I J z =
      koszulSign p *
        ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 *
            dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z := rfl

@[simp] theorem dbarCoordPred_succ {r : ℕ} (v : PQForm n p r) :
    dbarCoordPred (q := r + 1) v = dbarCoord v := rfl

@[simp] theorem dbarPred_succ {r : ℕ} (S : Setting n) (v : PQForm n p r) :
    dbarPred (q := r + 1) S v = dbar S v := rfl

@[simp] theorem dbarCoordPred_zero_deg (v : PQForm n p (0 - 1)) :
    dbarCoordPred (q := 0) v = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  have hJ : J = default := Subsingleton.elim J default
  subst hJ
  change koszulSign p *
    (∑ k ∈ (default : MultiIdx n 0).1.attach,
      wedgeSign (default : MultiIdx n 0).1 k.1 *
        dzbar k.1 (PQForm.coeff v I (MultiIdx.erasePred default k.1 k.2)) z) = 0
  simp

@[simp] theorem dbarPred_zero_deg (S : Setting n) (v : PQForm n p (0 - 1)) :
    dbarPred (q := 0) S v = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  have hJ : J = default := Subsingleton.elim J default
  subst hJ
  change koszulSign p *
    (∑ k ∈ (default : MultiIdx n 0).1.attach,
      wedgeSign (default : MultiIdx n 0).1 k.1 *
        dzbarClosure S.Ω k.1 (PQForm.coeff v I (MultiIdx.erasePred default k.1 k.2)) z) = 0
  simp

/-- Top-degree vanishing: for `u : PQForm n p n`, `dbarCoord u = 0`. -/
@[simp] theorem dbarCoord_top (u : PQForm n p n) : dbarCoord u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_self n) (dbarCoord u)

/-- Top-degree vanishing (`c87:def:W5-dbar`): for `u : PQForm n p n`, `dbar S u = 0`. -/
@[simp] theorem dbar_top (S : Setting n) (u : PQForm n p n) : dbar S u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_self n) (dbar S u)

theorem dbar_eq_zero_of_le (S : Setting n) (hq : n ≤ q) (u : PQForm n p q) : dbar S u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_of_le hq) (dbar S u)

/-- On the open domain `S.Ω`, `dbar S u` agrees pointwise with `dbarCoord u` for every `u`. -/
theorem dbar_eq_dbarCoord_of_mem_open (S : Setting n) (u : PQForm n p q) {z : Cn n}
    (hz : z ∈ S.Ω) :
    dbar S u z = dbarCoord u z := by
  apply FormFiber.ext
  intro I J
  simp only [FormFiber.coeff, dbar, dbarCoord, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dzbarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]

theorem dbarPred_eq_dbarCoordPred_of_mem_open (S : Setting n) (v : PQForm n p (q - 1))
    {z : Cn n} (hz : z ∈ S.Ω) :
    dbarPred S v z = dbarCoordPred v z := by
  cases q with
  | zero => simp
  | succ r => exact dbar_eq_dbarCoord_of_mem_open S v hz

/-- If `g` is `C^1` on an open set `U'` and agrees with `u` on `U' ∩ closure S.Ω`, then
`dbar S u` agrees with `dbarCoord g` on `U' ∩ closure S.Ω`. -/
theorem dbar_eq_dbarCoord_of_ext (S : Setting n) {U' : Set (Cn n)} (hU' : IsOpen U')
    {u g : PQForm n p q} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g u (U' ∩ closure S.Ω)) :
    Set.EqOn (dbar S u) (dbarCoord g) (U' ∩ closure S.Ω) := by
  intro z hz
  apply FormFiber.ext
  intro I J
  have hgIJ : ∀ K : MultiIdx n q, ContDiffOn ℝ 1 (PQForm.coeff g I K) U' := fun K =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, K)
  have heqIJ : ∀ K : MultiIdx n q,
      Set.EqOn (PQForm.coeff g I K) (PQForm.coeff u I K) (U' ∩ closure S.Ω) := fun K w hw =>
    congrArg (fun f : FormFiber n p q => f (I, K)) (heq hw)
  simp only [FormFiber.coeff, dbar, dbarCoord, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dzbarClosure_eq_of_ext S.isOpen_Ω hU' (hgIJ _) (heqIJ _) k.1 hz.1 hz.2]

theorem dbarPred_eq_dbarCoordPred_of_ext (S : Setting n) {U' : Set (Cn n)} (hU' : IsOpen U')
    {v g : PQForm n p (q - 1)} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g v (U' ∩ closure S.Ω)) :
    Set.EqOn (dbarPred S v) (dbarCoordPred g) (U' ∩ closure S.Ω) := by
  cases q with
  | zero =>
    intro z _
    simp
  | succ r => exact dbar_eq_dbarCoord_of_ext S hU' hg heq

/-- Whenever `u` itself is `C^1` on an open set `U'`, `dbar S u z = dbarCoord u z` for all `z ∈ U'`. -/
theorem dbar_eq_dbarCoord_of_contDiffOn (S : Setting n) {U' : Set (Cn n)} (hU' : IsOpen U')
    {u : PQForm n p q} (hu : ContDiffOn ℝ 1 u U') {z : Cn n} (hz : z ∈ U') :
    dbar S u z = dbarCoord u z := by
  apply FormFiber.ext
  intro I J
  have huIJ : ∀ K : MultiIdx n q, ContDiffOn ℝ 1 (PQForm.coeff u I K) U' := fun K =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hu (I, K)
  simp only [FormFiber.coeff, dbar, dbarCoord, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dzbarClosure_eq_of_contDiffOn S.isOpen_Ω hU' (huIJ _) k.1 hz]

@[simp] theorem dbarCoord_zero : dbarCoord (0 : PQForm n p q) = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  change koszulSign p *
    (∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff (0 : PQForm n p q) I (MultiIdx.erase J k.1 k.2)) z) = 0
  have h0 : ∀ K : MultiIdx n q, PQForm.coeff (0 : PQForm n p q) I K = fun _ => 0 := fun _ => rfl
  simp [h0, dzbar, dzbarDir]

@[simp] theorem dbar_zero (S : Setting n) : dbar S (0 : PQForm n p q) = 0 := by
  funext z
  have h0 : (0 : PQForm n p q) = fun _ => 0 := rfl
  rw [h0, dbar_eq_dbarCoord_of_contDiffOn S isOpen_univ contDiffOn_const (Set.mem_univ z)]
  exact congrFun (dbarCoord_zero (n := n) (p := p) (q := q)) z

@[simp] theorem dbarPred_zero (S : Setting n) : dbarPred S (0 : PQForm n p (q - 1)) = 0 := by
  cases q with
  | zero => simp
  | succ r => exact dbar_zero S

/-- Smoothness of `dbarCoord` on open sets. -/
theorem contDiffOn_dbarCoord_zero_of_one {U' : Set (Cn n)} (hU' : IsOpen U') {g : PQForm n p q}
    (hg : ContDiffOn ℝ 1 g U') : ContDiffOn ℝ 0 (dbarCoord g) U' := by
  rw [show ContDiffOn ℝ 0 (dbarCoord g) U' ↔
      ∀ IJ : FormIdx n p (q + 1), ContDiffOn ℝ 0 (PQForm.coeff (dbarCoord g) IJ.1 IJ.2) U' from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have hgIJ : ∀ K : MultiIdx n q, ContDiffOn ℝ 1 (PQForm.coeff g I K) U' := fun K =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, K)
  have hdzbar : ∀ (k : Fin n) (K : MultiIdx n q),
      ContDiffOn ℝ 0 (dzbar k (PQForm.coeff g I K)) U' := by
    intro k K
    have hfderiv : ContinuousOn (fun z => fderiv ℝ (PQForm.coeff g I K) z) U' :=
      (hgIJ K).continuousOn_fderiv_of_isOpen hU' le_rfl
    have he1 : ContinuousOn (fun z => fderiv ℝ (PQForm.coeff g I K) z (Cn.e k)) U' :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e k)).continuous.comp_continuousOn hfderiv
    have he2 : ContinuousOn (fun z => fderiv ℝ (PQForm.coeff g I K) z (Complex.I • Cn.e k)) U' :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k)).continuous.comp_continuousOn hfderiv
    rw [contDiffOn_zero]
    have heq : dzbar k (PQForm.coeff g I K) =
        fun z => (1 / 2 : ℂ) * (fderiv ℝ (PQForm.coeff g I K) z (Cn.e k) +
          Complex.I * fderiv ℝ (PQForm.coeff g I K) z (Complex.I • Cn.e k)) := rfl
    rw [heq]
    exact continuousOn_const.mul (he1.add (continuousOn_const.mul he2))
  have hc : PQForm.coeff (dbarCoord g) I J =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z := rfl
  rw [hc]
  exact contDiffOn_const.mul
    (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hdzbar k.1 _))

theorem contDiffOn_dbarCoord_top {U' : Set (Cn n)} (hU' : IsOpen U') {g : PQForm n p q}
    (hg : ContDiffOn ℝ ∞ g U') : ContDiffOn ℝ ∞ (dbarCoord g) U' := by
  rw [PQForm.contDiffOn_iff_coeff] at hg ⊢
  intro I J
  have hc : PQForm.coeff (dbarCoord g) I J =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z := rfl
  rw [hc]
  exact contDiffOn_const.mul
    (ContDiffOn.sum fun k _ => contDiffOn_const.mul ((hg I _).dzbar hU' k.1))

/-- Regularity in `c87:def:W5-dbar`: for open `U`, if `u ∈ C^1(U ∩ Ω̄, Λ^{p,q})`, then
`dbar S u ∈ C^0(U ∩ Ω̄, Λ^{p,q+1})`. -/
theorem dbar_ckUpToBoundary_zero (S : Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} (hu : CkUpToBoundary 1 S.Ω U u) :
    CkUpToBoundary 0 S.Ω U (dbar S u) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hu
  let W := U ∩ U'
  have hW : IsOpen W := hU.inter hU'
  have hsubW : U ∩ closure S.Ω ⊆ W := fun z hz => ⟨hz.1, hsub hz⟩
  have heqW : Set.EqOn g u (W ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hd := dbar_eq_dbarCoord_of_ext S hW (hg.mono Set.inter_subset_right) heqW
  exact ⟨W, dbarCoord g, hW, hsubW,
    contDiffOn_dbarCoord_zero_of_one hW (hg.mono Set.inter_subset_right),
    fun z hz => (hd ⟨hsubW hz, hz.2⟩).symm⟩

theorem dbar_ckOnClosure_zero (S : Setting n) {u : PQForm n p q}
    (hu : CkOnClosure 1 S.Ω u) : CkOnClosure 0 S.Ω (dbar S u) :=
  dbar_ckUpToBoundary_zero S isOpen_univ hu

theorem dbarPred_ckOnClosure_zero (S : Setting n) {v : PQForm n p (q - 1)}
    (hv : CkOnClosure 1 S.Ω v) : CkOnClosure 0 S.Ω (dbarPred S v) := by
  cases q with
  | zero =>
    rw [dbarPred_zero_deg]
    exact CkUpToBoundary.zero 0 S.Ω Set.univ
  | succ r => exact dbar_ckOnClosure_zero S hv

/-- Smoothness preservation: for open `U`, if `u ∈ C^∞(U ∩ Ω̄, Λ^{p,q})`, then
`dbar S u ∈ C^∞(U ∩ Ω̄, Λ^{p,q+1})`. -/
theorem dbar_smoothUpToBoundary (S : Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} (hu : SmoothUpToBoundary S.Ω U u) :
    SmoothUpToBoundary S.Ω U (dbar S u) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hu
  let W := U ∩ U'
  have hW : IsOpen W := hU.inter hU'
  have hsubW : U ∩ closure S.Ω ⊆ W := fun z hz => ⟨hz.1, hsub hz⟩
  have heqW : Set.EqOn g u (W ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hg1 : ContDiffOn ℝ 1 g W := (hg.mono Set.inter_subset_right).of_le (by simp)
  have hd := dbar_eq_dbarCoord_of_ext S hW hg1 heqW
  exact ⟨W, dbarCoord g, hW, hsubW,
    contDiffOn_dbarCoord_top hW (hg.mono Set.inter_subset_right),
    fun z hz => (hd ⟨hsubW hz, hz.2⟩).symm⟩

theorem dbar_smoothOnClosure (S : Setting n) {u : PQForm n p q}
    (hu : SmoothOnClosure S.Ω u) : SmoothOnClosure S.Ω (dbar S u) :=
  dbar_smoothUpToBoundary S isOpen_univ hu

theorem dbarPred_smoothOnClosure (S : Setting n) {v : PQForm n p (q - 1)}
    (hv : SmoothOnClosure S.Ω v) : SmoothOnClosure S.Ω (dbarPred S v) := by
  cases q with
  | zero =>
    rw [dbarPred_zero_deg]
    exact SmoothOnClosure.zero S.Ω
  | succ r => exact dbar_smoothOnClosure S hv

end DbarOperators

end Catlin.C87
