import Catlin.C83.W9a.AdmissibleSystem
import Catlin.C83.W9a.BidegreeParameter
import Catlin.Standard.Holomorphic.ExteriorCalculus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate BigOperators Topology
open Catlin

namespace Catlin.C83.W9

section FrameDbarHelpers

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic

variable {n p q : ℕ}

private theorem fd_det_ne_zero {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) : (frameMatrix fun a => sys.L a z).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private theorem fd_sum_dite (L : Finset (Fin n)) (F : (j : Fin n) → j ∈ L → ℂ) :
    (∑ j : Fin n, if hj : j ∈ L then F j hj else 0) = ∑ j ∈ L.attach, F j.1 j.2 := by
  rw [← Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => dif_neg hj)]
  rw [← Finset.sum_attach L]
  exact Finset.sum_congr rfl fun x _ => dif_pos x.2

private theorem fd_frameCoeff_sum {α : Type*} (Lv : Fin n → Cn n) (s : Finset α)
    (g : α → FormFiber n p q) :
    frameCoeff Lv (∑ x ∈ s, g x) = ∑ x ∈ s, frameCoeff Lv (g x) :=
  exteriorMap_sum _ _ s g

private theorem fd_frameCoeff_smul (Lv : Fin n → Cn n) (c : ℂ) (f : FormFiber n p q) :
    frameCoeff Lv (c • f) = c • frameCoeff Lv f :=
  exteriorMap_smul _ _ c f

private theorem fd_frameCoeff_add (Lv : Fin n → Cn n) (f g : FormFiber n p q) :
    frameCoeff Lv (f + g) = frameCoeff Lv f + frameCoeff Lv g :=
  exteriorMap_add _ _ f g

private theorem fd_frameCoeff_zero (Lv : Fin n → Cn n) :
    frameCoeff Lv (0 : FormFiber n p q) = 0 := by
  simpa using fd_frameCoeff_smul Lv (0 : ℂ) (0 : FormFiber n p q)

/-- Coefficient expansion of `frameCoeff` in the Euclidean basis. -/
private theorem fd_coeff_frameCoeff (Lv : Fin n → Cn n) (f : FormFiber n p q)
    (I : MultiIdx n p) (L : MultiIdx n q) :
    FormFiber.coeff (frameCoeff Lv f) I L =
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, FormFiber.coeff f I' J' *
        FormFiber.coeff (frameCoeff Lv (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I L := by
  conv_lhs => rw [formFiber_eq_sum_single f]
  rw [fd_frameCoeff_sum, coeff_sum_finset]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [fd_frameCoeff_sum, coeff_sum_finset]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [fd_frameCoeff_smul, FormFiber.coeff_smul]

private theorem fd_contDiffOn_m {S : Setting n} (sys : AdmissibleSystem S)
    (I' I : MultiIdx n p) (J' L : MultiIdx n q) :
    ContDiffOn ℝ ∞ (fun w => FormFiber.coeff (frameCoeff (fun a => sys.L a w)
      (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I L) sys.Uc := by
  have h := C87.contDiffOn_formFrameCoeff (k := ∞) (W := sys.Uc) (L := sys.L) sys.smooth_L
    (g := fun _ => (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) contDiffOn_const
  exact (PQForm.contDiffOn_iff_coeff _ _).mp h I L

private theorem fd_dzbar_congr {U : Set (Cn n)} (hU : IsOpen U) {f g : Cn n → ℂ}
    (heq : Set.EqOn f g U) {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    dzbar k f z = dzbar k g z := by
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) heq
  simp only [dzbar, dzbarDir, hev.fderiv_eq]

private theorem fd_dbarCoord_congr {U : Set (Cn n)} (hU : IsOpen U) {u v : PQForm n p q}
    (heq : Set.EqOn u v U) {z : Cn n} (hz : z ∈ U) : dbarCoord u z = dbarCoord v z := by
  apply FormFiber.ext
  intro I J
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z =
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (MultiIdx.erase J k.1 k.2)) z
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [fd_dzbar_congr hU (g := PQForm.coeff v I (MultiIdx.erase J k.1 k.2))
    (fun w hw => by simp only [PQForm.coeff_apply, heq hw]) hz]

private theorem fd_dbar_eq_dbarCoord (S : Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u U) {z : Cn n} (hz : z ∈ U) :
    S.dbar u z = dbarCoord u z := by
  apply FormFiber.ext
  intro I J
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z =
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [dzbarLim_eq_of_contDiffOn S.isOpen_Ω hU
    (((PQForm.contDiffOn_iff_coeff u U).mp hu _ _).of_le (by simp)) k.1 hz]

private theorem fd_basisForm_eq {S : Setting n} (sys : AdmissibleSystem S) (I : MultiIdx n p)
    (J : MultiIdx n q) {w : Cn n} (hw : w ∈ sys.Uc) :
    sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then (1 : ℂ) else 0) w =
      wedgeBasisElem (Standard.Algebra.dualCoframeAt fun a => sys.L a w) I J := by
  rw [(isDualCoframeAt_dualCoframeAt (fd_det_ne_zero sys hw)).wedgeBasisElem_eq_ofFrameCoeff]
  change ofFrameCoeff (fun a => sys.L a w) _ = _
  congr 1
  apply FormFiber.ext
  intro I' J'
  rw [coeff_single_formIdx]
  rfl

private theorem fd_dbar_basisForm (S : Setting n) (sys : AdmissibleSystem S) (I : MultiIdx n p)
    (J : MultiIdx n q) {w : Cn n} (hw : w ∈ sys.Uc) :
    S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then (1 : ℂ) else 0)) w =
      dbarCoord (fun v => wedgeBasisElem (Standard.Algebra.dualCoframeAt fun a => sys.L a v) I J) w := by
  have hβ := contDiffOn_wedgeBasisElem_dualCoframe (U := sys.Uc) (p := p) (q := q) sys.smooth_L
    (fun z hz => fd_det_ne_zero sys hz) I J
  have heq : Set.EqOn
      (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then (1 : ℂ) else 0))
      (fun v => wedgeBasisElem (Standard.Algebra.dualCoframeAt fun a => sys.L a v) I J) sys.Uc :=
    fun v hv => fd_basisForm_eq sys I J hv
  rw [fd_dbar_eq_dbarCoord S sys.isOpen_Uc (hβ.congr heq) hw]
  exact fd_dbarCoord_congr sys.isOpen_Uc heq hw

/-- Steps 1–5 and 7 (coefficient form) on an open set where `u` is smooth. -/
private theorem fd_coeff_open (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)}
    (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O)
    {z : Cn n} (hz : z ∈ O) (I : MultiIdx n p) (L : MultiIdx n (q + 1)) :
    sys.coeffIJ (S.dbar u) I L z =
      koszulSign p *
        (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
          (sys.L j.1).applyBar (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z) +
      sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L z := by
  have hdecomp := dbarCoord_frame_decomp hO (fun a => (sys.smooth_L a).mono hO_sub)
    (fun w hw => fd_det_ne_zero sys (hO_sub hw)) (hu.of_le (by simp)) hz
  dsimp only at hdecomp
  show FormFiber.coeff (frameCoeff (fun a => sys.L a z) (S.dbar u z)) I L =
    _ + FormFiber.coeff (frameCoeff (fun a => sys.L a z)
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J z) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) z)) I L
  rw [fd_dbar_eq_dbarCoord S hO hu hz, hdecomp]
  simp only [fd_dbar_basisForm S sys (hw := hO_sub hz)]
  rw [fd_frameCoeff_add, frameCoeff_ofFrameCoeff (fd_det_ne_zero sys (hO_sub hz)),
    FormFiber.coeff_add]
  congr 1
  rw [coeff_sum_finset]
  simp_rw [wedgeZeroOne_basis_eq, FormFiber.coeff_ofCoeff]
  rw [fd_sum_dite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl

end FrameDbarHelpers

section FrameDbarAlgebra

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic

variable {n p q : ℕ}

/-- Frame coefficients of `ω_I ∧ ω̄_j ∧ ω̄_J` (Step 6). -/
private theorem fd_coeff_omegaWedge_one {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) (I : MultiIdx n p) (J : MultiIdx n q) (j : Fin n)
    (I₀ : MultiIdx n p) (L : MultiIdx n (q + 1)) :
    FormFiber.coeff (frameCoeff (fun b => sys.L b z)
      (open Classical in
        if hj : j ∈ J.1 then (0 : FormFiber n p (q + 1))
        else sys.ofCoeff (PQForm.ofCoeff fun I' L' _ =>
          if I' = I ∧ L' = MultiIdx.insert j J hj then
            wedgeSign (MultiIdx.insert j J hj).1 j
          else 0) z)) I₀ L =
      (open Classical in
        if hj : j ∈ J.1 then (0 : ℂ)
        else if I₀ = I ∧ L = MultiIdx.insert j J hj then
          wedgeSign (MultiIdx.insert j J hj).1 j
        else 0) := by
  by_cases hj : j ∈ J.1
  · rw [dif_pos hj, dif_pos hj, fd_frameCoeff_zero]
    rfl
  · rw [dif_neg hj, dif_neg hj]
    change FormFiber.coeff (frameCoeff (fun b => sys.L b z)
      (ofFrameCoeff (fun b => sys.L b z) _)) I₀ L = _
    rw [frameCoeff_ofFrameCoeff (fd_det_ne_zero sys hz)]
    rfl

/-- Steps 6–7: reindexing `(j, J) ↦ (j, L \ {j})`. -/
private theorem fd_coeff_omegaWedge {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) (a : MultiIdx n p → MultiIdx n q → Fin n → ℂ)
    (I₀ : MultiIdx n p) (L : MultiIdx n (q + 1)) :
    FormFiber.coeff (frameCoeff (fun b => sys.L b z)
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n, a I J j •
        (open Classical in
          if hj : j ∈ J.1 then (0 : FormFiber n p (q + 1))
          else sys.ofCoeff (PQForm.ofCoeff fun I' L' _ =>
            if I' = I ∧ L' = MultiIdx.insert j J hj then
              wedgeSign (MultiIdx.insert j J hj).1 j
            else 0) z))) I₀ L =
      ∑ j ∈ L.1.attach, wedgeSign L.1 j.1 * a I₀ (MultiIdx.erase L j.1 j.2) j.1 := by
  classical
  simp only [fd_frameCoeff_sum, coeff_sum_finset, fd_frameCoeff_smul, FormFiber.coeff_smul,
    fd_coeff_omegaWedge_one sys hz]
  rw [Fintype.sum_eq_single I₀ (fun I hI => by
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ J.1
    · rw [dif_pos hj, mul_zero]
    · rw [dif_neg hj, if_neg (fun h => hI h.1.symm), mul_zero])]
  rw [Finset.sum_comm,
    ← fd_sum_dite L.1 (fun j hj => wedgeSign L.1 j * a I₀ (MultiIdx.erase L j hj) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjL : j ∈ L.1
  · rw [dif_pos hjL]
    have hnot : j ∉ (MultiIdx.erase L j hjL).1 := MultiIdx.notMem_erase L j hjL
    rw [Fintype.sum_eq_single (MultiIdx.erase L j hjL) (fun J hJ => by
      by_cases hj : j ∈ J.1
      · rw [dif_pos hj, mul_zero]
      · rw [dif_neg hj, if_neg, mul_zero]
        rintro ⟨-, hL⟩
        apply hJ
        apply MultiIdx.ext
        rw [MultiIdx.coe_erase, hL, MultiIdx.coe_insert, Finset.erase_insert hj])]
    rw [dif_neg hnot, if_pos ⟨rfl, (MultiIdx.insert_erase L j hjL).symm⟩]
    simp only [MultiIdx.insert_erase]
    ring
  · rw [dif_neg hjL]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hj : j ∈ J.1
    · rw [dif_pos hj, mul_zero]
    · rw [dif_neg hj, if_neg, mul_zero]
      rintro ⟨-, hL⟩
      apply hjL
      rw [hL]
      exact MultiIdx.mem_insert_self j J hj

/-- Step 7 ⇒ first formula: the coefficient identity determines the form (uniqueness of
coefficients in the basis `ω_I ∧ ω̄_L`). -/
private theorem fd_clause1 {S : Setting n} (sys : AdmissibleSystem S) {z : Cn n}
    (hz : z ∈ sys.Uc) (op : Fin n → (Cn n → ℂ) → ℂ) (u : PQForm n p q)
    (X E : FormFiber n p (q + 1))
    (h : ∀ (I : MultiIdx n p) (L : MultiIdx n (q + 1)),
      FormFiber.coeff (frameCoeff (fun b => sys.L b z) X) I L =
        koszulSign p *
          (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
            op j.1 (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2))) +
        FormFiber.coeff (frameCoeff (fun b => sys.L b z) E) I L) :
    X = koszulSign p •
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
          op j (sys.coeffIJ u I J) •
            (open Classical in
              if hj : j ∈ J.1 then (0 : FormFiber n p (q + 1))
              else sys.ofCoeff (PQForm.ofCoeff fun I' L' _ =>
                if I' = I ∧ L' = MultiIdx.insert j J hj then
                  wedgeSign (MultiIdx.insert j J hj).1 j
                else 0) z)) + E := by
  have hinj : ∀ Y₁ Y₂ : FormFiber n p (q + 1),
      frameCoeff (fun b => sys.L b z) Y₁ = frameCoeff (fun b => sys.L b z) Y₂ → Y₁ = Y₂ := by
    intro Y₁ Y₂ hY
    rw [← ofFrameCoeff_frameCoeff (fd_det_ne_zero sys hz) Y₁, hY,
      ofFrameCoeff_frameCoeff (fd_det_ne_zero sys hz)]
  apply hinj
  apply FormFiber.ext
  intro I L
  rw [h, fd_frameCoeff_add, fd_frameCoeff_smul, FormFiber.coeff_add, FormFiber.coeff_smul,
    fd_coeff_omegaWedge sys hz (fun I J j => op j (sys.coeffIJ u I J))]

end FrameDbarAlgebra

section FrameDbarBoundary

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic Filter

variable {n p q : ℕ}

/-- Regularity package along `𝓝[V] z`: differentiable on `V`, continuous along `V` at `z`, and
`fderiv` has a limit along `V` at `z`. -/
private def FdGood (V : Set (Cn n)) (z : Cn n) (f : Cn n → ℂ) : Prop :=
  (∀ w ∈ V, DifferentiableAt ℝ f w) ∧ Tendsto f (𝓝[V] z) (𝓝 (f z)) ∧
    ∃ D : Cn n →L[ℝ] ℂ, Tendsto (fderiv ℝ f) (𝓝[V] z) (𝓝 D)

private theorem fdGood_of_contDiffOn {V U : Set (Cn n)} {z : Cn n} (hU : IsOpen U) (hVU : V ⊆ U)
    (hz : z ∈ U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) : FdGood V z f := by
  have hfc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  refine ⟨fun w hw => (hf.differentiableOn (by simp) w (hVU hw)).differentiableAt
      (hU.mem_nhds (hVU hw)), ?_, fderiv ℝ f z, ?_⟩
  · exact ((hf.continuousOn.continuousAt (hU.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds
  · exact ((hfc.continuousAt (hU.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds

private theorem FdGood.mul {V : Set (Cn n)} {z : Cn n} (hV : IsOpen V) {f g : Cn n → ℂ}
    (hf : FdGood V z f) (hg : FdGood V z g) : FdGood V z (fun w => f w * g w) := by
  obtain ⟨hfd, hfc, Df, hDf⟩ := hf
  obtain ⟨hgd, hgc, Dg, hDg⟩ := hg
  refine ⟨fun w hw => (hfd w hw).mul (hgd w hw), hfc.mul hgc, f z • Dg + g z • Df, ?_⟩
  have hev : (fun w => f w • fderiv ℝ g w + g w • fderiv ℝ f w) =ᶠ[𝓝[V] z]
      fderiv ℝ (fun w => f w * g w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (((hfd w hw).hasFDerivAt.mul (hgd w hw).hasFDerivAt).fderiv).symm
  exact ((hfc.smul hDg).add (hgc.smul hDf)).congr' hev

private theorem FdGood.sum {V : Set (Cn n)} {z : Cn n} {ι : Type*} (s : Finset ι)
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, FdGood V z (F i)) :
    FdGood V z (fun w => ∑ i ∈ s, F i w) := by
  classical
  choose hd hc D hD using hF
  refine ⟨fun w hw => ?_, ?_, ∑ i ∈ s.attach, D i.1 i.2, ?_⟩
  · exact DifferentiableAt.fun_sum fun i hi => hd i hi w hw
  · exact tendsto_finset_sum s fun i hi => hc i hi
  · have hev : (fun w => ∑ i ∈ s.attach, fderiv ℝ (F i.1) w) =ᶠ[𝓝[V] z]
        fderiv ℝ (fun w => ∑ i ∈ s, F i w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [fderiv_fun_sum (fun i hi => hd i hi w hw)]
      exact Finset.sum_attach s (fun i => fderiv ℝ (F i) w)
    exact (tendsto_finset_sum s.attach fun i _ => hD i.1 i.2).congr' hev

/-- `∂̄_k` via `fderivLim` is continuous along `V ⊆ Ω` at `z ∈ Ω̄` when `fderiv f` has a limit. -/
private theorem fd_tendsto_dzbarLim {Ω V : Set (Cn n)} (hΩ : IsOpen Ω) (hVΩ : V ⊆ Ω) {z : Cn n}
    (hzcl : z ∈ closure Ω) (hΩV : 𝓝[V] z = 𝓝[Ω] z) {f : Cn n → ℂ} {D : Cn n →L[ℝ] ℂ}
    (ht : Tendsto (fderiv ℝ f) (𝓝[V] z) (𝓝 D)) (k : Fin n) :
    Tendsto (fun w => dzbarLim Ω k f w) (𝓝[V] z) (𝓝 (dzbarLim Ω k f z)) := by
  have hD : fderivLim Ω f z = D := fderivLim_eq_of_tendsto hzcl (hΩV ▸ ht)
  have hev : (fun w => (1 / 2 : ℂ) * (fderiv ℝ f w (Cn.e k) +
      Complex.I * fderiv ℝ f w (Complex.I • Cn.e k))) =ᶠ[𝓝[V] z]
      fun w => dzbarLim Ω k f w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [dzbarLim, fderivLim_eq_of_mem_open hΩ f (hVΩ hw)]
  have hval : dzbarLim Ω k f z =
      (1 / 2 : ℂ) * (D (Cn.e k) + Complex.I * D (Complex.I • Cn.e k)) := by
    simp only [dzbarLim, hD]
  rw [hval]
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun w => fderiv ℝ f w (Cn.e k)) (𝓝[V] z) (𝓝 (D (Cn.e k))) :=
    ((ContinuousLinearMap.apply ℝ ℂ (Cn.e k)).continuous.tendsto D).comp ht
  have h2 : Tendsto (fun w => fderiv ℝ f w (Complex.I • Cn.e k)) (𝓝[V] z)
      (𝓝 (D (Complex.I • Cn.e k))) :=
    ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k)).continuous.tendsto D).comp ht
  exact (h1.add (h2.const_mul Complex.I)).const_mul _

/-- Euclidean coefficients of `u ∈ C^∞(O ∩ Ω̄)` are `FdGood` along `O ∩ Ω`. -/
private theorem fd_good_coeff {Ω O : Set (Cn n)} (hO : IsOpen O) (hΩ : IsOpen Ω)
    {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 Ω O u) {z : Cn n} (hz : z ∈ O ∩ closure Ω)
    (I : MultiIdx n p) (J : MultiIdx n q) : FdGood (O ∩ Ω) z (PQForm.coeff u I J) := by
  let Pr : FormFiber n p q →L[ℝ] ℂ :=
    (EuclideanSpace.proj ((I, J) : FormIdx n p q) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ
  have hPr : PQForm.coeff u I J = fun w => Pr (u w) := rfl
  have hVsub : O ∩ Ω ⊆ O ∩ closure Ω := Set.inter_subset_inter_right O subset_closure
  have hV : IsOpen (O ∩ Ω) := hO.inter hΩ
  have hsm : ContDiffOn ℝ ∞ u (O ∩ Ω) := hu.contDiffOn_inter
  have hdiff : ∀ w ∈ O ∩ Ω, DifferentiableAt ℝ u w := fun w hw =>
    (hsm.differentiableOn (by simp) w hw).differentiableAt (hV.mem_nhds hw)
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := (hu 1).2.2 1 le_rfl le_rfl
  let Dl : Cn n → (Cn n →L[ℝ] FormFiber n p q) := fun x =>
    continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (Dm x)
  have hDl : ∀ w ∈ O ∩ Ω, Dl w = fderiv ℝ u w := by
    intro w hw
    ext1 v
    simp only [Dl, continuousMultilinearCurryFin1_apply, hDm_eq w hw, iteratedFDeriv_one_apply]
    rfl
  have hDl_t : Tendsto Dl (𝓝[O ∩ Ω] z) (𝓝 (Dl z)) := by
    have h0 : Tendsto Dm (𝓝[O ∩ Ω] z) (𝓝 (Dm z)) :=
      ((hDm_cont z hz).mono hVsub).tendsto
    exact ((continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q)).continuous.tendsto
      (Dm z)).comp h0
  rw [hPr]
  refine ⟨fun w hw => Pr.differentiableAt.comp w (hdiff w hw), ?_, Pr.comp (Dl z), ?_⟩
  · exact (Pr.continuous.tendsto (u z)).comp ((hu.continuousOn z hz).mono hVsub).tendsto
  · have hev : (fun w => Pr.comp (Dl w)) =ᶠ[𝓝[O ∩ Ω] z] fderiv ℝ (fun w => Pr (u w)) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hDl w hw]
      exact ((Pr.hasFDerivAt.comp w (hdiff w hw).hasFDerivAt).fderiv).symm
    exact (((ContinuousLinearMap.compL ℝ (Cn n) (FormFiber n p q) ℂ Pr).continuous.tendsto
      (Dl z)).comp hDl_t).congr' hev

end FrameDbarBoundary

section FrameDbarBoundaryMain

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic Filter

variable {n p q : ℕ}

/-- The coefficient formula up to the boundary, by passing to the limit from `O ∩ Ω`. -/
private theorem fd_coeff_bdry (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)}
    (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) {u : PQForm n p q}
    (hu : SmoothUpToBoundaryW9 S.Ω O u) {z : Cn n} (hz : z ∈ O ∩ closure S.Ω)
    (I : MultiIdx n p) (L : MultiIdx n (q + 1)) :
    sys.coeffIJ (S.dbar u) I L z =
      koszulSign p *
        (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
          (∑ k : Fin n, conj (sys.L j.1 z k) *
            dzbarLim S.Ω k (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z)) +
      sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L z := by
  have hV : IsOpen (O ∩ S.Ω) := hO.inter S.isOpen_Ω
  have hVU : O ∩ S.Ω ⊆ sys.Uc := fun w hw => hO_sub hw.1
  have hVΩ : O ∩ S.Ω ⊆ S.Ω := Set.inter_subset_right
  have hzUc : z ∈ sys.Uc := hO_sub hz.1
  have hΩV : 𝓝[O ∩ S.Ω] z = 𝓝[S.Ω] z :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1))
  have hne : (𝓝[O ∩ S.Ω] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hO.inter_closure hz)
  have hsm : ContDiffOn ℝ ∞ u (O ∩ S.Ω) := hu.contDiffOn_inter
  have hm : ∀ (I' I₀ : MultiIdx n p) (J' L₀ : MultiIdx n q), FdGood (O ∩ S.Ω) z
      (fun w => FormFiber.coeff (frameCoeff (fun a => sys.L a w)
        (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I₀ L₀) :=
    fun I' I₀ J' L₀ => fdGood_of_contDiffOn sys.isOpen_Uc hVU hzUc (fd_contDiffOn_m sys I' I₀ J' L₀)
  have hm' : ∀ (I' I₀ : MultiIdx n p) (J' L₀ : MultiIdx n (q + 1)), FdGood (O ∩ S.Ω) z
      (fun w => FormFiber.coeff (frameCoeff (fun a => sys.L a w)
        (EuclideanSpace.single (I', J') 1 : FormFiber n p (q + 1))) I₀ L₀) :=
    fun I' I₀ J' L₀ => fdGood_of_contDiffOn sys.isOpen_Uc hVU hzUc (fd_contDiffOn_m sys I' I₀ J' L₀)
  have hc : ∀ (I₀ : MultiIdx n p) (K : MultiIdx n q), FdGood (O ∩ S.Ω) z (sys.coeffIJ u I₀ K) := by
    intro I₀ K
    have heq : sys.coeffIJ u I₀ K = fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' w * FormFiber.coeff (frameCoeff (fun a => sys.L a w)
          (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I₀ K := by
      funext w
      exact fd_coeff_frameCoeff (fun a => sys.L a w) (u w) I₀ K
    rw [heq]
    exact FdGood.sum (F := fun I' w => ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' w * FormFiber.coeff (frameCoeff (fun a => sys.L a w)
          (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I₀ K) Finset.univ
      fun I' _ => FdGood.sum (F := fun J' w =>
        PQForm.coeff u I' J' w * FormFiber.coeff (frameCoeff (fun a => sys.L a w)
          (EuclideanSpace.single (I', J') 1 : FormFiber n p q)) I₀ K) Finset.univ
      fun J' _ => (fd_good_coeff hO S.isOpen_Ω hu hz I' J').mul hV (hm I' I₀ J' K)
  -- left-hand side
  have hLHS : Tendsto (fun w => sys.coeffIJ (S.dbar u) I L w) (𝓝[O ∩ S.Ω] z)
      (𝓝 (sys.coeffIJ (S.dbar u) I L z)) := by
    have heq : ∀ w, sys.coeffIJ (S.dbar u) I L w =
        ∑ I' : MultiIdx n p, ∑ L' : MultiIdx n (q + 1),
          (koszulSign p * ∑ k ∈ L'.1.attach, wedgeSign L'.1 k.1 *
            dzbarLim S.Ω k.1 (PQForm.coeff u I' (MultiIdx.erase L' k.1 k.2)) w) *
          FormFiber.coeff (frameCoeff (fun a => sys.L a w)
            (EuclideanSpace.single (I', L') 1 : FormFiber n p (q + 1))) I L :=
      fun w => fd_coeff_frameCoeff (fun a => sys.L a w) (S.dbar u w) I L
    simp only [heq]
    refine tendsto_finset_sum _ fun I' _ => tendsto_finset_sum _ fun L' _ => ?_
    refine Tendsto.mul (Tendsto.const_mul _ (tendsto_finset_sum _ fun k _ =>
      Tendsto.const_mul _ ?_)) (hm' I' I L' L).2.1
    obtain ⟨-, -, D, hD⟩ := fd_good_coeff hO S.isOpen_Ω hu hz I' (MultiIdx.erase L' k.1 k.2)
    exact fd_tendsto_dzbarLim S.isOpen_Ω hVΩ hz.2 hΩV hD k.1
  -- the `L̄_j` terms
  have hLk : ∀ (j k : Fin n), Tendsto (fun w => conj (sys.L j w k)) (𝓝[O ∩ S.Ω] z)
      (𝓝 (conj (sys.L j z k))) := by
    intro j k
    have h1 : Tendsto (sys.L j) (𝓝[O ∩ S.Ω] z) (𝓝 (sys.L j z)) :=
      ((sys.smooth_L j).continuousOn.continuousAt (sys.isOpen_Uc.mem_nhds hzUc)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ((Complex.continuous_conj.comp
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).continuous).tendsto _).comp h1
  have hLbar : ∀ (j : Fin n) (K : MultiIdx n q), Tendsto
      (fun w => ∑ k : Fin n, conj (sys.L j w k) * dzbarLim S.Ω k (sys.coeffIJ u I K) w)
      (𝓝[O ∩ S.Ω] z)
      (𝓝 (∑ k : Fin n, conj (sys.L j z k) * dzbarLim S.Ω k (sys.coeffIJ u I K) z)) := by
    intro j K
    obtain ⟨-, -, D, hD⟩ := hc I K
    exact tendsto_finset_sum _ fun k _ =>
      (hLk j k).mul (fd_tendsto_dzbarLim S.isOpen_Ω hVΩ hz.2 hΩV hD k)
  -- the zero-order term
  have hbas : ∀ (I₁ : MultiIdx n p) (J₁ : MultiIdx n q) (I' : MultiIdx n p)
      (L' : MultiIdx n (q + 1)), Tendsto
      (fun w => FormFiber.coeff (S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I₁ ∧ J' = J₁ then (1 : ℂ) else 0)) w) I' L') (𝓝[O ∩ S.Ω] z)
      (𝓝 (FormFiber.coeff (S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I₁ ∧ J' = J₁ then (1 : ℂ) else 0)) z) I' L')) := by
    intro I₁ J₁ I' L'
    have hβ := contDiffOn_dbarCoord_top sys.isOpen_Uc
      (contDiffOn_wedgeBasisElem_dualCoframe (U := sys.Uc) (p := p) (q := q) sys.smooth_L
        (fun z hz => fd_det_ne_zero sys hz) I₁ J₁)
    have hβc := ((PQForm.contDiffOn_iff_coeff _ _).mp hβ I' L').continuousOn
    have hev : (PQForm.coeff (dbarCoord fun v =>
        wedgeBasisElem (Standard.Algebra.dualCoframeAt fun a => sys.L a v) I₁ J₁) I' L') =ᶠ[𝓝 z]
        fun w => FormFiber.coeff (S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I₁ ∧ J' = J₁ then (1 : ℂ) else 0)) w) I' L' :=
      Filter.eventually_of_mem (sys.isOpen_Uc.mem_nhds hzUc) fun w hw =>
        (congrArg (fun f => FormFiber.coeff f I' L') (fd_dbar_basisForm S sys I₁ J₁ hw)).symm
    rw [fd_dbar_basisForm S sys I₁ J₁ hzUc]
    exact ((hβc.continuousAt (sys.isOpen_Uc.mem_nhds hzUc)).tendsto.congr' hev).mono_left
      nhdsWithin_le_nhds
  have hE : Tendsto (fun w => sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L w) (𝓝[O ∩ S.Ω] z)
      (𝓝 (sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L z)) := by
    have heq : ∀ w, sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L w =
        ∑ I' : MultiIdx n p, ∑ L' : MultiIdx n (q + 1),
          (∑ I₁ : MultiIdx n p, ∑ J₁ : MultiIdx n q, sys.coeffIJ u I₁ J₁ w *
            FormFiber.coeff (S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
              if I' = I₁ ∧ J' = J₁ then (1 : ℂ) else 0)) w) I' L') *
          FormFiber.coeff (frameCoeff (fun a => sys.L a w)
            (EuclideanSpace.single (I', L') 1 : FormFiber n p (q + 1))) I L := by
      intro w
      rw [show sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          (sys.coeffIJ u I J w) •
            S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
              if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L w =
          FormFiber.coeff (frameCoeff (fun a => sys.L a w)
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              (sys.coeffIJ u I J w) •
                S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
                  if I' = I ∧ J' = J then (1 : ℂ) else 0)) w)) I L from rfl,
        fd_coeff_frameCoeff]
      simp only [coeff_sum_finset, FormFiber.coeff_smul]
    simp only [heq]
    refine tendsto_finset_sum _ fun I' _ => tendsto_finset_sum _ fun L' _ => ?_
    refine Tendsto.mul (tendsto_finset_sum _ fun I₁ _ => tendsto_finset_sum _ fun J₁ _ =>
      ((hc I₁ J₁).2.1.mul (hbas I₁ J₁ I' L'))) (hm' I' I L' L).2.1
  -- the identity on `O ∩ Ω`, and passage to the limit
  have hEq : (fun w => sys.coeffIJ (S.dbar u) I L w) =ᶠ[𝓝[O ∩ S.Ω] z]
      fun w => koszulSign p *
        (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
          (∑ k : Fin n, conj (sys.L j.1 w k) *
            dzbarLim S.Ω k (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) w)) +
      sys.coeffIJ (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ u I J w) •
          S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ =>
            if I' = I ∧ J' = J then (1 : ℂ) else 0)) w) I L w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [fd_coeff_open S sys hV hVU hsm hw I L]
    simp only [VField.applyBar, dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ (hVΩ hw)]
  have hRHS := ((tendsto_finset_sum L.1.attach fun j _ =>
    (hLbar j.1 (MultiIdx.erase L j.1 j.2)).const_mul (wedgeSign L.1 j.1)).const_mul
      (koszulSign p)).add hE
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEq.symm)

end FrameDbarBoundaryMain

/-- [c83:aux:W9-frame-dbar] Formula for `∂̄ u` and its frame components `(∂̄ u)_{IL}` in an admissible orthonormal coframe on an open subset `O ⊆ U_c` (or on `O ∩ Ω̄`), with zero-order remainder `E_1 u = ∑'_{I,J} u_{IJ} ∂̄(ω_I ∧ ω̄_J)`. -/
theorem frameDbar {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) (u : PQForm n p q) :
    let basisForm (I : MultiIdx n p) (J : MultiIdx n q) : PQForm n p q :=
      sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0)
    let E1 (v : PQForm n p q) : PQForm n p (q + 1) :=
      fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (sys.coeffIJ v I J z) • S.dbar (basisForm I J) z
    let omegaWedge (I : MultiIdx n p) (J : MultiIdx n q) (j : Fin n) (z : Cn n) :
        FormFiber n p (q + 1) :=
      open Classical in
      if hj : j ∈ J.1 then 0
      else sys.ofCoeff (PQForm.ofCoeff fun I' L' _ =>
        if I' = I ∧ L' = MultiIdx.insert j J hj then
          wedgeSign (MultiIdx.insert j J hj).1 j
        else 0) z
    let Lbar (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
      ∑ k : Fin n, conj (sys.L j z k) * dzbarLim S.Ω k f z
    (ContDiffOn ℝ ∞ u O →
      ∀ z ∈ O,
        S.dbar u z =
          koszulSign p •
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
              ((sys.L j).applyBar (sys.coeffIJ u I J) z) • omegaWedge I J j z) +
            E1 u z ∧
        ∀ (I : MultiIdx n p) (L : MultiIdx n (q + 1)),
          sys.coeffIJ (S.dbar u) I L z =
            koszulSign p *
              (∑ j ∈ L.1.attach,
                wedgeSign L.1 j.1 *
                  (sys.L j.1).applyBar (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z) +
              sys.coeffIJ (E1 u) I L z) ∧
    (SmoothUpToBoundaryW9 S.Ω O u →
      ∀ z ∈ O ∩ closure S.Ω,
        S.dbar u z =
          koszulSign p •
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
              (Lbar j (sys.coeffIJ u I J) z) • omegaWedge I J j z) +
            E1 u z ∧
        ∀ (I : MultiIdx n p) (L : MultiIdx n (q + 1)),
          sys.coeffIJ (S.dbar u) I L z =
            koszulSign p *
              (∑ j ∈ L.1.attach,
                wedgeSign L.1 j.1 *
                  Lbar j.1 (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z) +
              sys.coeffIJ (E1 u) I L z) := by
  intro basisForm E1 omegaWedge Lbar
  refine ⟨fun hu z hz => ?_, fun hu z hz => ?_⟩
  · -- Steps 1–7 on the open set `O`
    have h2 := fun (I : MultiIdx n p) (L : MultiIdx n (q + 1)) =>
      fd_coeff_open S sys hO hO_sub hu hz I L
    exact ⟨fd_clause1 sys (hO_sub hz) (fun j f => (sys.L j).applyBar f z) u (S.dbar u z)
      (E1 u z) h2, h2⟩
  · -- Steps 1–7 up to the boundary, by continuity from `O ∩ Ω`
    have h2 := fun (I : MultiIdx n p) (L : MultiIdx n (q + 1)) =>
      fd_coeff_bdry S sys hO hO_sub hu hz I L
    exact ⟨fd_clause1 sys (hO_sub hz.1) (fun j f => Lbar j f z) u (S.dbar u z) (E1 u z) h2, h2⟩

end Catlin.C83.W9
