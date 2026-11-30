import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CStarAttained

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin

namespace Catlin.C84.BoundarySystem

private theorem contDiffOn_cplx {n : ℕ} {U : Set (Cn n)} {r : Cn n → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) : ContDiffOn ℝ ∞ (cplx r) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hr

private theorem vfield_apply_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L.apply f) U :=
  ContDiffOn.sum fun k _ =>
    (((VField.contDiffOn_iff_coeff L U).mp hL) k).mul (hf.dz hU k)

private theorem vfield_applyBar_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L.applyBar f) U :=
  ContDiffOn.sum fun k _ =>
    (Complex.conjCLE.contDiff.comp_contDiffOn (((VField.contDiffOn_iff_coeff L U).mp hL) k)).mul
      (hf.dzbar hU k)

private theorem cvfield_apply_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {Z : CVField n} (hZ : Z.SmoothOn U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Z.apply f) U :=
  (vfield_apply_contDiffOn hU hZ.1 hf).add (vfield_applyBar_contDiffOn hU hZ.2 hf)

private theorem bracket_smoothOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (cvfield_apply_contDiffOn hU hX ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (cvfield_apply_contDiffOn hU hY ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (cvfield_apply_contDiffOn hU hXc ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (cvfield_apply_contDiffOn hU hYc ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem evalListD_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (evalListD f Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · have hL : L.SmoothOn U := hLs L (by simp)
        have hM : M.SmoothOn U := hLs M (by simp)
        have hbr : (L.bracket M).SmoothOn U := bracket_smoothOn hU hL hM
        have hhol := (VField.contDiffOn_iff_coeff (L.bracket M).hol U).mp hbr.1
        change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, dz k f z * (L.bracket M).hol z k) U
        exact ContDiffOn.sum fun k _ => (hf.dz hU k).mul (hhol k)
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListD_cons_of_two_le f L hlen]
        exact cvfield_apply_contDiffOn hU (hLs L (by simp))
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem exists_mem_of_one_le_countIdx {n : ℕ} {w : Word n} {k : Fin n}
    (h : 1 ≤ w.countIdx k) : ∃ x ∈ w, x.1 = k := by
  induction w with
  | nil =>
    simp [Word.countIdx] at h
  | cons a tail ih =>
    by_cases ha : a.1 = k
    · exact ⟨a, _root_.List.mem_cons_self, ha⟩
    · unfold Word.countIdx at h
      rw [_root_.List.filter_cons] at h
      simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨x, hx, hxk⟩
      exact ⟨x, _root_.List.mem_cons_of_mem a hx, hxk⟩

private theorem le_head_of_isOrdered {n : ℕ} {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) {x : Fin n × Bool} (hx : x ∈ a :: tail) :
    x.1.val ≤ a.1.val := by
  simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
  rcases _root_.List.mem_cons.mp hx with rfl | hxt
  · exact le_rfl
  · exact hord.1 x.1 (_root_.List.mem_map.mpr ⟨x, hxt, rfl⟩)

private theorem apply_re_or_im_ne_zero {n : ℕ} (X : VField n) (F : Cn n → ℂ) (z₀ : Cn n)
    (h : X.apply F z₀ ≠ 0 ∨ X.applyBar F z₀ ≠ 0) :
    X.apply (cplx (fun z => (F z).re)) z₀ ≠ 0 ∨
      X.apply (cplx (fun z => (F z).im)) z₀ ≠ 0 := by
  let f : Cn n → ℝ := fun z => (F z).re
  let g : Cn n → ℝ := fun z => (F z).im
  by_cases hF : DifferentiableAt ℝ F z₀
  · have hf_fd : ∀ v : Cn n, fderiv ℝ f z₀ v = (fderiv ℝ F z₀ v).re := by
      intro v
      have := (Complex.reCLM.hasFDerivAt.comp z₀ hF.hasFDerivAt).fderiv
      change fderiv ℝ (⇑Complex.reCLM ∘ F) z₀ v = _
      rw [this]
      rfl
    have hg_fd : ∀ v : Cn n, fderiv ℝ g z₀ v = (fderiv ℝ F z₀ v).im := by
      intro v
      have := (Complex.imCLM.hasFDerivAt.comp z₀ hF.hasFDerivAt).fderiv
      change fderiv ℝ (⇑Complex.imCLM ∘ F) z₀ v = _
      rw [this]
      rfl
    have hF_fd : ∀ v : Cn n,
        fderiv ℝ F z₀ v = fderiv ℝ (cplx f) z₀ v + fderiv ℝ (cplx g) z₀ v * Complex.I := by
      intro v
      rw [fderiv_cplx, fderiv_cplx, hf_fd, hg_fd]
      exact (Complex.re_add_im (fderiv ℝ F z₀ v)).symm
    have hhol : X.apply F z₀ = X.apply (cplx f) z₀ + Complex.I * X.apply (cplx g) z₀ := by
      simp only [VField.apply_eq_dzDir, dzDir, hF_fd]
      ring
    have hbar_split :
        X.applyBar F z₀ = X.applyBar (cplx f) z₀ + Complex.I * X.applyBar (cplx g) z₀ := by
      simp only [VField.applyBar_eq_dzbarDir, dzbarDir, hF_fd]
      ring
    have hbar_real : ∀ r : Cn n → ℝ, X.applyBar (cplx r) z₀ = conj (X.apply (cplx r) z₀) := by
      intro r
      have hc : (fun y => conj (cplx r y)) = cplx r := by
        funext y
        exact Complex.conj_ofReal (r y)
      rw [VField.conj_apply, hc]
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    rcases h with h1 | h2
    · apply h1
      rw [hhol, hboth.1, hboth.2]
      ring
    · apply h2
      rw [hbar_split, hbar_real f, hbar_real g, hboth.1, hboth.2]
      simp
  · exfalso
    have hfd0 : fderiv ℝ F z₀ = 0 := fderiv_zero_of_not_differentiableAt hF
    rcases h with h1 | h2
    · apply h1
      simp [VField.apply_eq_dzDir, dzDir, hfd0]
    · apply h2
      simp [VField.applyBar_eq_dzbarDir, dzbarDir, hfd0]

private theorem cStar_eq_of_subset {n : ℕ} (D : BoundaryData n) {U U' : Set (Cn n)} {z : Cn n}
    (p μ : ℕ) (hU' : IsOpen U') (hz : z ∈ U') (hU'U : U' ⊆ U) :
    D.cStar U' p μ z = D.cStar U p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hμ, and_self, ↓reduceDIte]
    congr 1
    ext t
    constructor
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      exact ⟨w, g.monoAmbient hU'U, hord, hadm, hsec, hne, ht⟩
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      refine ⟨w, ⟨g.nhd ∩ U', g.field, g.isOpen_nhd.inter hU', ⟨g.mem_nhd, hz⟩,
        Set.inter_subset_right, g.smooth_field.mono Set.inter_subset_left⟩,
        hord, hadm, BoundaryData.SatisfiesTOn.mono hsec Set.inter_subset_left, hne, ht⟩
  · simp only [BoundaryData.cStarENNReal, hμ, ↓reduceDIte]

private theorem lowerWeightSum_congr {n : ℕ} {p v : ℕ} {k : Fin n} (hkv : k.val ≤ v)
    {c₁ c₂ : Fin n → ℝ} (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → c₁ j = c₂ j)
    (u : Word n) :
    u.lowerWeightSum p k c₁ = u.lowerWeightSum p k c₂ := by
  unfold Word.lowerWeightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p + 1 ≤ j.val ∧ j.val < k.val
  · simp only [hj, and_self, ↓reduceIte, hc j hj.1 (lt_of_lt_of_le hj.2 hkv)]
  · simp only [hj, ↓reduceIte]

private theorem isAdmissible_congr {n : ℕ} {p v : ℕ} {k : Fin n} (hkv : k.val ≤ v)
    {c₁ c₂ : Fin n → ℝ} (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → c₁ j = c₂ j)
    (u : Word n) :
    u.IsAdmissible p k c₁ ↔ u.IsAdmissible p k c₂ := by
  unfold Word.IsAdmissible
  rw [lowerWeightSum_congr hkv hc u]

private theorem cVal_congr {n : ℕ} {p v : ℕ} {k : Fin n} (hkv : k.val ≤ v)
    {c₁ c₂ : Fin n → ℝ} (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → c₁ j = c₂ j)
    (u : Word n) :
    u.cVal p k c₁ = u.cVal p k c₂ := by
  unfold Word.cVal
  rw [lowerWeightSum_congr hkv hc u]

private theorem satisfiesTOn_congr {n : ℕ} {D₁ D₂ : BoundaryData n} {p v μ : ℕ}
    (hpv : p + 1 ≤ v) (hμv : μ ≤ v) (hn : 0 < n)
    (hr0 : D₁.r ⟨0, hn⟩ = D₂.r ⟨0, hn⟩)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → D₁.L j = D₂.L j)
    (hr : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D₁.r k = D₂.r k)
    (S : Set (Cn n)) (Y : VField n) :
    D₁.SatisfiesTOn p μ hn S Y ↔ D₂.SatisfiesTOn p μ hn S Y := by
  unfold BoundaryData.SatisfiesTOn
  rw [hr0]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun j => imp_congr_right fun hj1 => imp_congr_right fun hjp => ?_
    rw [hL j hj1 (by omega)]
  · refine forall_congr' fun k => imp_congr_right fun hk1 => imp_congr_right fun hkμ => ?_
    rw [hr k hk1 (lt_of_lt_of_le hkμ hμv)]

private theorem realizeWith_congr_of_le {n : ℕ} {p v μ : ℕ} (hμv : μ ≤ v) (hμ : μ < n)
    {L₁ L₂ : Fin n → VField n}
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → L₁ j = L₂ j)
    (Y : VField n) {u : Word n} (hstep : u.IsStepWord p ⟨μ, hμ⟩) :
    Word.realizeWith L₁ ⟨μ, hμ⟩ Y u = Word.realizeWith L₂ ⟨μ, hμ⟩ Y u := by
  unfold Word.realizeWith Word.realize
  refine _root_.List.map_congr_left fun xb hxb => ?_
  by_cases heq : xb.1 = ⟨μ, hμ⟩
  · simp [heq]
  · have hrange : p + 1 ≤ xb.1.val ∧ xb.1.val ≤ μ := hstep.2 xb hxb
    have hval_ne : xb.1.val ≠ μ := fun hv_eq => heq (Fin.ext hv_eq)
    have h1 : 1 ≤ xb.1.val := by omega
    have hlt : xb.1.val < v := by omega
    simp [Function.update_of_ne heq, hL xb.1 h1 hlt]

private theorem cStar_congr_of_le {n : ℕ} {D₁ D₂ : BoundaryData n} {U' : Set (Cn n)}
    {z : Cn n} {p v μ : ℕ} (hpv : p + 1 ≤ v) (hμv : μ ≤ v) (hn : 0 < n)
    (hr0 : D₁.r ⟨0, hn⟩ = D₂.r ⟨0, hn⟩)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → D₁.L j = D₂.L j)
    (hr : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D₁.r k = D₂.r k)
    (hc : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D₁.c k = D₂.c k) :
    D₁.cStar U' p μ z = D₂.cStar U' p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hcond : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hcond, and_self, ↓reduceDIte]
    congr 1
    ext t
    refine exists_congr fun u => exists_congr fun g => and_congr_right fun _ => ?_
    have hkv : (⟨μ, hcond.2⟩ : Fin n).val ≤ v := hμv
    rw [isAdmissible_congr hkv hc u]
    refine and_congr_right fun hadm => ?_
    have hsec : D₁.IsSectionT U' p μ hcond.1 z g ↔ D₂.IsSectionT U' p μ hcond.1 z g := by
      unfold BoundaryData.IsSectionT
      have hfin : (⟨0, hcond.1⟩ : Fin n) = ⟨0, hn⟩ := rfl
      exact satisfiesTOn_congr hpv hμv hcond.1 (by simpa [hfin] using hr0) hL hr g.nhd g.field
    rw [hsec]
    have hfin0 : (⟨0, hcond.1⟩ : Fin n) = ⟨0, hn⟩ := rfl
    rw [hfin0, hr0, realizeWith_congr_of_le hμv hcond.2 hL g.field hadm.1,
      cVal_congr hkv hc u]
  · simp only [BoundaryData.cStarENNReal, hcond, ↓reduceDIte]

/-- [c84:aux:W1-extension] If `v ≤ n - 1` and `c*_{v+1}(ℬ_v; z₀) < ∞`, `ℬ_v` extends to a boundary
system `ℬ_{v+1}` of codimension `n - v - 1` at `z₀` on a shrunk open neighbourhood `U₂ ⊆ U`. -/
theorem extend {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (hv : v < n)
    (hc : B.toBoundaryData.cStar U p v z₀ < ⊤) :
    ∃ (U₂ : Set (Cn n)) (B' : BoundarySystem n U₂ z₀ p (v + 1)),
      IsOpen U₂ ∧ z₀ ∈ U₂ ∧ U₂ ⊆ U ∧
      B'.r ⟨0, B'.hn⟩ = B.r ⟨0, B.hn⟩ ∧
      ((B'.c ⟨v, hv⟩ : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z₀ ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val < v → B'.L j = B.L j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        B'.r k = B.r k ∧ B'.c k = B.c k ∧ B'.w k = B.w k ∧ B'.useIm k = B.useIm k) := by
  classical
  let vIdx : Fin n := ⟨v, hv⟩
  -- Step 1: Take (w, X) attaining c* with length ≥ 3 on an open U₂ ⊆ U containing z₀,
  -- satisfying the identities of 𝒯_{v+1} on U₂.
  have step1 :
      ∃ (w : Word n) (U₂ : Set (Cn n)) (X : VField n),
        IsOpen U₂ ∧ z₀ ∈ U₂ ∧ U₂ ⊆ U ∧
        ContDiffOn ℝ ∞ X U₂ ∧
        3 ≤ w.length ∧
        w.IsOrdered ∧
        w.IsAdmissible p vIdx B.c ∧
        B.toBoundaryData.SatisfiesTOn p v B.hn U₂ X ∧
        evalListD (cplx B.r1) (Word.realizeWith B.L vIdx X w) z₀ ≠ 0 ∧
        ((w.cVal p vIdx B.c : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z₀ := by
    have hatt := (cStarAttained B).1 hv
    obtain ⟨w, g, hord, hadm, hsec, hne, hcval⟩ := hatt.2.1 hc
    have hlen : 3 ≤ w.length := hatt.2.2.1 w g hord hadm hsec hne hcval
    exact ⟨w, g.nhd, g.field, g.isOpen_nhd, g.mem_nhd, g.nhd_subset, g.smooth_field,
      hlen, hord, hadm, hsec, hne, hcval⟩
  obtain ⟨w, U₂, X, hU₂, hz₀, hU₂U, hX_smooth, hlen, hord, hadm, hX_sat, hne, hcval⟩ := step1
  let L' : Fin n → VField n := Function.update B.L vIdx X
  let F : Cn n → ℂ := evalListD (cplx B.r1) (Word.realize L' w.tail)
  -- Step 2: The first letter of w has index v + 1 (0-based vIdx), so L¹ ∈ {X, X̄} and L¹F(z₀) ≠ 0.
  have step2 : X.apply F z₀ ≠ 0 ∨ X.applyBar F z₀ ≠ 0 := by
    rcases w with _ | ⟨xb, rest⟩
    · simp at hlen
    · have hrest_len : 2 ≤ rest.length := by
        simp only [_root_.List.length_cons] at hlen
        omega
      obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_of_one_le_countIdx hadm.2.1
      have hv_le : v ≤ xb.1.val := by
        have hle := le_head_of_isOrdered hord hy_mem
        simpa [hy_eq, vIdx] using hle
      have hxb_le : xb.1.val ≤ v := (hadm.1.2 xb _root_.List.mem_cons_self).2
      have hxb_idx : xb.1 = vIdx := Fin.ext (le_antisymm hxb_le hv_le)
      have hreal_len : 2 ≤ (Word.realize L' rest).length := by
        simpa [Word.length_realize] using hrest_len
      have hne' : evalListD (cplx B.r1) (Word.realize L' (xb :: rest)) z₀ ≠ 0 := hne
      rw [Word.realize_cons, evalListD_cons_of_two_le (cplx B.r1) _ hreal_len] at hne'
      have hL1 : L' xb.1 = X := by
        rw [hxb_idx]
        exact Function.update_self vIdx X B.L
      rw [hL1] at hne'
      change (if xb.2 then CVField.ofBar X else CVField.ofHol X).apply F z₀ ≠ 0 at hne'
      cases hbar : xb.2
      · left
        simpa [hbar] using hne'
      · right
        simpa [hbar] using hne'
  -- Step 3: Writing F = f + i g with f = Re F and g = Im F, either Xf(z₀) ≠ 0 or Xg(z₀) ≠ 0.
  have step3 :
      ContDiffOn ℝ ∞ F U₂ ∧
        (X.apply (cplx (fun z => (F z).re)) z₀ ≠ 0 ∨
          X.apply (cplx (fun z => (F z).im)) z₀ ≠ 0) := by
    have hLs_smooth : ∀ Z ∈ Word.realize L' w.tail, Z.SmoothOn U₂ := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨⟨j, b⟩, hjb_tail, rfl⟩
      have hjb : (j, b) ∈ w := _root_.List.mem_of_mem_tail hjb_tail
      have hj_range : p + 1 ≤ j.val ∧ j.val ≤ v := hadm.1.2 (j, b) hjb
      have hLj : ContDiffOn ℝ ∞ (L' j) U₂ := by
        by_cases hjv : j = vIdx
        · subst hjv
          simpa [L'] using hX_smooth
        · have hj_ne : j.val ≠ v := fun heq => hjv (Fin.ext heq)
          have hj1 : 1 ≤ j.val := by omega
          have hj_lt : j.val < v := by omega
          simpa [L', Function.update_of_ne hjv] using (B.Lj_smooth j hj1 hj_lt).mono hU₂U
      cases b
      · exact ⟨hLj, contDiffOn_const⟩
      · exact ⟨contDiffOn_const, hLj⟩
    have hF_smooth : ContDiffOn ℝ ∞ F U₂ :=
      evalListD_contDiffOn hU₂ (contDiffOn_cplx (B.r1_def.smooth.mono hU₂U)) hLs_smooth
    exact ⟨hF_smooth, apply_re_or_im_ne_zero X F z₀ step2⟩
  -- Step 4: Define L_{v+1} := X, w_{v+1} := w, c_{v+1} := c(w), ε_{v+1} := Re if Xf(z₀) ≠ 0 else Im,
  -- and r_{v+1} := ε_{v+1}(F); verify (BS2)(a)–(e) for k = v + 1 and persistence for k ≤ v on U₂.
  have step4 :
      ∃ (B' : BoundarySystem n U₂ z₀ p (v + 1)),
        B'.r ⟨0, B'.hn⟩ = B.r ⟨0, B.hn⟩ ∧
        ((B'.c ⟨v, hv⟩ : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z₀ ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val < v → B'.L j = B.L j) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          B'.r k = B.r k ∧ B'.c k = B.c k ∧ B'.w k = B.w k ∧ B'.useIm k = B.useIm k) := by
    let useIm_v : Bool :=
      if X.apply (cplx (fun z => (F z).re)) z₀ ≠ 0 then false else true
    let r_v : Cn n → ℝ := fun z => realPartChoice useIm_v (F z)
    let c_v : ℝ := w.cVal p vIdx B.c
    let D' : BoundaryData n := {
      r := Function.update B.r vIdx r_v
      L := L'
      c := Function.update B.c vIdx c_v
      w := Function.update B.w vIdx w
      useIm := Function.update B.useIm vIdx useIm_v
    }
    have hne_vIdx : ∀ m : Fin n, m.val < v → m ≠ vIdx := by
      intro m hm heq
      have hmv : m.val = v := congrArg Fin.val heq
      omega
    have h0_lt : (⟨0, B.hn⟩ : Fin n).val < v := by
      change 0 < v
      have := B.hpv
      omega
    have hr0 : D'.r ⟨0, B.hn⟩ = B.r ⟨0, B.hn⟩ :=
      Function.update_of_ne (hne_vIdx ⟨0, B.hn⟩ h0_lt) r_v B.r
    have hL_lt : ∀ j : Fin n, 1 ≤ j.val → j.val < v → D'.L j = B.L j :=
      fun j _ hj_lt => Function.update_of_ne (hne_vIdx j hj_lt) X B.L
    have hr_lt : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D'.r k = B.r k :=
      fun k _ hk_lt => Function.update_of_ne (hne_vIdx k hk_lt) r_v B.r
    have hc_lt : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D'.c k = B.c k :=
      fun k _ hk_lt => Function.update_of_ne (hne_vIdx k hk_lt) c_v B.c
    have hw_lt : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D'.w k = B.w k :=
      fun k _ hk_lt => Function.update_of_ne (hne_vIdx k hk_lt) w B.w
    have huse_lt : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → D'.useIm k = B.useIm k :=
      fun k _ hk_lt => Function.update_of_ne (hne_vIdx k hk_lt) useIm_v B.useIm
    have hrealize_lt : ∀ u : Word n, (∀ y ∈ u, 1 ≤ y.1.val ∧ y.1.val < v) →
        Word.realize D'.L u = Word.realize B.L u := by
      intro u hu
      unfold Word.realize
      refine _root_.List.map_congr_left fun xb hxb => ?_
      have hxb_r := hu xb hxb
      rw [hL_lt xb.1 hxb_r.1 hxb_r.2]
    let B' : BoundarySystem n U₂ z₀ p (v + 1) := {
      toBoundaryData := D'
      hn := B.hn
      hpv := by have := B.hpv; omega
      hvn := hv
      hz₀ := hz₀
      r1_def := by
        rw [hr0]
        exact B.r1_def.mono hU₂ hU₂U
      r1_zero := by
        rw [hr0]
        exact B.r1_zero
      rank_eq := by
        rw [hr0]
        exact B.rank_eq
      rk_smooth := by
        intro k hk1 hk_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hk_eq
        · rw [hr_lt k hk1 hk_v]
          exact (B.rk_smooth k hk1 hk_v).mono hU₂U
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hrv_eq : D'.r vIdx = r_v := Function.update_self vIdx r_v B.r
          rw [hrv_eq]
          cases huse : useIm_v
          · have hre : r_v = fun z => (F z).re := by
              funext z
              simp [r_v, huse]
            rw [hre]
            exact Complex.reCLM.contDiff.comp_contDiffOn step3.1
          · have him : r_v = fun z => (F z).im := by
              funext z
              simp [r_v, huse]
            rw [him]
            exact Complex.imCLM.contDiff.comp_contDiffOn step3.1
      Lj_smooth := by
        intro j hj1 hj_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_v | hj_eq
        · rw [hL_lt j hj1 hj_v]
          exact (B.Lj_smooth j hj1 hj_v).mono hU₂U
        · have hj_idx : j = vIdx := Fin.ext hj_eq
          rw [hj_idx]
          have hLv : D'.L vIdx = X := Function.update_self vIdx X B.L
          rw [hLv]
          exact hX_smooth
      ck_pos := by
        intro k hk1 hk_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hj_eq
        · rw [hc_lt k hk1 hk_v]
          exact B.ck_pos k hk1 hk_v
        · have hk_idx : k = vIdx := Fin.ext hj_eq
          rw [hk_idx]
          have hcv : D'.c vIdx = c_v := Function.update_self vIdx c_v B.c
          rw [hcv]
          exact Word.cVal_pos hadm
      bs1_tang := by
        intro j hj1 hjp z hz
        rw [hr0, hL_lt j hj1 (by have := B.hpv; omega)]
        exact B.bs1_tang j hj1 hjp z (hU₂U hz)
      bs1_inv := by
        have hmat :
            (Matrix.of fun (i j : Fin p) =>
              CVField.ddbar (cplx (D'.r ⟨0, B.hn⟩))
                (CVField.ofHol (D'.L ⟨i.val + 1, by have := B.hpv; omega⟩))
                (CVField.ofBar (D'.L ⟨j.val + 1, by have := B.hpv; omega⟩)) z₀) =
            (Matrix.of fun (i j : Fin p) =>
              CVField.ddbar (cplx (B.r ⟨0, B.hn⟩))
                (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
                (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) z₀) := by
          ext i j
          simp only [Matrix.of_apply, hr0]
          let ii : Fin n := ⟨i.val + 1, by have := B.hpv; omega⟩
          let jj : Fin n := ⟨j.val + 1, by have := B.hpv; omega⟩
          have hii_1 : 1 ≤ ii.val := by change 1 ≤ i.val + 1; omega
          have hii_lt : ii.val < v := by
            change i.val + 1 < v
            have := i.isLt
            have := B.hpv
            omega
          have hjj_1 : 1 ≤ jj.val := by change 1 ≤ j.val + 1; omega
          have hjj_lt : jj.val < v := by
            change j.val + 1 < v
            have := j.isLt
            have := B.hpv
            omega
          have hi : D'.L ii = B.L ii := hL_lt ii hii_1 hii_lt
          have hj : D'.L jj = B.L jj := hL_lt jj hjj_1 hjj_lt
          exact congrArg₂ (fun A C => CVField.ddbar (cplx (B.r ⟨0, B.hn⟩))
            (CVField.ofHol A) (CVField.ofBar C) z₀) hi hj
        rw [hmat]
        exact B.bs1_inv
      bs2_a := by
        intro k hk1 hk_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hk_eq
        · rw [hL_lt k (by omega) hk_v,
            satisfiesTOn_congr B.hpv (le_of_lt hk_v) B.hn hr0 hL_lt hr_lt U₂ (B.L k)]
          exact (B.bs2_a k hk1 hk_v).mono hU₂U
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hLv : D'.L vIdx = X := Function.update_self vIdx X B.L
          rw [hLv]
          change D'.SatisfiesTOn p v B.hn U₂ X
          rw [satisfiesTOn_congr B.hpv le_rfl B.hn hr0 hL_lt hr_lt U₂ X]
          exact hX_sat
      bs2_b := by
        intro k hk1 hk_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hk_eq
        · rcases B.bs2_b k hk1 hk_v with ⟨hlen_k, hord_k, hadm_k, hcval_k, hne_k⟩
          rw [hw_lt k hk1 hk_v, hc_lt k hk1 hk_v, hr0,
            isAdmissible_congr (le_of_lt hk_v) hc_lt (B.w k),
            cVal_congr (le_of_lt hk_v) hc_lt (B.w k),
            hrealize_lt (B.w k) (fun y hy => by
              have hyr := hadm_k.1.2 y hy
              exact ⟨by omega, lt_of_le_of_lt hyr.2 hk_v⟩)]
          exact ⟨hlen_k, hord_k, hadm_k, hcval_k, hne_k⟩
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hwv : D'.w vIdx = w := Function.update_self vIdx w B.w
          have hcv : D'.c vIdx = c_v := Function.update_self vIdx c_v B.c
          rw [hwv, hcv, hr0, isAdmissible_congr le_rfl hc_lt w, cVal_congr le_rfl hc_lt w]
          exact ⟨hlen, hord, hadm, rfl, hne⟩
      bs2_c := by
        intro k hk1 hk_lt
        have hkv : k.val ≤ v := Nat.le_of_lt_succ hk_lt
        rw [cStar_congr_of_le B.hpv hkv B.hn hr0 hL_lt hr_lt hc_lt,
          cStar_eq_of_subset B.toBoundaryData p k.val hU₂ hz₀ hU₂U]
        rcases Nat.lt_or_eq_of_le hkv with hk_v | hk_eq
        · rw [hc_lt k hk1 hk_v]
          exact B.bs2_c k hk1 hk_v
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hcv : D'.c vIdx = c_v := Function.update_self vIdx c_v B.c
          rw [hcv]
          exact hcval
      bs2_d := by
        intro k hk1 hk_lt z hz
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hk_eq
        · rcases B.bs2_b k hk1 hk_v with ⟨_, _, hadm_k, _, _⟩
          rw [hr_lt k hk1 hk_v, huse_lt k hk1 hk_v, hw_lt k hk1 hk_v, hr0,
            hrealize_lt (B.w k).tail (fun y hy => by
              have hyr := hadm_k.1.2 y (_root_.List.mem_of_mem_tail hy)
              exact ⟨by omega, lt_of_le_of_lt hyr.2 hk_v⟩)]
          exact B.bs2_d k hk1 hk_v z (hU₂U hz)
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hrv : D'.r vIdx = r_v := Function.update_self vIdx r_v B.r
          have husev : D'.useIm vIdx = useIm_v := Function.update_self vIdx useIm_v B.useIm
          have hwv : D'.w vIdx = w := Function.update_self vIdx w B.w
          rw [hrv, husev, hwv, hr0]
          rfl
      bs2_e := by
        intro k hk1 hk_lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_v | hk_eq
        · rw [hL_lt k (by omega) hk_v, hr_lt k hk1 hk_v]
          exact B.bs2_e k hk1 hk_v
        · have hk_idx : k = vIdx := Fin.ext hk_eq
          rw [hk_idx]
          have hLv : D'.L vIdx = X := Function.update_self vIdx X B.L
          have hrv : D'.r vIdx = r_v := Function.update_self vIdx r_v B.r
          rw [hLv, hrv]
          by_cases hre : X.apply (cplx (fun z => (F z).re)) z₀ = 0
          · have him : X.apply (cplx (fun z => (F z).im)) z₀ ≠ 0 := by
              rcases step3.2 with h1 | h2
              · exact absurd hre h1
              · exact h2
            have hrv_eq : r_v = fun z => (F z).im := by
              funext z
              simp [r_v, useIm_v, hre]
            rw [hrv_eq]
            exact him
          · have hrv_eq : r_v = fun z => (F z).re := by
              funext z
              simp [r_v, useIm_v, hre]
            rw [hrv_eq]
            exact hre
    }
    refine ⟨B', hr0, ?_, hL_lt, fun k hk1 hk_lt =>
      ⟨hr_lt k hk1 hk_lt, hc_lt k hk1 hk_lt, hw_lt k hk1 hk_lt, huse_lt k hk1 hk_lt⟩⟩
    change ((D'.c vIdx : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z₀
    have hcv : D'.c vIdx = c_v := Function.update_self vIdx c_v B.c
    rw [hcv]
    exact hcval
  obtain ⟨B', hr0, hcv, hL_eq, hrest_eq⟩ := step4
  exact ⟨U₂, B', hU₂, hz₀, hU₂U, hr0, hcv, hL_eq, hrest_eq⟩

end Catlin.C84.BoundarySystem
