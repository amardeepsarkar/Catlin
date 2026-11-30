import Mathlib
import Catlin.C84.W4a.Notation
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W3a.Lem72
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W3a.NoZn

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem ofHol_mem_HclassVF {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) :
    CVField.ofHol L_n ∈ HclassVF Λ.recip (Λ.recip ⟨n - 1, by have := h.hn; omega⟩) := by
  intro k
  refine ⟨h.L_homog k, ?_⟩
  have h0 : (CVField.ofHol L_n).coeffBar k = fun _ => 0 := by
    funext z
    simp [CVField.coeffBar, CVField.ofHol]
  rw [h0]
  exact ⟨0, zero_mem_Hclass _ _, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem ofBar_mem_HclassVF {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) :
    CVField.ofBar L_n ∈ HclassVF Λ.recip (Λ.recip ⟨n - 1, by have := h.hn; omega⟩) := by
  change (CVField.ofHol L_n).conjugate ∈
    HclassVF Λ.recip (Λ.recip ⟨n - 1, by have := h.hn; omega⟩)
  exact W4.HclassVF.conjugate (ofHol_mem_HclassVF h)

private theorem bracket_mem_HclassVF {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) {tX tY : ℝ} {X Y : CVField n}
    (hX : X ∈ HclassVF Λ.recip tX) (hY : Y ∈ HclassVF Λ.recip tY) :
    X.bracket Y ∈ HclassVF Λ.recip (tX + tY) := by
  let lam : Fin n → ℝ := fun i => 1 / Λ.recip i
  have hlam : ∀ i : Fin n, 0 < lam i := fun i => one_div_pos.mpr (h.μ_pos i)
  have hrecip : (fun i : Fin n => 1 / lam i) = Λ.recip := by
    funext i
    exact one_div_one_div (Λ.recip i)
  have hX' : X ∈ HclassVF (fun i => 1 / lam i) tX := by rw [hrecip]; exact hX
  have hY' : Y ∈ HclassVF (fun i => 1 / lam i) tY := by rw [hrecip]; exact hY
  have hbr := lem72.2 hlam hX' hY'
  rwa [hrecip] at hbr

private theorem rightBracket_mem_HclassVF {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n)
    {Xs : _root_.List (CVField n)}
    (hXs : ∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n)
    {Y : CVField n} (hY : Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) :
    rightBracket Xs Y ∈
      HclassVF Λ.recip (((Xs.length + 1 : ℕ) : ℝ) * Λ.recip ⟨n - 1, by have := h.hn; omega⟩) := by
  let c : ℝ := Λ.recip ⟨n - 1, by have := h.hn; omega⟩
  have hmem : ∀ Z : CVField n, (Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) →
      Z ∈ HclassVF Λ.recip c := by
    rintro Z (rfl | rfl)
    · exact ofHol_mem_HclassVF h
    · exact ofBar_mem_HclassVF h
  induction Xs with
  | nil =>
    simpa [c] using hmem Y hY
  | cons Z Xs' ih =>
    have hZ : Z ∈ HclassVF Λ.recip c := hmem Z (hXs Z _root_.List.mem_cons_self)
    have hXs' : rightBracket Xs' Y ∈ HclassVF Λ.recip (((Xs'.length + 1 : ℕ) : ℝ) * c) :=
      ih fun U hU => hXs U (_root_.List.mem_cons_of_mem Z hU)
    have hbr := bracket_mem_HclassVF h hZ hXs'
    have hwt : c + ((Xs'.length + 1 : ℕ) : ℝ) * c =
        (((Z :: Xs').length + 1 : ℕ) : ℝ) * c := by
      simp only [_root_.List.length_cons]
      push_cast
      ring
    rwa [hwt] at hbr

private theorem dependsOnZ_of_mem_Hclass {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) {l i : Fin n} (hi : Λ l < Λ i ∨ i = l)
    {q : ℕ} (hq : 1 ≤ q) {p : Poly (Fin n)}
    (hp : p ∈ Hclass Λ.recip (Λ.recip i - (q : ℝ) * Λ.recip ⟨n - 1, by have := h.hn; omega⟩)) :
    W2.DependsOnZ {k : Fin n | Λ l < Λ k} p := by
  let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
  let lam : Fin n → ℝ := fun j => 1 / Λ.recip j
  have hlam : ∀ j : Fin n, 0 < lam j := fun j => one_div_pos.mpr (h.μ_pos j)
  have hrecip : (fun j : Fin n => 1 / lam j) = Λ.recip := by
    funext j
    exact one_div_one_div (Λ.recip j)
  have hp' : p ∈ Hclass (fun j => 1 / lam j) (Λ.recip i - (q : ℝ) * Λ.recip lastIdx) := by
    rw [hrecip]
    exact hp
  have hil : Λ.recip i ≤ Λ.recip l := by
    rcases hi with hlt | rfl
    · exact le_of_lt ((wtRecip_lt_wtRecip_iff (Λ.one_le l) (Λ.one_le i)).mpr hlt)
    · exact le_rfl
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hw_lt : Λ.recip i - (q : ℝ) * Λ.recip lastIdx < 1 / lam l := by
    have hmul : 0 < (q : ℝ) * Λ.recip lastIdx := mul_pos hq_pos (h.μ_pos lastIdx)
    rw [congrFun hrecip l]
    linarith
  have hdep := (weightVars hlam hp').2.1.2 l hw_lt
  refine hdep.mono fun k hk => ?_
  change lam l < lam k at hk
  have hrecip_lt : Λ.recip k < Λ.recip l := by
    dsimp [lam] at hk
    have hmul := (div_lt_div_iff₀ (h.μ_pos l) (h.μ_pos k)).mp hk
    linarith
  exact (wtRecip_lt_wtRecip_iff (Λ.one_le l) (Λ.one_le k)).mp hrecip_lt

private theorem dz_eq_zero_of_dependsOnZ {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) {k : Fin n} (hk : k ∉ S) (z : Cn n) :
    dz k (Poly.toFn p) z = 0 := by
  rw [Poly.dz_toFn]
  have h0 : MvPolynomial.pderiv (Sum.inl k) p = 0 :=
    (Poly.pderivZ_eq_zero_iff p k).mpr fun α β hc => (hp α β hc k hk).1
  rw [h0]
  simp [Poly.toFn, Poly.zeval]

private theorem dzbar_eq_zero_of_dependsOnZ {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) {k : Fin n} (hk : k ∉ S) (z : Cn n) :
    dzbar k (Poly.toFn p) z = 0 := by
  rw [Poly.dzbar_toFn]
  have h0 : MvPolynomial.pderiv (Sum.inr k) p = 0 :=
    (Poly.pderivZbar_eq_zero_iff p k).mpr fun α β hc => (hp α β hc k hk).2
  rw [h0]
  simp [Poly.toFn, Poly.zeval]

private theorem tailProj_eq_smul_e {n : ℕ} (hn : 0 < n) (w : Cn n) :
    W4.tailProj (n - 1) w = (w ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
  apply Cn.ext
  intro i
  by_cases hi : n - 1 ≤ i.val
  · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; have := i.isLt; omega)
    have hge : n - 1 ≤ (⟨n - 1, by omega⟩ : Fin n).val := le_rfl
    rw [heq, W4.tailProj_apply_of_ge (n - 1) w ⟨n - 1, by omega⟩ hge]
    simp
  · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h => hi (by simp [h])
    simp [W4.tailProj_apply_of_lt (n - 1) w i (not_le.mp hi), hne]

private noncomputable def tailProjCLM {n : ℕ} (hn : 0 < n) : Cn n →L[ℝ] Cn n :=
  ((EuclideanSpace.proj ⟨n - 1, by omega⟩ : Cn n →L[ℂ] ℂ).smulRight
    (Cn.e ⟨n - 1, by omega⟩ : Cn n)).restrictScalars ℝ

private theorem tailProjCLM_apply {n : ℕ} (hn : 0 < n) (w : Cn n) :
    tailProjCLM hn w = W4.tailProj (n - 1) w := by
  rw [tailProj_eq_smul_e hn w]
  simp [tailProjCLM]

private theorem tailProjCLM_e {n : ℕ} (hn : 0 < n) :
    tailProjCLM hn (Cn.e ⟨n - 1, by omega⟩ : Cn n) = Cn.e ⟨n - 1, by omega⟩ := by
  simp [tailProjCLM]

private theorem tailProjCLM_I_smul_e {n : ℕ} (hn : 0 < n) :
    tailProjCLM hn (Complex.I • (Cn.e ⟨n - 1, by omega⟩ : Cn n)) =
      Complex.I • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
  simp [tailProjCLM]

private theorem dz_comp_tailProj {n : ℕ} (hn : 0 < n) {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f (W4.tailProj (n - 1) z)) :
    dz ⟨n - 1, by omega⟩ (fun w => f (W4.tailProj (n - 1) w)) z =
      dz ⟨n - 1, by omega⟩ f (W4.tailProj (n - 1) z) := by
  have heq : (fun w => f (W4.tailProj (n - 1) w)) = f ∘ ⇑(tailProjCLM hn) := by
    funext w
    exact congrArg f (tailProjCLM_apply hn w).symm
  rw [← tailProjCLM_apply hn z] at hf
  have hfd : fderiv ℝ (fun w => f (W4.tailProj (n - 1) w)) z =
      (fderiv ℝ f (W4.tailProj (n - 1) z)).comp (tailProjCLM hn) := by
    rw [heq]
    have h1 : HasFDerivAt (⇑(tailProjCLM hn)) (tailProjCLM hn) z :=
      (tailProjCLM hn).hasFDerivAt
    have hcomp := (hf.hasFDerivAt.comp z h1).fderiv
    simpa [tailProjCLM_apply] using hcomp
  simp only [dz, dzDir, hfd, ContinuousLinearMap.comp_apply, tailProjCLM_e, tailProjCLM_I_smul_e]

private theorem dzbar_comp_tailProj {n : ℕ} (hn : 0 < n) {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f (W4.tailProj (n - 1) z)) :
    dzbar ⟨n - 1, by omega⟩ (fun w => f (W4.tailProj (n - 1) w)) z =
      dzbar ⟨n - 1, by omega⟩ f (W4.tailProj (n - 1) z) := by
  have heq : (fun w => f (W4.tailProj (n - 1) w)) = f ∘ ⇑(tailProjCLM hn) := by
    funext w
    exact congrArg f (tailProjCLM_apply hn w).symm
  rw [← tailProjCLM_apply hn z] at hf
  have hfd : fderiv ℝ (fun w => f (W4.tailProj (n - 1) w)) z =
      (fderiv ℝ f (W4.tailProj (n - 1) z)).comp (tailProjCLM hn) := by
    rw [heq]
    have h1 : HasFDerivAt (⇑(tailProjCLM hn)) (tailProjCLM hn) z :=
      (tailProjCLM hn).hasFDerivAt
    have hcomp := (hf.hasFDerivAt.comp z h1).fderiv
    simpa [tailProjCLM_apply] using hcomp
  simp only [dzbar, dzbarDir, hfd, ContinuousLinearMap.comp_apply, tailProjCLM_e, tailProjCLM_I_smul_e]

private theorem dz_congr_on_tailSubspace {n : ℕ} (hn : 0 < n) {f₁ f₂ : Cn n → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (heq : ∀ w ∈ W4.tailSubspace n (n - 1), f₁ w = f₂ w)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    dz ⟨n - 1, by omega⟩ f₁ z = dz ⟨n - 1, by omega⟩ f₂ z := by
  have hproj : W4.tailProj (n - 1) z = z := W4.mem_tailSubspace_iff_tailProj_eq_self.mp hz
  have hcomp : (fun w => f₁ (W4.tailProj (n - 1) w)) = fun w => f₂ (W4.tailProj (n - 1) w) :=
    funext fun w => heq _ (W4.tailProj_mem_tailSubspace (n - 1) w)
  calc dz ⟨n - 1, by omega⟩ f₁ z
      = dz ⟨n - 1, by omega⟩ f₁ (W4.tailProj (n - 1) z) := by rw [hproj]
    _ = dz ⟨n - 1, by omega⟩ (fun w => f₁ (W4.tailProj (n - 1) w)) z :=
      (dz_comp_tailProj hn (hf₁ _)).symm
    _ = dz ⟨n - 1, by omega⟩ (fun w => f₂ (W4.tailProj (n - 1) w)) z := by rw [hcomp]
    _ = dz ⟨n - 1, by omega⟩ f₂ (W4.tailProj (n - 1) z) := dz_comp_tailProj hn (hf₂ _)
    _ = dz ⟨n - 1, by omega⟩ f₂ z := by rw [hproj]

private theorem dzbar_congr_on_tailSubspace {n : ℕ} (hn : 0 < n) {f₁ f₂ : Cn n → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (heq : ∀ w ∈ W4.tailSubspace n (n - 1), f₁ w = f₂ w)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    dzbar ⟨n - 1, by omega⟩ f₁ z = dzbar ⟨n - 1, by omega⟩ f₂ z := by
  have hproj : W4.tailProj (n - 1) z = z := W4.mem_tailSubspace_iff_tailProj_eq_self.mp hz
  have hcomp : (fun w => f₁ (W4.tailProj (n - 1) w)) = fun w => f₂ (W4.tailProj (n - 1) w) :=
    funext fun w => heq _ (W4.tailProj_mem_tailSubspace (n - 1) w)
  calc dzbar ⟨n - 1, by omega⟩ f₁ z
      = dzbar ⟨n - 1, by omega⟩ f₁ (W4.tailProj (n - 1) z) := by rw [hproj]
    _ = dzbar ⟨n - 1, by omega⟩ (fun w => f₁ (W4.tailProj (n - 1) w)) z :=
      (dzbar_comp_tailProj hn (hf₁ _)).symm
    _ = dzbar ⟨n - 1, by omega⟩ (fun w => f₂ (W4.tailProj (n - 1) w)) z := by rw [hcomp]
    _ = dzbar ⟨n - 1, by omega⟩ f₂ (W4.tailProj (n - 1) z) := dzbar_comp_tailProj hn (hf₂ _)
    _ = dzbar ⟨n - 1, by omega⟩ f₂ z := by rw [hproj]

private theorem dz_eq_zero_of_vanish_tailSubspace {n : ℕ} (hn : 0 < n) {f : Cn n → ℂ}
    (hf : Differentiable ℝ f) (h0 : ∀ w ∈ W4.tailSubspace n (n - 1), f w = 0)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    dz ⟨n - 1, by omega⟩ f z = 0 := by
  rw [dz_congr_on_tailSubspace hn hf (differentiable_const 0) h0 hz]
  simp [dz, dzDir]

private theorem dzbar_eq_zero_of_vanish_tailSubspace {n : ℕ} (hn : 0 < n) {f : Cn n → ℂ}
    (hf : Differentiable ℝ f) (h0 : ∀ w ∈ W4.tailSubspace n (n - 1), f w = 0)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    dzbar ⟨n - 1, by omega⟩ f z = 0 := by
  rw [dzbar_congr_on_tailSubspace hn hf (differentiable_const 0) h0 hz]
  simp [dzbar, dzbarDir]

private theorem dz_neg {n : ℕ} (j : Fin n) {g : Cn n → ℂ} {z : Cn n}
    (hg : DifferentiableAt ℝ g z) :
    dz j (fun w => -g w) z = -dz j g z := by
  have hfd : fderiv ℝ (fun w => -g w) z = -fderiv ℝ g z := hg.hasFDerivAt.neg.fderiv
  simp only [dz, dzDir, hfd, neg_apply]
  ring

private theorem dzbar_neg {n : ℕ} (j : Fin n) {g : Cn n → ℂ} {z : Cn n}
    (hg : DifferentiableAt ℝ g z) :
    dzbar j (fun w => -g w) z = -dzbar j g z := by
  have hfd : fderiv ℝ (fun w => -g w) z = -fderiv ℝ g z := hg.hasFDerivAt.neg.fderiv
  simp only [dzbar, dzbarDir, hfd, neg_apply]
  ring

private theorem contDiffOn_dz_iter {n : ℕ} (j : Fin n) {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Set.univ) (k : ℕ) :
    ContDiffOn ℝ ∞ ((dz j)^[k] f) Set.univ := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact ih.dz isOpen_univ j

private theorem contDiffOn_dzbar_iter {n : ℕ} (j : Fin n) {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Set.univ) (k : ℕ) :
    ContDiffOn ℝ ∞ ((dzbar j)^[k] f) Set.univ := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact ih.dzbar isOpen_univ j

private theorem dz_coord {n : ℕ} (k j : Fin n) (z : Cn n) :
    dz k (fun w : Cn n => w j) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => w j) = Poly.toFn (Poly.z j) := by
    funext w; simp [Poly.toFn]
  rw [heq, Poly.dz_toFn, Poly.z, MvPolynomial.pderiv_X]
  by_cases hkj : k = j
  · subst hkj; simp [Poly.toFn, Poly.zeval]
  · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl k := by simp [Ne.symm hkj]
    simp [hkj, hne, Poly.toFn, Poly.zeval]

private theorem dzbar_coord {n : ℕ} (k j : Fin n) (z : Cn n) :
    dzbar k (fun w : Cn n => w j) z = 0 := by
  have heq : (fun w : Cn n => w j) = Poly.toFn (Poly.z j) := by
    funext w; simp [Poly.toFn]
  rw [heq, Poly.dzbar_toFn, Poly.z, MvPolynomial.pderiv_X]
  have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
  simp [hne, Poly.toFn, Poly.zeval]

private theorem cvfield_apply_coord {n : ℕ} (Z : CVField n) (j : Fin n) (z : Cn n) :
    Z.apply (fun w => w j) z = Z.coeff j z := by
  rw [Z.apply_def]
  have h1 : (∑ k : Fin n, Z.coeff k z * dz k (fun w => w j) z) = Z.coeff j z := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [dz_coord]; simp
    · intro k _ hk
      rw [dz_coord]; simp [hk]
  have h2 : (∑ k : Fin n, Z.coeffBar k z * dzbar k (fun w => w j) z) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [dzbar_coord, mul_zero]
  rw [h1, h2, add_zero]

private theorem cvfield_apply_conj_coord {n : ℕ} (Z : CVField n) (j : Fin n) (z : Cn n) :
    Z.apply (fun w => conj (w j)) z = Z.coeffBar j z := by
  rw [Z.apply_def]
  have h1 : (∑ k : Fin n, Z.coeff k z * dz k (fun w => conj (w j)) z) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [← conj_dzbar k (fun w => w j) z, dzbar_coord, map_zero, mul_zero]
  have h2 : (∑ k : Fin n, Z.coeffBar k z * dzbar k (fun w => conj (w j)) z) = Z.coeffBar j z := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [← conj_dz j (fun w => w j) z, dz_coord]; simp
    · intro k _ hk
      rw [← conj_dz k (fun w => w j) z, dz_coord]; simp [hk]
  rw [h1, h2, zero_add]

private theorem rightBracket_coeff_last_eq_zero {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n)
    {X : CVField n} (hX : X = CVField.ofHol L_n ∨ X = CVField.ofBar L_n)
    {Xs : _root_.List (CVField n)}
    (hXs : ∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n)
    {Y : CVField n} (hY : Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) (z : Cn n) :
    (rightBracket (X :: Xs) Y).coeff ⟨n - 1, by have := h.hn; omega⟩ z = 0 ∧
    (rightBracket (X :: Xs) Y).coeffBar ⟨n - 1, by have := h.hn; omega⟩ z = 0 := by
  have hno := (noZn h hX hXs hY).1 z
  rw [cvfield_apply_coord, cvfield_apply_conj_coord] at hno
  exact hno

private theorem ofHol_apply_of_dependsOnZ {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) {l : Fin n}
    (haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := h.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0)
    {p : Poly (Fin n)} (hp : W2.DependsOnZ {k : Fin n | Λ l < Λ k} p)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    (CVField.ofHol L_n).apply (Poly.toFn p) z =
      dz ⟨n - 1, by have := h.hn; omega⟩ (Poly.toFn p) z := by
  let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
  rw [CVField.apply_ofHol, VField.apply_def]
  rw [Finset.sum_eq_single_of_mem lastIdx (Finset.mem_univ _)]
  · change L_n.coeff lastIdx z * dz lastIdx (Poly.toFn p) z = dz lastIdx (Poly.toFn p) z
    rw [h.coeff_last_eq_one z, one_mul]
  · intro k _ hk
    by_cases hSk : Λ l < Λ k
    · change L_n.coeff k z * dz k (Poly.toFn p) z = 0
      rw [haS k hSk hk z hz, zero_mul]
    · rw [dz_eq_zero_of_dependsOnZ hp hSk z, mul_zero]

private theorem ofBar_apply_of_dependsOnZ {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n) {l : Fin n}
    (haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := h.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0)
    {p : Poly (Fin n)} (hp : W2.DependsOnZ {k : Fin n | Λ l < Λ k} p)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    (CVField.ofBar L_n).apply (Poly.toFn p) z =
      dzbar ⟨n - 1, by have := h.hn; omega⟩ (Poly.toFn p) z := by
  let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
  rw [CVField.apply_ofBar, VField.applyBar_def]
  rw [Finset.sum_eq_single_of_mem lastIdx (Finset.mem_univ _)]
  · change conj (L_n.coeff lastIdx z) * dzbar lastIdx (Poly.toFn p) z =
      dzbar lastIdx (Poly.toFn p) z
    rw [h.coeff_last_eq_one z, map_one, one_mul]
  · intro k _ hk
    by_cases hSk : Λ l < Λ k
    · change conj (L_n.coeff k z) * dzbar k (Poly.toFn p) z = 0
      rw [haS k hSk hk z hz, map_zero, zero_mul]
    · rw [dzbar_eq_zero_of_dependsOnZ hp hSk z, mul_zero]

private theorem rightBracket_append_singleton {n : ℕ} (L : _root_.List (CVField n))
    (X Y : CVField n) :
    rightBracket L (X.bracket Y) = rightBracket (L ++ [X]) Y := by
  induction L with
  | nil => rfl
  | cons Z L ih => simp [rightBracket, ih]

/-- [c84:aux:W3-axis] Axis recurrence along `A_n = {z_1 = ⋯ = z_{n-1} = 0}`: if `1 ≤ l ≤ n - 1`
has `λ_l < λ_n` and `a_i|_{A_n} ≡ 0` for all `i ∈ {k : λ_k > λ_l} \ {n}`, then for all `s, t ≥ 1`
the `∂_{z_l}`-coefficient of `L_{s,t}` on `A_n` equals `-∂_n^{s-1} ∂̄_n^t (a_l|_{A_n})`. -/
theorem axisRecurrence {n : ℕ} {Λ : Weight n} {L_n : VField n}
    (h : IsCodimOneField Λ.recip L_n)
    {l : Fin n} (hl : l.val < n - 1) (hΛl : Λ l < Λ ⟨n - 1, by have := h.hn; omega⟩)
    (haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := h.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
    let Lst : CVField n :=
      rightBracket
        (_root_.List.replicate (s - 1) (CVField.ofHol L_n) ++
          _root_.List.replicate (t - 1) (CVField.ofBar L_n))
        ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))
    ∀ z ∈ W4.tailSubspace n (n - 1),
      Lst.coeff l z =
        -((dz lastIdx)^[s - 1]
          ((dzbar lastIdx)^[t] (fun w => L_n.coeff l (W4.tailProj (n - 1) w))) z) := by
  intro lastIdx Lst z hz
  have _ := hl
  have _ := hΛl
  have _ := hs
  have step1 :
      (∀ (Xs : _root_.List (CVField n)) (Y : CVField n),
        (∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) →
        (Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) →
        rightBracket Xs Y ∈ HclassVF Λ.recip (((Xs.length + 1 : ℕ) : ℝ) * Λ.recip lastIdx)) ∧
      (∀ {q : ℕ} (hq : 1 ≤ q) {W : CVField n},
        W ∈ HclassVF Λ.recip ((q : ℝ) * Λ.recip lastIdx) →
        ∀ i : Fin n, Λ l < Λ i ∨ i = l →
          (∃ p : Poly (Fin n), W2.DependsOnZ {k : Fin n | Λ l < Λ k} p ∧ W.coeff i = Poly.toFn p) ∧
          (∃ p' : Poly (Fin n),
            W2.DependsOnZ {k : Fin n | Λ l < Λ k} p' ∧ W.coeffBar i = Poly.toFn p')) := by
    refine ⟨fun Xs Y hXs hY => rightBracket_mem_HclassVF h hXs hY, fun {q} hq {W} hW i hi => ?_⟩
    rcases hW i with ⟨⟨p, hp, hpc⟩, ⟨p', hp', hpc'⟩⟩
    exact ⟨⟨p, dependsOnZ_of_mem_Hclass h hi hq hp, hpc⟩,
      ⟨p', dependsOnZ_of_mem_Hclass h hi hq hp', hpc'⟩⟩
  have step2 :
      ∀ (Xs : _root_.List (CVField n)) (X Y : CVField n),
        (X = CVField.ofHol L_n ∨ X = CVField.ofBar L_n) →
        (∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) →
        (Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) →
        ∀ i : Fin n, Λ l < Λ i → i ≠ lastIdx →
          ∀ z ∈ W4.tailSubspace n (n - 1),
            (rightBracket (X :: Xs) Y).coeff i z = 0 ∧
            (rightBracket (X :: Xs) Y).coeffBar i z = 0 := by
    intro Xs
    induction Xs with
    | nil =>
      intro X Y hX _ hY i hiΛ hine z hz'
      have hvan : ∀ (Z : CVField n),
          (Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) →
          ∀ (U : CVField n),
          (U = CVField.ofHol L_n ∨ U = CVField.ofBar L_n) →
          ∀ w ∈ W4.tailSubspace n (n - 1),
            Z.apply (U.coeff i) w = 0 ∧ Z.apply (U.coeffBar i) w = 0 := by
        intro Z hZ U hU w hw
        have hU_mem : U ∈ HclassVF Λ.recip ((1 : ℕ) * Λ.recip lastIdx) := by
          rw [Nat.cast_one, one_mul]
          rcases hU with rfl | rfl
          · exact ofHol_mem_HclassVF h
          · exact ofBar_mem_HclassVF h
        rcases step1.2 (le_refl 1) hU_mem i (Or.inl hiΛ) with ⟨⟨p, hp_dep, hp_eq⟩, ⟨p', hp'_dep, hp'_eq⟩⟩
        have hUc0 : ∀ u ∈ W4.tailSubspace n (n - 1), U.coeff i u = 0 := by
          intro u hu
          rcases hU with rfl | rfl
          · exact haS i hiΛ hine u hu
          · simp [CVField.coeff, CVField.ofBar, VField.coeff]
        have hUb0 : ∀ u ∈ W4.tailSubspace n (n - 1), U.coeffBar i u = 0 := by
          intro u hu
          rcases hU with rfl | rfl
          · simp [CVField.coeffBar, CVField.ofHol]
          · change conj (L_n.coeff i u) = 0
            rw [haS i hiΛ hine u hu, map_zero]
        refine ⟨?_, ?_⟩
        · rw [hp_eq]
          rcases hZ with rfl | rfl
          · rw [ofHol_apply_of_dependsOnZ h haS hp_dep hw, ← hp_eq]
            exact dz_eq_zero_of_vanish_tailSubspace h.hn
              (hp_eq ▸ Poly.differentiable_toFn p) hUc0 hw
          · rw [ofBar_apply_of_dependsOnZ h haS hp_dep hw, ← hp_eq]
            exact dzbar_eq_zero_of_vanish_tailSubspace h.hn
              (hp_eq ▸ Poly.differentiable_toFn p) hUc0 hw
        · rw [hp'_eq]
          rcases hZ with rfl | rfl
          · rw [ofHol_apply_of_dependsOnZ h haS hp'_dep hw, ← hp'_eq]
            exact dz_eq_zero_of_vanish_tailSubspace h.hn
              (hp'_eq ▸ Poly.differentiable_toFn p') hUb0 hw
          · rw [ofBar_apply_of_dependsOnZ h haS hp'_dep hw, ← hp'_eq]
            exact dzbar_eq_zero_of_vanish_tailSubspace h.hn
              (hp'_eq ▸ Poly.differentiable_toFn p') hUb0 hw
      have hXY := hvan X hX Y hY z hz'
      have hYX := hvan Y hY X hX z hz'
      refine ⟨?_, ?_⟩
      · simp only [rightBracket_cons, rightBracket_nil, CVField.bracket_coeff]
        rw [hXY.1, hYX.1, sub_zero]
      · simp only [rightBracket_cons, rightBracket_nil, CVField.bracket_coeffBar]
        rw [hXY.2, hYX.2, sub_zero]
    | cons X' Xs' ih =>
      intro X Y hX hXs hY i hiΛ hine z hz'
      have hX' : X' = CVField.ofHol L_n ∨ X' = CVField.ofBar L_n :=
        hXs X' _root_.List.mem_cons_self
      have hXs' : ∀ Z ∈ Xs', Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n :=
        fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X' hZ)
      let W : CVField n := rightBracket (X' :: Xs') Y
      have hW_mem : W ∈ HclassVF Λ.recip ((((X' :: Xs').length + 1 : ℕ) : ℝ) * Λ.recip lastIdx) :=
        step1.1 (X' :: Xs') Y (fun Z hZ => hXs Z hZ) hY
      have hlen : 1 ≤ (X' :: Xs').length + 1 := by simp
      rcases step1.2 hlen hW_mem i (Or.inl hiΛ) with ⟨⟨pW, hpW_dep, hpW_eq⟩, ⟨pW', hpW'_dep, hpW'_eq⟩⟩
      have hW_van : ∀ k : Fin n, Λ l < Λ k → k ≠ lastIdx → ∀ w ∈ W4.tailSubspace n (n - 1),
          W.coeff k w = 0 ∧ W.coeffBar k w = 0 :=
        ih X' Y hX' hXs' hY
      have hX_mem : X ∈ HclassVF Λ.recip ((1 : ℕ) * Λ.recip lastIdx) := by
        rw [Nat.cast_one, one_mul]
        rcases hX with rfl | rfl
        · exact ofHol_mem_HclassVF h
        · exact ofBar_mem_HclassVF h
      rcases step1.2 (le_refl 1) hX_mem i (Or.inl hiΛ) with ⟨⟨pX, hpX_dep, hpX_eq⟩, ⟨pX', hpX'_dep, hpX'_eq⟩⟩
      have hW_last := rightBracket_coeff_last_eq_zero h hX' hXs' hY z
      have hW_apply_S : ∀ {q : Poly (Fin n)},
          W2.DependsOnZ {k : Fin n | Λ l < Λ k} q →
          W.apply (Poly.toFn q) z = 0 := by
        intro q hq
        rw [CVField.apply_def]
        have hs1 : (∑ k : Fin n, W.coeff k z * dz k (Poly.toFn q) z) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hSk : Λ l < Λ k
          · by_cases hkl : k = lastIdx
            · subst hkl; rw [hW_last.1, zero_mul]
            · rw [(hW_van k hSk hkl z hz').1, zero_mul]
          · rw [dz_eq_zero_of_dependsOnZ hq hSk z, mul_zero]
        have hs2 : (∑ k : Fin n, W.coeffBar k z * dzbar k (Poly.toFn q) z) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hSk : Λ l < Λ k
          · by_cases hkl : k = lastIdx
            · subst hkl; rw [hW_last.2, zero_mul]
            · rw [(hW_van k hSk hkl z hz').2, zero_mul]
          · rw [dzbar_eq_zero_of_dependsOnZ hq hSk z, mul_zero]
        rw [hs1, hs2, add_zero]
      refine ⟨?_, ?_⟩
      · change (X.bracket W).coeff i z = 0
        rw [CVField.bracket_coeff]
        have hXW0 : X.apply (W.coeff i) z = 0 := by
          rw [hpW_eq]
          rcases hX with rfl | rfl
          · rw [ofHol_apply_of_dependsOnZ h haS hpW_dep hz', ← hpW_eq]
            exact dz_eq_zero_of_vanish_tailSubspace h.hn
              (hpW_eq ▸ Poly.differentiable_toFn pW)
              (fun w hw => (hW_van i hiΛ hine w hw).1) hz'
          · rw [ofBar_apply_of_dependsOnZ h haS hpW_dep hz', ← hpW_eq]
            exact dzbar_eq_zero_of_vanish_tailSubspace h.hn
              (hpW_eq ▸ Poly.differentiable_toFn pW)
              (fun w hw => (hW_van i hiΛ hine w hw).1) hz'
        have hWX0 : W.apply (X.coeff i) z = 0 := by
          rw [hpX_eq]
          exact hW_apply_S hpX_dep
        rw [hXW0, hWX0, sub_zero]
      · change (X.bracket W).coeffBar i z = 0
        rw [CVField.bracket_coeffBar]
        have hXW0 : X.apply (W.coeffBar i) z = 0 := by
          rw [hpW'_eq]
          rcases hX with rfl | rfl
          · rw [ofHol_apply_of_dependsOnZ h haS hpW'_dep hz', ← hpW'_eq]
            exact dz_eq_zero_of_vanish_tailSubspace h.hn
              (hpW'_eq ▸ Poly.differentiable_toFn pW')
              (fun w hw => (hW_van i hiΛ hine w hw).2) hz'
          · rw [ofBar_apply_of_dependsOnZ h haS hpW'_dep hz', ← hpW'_eq]
            exact dzbar_eq_zero_of_vanish_tailSubspace h.hn
              (hpW'_eq ▸ Poly.differentiable_toFn pW')
              (fun w hw => (hW_van i hiΛ hine w hw).2) hz'
        have hWX0 : W.apply (X.coeffBar i) z = 0 := by
          rw [hpX'_eq]
          exact hW_apply_S hpX'_dep
        rw [hXW0, hWX0, sub_zero]
  have step3 :
      ∀ (s' t' : ℕ) (w : Cn n), w ∈ W4.tailSubspace n (n - 1) →
        (rightBracket
          (_root_.List.replicate s' (CVField.ofHol L_n) ++
            _root_.List.replicate t' (CVField.ofBar L_n))
          ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))).coeff l w =
          -((dz lastIdx)^[s']
            ((dzbar lastIdx)^[t' + 1] (fun u => L_n.coeff l (W4.tailProj (n - 1) u))) w) := by
    let baseFn : Cn n → ℂ := fun u => L_n.coeff l (W4.tailProj (n - 1) u)
    have hbase_smooth : ContDiffOn ℝ ∞ baseFn Set.univ := by
      have hLn_sm : ContDiffOn ℝ ∞ (L_n.coeff l) Set.univ :=
        (VField.contDiffOn_iff_coeff L_n Set.univ).mp h.contDiff_L.contDiffOn l
      have hP_sm : ContDiffOn ℝ ∞ (W4.tailProj (n - 1) : Cn n → Cn n) Set.univ := by
        have hP_eq : (W4.tailProj (n - 1) : Cn n → Cn n) = ⇑(tailProjCLM h.hn) :=
          funext fun u => (tailProjCLM_apply h.hn u).symm
        rw [hP_eq]
        exact (tailProjCLM h.hn).contDiff.contDiffOn
      exact hLn_sm.comp hP_sm (Set.mapsTo_univ _ _)
    have hiter_diff_pos : ∀ a b : ℕ,
        Differentiable ℝ ((dz lastIdx)^[a] ((dzbar lastIdx)^[b] baseFn)) := by
      intro a b
      have hc : ContDiffOn ℝ ∞ ((dz lastIdx)^[a] ((dzbar lastIdx)^[b] baseFn)) Set.univ :=
        contDiffOn_dz_iter lastIdx (contDiffOn_dzbar_iter lastIdx hbase_smooth b) a
      exact fun x => (hc.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    have hiter_diff_neg : ∀ a b : ℕ,
        Differentiable ℝ (fun u => -((dz lastIdx)^[a] ((dzbar lastIdx)^[b] baseFn) u)) :=
      fun a b => (hiter_diff_pos a b).neg
    have hbr_form : ∀ (L : _root_.List (CVField n)),
        (∀ Z ∈ L, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) →
        ∃ X₀ Xs₀, (X₀ = CVField.ofHol L_n ∨ X₀ = CVField.ofBar L_n) ∧
          (∀ Z ∈ Xs₀, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) ∧
          rightBracket L ((CVField.ofHol L_n).bracket (CVField.ofBar L_n)) =
            rightBracket (X₀ :: Xs₀) (CVField.ofBar L_n) := by
      intro L hL
      cases L with
      | nil => exact ⟨CVField.ofHol L_n, [], Or.inl rfl, by simp, rfl⟩
      | cons Z L' =>
        refine ⟨Z, L' ++ [CVField.ofHol L_n], hL Z _root_.List.mem_cons_self, ?_, ?_⟩
        · intro U hU
          rcases _root_.List.mem_append.mp hU with hU' | hU'
          · exact hL U (_root_.List.mem_cons_of_mem Z hU')
          · rw [_root_.List.mem_singleton.mp hU']; exact Or.inl rfl
        · rw [rightBracket_cons, rightBracket_append_singleton]; rfl
    have step3_bar : ∀ (t' : ℕ) (w : Cn n), w ∈ W4.tailSubspace n (n - 1) →
        (rightBracket (_root_.List.replicate t' (CVField.ofBar L_n))
          ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))).coeff l w =
          -((dzbar lastIdx)^[t' + 1] baseFn w) := by
      intro t'
      induction t' with
      | zero =>
        intro w hw
        simp only [_root_.List.replicate_zero, rightBracket_nil, CVField.bracket_coeff]
        have hbar0 : (CVField.ofBar L_n).coeff l = fun _ => 0 := by
          funext u; simp [CVField.coeff, CVField.ofBar, VField.coeff]
        rw [hbar0, CVField.apply_const, zero_sub]
        have hhol_mem : CVField.ofHol L_n ∈ HclassVF Λ.recip ((1 : ℕ) * Λ.recip lastIdx) := by
          rw [Nat.cast_one, one_mul]
          exact ofHol_mem_HclassVF h
        rcases step1.2 (le_refl 1) hhol_mem l (Or.inr rfl) with ⟨⟨pl, hpl_dep, hpl_eq⟩, _⟩
        have hpl_apply : (CVField.ofHol L_n).coeff l = Poly.toFn pl := hpl_eq
        change -((CVField.ofBar L_n).apply ((CVField.ofHol L_n).coeff l) w) = -dzbar lastIdx baseFn w
        rw [hpl_apply, ofBar_apply_of_dependsOnZ h haS hpl_dep hw, ← hpl_apply]
        have heq_base : dzbar lastIdx (L_n.coeff l) w = dzbar lastIdx baseFn w := by
          have hproj : W4.tailProj (n - 1) w = w :=
            W4.mem_tailSubspace_iff_tailProj_eq_self.mp hw
          have hdiff : DifferentiableAt ℝ (L_n.coeff l) (W4.tailProj (n - 1) w) := by
            change DifferentiableAt ℝ ((CVField.ofHol L_n).coeff l) _
            rw [hpl_apply]
            exact (Poly.differentiable_toFn pl) _
          dsimp only [baseFn]
          conv_lhs => rw [← hproj]
          exact (dzbar_comp_tailProj h.hn hdiff).symm
        change -dzbar lastIdx (L_n.coeff l) w = -dzbar lastIdx baseFn w
        rw [heq_base]
      | succ t' ih =>
        intro w hw
        let W := rightBracket (_root_.List.replicate t' (CVField.ofBar L_n))
          ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))
        have hrep : _root_.List.replicate (t' + 1) (CVField.ofBar L_n) =
            CVField.ofBar L_n :: _root_.List.replicate t' (CVField.ofBar L_n) :=
          _root_.List.replicate_succ
        change (rightBracket (_root_.List.replicate (t' + 1) (CVField.ofBar L_n))
          ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))).coeff l w =
          -((dzbar lastIdx)^[t' + 1 + 1] baseFn w)
        rw [hrep, rightBracket_cons]
        change ((CVField.ofBar L_n).bracket W).coeff l w = _
        rw [CVField.bracket_coeff]
        have hbar0 : (CVField.ofBar L_n).coeff l = fun _ => 0 := by
          funext u; simp [CVField.coeff, CVField.ofBar, VField.coeff]
        rw [hbar0, CVField.apply_const, sub_zero]
        have hL_gen : ∀ Z ∈ _root_.List.replicate t' (CVField.ofBar L_n),
            Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n := by
          intro Z hZ
          rw [_root_.List.mem_replicate.mp hZ |>.2]
          exact Or.inr rfl
        rcases hbr_form (_root_.List.replicate t' (CVField.ofBar L_n)) hL_gen with
          ⟨X₀, Xs₀, hX₀, hXs₀, hW_eq⟩
        have hW_mem : W ∈ HclassVF Λ.recip ((((X₀ :: Xs₀).length + 1 : ℕ) : ℝ) * Λ.recip lastIdx) := by
          change rightBracket _ _ ∈ _
          rw [hW_eq]
          exact step1.1 (X₀ :: Xs₀) (CVField.ofBar L_n) (fun Z hZ => by
            rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
            · exact hX₀
            · exact hXs₀ Z hZ') (Or.inr rfl)
        have hlen : 1 ≤ (X₀ :: Xs₀).length + 1 := by simp
        rcases step1.2 hlen hW_mem l (Or.inr rfl) with ⟨⟨pW, hpW_dep, hpW_eq⟩, _⟩
        rw [hpW_eq, ofBar_apply_of_dependsOnZ h haS hpW_dep hw, ← hpW_eq]
        have heq_on : ∀ u ∈ W4.tailSubspace n (n - 1),
            W.coeff l u = -((dzbar lastIdx)^[t' + 1] baseFn u) := ih
        have hW_diff : Differentiable ℝ (W.coeff l) := hpW_eq ▸ Poly.differentiable_toFn pW
        rw [dzbar_congr_on_tailSubspace h.hn hW_diff (hiter_diff_neg 0 (t' + 1)) heq_on hw]
        rw [dzbar_neg lastIdx ((hiter_diff_pos 0 (t' + 1)) w)]
        simp only [Function.iterate_zero, id_eq]
        rw [← Function.iterate_succ_apply' (dzbar lastIdx) (t' + 1)]
    intro s'
    induction s' with
    | zero =>
      intro t' w hw
      simpa [baseFn] using step3_bar t' w hw
    | succ s' ih =>
      intro t' w hw
      let W := rightBracket
        (_root_.List.replicate s' (CVField.ofHol L_n) ++
          _root_.List.replicate t' (CVField.ofBar L_n))
        ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))
      have hrep : _root_.List.replicate (s' + 1) (CVField.ofHol L_n) ++
          _root_.List.replicate t' (CVField.ofBar L_n) =
          CVField.ofHol L_n ::
            (_root_.List.replicate s' (CVField.ofHol L_n) ++
              _root_.List.replicate t' (CVField.ofBar L_n)) := by
        rw [_root_.List.replicate_succ, _root_.List.cons_append]
      rw [hrep, rightBracket_cons]
      change ((CVField.ofHol L_n).bracket W).coeff l w = _
      rw [CVField.bracket_coeff]
      have hL_gen : ∀ Z ∈ _root_.List.replicate s' (CVField.ofHol L_n) ++
          _root_.List.replicate t' (CVField.ofBar L_n),
          Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n := by
        intro Z hZ
        rcases _root_.List.mem_append.mp hZ with hZ' | hZ'
        · rw [(_root_.List.mem_replicate.mp hZ').2]; exact Or.inl rfl
        · rw [(_root_.List.mem_replicate.mp hZ').2]; exact Or.inr rfl
      rcases hbr_form _ hL_gen with ⟨X₀, Xs₀, hX₀, hXs₀, hW_eq⟩
      have hW_mem : W ∈ HclassVF Λ.recip ((((X₀ :: Xs₀).length + 1 : ℕ) : ℝ) * Λ.recip lastIdx) := by
        change rightBracket _ _ ∈ _
        rw [hW_eq]
        exact step1.1 (X₀ :: Xs₀) (CVField.ofBar L_n) (fun Z hZ => by
          rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
          · exact hX₀
          · exact hXs₀ Z hZ') (Or.inr rfl)
      have hlen : 1 ≤ (X₀ :: Xs₀).length + 1 := by simp
      rcases step1.2 hlen hW_mem l (Or.inr rfl) with ⟨⟨pW, hpW_dep, hpW_eq⟩, _⟩
      have h1 : (CVField.ofHol L_n).apply (W.coeff l) w =
          -((dz lastIdx)^[s' + 1] ((dzbar lastIdx)^[t' + 1] baseFn) w) := by
        rw [hpW_eq, ofHol_apply_of_dependsOnZ h haS hpW_dep hw, ← hpW_eq]
        have heq_on : ∀ u ∈ W4.tailSubspace n (n - 1),
            W.coeff l u = -((dz lastIdx)^[s'] ((dzbar lastIdx)^[t' + 1] baseFn) u) := ih t'
        have hW_diff : Differentiable ℝ (W.coeff l) := hpW_eq ▸ Poly.differentiable_toFn pW
        rw [dz_congr_on_tailSubspace h.hn hW_diff (hiter_diff_neg s' (t' + 1)) heq_on hw]
        rw [dz_neg lastIdx ((hiter_diff_pos s' (t' + 1)) w)]
        rw [← Function.iterate_succ_apply' (dz lastIdx) s']
      have h2 : W.apply ((CVField.ofHol L_n).coeff l) w = 0 := by
        have hhol_mem : CVField.ofHol L_n ∈ HclassVF Λ.recip ((1 : ℕ) * Λ.recip lastIdx) := by
          rw [Nat.cast_one, one_mul]
          exact ofHol_mem_HclassVF h
        rcases step1.2 (le_refl 1) hhol_mem l (Or.inr rfl) with ⟨⟨pl, hpl_dep, hpl_eq⟩, _⟩
        have hW_van : ∀ k : Fin n, Λ l < Λ k → k ≠ lastIdx →
            W.coeff k w = 0 ∧ W.coeffBar k w = 0 := by
          intro k hk hkl
          have hstep2 := step2 Xs₀ X₀ (CVField.ofBar L_n) hX₀ hXs₀ (Or.inr rfl) k hk hkl w hw
          have hW_coeff : W.coeff k w = (rightBracket (X₀ :: Xs₀) (CVField.ofBar L_n)).coeff k w :=
            congrArg (fun Z : CVField n => Z.coeff k w) hW_eq
          have hW_coeffBar : W.coeffBar k w =
              (rightBracket (X₀ :: Xs₀) (CVField.ofBar L_n)).coeffBar k w :=
            congrArg (fun Z : CVField n => Z.coeffBar k w) hW_eq
          rw [hW_coeff, hW_coeffBar]
          exact hstep2
        have hW_last : W.coeff lastIdx w = 0 ∧ W.coeffBar lastIdx w = 0 := by
          have hlast := rightBracket_coeff_last_eq_zero h hX₀ hXs₀ (Or.inr rfl) w
          have hW_coeff : W.coeff lastIdx w =
              (rightBracket (X₀ :: Xs₀) (CVField.ofBar L_n)).coeff lastIdx w :=
            congrArg (fun Z : CVField n => Z.coeff lastIdx w) hW_eq
          have hW_coeffBar : W.coeffBar lastIdx w =
              (rightBracket (X₀ :: Xs₀) (CVField.ofBar L_n)).coeffBar lastIdx w :=
            congrArg (fun Z : CVField n => Z.coeffBar lastIdx w) hW_eq
          rw [hW_coeff, hW_coeffBar]
          exact hlast
        rw [hpl_eq, CVField.apply_def]
        have hs1 : (∑ k : Fin n, W.coeff k w * dz k (Poly.toFn pl) w) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hSk : Λ l < Λ k
          · by_cases hkl : k = lastIdx
            · subst hkl; rw [hW_last.1, zero_mul]
            · rw [(hW_van k hSk hkl).1, zero_mul]
          · rw [dz_eq_zero_of_dependsOnZ hpl_dep hSk w, mul_zero]
        have hs2 : (∑ k : Fin n, W.coeffBar k w * dzbar k (Poly.toFn pl) w) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hSk : Λ l < Λ k
          · by_cases hkl : k = lastIdx
            · subst hkl; rw [hW_last.2, zero_mul]
            · rw [(hW_van k hSk hkl).2, zero_mul]
          · rw [dzbar_eq_zero_of_dependsOnZ hpl_dep hSk w, mul_zero]
        rw [hs1, hs2, add_zero]
      rw [h1, h2, sub_zero]
  have hst := step3 (s - 1) (t - 1) z hz
  rwa [Nat.sub_add_cancel ht] at hst

end Catlin.C84.W3
