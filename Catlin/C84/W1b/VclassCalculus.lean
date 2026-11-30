import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.List
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.Vclass

private structure WeightedFnCalculus {n : ℕ} (μ : Fin n → ℝ) (C : ℝ → Set (Cn n → ℂ)) : Prop where
  zero_mem : ∀ t, (0 : Cn n → ℂ) ∈ C t
  add_mem : ∀ {t f g}, f ∈ C t → g ∈ C t → f + g ∈ C t
  smul_mem : ∀ (c : ℂ) {t f}, f ∈ C t → c • f ∈ C t
  conj_mem : ∀ {t f}, f ∈ C t → (fun z => conj (f z)) ∈ C t
  mul_mem : ∀ {t₁ t₂ f₁ f₂}, f₁ ∈ C t₁ → f₂ ∈ C t₂ → f₁ * f₂ ∈ C (t₁ + t₂)
  dz_mem : ∀ {t f}, f ∈ C t → ∀ k, dz k f ∈ C (t - μ k)
  dzbar_mem : ∀ {t f}, f ∈ C t → ∀ k, dzbar k f ∈ C (t - μ k)

private abbrev VFOf {n : ℕ} (μ : Fin n → ℝ) (C : ℝ → Set (Cn n → ℂ)) (w : ℝ) :
    Set (CVField n) :=
  {Z | ∀ k : Fin n, Z.coeff k ∈ C (μ k - w) ∧ Z.coeffBar k ∈ C (μ k - w)}

private theorem WeightedFnCalculus.congr_wt {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (_ : WeightedFnCalculus μ C) {t₁ t₂ : ℝ} (ht : t₁ = t₂) {f : Cn n → ℂ} (hf : f ∈ C t₁) :
    f ∈ C t₂ :=
  ht ▸ hf

private theorem WeightedFnCalculus.neg_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t) : -f ∈ C t := by
  have h : (-1 : ℂ) • f = -f := by funext z; simp
  rw [← h]
  exact hC.smul_mem (-1) hf

private theorem WeightedFnCalculus.sub_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t : ℝ} {f g : Cn n → ℂ} (hf : f ∈ C t) (hg : g ∈ C t) :
    f - g ∈ C t := by
  rw [sub_eq_add_neg]
  exact hC.add_mem hf (hC.neg_mem hg)

private theorem WeightedFnCalculus.sum_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {ι : Type*} (s : Finset ι) {t : ℝ} (F : ι → Cn n → ℂ)
    (hF : ∀ i ∈ s, F i ∈ C t) : (∑ i ∈ s, F i) ∈ C t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hC.zero_mem t
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hC.add_mem (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem WeightedFnCalculus.apply_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t w : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t)
    {Z : CVField n} (hZ : Z ∈ VFOf μ C w) : Z.apply f ∈ C (t - w) := by
  have heq : Z.apply f =
      (∑ k : Fin n, Z.coeff k * dz k f) + (∑ k : Fin n, Z.coeffBar k * dzbar k f) := by
    funext z
    simp [CVField.apply_def, Finset.sum_apply]
  rw [heq]
  refine hC.add_mem (hC.sum_mem Finset.univ _ fun k _ => ?_)
    (hC.sum_mem Finset.univ _ fun k _ => ?_)
  · exact hC.congr_wt (by ring) (hC.mul_mem (hZ k).1 (hC.dz_mem hf k))
  · exact hC.congr_wt (by ring) (hC.mul_mem (hZ k).2 (hC.dzbar_mem hf k))

private theorem WeightedFnCalculus.bracket_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {w₁ w₂ : ℝ} {X Y : CVField n}
    (hX : X ∈ VFOf μ C w₁) (hY : Y ∈ VFOf μ C w₂) :
    X.bracket Y ∈ VFOf μ C (w₁ + w₂) := by
  intro k
  have hc : (X.bracket Y).coeff k = X.apply (Y.coeff k) - Y.apply (X.coeff k) :=
    funext fun z => CVField.bracket_coeff X Y k z
  have hcb : (X.bracket Y).coeffBar k = X.apply (Y.coeffBar k) - Y.apply (X.coeffBar k) :=
    funext fun z => bracket_coeffBar X Y k z
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact hC.sub_mem
      (hC.congr_wt (by ring) (hC.apply_mem (hY k).1 hX))
      (hC.congr_wt (by ring) (hC.apply_mem (hX k).1 hY))
  · rw [hcb]
    exact hC.sub_mem
      (hC.congr_wt (by ring) (hC.apply_mem (hY k).2 hX))
      (hC.congr_wt (by ring) (hC.apply_mem (hX k).2 hY))

private theorem WeightedFnCalculus.d_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t w : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t)
    {Z : CVField n} (hZ : Z ∈ VFOf μ C w) : CVField.d f Z ∈ C (t - w) := by
  have heq : CVField.d f Z = ∑ k : Fin n, dz k f * Z.coeff k := by
    funext z
    simp [CVField.d, dAt_def, CVField.coeff, VField.coeff, Finset.sum_apply]
  rw [heq]
  refine hC.sum_mem Finset.univ _ fun k _ => ?_
  exact hC.congr_wt (by ring) (hC.mul_mem (hC.dz_mem hf k) (hZ k).1)

private theorem WeightedFnCalculus.ddbar_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t w₁ w₂ : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t)
    {X Y : CVField n} (hX : X ∈ VFOf μ C w₁) (hY : Y ∈ VFOf μ C w₂) :
    CVField.ddbar f X Y ∈ C (t - w₁ - w₂) := by
  have heq : CVField.ddbar f X Y =
      ∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k f) * (X.coeff j * Y.coeffBar k - Y.coeff j * X.coeffBar k) := by
    funext z
    rw [ddbar_eq_sum]
    simp [Finset.sum_apply]
  rw [heq]
  refine hC.sum_mem Finset.univ _ fun j _ => hC.sum_mem Finset.univ _ fun k _ => ?_
  have hfjk : dz j (dzbar k f) ∈ C (t - μ k - μ j) := hC.dz_mem (hC.dzbar_mem hf k) j
  have hxy : X.coeff j * Y.coeffBar k ∈ C ((μ j - w₁) + (μ k - w₂)) :=
    hC.mul_mem (hX j).1 (hY k).2
  have hyx : Y.coeff j * X.coeffBar k ∈ C ((μ j - w₁) + (μ k - w₂)) :=
    hC.congr_wt (by ring) (hC.mul_mem (hY j).1 (hX k).2)
  exact hC.congr_wt (by ring) (hC.mul_mem hfjk (hC.sub_mem hxy hyx))

private theorem WeightedFnCalculus.zero_vf_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) (w : ℝ) : (⟨0, 0⟩ : CVField n) ∈ VFOf μ C w := by
  intro k
  have hc : (⟨0, 0⟩ : CVField n).coeff k = 0 := rfl
  have hcb : (⟨0, 0⟩ : CVField n).coeffBar k = 0 := by
    funext z
    simp [CVField.coeffBar]
  rw [hc, hcb]
  exact ⟨hC.zero_mem _, hC.zero_mem _⟩

private theorem WeightedFnCalculus.add_vf_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {w : ℝ} {Z₁ Z₂ : CVField n}
    (hZ₁ : Z₁ ∈ VFOf μ C w) (hZ₂ : Z₂ ∈ VFOf μ C w) :
    (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n) ∈ VFOf μ C w := by
  intro k
  have hc : (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n).coeff k =
      Z₁.coeff k + Z₂.coeff k := rfl
  have hcb : (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n).coeffBar k =
      Z₁.coeffBar k + Z₂.coeffBar k := by
    funext z
    simp [CVField.coeffBar, map_add]
  rw [hc, hcb]
  exact ⟨hC.add_mem (hZ₁ k).1 (hZ₂ k).1, hC.add_mem (hZ₁ k).2 (hZ₂ k).2⟩

private theorem WeightedFnCalculus.smul_vf_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {w : ℝ} (c : ℂ) {Z : CVField n} (hZ : Z ∈ VFOf μ C w) :
    cvfieldOfCoeffs (fun k => c • Z.coeff k) (fun k => c • Z.coeffBar k) ∈ VFOf μ C w := by
  intro k
  simp only [coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs]
  exact ⟨hC.smul_mem c (hZ k).1, hC.smul_mem c (hZ k).2⟩

private theorem WeightedFnCalculus.conj_vf_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {w : ℝ} {Z : CVField n} (hZ : Z ∈ VFOf μ C w) :
    Z.conjugate ∈ VFOf μ C w := by
  intro k
  have hc : Z.conjugate.coeff k = fun z => conj (Z.coeffBar k z) := by
    funext z
    simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
  have hcb : Z.conjugate.coeffBar k = fun z => conj (Z.coeff k z) := by
    funext z
    simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
  rw [hc, hcb]
  exact ⟨hC.conj_mem (hZ k).2, hC.conj_mem (hZ k).1⟩

private theorem WeightedFnCalculus.mul_fn_vf_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {w s : ℝ} {g : Cn n → ℂ} (hg : g ∈ C s)
    {Z : CVField n} (hZ : Z ∈ VFOf μ C w) :
    cvfieldOfCoeffs (fun k => g * Z.coeff k) (fun k => g * Z.coeffBar k) ∈ VFOf μ C (w - s) := by
  intro k
  simp only [coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs]
  exact ⟨hC.congr_wt (by ring) (hC.mul_mem hg (hZ k).1),
         hC.congr_wt (by ring) (hC.mul_mem hg (hZ k).2)⟩

private theorem WeightedFnCalculus.evalListD_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t) :
    ∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
      2 ≤ Ls.length →
      (∀ i : Fin Ls.length, Ls.get i ∈ VFOf μ C (w i)) →
      evalListD f Ls ∈ C (t - ∑ i : Fin Ls.length, w i)
  | [], _, hlen, _ => by simp at hlen
  | [_], _, hlen, _ => by simp at hlen
  | [L₁, L₂], w, _, hw => by
    have hsum : (∑ i : Fin [L₁, L₂].length, w i) = w 0 + w 1 := Fin.sum_univ_two w
    rw [evalListD_pair, hsum]
    exact hC.d_mem hf (hC.bracket_mem (hw 0) (hw 1))
  | L₁ :: L₂ :: L₃ :: rest, w, _, hw => by
    have htail_len : 2 ≤ (L₂ :: L₃ :: rest).length := by simp
    have hsum : (∑ i : Fin (L₁ :: L₂ :: L₃ :: rest).length, w i) =
        w 0 + ∑ i : Fin (L₂ :: L₃ :: rest).length, w i.succ := Fin.sum_univ_succ w
    rw [evalListD_cons_of_two_le f L₁ htail_len, hsum]
    have hih := hC.evalListD_mem hf (L₂ :: L₃ :: rest) (fun i => w i.succ) htail_len
      (fun i => hw i.succ)
    exact hC.congr_wt (by ring) (hC.apply_mem hih (hw 0))

private theorem WeightedFnCalculus.applyList_mem {n : ℕ} {μ : Fin n → ℝ} {C : ℝ → Set (Cn n → ℂ)}
    (hC : WeightedFnCalculus μ C) {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ C t) :
    ∀ (Ms : _root_.List (CVField n)) (w : Fin Ms.length → ℝ),
      (∀ i : Fin Ms.length, Ms.get i ∈ VFOf μ C (w i)) →
      CVField.applyList Ms f ∈ C (t - ∑ i : Fin Ms.length, w i)
  | [], w, _ => by
    have hsum : (∑ i : Fin ([] : _root_.List (CVField n)).length, w i) = 0 := Fin.sum_univ_zero w
    rw [CVField.applyList_nil, hsum, sub_zero]
    exact hf
  | M :: rest, w, hw => by
    have hsum : (∑ i : Fin (M :: rest).length, w i) =
        w 0 + ∑ i : Fin rest.length, w i.succ := Fin.sum_univ_succ w
    rw [CVField.applyList_cons, hsum]
    have hih := hC.applyList_mem hf rest (fun i => w i.succ) (fun i => hw i.succ)
    exact hC.congr_wt (by ring) (hC.apply_mem hih (hw 0))

private theorem aclass_calculus {n : ℕ} (Λ : Weight n) :
    WeightedFnCalculus Λ.recip (Aclass Λ.recip) := by
  have hb := Aclass.basic Λ
  have hl := lem31 Λ
  refine ⟨fun t => (hb.1 t).1,
    fun hf hg => (hb.1 _).2.1 _ hf _ hg,
    fun c {_ _} hf => (hb.1 _).2.2.1 c _ hf,
    fun hf => (hb.1 _).2.2.2.1 _ hf,
    fun {t₁ t₂ f₁ f₂} hf₁ hf₂ => ?_,
    fun hf k => (hl.1 _ _ hf k).1,
    fun hf k => (hl.1 _ _ hf k).2⟩
  have hprod := hl.2.2.2.1 2 ![t₁, t₂] ![f₁, f₂] fun i => by
    fin_cases i
    · exact hf₁
    · exact hf₂
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hprod

private theorem hclassFn_calculus {n : ℕ} (Λ : Weight n) :
    WeightedFnCalculus Λ.recip (HclassFn Λ.recip) := by
  have hH := (Aclass.basic Λ).2.2.2.2.2
  have hl := lem31 Λ
  refine ⟨fun t => ⟨0, (hH t).1, by funext z; simp [Poly.toFn, Poly.zeval]⟩,
    fun {t f g} hf hg => ?_,
    fun c {t f} hf => ?_,
    fun {t f} hf => ?_,
    fun {t₁ t₂ f₁ f₂} hf₁ hf₂ => ?_,
    fun hf k => (hl.2.2.1 _ _ hf k).1,
    fun hf k => (hl.2.2.1 _ _ hf k).2⟩
  · obtain ⟨p, hp, rfl⟩ := hf
    obtain ⟨q, hq, rfl⟩ := hg
    exact ⟨p + q, (hH t).2.1 p hp q hq, by funext z; simp [Poly.toFn]⟩
  · obtain ⟨p, hp, rfl⟩ := hf
    refine ⟨c • p, (hH t).2.2.1 c p hp, ?_⟩
    funext z
    rw [MvPolynomial.smul_eq_C_mul]
    simp [Poly.toFn, smul_eq_mul]
  · obtain ⟨p, hp, rfl⟩ := hf
    exact ⟨Poly.conjPoly p, (hH t).2.2.2 p hp,
      by funext z; exact (Poly.toFn_conjPoly p z).symm⟩
  · have hprod := hl.2.2.2.2.2.1 2 ![t₁, t₂] ![f₁, f₂] fun i => by
      fin_cases i
      · exact hf₁
      · exact hf₂
    simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hprod

/-- [c84:aux:W1-V-calculus] Weight-shift calculus for vector fields, brackets, forms, and lists in `Vclass` and `HclassVF`. -/
theorem calculus {n : ℕ} (Λ : Weight n) :
    ((∀ (t w : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ Z ∈ Vclass Λ.recip w,
        Z.apply f ∈ Aclass Λ.recip (t - w)) ∧
      (∀ (w₁ w₂ : ℝ), ∀ X ∈ Vclass Λ.recip w₁, ∀ Y ∈ Vclass Λ.recip w₂,
        X.bracket Y ∈ Vclass Λ.recip (w₁ + w₂)) ∧
      (∀ (t w : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ Z ∈ Vclass Λ.recip w,
        CVField.d f Z ∈ Aclass Λ.recip (t - w)) ∧
      (∀ (t w₁ w₂ : ℝ), ∀ f ∈ Aclass Λ.recip t,
        ∀ X ∈ Vclass Λ.recip w₁, ∀ Y ∈ Vclass Λ.recip w₂,
        CVField.ddbar f X Y ∈ Aclass Λ.recip (t - w₁ - w₂)) ∧
      (∀ w : ℝ,
        (⟨0, 0⟩ : CVField n) ∈ Vclass Λ.recip w ∧
        (∀ Z₁ ∈ Vclass Λ.recip w, ∀ Z₂ ∈ Vclass Λ.recip w,
          (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n) ∈ Vclass Λ.recip w) ∧
        (∀ (c : ℂ), ∀ Z ∈ Vclass Λ.recip w,
          cvfieldOfCoeffs (fun k => c • Z.coeff k) (fun k => c • Z.coeffBar k) ∈
            Vclass Λ.recip w) ∧
        (∀ Z ∈ Vclass Λ.recip w, Z.conjugate ∈ Vclass Λ.recip w) ∧
        (∀ g : Cn n → ℂ, SmoothNear g 0 → ∀ Z ∈ Vclass Λ.recip w,
          cvfieldOfCoeffs (fun k => g * Z.coeff k) (fun k => g * Z.coeffBar k) ∈
            Vclass Λ.recip w) ∧
        (∀ w' : ℝ, w ≤ w' → Vclass Λ.recip w ⊆ Vclass Λ.recip w')) ∧
      (∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t,
        (∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
          2 ≤ Ls.length →
          (∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i)) →
          evalListD f Ls ∈ Aclass Λ.recip (t - ∑ i : Fin Ls.length, w i)) ∧
        (∀ (Ms : _root_.List (CVField n)) (w : Fin Ms.length → ℝ),
          (∀ i : Fin Ms.length, Ms.get i ∈ Vclass Λ.recip (w i)) →
          CVField.applyList Ms f ∈ Aclass Λ.recip (t - ∑ i : Fin Ms.length, w i)))) ∧
    ((∀ (t w : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ Z ∈ HclassVF Λ.recip w,
        Z.apply f ∈ HclassFn Λ.recip (t - w)) ∧
      (∀ (w₁ w₂ : ℝ), ∀ X ∈ HclassVF Λ.recip w₁, ∀ Y ∈ HclassVF Λ.recip w₂,
        X.bracket Y ∈ HclassVF Λ.recip (w₁ + w₂)) ∧
      (∀ (t w : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ Z ∈ HclassVF Λ.recip w,
        CVField.d f Z ∈ HclassFn Λ.recip (t - w)) ∧
      (∀ (t w₁ w₂ : ℝ), ∀ f ∈ HclassFn Λ.recip t,
        ∀ X ∈ HclassVF Λ.recip w₁, ∀ Y ∈ HclassVF Λ.recip w₂,
        CVField.ddbar f X Y ∈ HclassFn Λ.recip (t - w₁ - w₂)) ∧
      (∀ w : ℝ,
        (⟨0, 0⟩ : CVField n) ∈ HclassVF Λ.recip w ∧
        (∀ Z₁ ∈ HclassVF Λ.recip w, ∀ Z₂ ∈ HclassVF Λ.recip w,
          (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n) ∈ HclassVF Λ.recip w) ∧
        (∀ (c : ℂ), ∀ Z ∈ HclassVF Λ.recip w,
          cvfieldOfCoeffs (fun k => c • Z.coeff k) (fun k => c • Z.coeffBar k) ∈
            HclassVF Λ.recip w) ∧
        (∀ Z ∈ HclassVF Λ.recip w, Z.conjugate ∈ HclassVF Λ.recip w) ∧
        (∀ (s : ℝ), ∀ g ∈ HclassFn Λ.recip s, ∀ Z ∈ HclassVF Λ.recip w,
          cvfieldOfCoeffs (fun k => g * Z.coeff k) (fun k => g * Z.coeffBar k) ∈
            HclassVF Λ.recip (w - s))) ∧
      (∀ (t : ℝ), ∀ f ∈ HclassFn Λ.recip t,
        (∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
          2 ≤ Ls.length →
          (∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (w i)) →
          evalListD f Ls ∈ HclassFn Λ.recip (t - ∑ i : Fin Ls.length, w i)) ∧
        (∀ (Ms : _root_.List (CVField n)) (w : Fin Ms.length → ℝ),
          (∀ i : Fin Ms.length, Ms.get i ∈ HclassVF Λ.recip (w i)) →
          CVField.applyList Ms f ∈ HclassFn Λ.recip (t - ∑ i : Fin Ms.length, w i)))) := by
  have hA := aclass_calculus Λ
  have hH := hclassFn_calculus Λ
  have hl := lem31 Λ
  -- Step 1 (a): Action of Z ∈ Vclass(w) lowers Aclass(t) weight by w
  have step1 : ∀ (t w : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ Z ∈ Vclass Λ.recip w,
      Z.apply f ∈ Aclass Λ.recip (t - w) :=
    fun _ _ _ hf _ hZ => hA.apply_mem hf hZ
  -- Step 2 (b): Lie bracket [X, Y] lies in Vclass(w₁ + w₂)
  have step2 : ∀ (w₁ w₂ : ℝ), ∀ X ∈ Vclass Λ.recip w₁, ∀ Y ∈ Vclass Λ.recip w₂,
      X.bracket Y ∈ Vclass Λ.recip (w₁ + w₂) :=
    fun _ _ _ hX _ hY => hA.bracket_mem hX hY
  -- Step 3 (c): Evaluation of ∂f on Z ∈ Vclass(w) lies in Aclass(t - w)
  have step3 : ∀ (t w : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ Z ∈ Vclass Λ.recip w,
      CVField.d f Z ∈ Aclass Λ.recip (t - w) :=
    fun _ _ _ hf _ hZ => hA.d_mem hf hZ
  -- Step 4 (d): Evaluation of ∂∂̄f on X ∈ Vclass(w₁), Y ∈ Vclass(w₂) lies in Aclass(t - w₁ - w₂)
  have step4 : ∀ (t w₁ w₂ : ℝ), ∀ f ∈ Aclass Λ.recip t,
      ∀ X ∈ Vclass Λ.recip w₁, ∀ Y ∈ Vclass Λ.recip w₂,
      CVField.ddbar f X Y ∈ Aclass Λ.recip (t - w₁ - w₂) :=
    fun _ _ _ _ hf _ hX _ hY => hA.ddbar_mem hf hX hY
  -- Step 5 (e): Vector-space, conjugation, smooth-multiplier, and monotonicity properties of Vclass
  have step5 : ∀ w : ℝ,
      (⟨0, 0⟩ : CVField n) ∈ Vclass Λ.recip w ∧
      (∀ Z₁ ∈ Vclass Λ.recip w, ∀ Z₂ ∈ Vclass Λ.recip w,
        (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n) ∈ Vclass Λ.recip w) ∧
      (∀ (c : ℂ), ∀ Z ∈ Vclass Λ.recip w,
        cvfieldOfCoeffs (fun k => c • Z.coeff k) (fun k => c • Z.coeffBar k) ∈
          Vclass Λ.recip w) ∧
      (∀ Z ∈ Vclass Λ.recip w, Z.conjugate ∈ Vclass Λ.recip w) ∧
      (∀ g : Cn n → ℂ, SmoothNear g 0 → ∀ Z ∈ Vclass Λ.recip w,
        cvfieldOfCoeffs (fun k => g * Z.coeff k) (fun k => g * Z.coeffBar k) ∈
          Vclass Λ.recip w) ∧
      (∀ w' : ℝ, w ≤ w' → Vclass Λ.recip w ⊆ Vclass Λ.recip w') := by
    intro w
    refine ⟨hA.zero_vf_mem w,
      fun _ hZ₁ _ hZ₂ => hA.add_vf_mem hZ₁ hZ₂,
      fun c _ hZ => hA.smul_vf_mem c hZ,
      fun _ hZ => hA.conj_vf_mem hZ,
      fun g hg _ hZ => ?_,
      fun _ hw' => Vclass.mono hw'⟩
    have hg0 : g ∈ Aclass Λ.recip 0 := (hl.2.2.2.2.2.2 g hg).1
    have hm := hA.mul_fn_vf_mem hg0 hZ
    rwa [sub_zero] at hm
  -- Step 6 (f): List evaluations evalListD and CVField.applyList in Aclass
  have step6 : ∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t,
      (∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
        2 ≤ Ls.length →
        (∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i)) →
        evalListD f Ls ∈ Aclass Λ.recip (t - ∑ i : Fin Ls.length, w i)) ∧
      (∀ (Ms : _root_.List (CVField n)) (w : Fin Ms.length → ℝ),
        (∀ i : Fin Ms.length, Ms.get i ∈ Vclass Λ.recip (w i)) →
        CVField.applyList Ms f ∈ Aclass Λ.recip (t - ∑ i : Fin Ms.length, w i)) :=
    fun _ _ hf => ⟨hA.evalListD_mem hf, hA.applyList_mem hf⟩
  -- Step 7: Homogeneous versions for HclassFn and HclassVF
  have step7 :
      (∀ (t w : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ Z ∈ HclassVF Λ.recip w,
        Z.apply f ∈ HclassFn Λ.recip (t - w)) ∧
      (∀ (w₁ w₂ : ℝ), ∀ X ∈ HclassVF Λ.recip w₁, ∀ Y ∈ HclassVF Λ.recip w₂,
        X.bracket Y ∈ HclassVF Λ.recip (w₁ + w₂)) ∧
      (∀ (t w : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ Z ∈ HclassVF Λ.recip w,
        CVField.d f Z ∈ HclassFn Λ.recip (t - w)) ∧
      (∀ (t w₁ w₂ : ℝ), ∀ f ∈ HclassFn Λ.recip t,
        ∀ X ∈ HclassVF Λ.recip w₁, ∀ Y ∈ HclassVF Λ.recip w₂,
        CVField.ddbar f X Y ∈ HclassFn Λ.recip (t - w₁ - w₂)) ∧
      (∀ w : ℝ,
        (⟨0, 0⟩ : CVField n) ∈ HclassVF Λ.recip w ∧
        (∀ Z₁ ∈ HclassVF Λ.recip w, ∀ Z₂ ∈ HclassVF Λ.recip w,
          (⟨Z₁.hol + Z₂.hol, Z₁.bar + Z₂.bar⟩ : CVField n) ∈ HclassVF Λ.recip w) ∧
        (∀ (c : ℂ), ∀ Z ∈ HclassVF Λ.recip w,
          cvfieldOfCoeffs (fun k => c • Z.coeff k) (fun k => c • Z.coeffBar k) ∈
            HclassVF Λ.recip w) ∧
        (∀ Z ∈ HclassVF Λ.recip w, Z.conjugate ∈ HclassVF Λ.recip w) ∧
        (∀ (s : ℝ), ∀ g ∈ HclassFn Λ.recip s, ∀ Z ∈ HclassVF Λ.recip w,
          cvfieldOfCoeffs (fun k => g * Z.coeff k) (fun k => g * Z.coeffBar k) ∈
            HclassVF Λ.recip (w - s))) ∧
      (∀ (t : ℝ), ∀ f ∈ HclassFn Λ.recip t,
        (∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
          2 ≤ Ls.length →
          (∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (w i)) →
          evalListD f Ls ∈ HclassFn Λ.recip (t - ∑ i : Fin Ls.length, w i)) ∧
        (∀ (Ms : _root_.List (CVField n)) (w : Fin Ms.length → ℝ),
          (∀ i : Fin Ms.length, Ms.get i ∈ HclassVF Λ.recip (w i)) →
          CVField.applyList Ms f ∈ HclassFn Λ.recip (t - ∑ i : Fin Ms.length, w i))) :=
    ⟨fun _ _ _ hf _ hZ => hH.apply_mem hf hZ,
     fun _ _ _ hX _ hY => hH.bracket_mem hX hY,
     fun _ _ _ hf _ hZ => hH.d_mem hf hZ,
     fun _ _ _ _ hf _ hX _ hY => hH.ddbar_mem hf hX hY,
     fun w => ⟨hH.zero_vf_mem w,
       fun _ hZ₁ _ hZ₂ => hH.add_vf_mem hZ₁ hZ₂,
       fun c _ hZ => hH.smul_vf_mem c hZ,
       fun _ hZ => hH.conj_vf_mem hZ,
       fun _ _ hg _ hZ => hH.mul_fn_vf_mem hg hZ⟩,
     fun _ _ hf => ⟨hH.evalListD_mem hf, hH.applyList_mem hf⟩⟩
  exact ⟨⟨step1, step2, step3, step4, step5, step6⟩, step7⟩

end Catlin.C84.Vclass
