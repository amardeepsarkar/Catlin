import Mathlib
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.DetWeight
import Catlin.C84.W4b.FieldWeight
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.NormalizedFacts
import Catlin.C84.W4d.Model10

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  simp [Poly.toFn]

private theorem hclassFn_neg {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) : -f ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨(-1 : ℂ) • p, Hclass.smul (-1) hp, ?_⟩
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem hclassFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ HclassFn μ t) :
    (fun z => ∑ i ∈ s, F i z) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hclassFn_zero μ t
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem hclassFn_const_zero {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) (c : ℂ) :
    (fun _ : Cn n => c) ∈ HclassFn Λ.recip 0 := by
  rw [(Hcalculus Λ hfin).1.2.2.2]
  exact ⟨c, rfl⟩

private theorem coord_mem_HclassVF10 {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) (j : Fin n) :
    VField.coord j ∈ HclassVF10 Λ.recip (Λ.recip j) := by
  intro k
  by_cases hk : k = j
  · subst hk
    rw [sub_self]
    have heq : (VField.coord k).coeff k = fun _ : Cn n => (1 : ℂ) := by
      funext z
      simp [VField.coeff, VField.coord]
    rw [heq]
    exact hclassFn_const_zero Λ hfin 1
  · have heq : (VField.coord j).coeff k = (0 : Cn n → ℂ) := by
      funext z
      simp [VField.coeff, VField.coord, hk]
    rw [heq]
    exact hclassFn_zero Λ.recip (Λ.recip k - Λ.recip j)

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofHol L ∈ HclassVF μ w := by
  intro k
  refine ⟨hL k, ?_⟩
  refine ⟨0, zero_mem_Hclass μ (μ k - w), ?_⟩
  funext z
  simp [CVField.coeffBar, Poly.toFn, Poly.zeval]

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofBar L ∈ HclassVF μ w := by
  simpa using HclassVF.conjugate (ofHol_mem_HclassVF hL)

private theorem canonicalEntry_mem_HclassFn {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ) (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ) (r : Fin v) (j : Fin n) :
    (fun z : Cn n =>
      if 1 ≤ r.val ∧ r.val ≤ p then
        LeviForm (B.r ⟨0, B.hn⟩) z (Cn.e j) (B.L ⟨r.val, lt_trans r.isLt hv⟩ z)
      else
        dz j (cplx (B.r ⟨r.val, lt_trans r.isLt hv⟩)) z) ∈
      HclassFn Λ.recip (Λ.recip ⟨r.val, lt_trans r.isLt hv⟩ - Λ.recip j) := by
  have hfin : Λ.IsFinite := hstd.isFinite
  obtain ⟨hr1_hom, hrk_hom, hL_hom⟩ := (isHomogRelativeTo_univ_iff Λ B).mp hhom.2
  have hrecip0 : Λ.recip ⟨0, B.hn⟩ = 1 := by
    rw [Weight.recip_apply, hstd.hasBaseWeights.1 B.hn, wtRecip_one]
  let r' : Fin n := ⟨r.val, lt_trans r.isLt hv⟩
  by_cases hspec : 1 ≤ r.val ∧ r.val ≤ p
  · have hfun : (fun z : Cn n =>
        if 1 ≤ r.val ∧ r.val ≤ p then
          LeviForm (B.r ⟨0, B.hn⟩) z (Cn.e j) (B.L r' z)
        else
          dz j (cplx (B.r r')) z) =
        CVField.ddbar (cplx B.r1) (CVField.ofHol (VField.coord j)) (CVField.ofBar (B.L r')) := by
      funext z
      simp only [hspec, and_self, ↓reduceIte]
      rw [CVField.ddbar_ofHol_ofBar]
      rfl
    change _ ∈ _
    rw [show (fun z : Cn n =>
        if 1 ≤ r.val ∧ r.val ≤ p then
          LeviForm (B.r ⟨0, B.hn⟩) z (Cn.e j) (B.L ⟨r.val, lt_trans r.isLt hv⟩ z)
        else
          dz j (cplx (B.r ⟨r.val, lt_trans r.isLt hv⟩)) z) =
        CVField.ddbar (cplx B.r1) (CVField.ofHol (VField.coord j)) (CVField.ofBar (B.L r')) from hfun]
    have hr1_1 : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
      change cplx (B.r ⟨0, B.hn⟩) ∈ HclassFn Λ.recip 1
      rwa [← hrecip0]
    have hddbar :=
      (fieldWeight Λ hfin
        (ofHol_mem_HclassVF (coord_mem_HclassVF10 Λ hfin j)) (CVField.isPure_ofHol _)
        (ofBar_mem_HclassVF (hL_hom r' hspec.1 r.isLt)) (CVField.isPure_ofBar _)).2.2
        (cplx B.r1) hr1_1
    have hrec_r : Λ.recip r' = 1 / 2 := by
      rw [Weight.recip_apply, hstd.hasBaseWeights.2 r' hspec.1 hspec.2, wtRecip_ofNat]
      norm_num
    have hwt : 1 - Λ.recip j - Λ.recip r' = Λ.recip r' - Λ.recip j := by
      rw [hrec_r]
      ring
    rw [hwt] at hddbar
    exact hddbar.2
  · have hfun : (fun z : Cn n =>
        if 1 ≤ r.val ∧ r.val ≤ p then
          LeviForm (B.r ⟨0, B.hn⟩) z (Cn.e j) (B.L ⟨r.val, lt_trans r.isLt hv⟩ z)
        else
          dz j (cplx (B.r ⟨r.val, lt_trans r.isLt hv⟩)) z) =
        dz j (cplx (B.r r')) := by
      funext z
      simp [hspec, r']
    rw [hfun]
    have hrr : cplx (B.r r') ∈ HclassFn Λ.recip (Λ.recip r') := by
      by_cases hr0 : r.val = 0
      · have hreq : r' = ⟨0, B.hn⟩ := Fin.ext hr0
        rw [hreq]
        exact hr1_hom
      · have hrp : p + 1 ≤ r'.val := by dsimp [r']; omega
        exact hrk_hom r' hrp r.isLt
    exact ((Hcalculus Λ hfin).2.2.1 (Λ.recip r') j).2 (cplx (B.r r')) hrr |>.1

/-- [c84:aux:W4-canonical-fields] Invertibility and weight homogeneity of the `v × v` canonical
matrix `M(z)`, and existence, uniqueness, pointwise characterization, and coordinate reduction of
the canonical homogeneous fields `L^c_j ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)` of `𝒯_{v+1}(ℬ_v)`. -/
theorem canonicalFields {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ)
    (hnorm : Normalized p v B.toBoundaryData) :
    let M : Cn n → Matrix (Fin v) (Fin v) ℂ :=
      canonicalMatrix B.toBoundaryData p v B.hvn
    let Lc : Fin n → VField n :=
      canonicalField B.toBoundaryData p v B.hvn
    ((M 0).det ≠ 0 ∧
      (∀ z : Cn n, (M z).det = (M 0).det ∧ IsUnit (M z)) ∧
      (∀ i r : Fin v,
        (fun z : Cn n => (M z)⁻¹ i r) ∈
          HclassFn Λ.recip
            (Λ.recip ⟨i.val, lt_trans i.isLt hv⟩ - Λ.recip ⟨r.val, lt_trans r.isLt hv⟩))) ∧
    (∀ j : Fin n, v ≤ j.val →
      (∀ l : Fin n, v ≤ l.val → ∀ z : Cn n, Lc j z l = if l = j then 1 else 0) ∧
      B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Lc j) ∧
      (∀ i : Fin n, i.val < v →
        (Lc j).coeff i ∈ HclassFn Λ.recip (Λ.recip i - Λ.recip j)) ∧
      Lc j ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
      (∀ X : VField n,
        (∀ l : Fin n, v ≤ l.val → ∀ z : Cn n, X z l = if l = j then 1 else 0) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        X = Lc j)) ∧
    (∀ (j : Fin n), v ≤ j.val → ∀ (z ξ : Cn n),
      ξ ∈ B.toBoundaryData.pointwiseT p v z →
      ξ - Cn.e j ∈
        Submodule.span ℂ ((fun i : Fin v => (Cn.e ⟨i.val, lt_trans i.isLt hv⟩ : Cn n)) '' Set.univ) →
      ξ = Lc j z) ∧
    (∀ (j : Fin n), v ≤ j.val → ∀ z : Cn n,
      (∀ k : Fin n, IsActiveSystemIdx p v k → dz j (cplx (B.r k)) z = 0) →
      (∀ m : Fin n, IsSpecialIdx p m →
        CVField.ddbar (cplx B.r1) (CVField.ofHol (VField.coord j)) (CVField.ofBar (B.L m)) z = 0) →
      Lc j z = Cn.e j) := by
  classical
  intro M Lc
  have hfin : Λ.IsFinite := hstd.isFinite
  let u : Fin v → ℝ := fun r => Λ.recip ⟨r.val, lt_trans r.isLt hv⟩
  -- Step 1: Weight homogeneity M_{ri} ∈ ℋ(1/λ_r - 1/λ_i; Λ)
  have step1 : ∀ r i : Fin v, (fun z : Cn n => M z r i) ∈ HclassFn Λ.recip (u r - u i) := by
    intro r i
    simpa [M, canonicalMatrix, u] using
      canonicalEntry_mem_HclassFn hv Λ hstd B hhom r ⟨i.val, lt_trans i.isLt hv⟩
  -- Step 2: Explicit block structure of M(0) and det M(0) ≠ 0
  have step2 : (M 0).det ≠ 0 := by
    let specIdx : Fin p → Fin n := fun a =>
      ⟨a.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ a.isLt) (le_trans B.hpv B.hvn)⟩
    let C : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun a b : Fin p => B.L (specIdx a) 0 (specIdx b)
    have hNF := normalizedFacts Λ hstd hgamma B hhom
    have hC_unit : IsUnit C := hNF.1.2.1
    have hNF_norm := hNF.2.2 hnorm
    have hdz0 := hNF_norm.2.1
    have hddbar0 := hNF_norm.2.2.1
    have hM0_nonspec : ∀ r i : Fin v, ¬ (1 ≤ r.val ∧ r.val ≤ p) →
        M 0 r i = if i = r then 1 else 0 := by
      intro r i hr
      let r' : Fin n := ⟨r.val, lt_trans r.isLt hv⟩
      let i' : Fin n := ⟨i.val, lt_trans i.isLt hv⟩
      have hact : IsActiveSystemIdx p v r' := by
        dsimp [IsActiveSystemIdx, r']
        have := r.isLt
        omega
      have hval : M 0 r i = dz i' (cplx (B.r r')) 0 := by
        simp [M, canonicalMatrix, hr, i', r']
      rw [hval, hdz0 r' hact i']
      by_cases hir : i = r
      · subst hir; simp [i', r']
      · have hne : i' ≠ r' := fun h => hir (Fin.ext (by
          have hv' := congrArg (fun x : Fin n => x.val) h
          simpa [i', r'] using hv'))
        simp [hir, hne]
    have hM0_spec : ∀ r i : Fin v, ∀ hr : (1 ≤ r.val ∧ r.val ≤ p),
        M 0 r i =
          if hi : 1 ≤ i.val ∧ i.val ≤ p then
            starRingEnd ℂ (C ⟨r.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩)
          else 0 := by
      intro r i hr
      let r' : Fin n := ⟨r.val, lt_trans r.isLt hv⟩
      let i' : Fin n := ⟨i.val, lt_trans i.isLt hv⟩
      have hval : M 0 r i = LeviForm (B.r ⟨0, B.hn⟩) 0 (Cn.e i') (B.L r' 0) := by
        simp [M, canonicalMatrix, hr, i', r']
      rw [hval, LeviForm, leviAt_def]
      change (∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k (cplx B.r1)) 0 * (Cn.e i' : Cn n) j * starRingEnd ℂ (B.L r' 0 k)) = _
      have houter : (∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k (cplx B.r1)) 0 * (Cn.e i' : Cn n) j * starRingEnd ℂ (B.L r' 0 k)) =
          ∑ k : Fin n, dz i' (dzbar k (cplx B.r1)) 0 * starRingEnd ℂ (B.L r' 0 k) := by
        rw [Finset.sum_eq_single i']
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i'))
      rw [houter]
      by_cases hi : 1 ≤ i.val ∧ i.val ≤ p
      · simp only [hi, and_self, ↓reduceDIte]
        rw [Finset.sum_eq_single i']
        · have hi' : 1 ≤ i'.val ∧ i'.val ≤ p := hi
          rw [hddbar0 i' i']
          simp only [hi', and_self, ↓reduceIte, one_mul]
          have hr_eq : specIdx ⟨r.val - 1, by omega⟩ = r' := Fin.ext (by dsimp [specIdx, r']; omega)
          have hi_eq : specIdx ⟨i.val - 1, by omega⟩ = i' := Fin.ext (by dsimp [specIdx, i']; omega)
          simp [C, hr_eq, hi_eq]
        · intro k _ hk
          rw [hddbar0 i' k]
          simp [Ne.symm hk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i'))
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hi' : ¬ (1 ≤ i'.val ∧ i'.val ≤ p) := hi
        rw [hddbar0 i' k]
        simp [hi']
    by_contra hdet0
    obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hx_nonspec : ∀ r : Fin v, ¬ (1 ≤ r.val ∧ r.val ≤ p) → x r = 0 := by
      intro r hr
      have hr0 := congrFun hx_mul r
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hr0
      rw [Finset.sum_eq_single r] at hr0
      · simpa [hM0_nonspec r r hr] using hr0
      · intro i _ hir
        rw [hM0_nonspec r i hr]
        simp [hir]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ r))
    let embed : Fin p → Fin v := fun b => ⟨b.val + 1, by have := B.hpv; omega⟩
    let y : Fin p → ℂ := fun b => x (embed b)
    have hy_mul : (C.map (starRingEnd ℂ)).mulVec y = 0 := by
      ext a
      have hr0 := congrFun hx_mul (embed a)
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hr0
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin v))
        (fun i => 1 ≤ i.val ∧ i.val ≤ p)] at hr0
      have hnot_sum : (∑ i ∈ (Finset.univ : Finset (Fin v)).filter
          (fun i => ¬ (1 ≤ i.val ∧ i.val ≤ p)), M 0 (embed a) i * x i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hni : ¬ (1 ≤ i.val ∧ i.val ≤ p) := (Finset.mem_filter.mp hi).2
        rw [hx_nonspec i hni, mul_zero]
      rw [hnot_sum, add_zero] at hr0
      have hspec_sum : (∑ i ∈ (Finset.univ : Finset (Fin v)).filter
          (fun i => 1 ≤ i.val ∧ i.val ≤ p), M 0 (embed a) i * x i) =
          ∑ b : Fin p, starRingEnd ℂ (C a b) * y b := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv_eq := congrArg Fin.val heq
          dsimp at hv_eq
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨embed b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp [embed]; omega
          · exact Fin.ext (by dsimp [embed])
        · intro i hi
          have hi_spec : 1 ≤ i.val ∧ i.val ≤ p := (Finset.mem_filter.mp hi).2
          have ha_spec : 1 ≤ (embed a).val ∧ (embed a).val ≤ p := by dsimp [embed]; omega
          rw [hM0_spec (embed a) i ha_spec]
          simp only [hi_spec, and_self, ↓reduceDIte]
          have ha_idx : (⟨(embed a).val - 1, by omega⟩ : Fin p) = a :=
            Fin.ext (by dsimp [embed])
          have hxi : x i = y ⟨i.val - 1, by omega⟩ := by
            dsimp [y]
            congr 1
            exact Fin.ext (by dsimp [embed]; omega)
          rw [ha_idx, hxi]
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← hspec_sum]
      exact hr0
    have hCbar_det : (C.map (starRingEnd ℂ)).det ≠ 0 := by
      change ((starRingEnd ℂ).mapMatrix C).det ≠ 0
      rw [← (starRingEnd ℂ).map_det C]
      have hC_det : C.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp hC_unit)
      exact star_ne_zero.mpr hC_det
    have hy0 : y = 0 := by
      have hdet_unit : IsUnit (C.map (starRingEnd ℂ)).det := isUnit_iff_ne_zero.mpr hCbar_det
      calc y = (1 : Matrix (Fin p) (Fin p) ℂ).mulVec y := (Matrix.one_mulVec y).symm
        _ = ((C.map (starRingEnd ℂ))⁻¹ * C.map (starRingEnd ℂ)).mulVec y := by
            rw [Matrix.nonsing_inv_mul _ hdet_unit]
        _ = (C.map (starRingEnd ℂ))⁻¹.mulVec ((C.map (starRingEnd ℂ)).mulVec y) :=
            (Matrix.mulVec_mulVec y _ _).symm
        _ = (C.map (starRingEnd ℂ))⁻¹.mulVec 0 := by rw [hy_mul]
        _ = 0 := Matrix.mulVec_zero _
    apply hx_ne
    funext i
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ p
    · have hy_i := congrFun hy0 ⟨i.val - 1, by omega⟩
      have hemb : embed ⟨i.val - 1, by omega⟩ = i := Fin.ext (by dsimp [embed]; omega)
      simpa [y, hemb] using hy_i
    · exact hx_nonspec i hi
  -- Step 3: Part (a) via DetWeight since row and column weights are both u
  have step3 :
      (M 0).det ≠ 0 ∧
      (∀ z : Cn n, (M z).det = (M 0).det ∧ IsUnit (M z)) ∧
      (∀ i r : Fin v,
        (fun z : Cn n => (M z)⁻¹ i r) ∈
          HclassFn Λ.recip
            (Λ.recip ⟨i.val, lt_trans i.isLt hv⟩ - Λ.recip ⟨r.val, lt_trans r.isLt hv⟩)) := by
    let MP : Matrix (Fin v) (Fin v) (Poly (Fin n)) :=
      Matrix.of fun r i => (step1 r i).choose
    have hMP : ∀ r i : Fin v, MP r i ∈ Hclass Λ.recip (u r - u i) :=
      fun r i => (step1 r i).choose_spec.1
    have hMP_fn : ∀ z : Cn n, MP.map (fun p => Poly.toFn p z) = M z := by
      intro z
      ext r i
      exact (congrFun (step1 r i).choose_spec.2 z).symm
    have hdet0 : (MP.map (fun p => Poly.toFn p 0)).det ≠ 0 := by
      rw [hMP_fn 0]
      exact step2
    have hDW := (detWeight Λ hfin (by have := B.hpv; omega : 1 ≤ v) u u MP hMP).2.2 rfl hdet0
    refine ⟨step2, ?_, ?_⟩
    · intro z
      have hdz := hDW.1 z
      have huz := hDW.2.1 z
      rw [hMP_fn z, hMP_fn 0] at hdz
      rw [hMP_fn z] at huz
      exact ⟨hdz.1, huz⟩
    · intro i r
      simpa [hMP_fn, u] using hDW.2.2 i r
  -- Step 4: Pointwise T_{v+1} characterization and weight homogeneity c_r ∈ ℋ(u_r - 1/λ_j; Λ)
  have step4 :
      (∀ j : Fin n, v ≤ j.val → ∀ z : Cn n, ∀ ξ : Cn n,
        (∀ l : Fin n, v ≤ l.val → ξ l = if l = j then 1 else 0) →
        (ξ ∈ B.toBoundaryData.pointwiseT p v z ↔
          (M z).mulVec (fun i : Fin v => ξ ⟨i.val, lt_trans i.isLt hv⟩) +
            canonicalRHS B.toBoundaryData p v B.hvn j z = 0)) ∧
      (∀ (j : Fin n) (r : Fin v),
        (fun z : Cn n => canonicalRHS B.toBoundaryData p v B.hvn j z r) ∈
          HclassFn Λ.recip (u r - Λ.recip j)) := by
    refine ⟨fun j hj z ξ hξ => mem_pointwiseT_iff_mulVec_add_rhs B.toBoundaryData B.hpv B.hvn hj z hξ,
      fun j r => ?_⟩
    simpa [canonicalRHS, u] using canonicalEntry_mem_HclassFn hv Λ hstd B hhom r j
  -- Step 5: Parts (b), (c), (d) from Steps 3-4 and Γ_{n,v+1}
  have step5 :
      (∀ j : Fin n, v ≤ j.val →
        (∀ l : Fin n, v ≤ l.val → ∀ z : Cn n, Lc j z l = if l = j then 1 else 0) ∧
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Lc j) ∧
        (∀ i : Fin n, i.val < v →
          (Lc j).coeff i ∈ HclassFn Λ.recip (Λ.recip i - Λ.recip j)) ∧
        Lc j ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
        (∀ X : VField n,
          (∀ l : Fin n, v ≤ l.val → ∀ z : Cn n, X z l = if l = j then 1 else 0) →
          B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
          X = Lc j)) ∧
      (∀ (j : Fin n), v ≤ j.val → ∀ (z ξ : Cn n),
        ξ ∈ B.toBoundaryData.pointwiseT p v z →
        ξ - Cn.e j ∈
          Submodule.span ℂ ((fun i : Fin v => (Cn.e ⟨i.val, lt_trans i.isLt hv⟩ : Cn n)) '' Set.univ) →
        ξ = Lc j z) ∧
      (∀ (j : Fin n), v ≤ j.val → ∀ z : Cn n,
        (∀ k : Fin n, IsActiveSystemIdx p v k → dz j (cplx (B.r k)) z = 0) →
        (∀ m : Fin n, IsSpecialIdx p m →
          CVField.ddbar (cplx B.r1) (CVField.ofHol (VField.coord j)) (CVField.ofBar (B.L m)) z = 0) →
        Lc j z = Cn.e j) := by
    have hUnit : ∀ z : Cn n, IsUnit (M z) := fun z => (step3.2.1 z).2
    have hcoeff_lt : ∀ (j : Fin n) (i : Fin n), i.val < v →
        (Lc j).coeff i ∈ HclassFn Λ.recip (Λ.recip i - Λ.recip j) := by
      intro j i hi
      let i₀ : Fin v := ⟨i.val, hi⟩
      have heq : (Lc j).coeff i =
          -(fun z : Cn n => ∑ r : Fin v, (M z)⁻¹ i₀ r * canonicalRHS B.toBoundaryData p v B.hvn j z r) := by
        funext z
        change Lc j z i = -∑ r : Fin v, (M z)⁻¹ i₀ r * canonicalRHS B.toBoundaryData p v B.hvn j z r
        rw [canonicalField_apply_lt B.toBoundaryData p v B.hvn j z hi, Matrix.mulVec, dotProduct]
      rw [heq]
      refine hclassFn_neg (hclassFn_sum Finset.univ fun r _ => ?_)
      have hprod := ((Hcalculus Λ hfin).2.1.1 (u i₀ - u r) (u r - Λ.recip j)).2
        (fun z => (M z)⁻¹ i₀ r) (step3.2.2 i₀ r)
        (fun z => canonicalRHS B.toBoundaryData p v B.hvn j z r) (step4.2 j r)
      have hwt : (u i₀ - u r) + (u r - Λ.recip j) = Λ.recip i - Λ.recip j := by
        dsimp [u, i₀]
        ring
      rwa [hwt] at hprod
    have hΛ_tail : ∀ l : Fin n, v ≤ l.val → Λ.recip l = Λ.recip ⟨v, hv⟩ := by
      intro l hl
      have hgm : Λ l = Λ ⟨v, hv⟩ := (Weight.inGammaNV_iff (by omega) hv Λ).mp hgamma l hl
      rw [Weight.recip_apply, Weight.recip_apply, hgm]
    refine ⟨fun j hj => ?_, fun j hj z ξ hξ hspan => ?_, fun j hj z hk_hyp hm_hyp => ?_⟩
    · refine ⟨fun l hl z => canonicalField_apply_ge B.toBoundaryData p v B.hvn j z hl,
        canonicalField_satisfiesTOn B.toBoundaryData B.hpv B.hvn B.hn hj (fun z _ => hUnit z),
        fun i hi => hcoeff_lt j i hi,
        ?_,
        fun X htail hT => eq_canonicalField_of_satisfiesTOn B.toBoundaryData B.hpv B.hvn B.hn hj
          hUnit hT htail⟩
      intro k
      by_cases hk : k.val < v
      · have hck := hcoeff_lt j k hk
        rwa [hΛ_tail j hj] at hck
      · have hge : v ≤ k.val := not_lt.mp hk
        rw [hΛ_tail k hge, sub_self]
        have heq : (Lc j).coeff k = fun _ : Cn n => if k = j then (1 : ℂ) else 0 := by
          funext z
          exact canonicalField_apply_ge B.toBoundaryData p v B.hvn j z hge
        rw [heq]
        exact hclassFn_const_zero Λ hfin (if k = j then 1 else 0)
    · have htail : ∀ l : Fin n, v ≤ l.val → ξ l = if l = j then 1 else 0 := by
        intro l hl
        have hzero : (ξ - Cn.e j) l = 0 := by
          refine Submodule.span_induction
            (p := fun w _ => w l = 0)
            (fun w hw => ?_)
            (by simp)
            (fun x y _ _ hx hy => by simp [hx, hy])
            (fun c x _ hx => by simp [hx])
            hspan
          rcases hw with ⟨i, _, rfl⟩
          have hne : l ≠ ⟨i.val, lt_trans i.isLt hv⟩ := fun h => by
            have := congrArg Fin.val h
            dsimp at this
            omega
          simp [hne]
        have hsub : ξ l - (Cn.e j : Cn n) l = 0 := by
          simpa using hzero
        rw [sub_eq_zero.mp hsub, Cn.e_apply]
      exact eq_canonicalField_at_of_mem_pointwiseT B.toBoundaryData B.hpv B.hvn hj (hUnit z) hξ htail
    · have hrhs : canonicalRHS B.toBoundaryData p v B.hvn j z = 0 := by
        funext r
        dsimp [canonicalRHS]
        let r' : Fin n := ⟨r.val, lt_trans r.isLt hv⟩
        by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
        · simp only [hr, and_self, ↓reduceIte]
          have hspec : IsSpecialIdx p r' := hr
          have hm0 := hm_hyp r' hspec
          rw [CVField.ddbar_ofHol_ofBar] at hm0
          exact hm0
        · simp only [hr, ↓reduceIte]
          have hact : IsActiveSystemIdx p v r' := by
            dsimp [IsActiveSystemIdx, r']
            have := r.isLt
            omega
          exact hk_hyp r' hact
      exact canonicalField_eq_coord_of_rhs_zero B.toBoundaryData p v B.hvn hj hrhs
  exact ⟨step3, step5.1, step5.2.1, step5.2.2⟩

end Catlin.C84.W4
