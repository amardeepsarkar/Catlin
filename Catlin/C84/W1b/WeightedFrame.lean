import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31
import Catlin.C84.W1b.LeviBlock
import Catlin.C84.W1b.TangentialCoeff
import Catlin.C84.W1b.VclassCalculus
import Catlin.Cited.MatrixInverse
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.W4PolyOpen

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

@[simp]
private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def leviIdx {n p : ℕ} (hp : p + 1 ≤ n) (j : Fin p) : Fin n :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

@[simp]
private theorem leviIdx_val {n p : ℕ} (hp : p + 1 ≤ n) (j : Fin p) :
    (leviIdx hp j).val = j.val + 1 := rfl

private theorem leviIdx_one_le {n p : ℕ} (hp : p + 1 ≤ n) (j : Fin p) :
    1 ≤ (leviIdx hp j).val := Nat.le_add_left 1 j.val

private theorem leviIdx_le_p {n p : ℕ} (hp : p + 1 ≤ n) (j : Fin p) :
    (leviIdx hp j).val ≤ p := Nat.succ_le_of_lt j.isLt

private theorem leviIdx_lt_v {n p v : ℕ} (hp : p + 1 ≤ n) (hpv : p + 1 ≤ v) (j : Fin p) :
    (leviIdx hp j).val < v := by
  have := j.isLt
  change j.val + 1 < v
  omega

private noncomputable def frameFieldOfCoeff (n μ : ℕ)
    (e : Fin n → Fin n → Cn n → ℂ) (i : Fin n) : VField n :=
  fun z =>
    Cn.e i +
      ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ), e i l z • Cn.e l

private theorem frameFieldOfCoeff_apply_lt {n μ : ℕ}
    (e : Fin n → Fin n → Cn n → ℂ) {i l : Fin n} (hi : μ ≤ i.val) (hl : l.val < μ)
    (z : Cn n) :
    frameFieldOfCoeff n μ e i z l = e i l z := by
  have hli : l ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hl_mem : l ∈ Finset.univ.filter (fun m : Fin n => m.val < μ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  simp only [frameFieldOfCoeff, PiLp.add_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul,
    Cn.e_apply, hli, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hml
    simp [hml.symm]
  · intro hnot
    exact False.elim (hnot hl_mem)

private theorem frameFieldOfCoeff_apply_ge {n μ : ℕ}
    (e : Fin n → Fin n → Cn n → ℂ) (i : Fin n) {m : Fin n} (hm : μ ≤ m.val) (z : Cn n) :
    frameFieldOfCoeff n μ e i z m = if m = i then 1 else 0 := by
  simp only [frameFieldOfCoeff, PiLp.add_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul,
    Cn.e_apply]
  have hsum : (∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ),
      e i l z * (if m = l then (1 : ℂ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlt : l.val < μ := (Finset.mem_filter.mp hl).2
    have hml : m ≠ l := fun h => by have := congrArg Fin.val h; omega
    simp [hml]
  rw [hsum, add_zero]

private theorem satisfiesTOn_iff_pointwiseT {n : ℕ} (D : BoundaryData n) (p μ : ℕ) (hn : 0 < n)
    (S : Set (Cn n)) (X : VField n) :
    D.SatisfiesTOn p μ hn S X ↔ ∀ w ∈ S, X w ∈ D.pointwiseT p μ w := by
  constructor
  · exact fun h w hw => BoundaryData.mem_pointwiseT_of_satisfiesTOn hn h hw
  · intro h
    refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
    · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      exact (h w hw).1 hn
    · rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
      exact (h w hw).2.1 hn j hj1 hjp
    · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      exact (h w hw).2.2 k hk1 hkμ

private theorem contDiffOn_vfield_apply {n : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L W) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (L.apply f) W := by
  have hcoeff := (VField.contDiffOn_iff_coeff L W).mp hL
  change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, L z k * dz k f z) W
  exact ContDiffOn.sum fun k _ => (hcoeff k).mul (hf.dz hW k)

private theorem contDiffOn_ddbar_ofHol_ofBar {n : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f W)
    {X Y : VField n} (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W) :
    ContDiffOn ℝ ∞ (CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y)) W := by
  have hXc := (VField.contDiffOn_iff_coeff X W).mp hX
  have hYc := (VField.contDiffOn_iff_coeff Y W).mp hY
  have heq : CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) =
      fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * X z j * conj (Y z k) := by
    funext z
    rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
  rw [heq]
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    (((hf.dzbar hW k).dz hW j).mul (hXc j)).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (hYc k))

private theorem vfield_apply_eq_of_eqOn_open {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g : Cn n → ℂ} (hfg : Set.EqOn f g U) (X : VField n) {w : Cn n} (hw : w ∈ U) :
    X.apply f w = X.apply g w := by
  have hev : f =ᶠ[nhds w] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hw) hfg
  simp only [VField.apply_def]
  exact Finset.sum_congr rfl fun k _ => by rw [dz_congr_of_eventuallyEq hev k]

private theorem ddbar_ofHol_ofBar_eq_of_eqOn_open {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g : Cn n → ℂ} (hfg : Set.EqOn f g U) {Y₁ Y₂ : VField n} (hY : Set.EqOn Y₁ Y₂ U)
    (X : VField n) {w : Cn n} (hw : w ∈ U) :
    CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y₁) w =
      CVField.ddbar g (CVField.ofHol X) (CVField.ofBar Y₂) w := by
  have hev : f =ᶠ[nhds w] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hw) hfg
  have hdzb : ∀ q : Fin n, dzbar q f =ᶠ[nhds w] dzbar q g := fun q =>
    hev.eventually_nhds.mono fun y hy => dzbar_congr_of_eventuallyEq hy q
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar, leviAt_def, leviAt_def, hY hw]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [dz_congr_of_eventuallyEq (hdzb b) a]

private theorem leviAt_add_left {n : ℕ} (f : Cn n → ℂ) (z ξ₁ ξ₂ η : Cn n) :
    leviAt f z (ξ₁ + ξ₂) η = leviAt f z ξ₁ η + leviAt f z ξ₂ η := by
  simp only [leviAt_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem leviAt_smul_left {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f z (c • ξ) η = c * leviAt f z ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem leviAt_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : Cn n → ℂ) (z : Cn n) (v : ι → Cn n) (η : Cn n) :
    leviAt f z (∑ i ∈ s, v i) η = ∑ i ∈ s, leviAt f z (v i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, leviAt_add_left, ih, Finset.sum_insert ha]

private theorem dzDir_sum_dir {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Cn n) (f : Cn n → ℂ) (z : Cn n) :
    dzDir (∑ i ∈ s, v i) f z = ∑ i ∈ s, dzDir (v i) f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzDir]
  | insert a s ha ih => rw [Finset.sum_insert ha, dzDir_add_dir, ih, Finset.sum_insert ha]

private theorem sum_fin_eq_sum_lt {n μ : ℕ} (hμn : μ ≤ n) (f : Fin n → ℂ)
    (hzero : ∀ i : Fin n, μ ≤ i.val → f i = 0) :
    ∑ i : Fin n, f i = ∑ l : Fin μ, f ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ := by
  let emb : Fin μ → Fin n := fun l => ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩
  have hinj : Function.Injective emb := fun a b h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hsub : ∑ i : Fin n, f i = ∑ i ∈ Finset.univ.image emb, f i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    by_cases hlt : i.val < μ
    · exfalso
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · exact hzero i (by omega)
  rw [hsub, Finset.sum_image (fun a _ b _ h => hinj h)]

private theorem aclass_neg {n : ℕ} (Λ : Weight n) {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass Λ.recip t) : -f ∈ Aclass Λ.recip t := by
  have heq : (-1 : ℂ) • f = -f := by funext z; simp
  rw [← heq]
  exact ((Aclass.basic Λ).1 t).2.2.1 (-1) f hf

private theorem aclass_sub {n : ℕ} (Λ : Weight n) {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ Aclass Λ.recip t) (hg : g ∈ Aclass Λ.recip t) :
    f - g ∈ Aclass Λ.recip t := by
  rw [sub_eq_add_neg]
  exact ((Aclass.basic Λ).1 t).2.1 f hf (-g) (aclass_neg Λ hg)

private theorem aclass_sum_fn {n : ℕ} {ι : Type*} (Λ : Weight n) (t : ℝ)
    (s : Finset ι) (f : ι → Cn n → ℂ) (hf : ∀ i ∈ s, f i ∈ Aclass Λ.recip t) :
    (fun z => ∑ i ∈ s, f i z) ∈ Aclass Λ.recip t := by
  classical
  have hbasic := (Aclass.basic Λ).1 t
  have hsum : (∑ i ∈ s, f i) ∈ Aclass Λ.recip t := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hbasic.1
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hbasic.2.1 _ (hf a (Finset.mem_insert_self a s)) _
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have heq : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    simp
  rwa [heq]

private theorem aclass_mul_bin {n : ℕ} (Λ : Weight n) {t₁ t₂ : ℝ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : f₁ ∈ Aclass Λ.recip t₁) (hf₂ : f₂ ∈ Aclass Λ.recip t₂) :
    f₁ * f₂ ∈ Aclass Λ.recip (t₁ + t₂) := by
  have h := (lem31 Λ).2.2.2.1 2 ![t₁, t₂] ![f₁, f₂] (Fin.forall_fin_two.mpr ⟨hf₁, hf₂⟩)
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

private theorem frameFieldOfCoeff_mem_Vclass10 {n μ : ℕ} (Λ : Weight n)
    (e : Fin n → Fin n → Cn n → ℂ) {i : Fin n} (hi : μ ≤ i.val)
    (he : ∀ l : Fin n, l.val < μ → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i)) :
    frameFieldOfCoeff n μ e i ∈ Vclass10 Λ.recip (Λ.recip i) := by
  intro k
  by_cases hk : k.val < μ
  · have hcoeff : (frameFieldOfCoeff n μ e i).coeff k = e i k := by
      funext z
      exact frameFieldOfCoeff_apply_lt e hi hk z
    rw [hcoeff]
    exact he k hk
  · have hcoeff : (frameFieldOfCoeff n μ e i).coeff k = fun _ => if k = i then (1 : ℂ) else 0 := by
      funext z
      exact frameFieldOfCoeff_apply_ge e i (by omega) z
    rw [hcoeff]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, sub_self]
      exact (Aclass.basic Λ).2.2.1 0 le_rfl (fun _ => 1) (SmoothNear.const 1 0)
    · simp only [hki, ↓reduceIte]
      exact zero_mem_Aclass Λ.recip (Λ.recip k - Λ.recip i)

private theorem hclassFn_zero_mem {n : ℕ} (Λ : Weight n) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn Λ.recip t :=
  ⟨0, zero_mem_Hclass Λ.recip t, Poly.toFn_zero_fn.symm⟩

private theorem hclassFn_one_mem {n : ℕ} (Λ : Weight n) :
    (1 : Cn n → ℂ) ∈ HclassFn Λ.recip 0 := by
  refine ⟨MvPolynomial.C 1, ?_, funext fun z => (Poly.toFn_C_apply 1 z).symm⟩
  rw [mem_Hclass_iff]
  intro α β hne
  rw [Poly.zcoeff_C] at hne
  by_cases h0 : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact wt_zero Λ.recip
  · simp [h0] at hne

private theorem hclassFn_add {n : ℕ} (Λ : Weight n) {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn Λ.recip t) (hg : g ∈ HclassFn Λ.recip t) :
    f + g ∈ HclassFn Λ.recip t := by
  obtain ⟨P, hP, rfl⟩ := hf
  obtain ⟨Q, hQ, rfl⟩ := hg
  exact ⟨P + Q, Hclass.add hP hQ, funext fun z => (Poly.toFn_add_apply P Q z).symm⟩

private theorem hclassFn_smul {n : ℕ} (Λ : Weight n) (c : ℂ) {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn Λ.recip t) :
    c • f ∈ HclassFn Λ.recip t := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨c • P, Hclass.smul c hP, funext fun z => (Poly.toFn_smul_apply c P z).symm⟩

private theorem hclassFn_neg {n : ℕ} (Λ : Weight n) {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn Λ.recip t) : -f ∈ HclassFn Λ.recip t := by
  have heq : (-1 : ℂ) • f = -f := by funext z; simp
  rw [← heq]
  exact hclassFn_smul Λ (-1) hf

private theorem hclassFn_sub {n : ℕ} (Λ : Weight n) {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn Λ.recip t) (hg : g ∈ HclassFn Λ.recip t) :
    f - g ∈ HclassFn Λ.recip t := by
  rw [sub_eq_add_neg]
  exact hclassFn_add Λ hf (hclassFn_neg Λ hg)

private theorem hclassFn_sum_fn {n : ℕ} {ι : Type*} (Λ : Weight n) (t : ℝ)
    (s : Finset ι) (f : ι → Cn n → ℂ) (hf : ∀ i ∈ s, f i ∈ HclassFn Λ.recip t) :
    (fun z => ∑ i ∈ s, f i z) ∈ HclassFn Λ.recip t := by
  classical
  have hsum : (∑ i ∈ s, f i) ∈ HclassFn Λ.recip t := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hclassFn_zero_mem Λ t
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hclassFn_add Λ (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have heq : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    simp
  rwa [heq]

private theorem hclassFn_mul_bin {n : ℕ} (Λ : Weight n) {t₁ t₂ : ℝ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : f₁ ∈ HclassFn Λ.recip t₁) (hf₂ : f₂ ∈ HclassFn Λ.recip t₂) :
    f₁ * f₂ ∈ HclassFn Λ.recip (t₁ + t₂) := by
  have h := (lem31 Λ).2.2.2.2.2.1 2 ![t₁, t₂] ![f₁, f₂] (Fin.forall_fin_two.mpr ⟨hf₁, hf₂⟩)
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

private theorem hclassFn_zero_eq_const {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip 0) (z : Cn n) :
    f z = f 0 := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [((Aclass.basic Λ).2.2.2.2.1.2.2.2 hfin).1] at hP
  obtain ⟨c, rfl⟩ := hP
  rw [Poly.toFn_C_apply, Poly.toFn_C_apply]

private theorem ofHol_mem_HclassVF_iff {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n} :
    CVField.ofHol L ∈ HclassVF μ w ↔ L ∈ HclassVF10 μ w := by
  constructor
  · exact fun h k => (h k).1
  · intro h k
    refine ⟨h k, ?_⟩
    have h0 : (CVField.ofHol L).coeffBar k = 0 := by
      funext z
      simp [CVField.coeffBar]
    rw [h0]
    exact ⟨0, zero_mem_Hclass μ (μ k - w), Poly.toFn_zero_fn.symm⟩

private theorem frameFieldOfCoeff_mem_HclassVF10 {n μ : ℕ} (Λ : Weight n)
    (e : Fin n → Fin n → Cn n → ℂ) {i : Fin n} (hi : μ ≤ i.val)
    (he : ∀ l : Fin n, l.val < μ → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) :
    frameFieldOfCoeff n μ e i ∈ HclassVF10 Λ.recip (Λ.recip i) := by
  intro k
  by_cases hk : k.val < μ
  · have hcoeff : (frameFieldOfCoeff n μ e i).coeff k = e i k := by
      funext z
      exact frameFieldOfCoeff_apply_lt e hi hk z
    rw [hcoeff]
    exact he k hk
  · have hcoeff : (frameFieldOfCoeff n μ e i).coeff k = fun _ => if k = i then (1 : ℂ) else 0 := by
      funext z
      exact frameFieldOfCoeff_apply_ge e i (by omega) z
    rw [hcoeff]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, sub_self]
      exact hclassFn_one_mem Λ
    · simp only [hki, ↓reduceIte]
      exact hclassFn_zero_mem Λ (Λ.recip k - Λ.recip i)

private theorem contDiffOn_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) (S : Set (Cn n)) : ContDiffOn ℝ ∞ L S := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  obtain ⟨P, _, hP⟩ := hL k
  rw [hP]
  exact (Catlin.Cited.contDiff_polyToFn P).contDiffOn

private noncomputable def uniqSysMat {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (B : BoundarySystem n U 0 p v) (μ : ℕ) (hμv : μ ≤ v) (hv : v < n) (z : Cn n) :
    Matrix (Fin μ) (Fin μ) ℂ :=
  Matrix.of fun r l : Fin μ =>
    let lFin : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt (hμv.trans hv.le)⟩
    let rFin : Fin n := ⟨r.val, Nat.lt_of_lt_of_le r.isLt (hμv.trans hv.le)⟩
    if r.val = 0 then
      dz lFin (cplx B.r1) z
    else if r.val ≤ p then
      leviAt (cplx B.r1) z (Cn.e lFin) (B.L rFin z)
    else
      dz lFin (cplx (B.r rFin)) z

/-- [c84:aux:W1-frame-weighted] Existence, uniqueness, spanning, and homogeneous refinement of weighted local frames for `𝒯_{μ+1}(ℬ_μ)`. -/
theorem weightedFrame {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hv : v < n) (hWv : HypWv Λ B)
    (hN1 : ∃ c₀ : ℂ, ∀ ξ : Cn n, dAt (cplx B.r1) 0 ξ = c₀ * ξ ⟨0, B.hn⟩)
    (hNk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ∀ ξ : Cn n, dAt (cplx (B.r k)) 0 ξ = ξ k) :
    ∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v →
      (∃ (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
        let Z : Fin n → VField n := fun i z =>
          Cn.e i +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ), e i l z • Cn.e l
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
        (∀ i : Fin n, μ ≤ i.val →
          ContDiffOn ℝ ∞ (Z i) W ∧
          B.toBoundaryData.SatisfiesTOn p μ B.hn W (Z i) ∧
          ∀ l : Fin n, l.val < μ → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i)) ∧
        (∀ Y : GermConvention n U 0,
          B.toBoundaryData.IsSectionT U p μ B.hn 0 Y →
          (Y.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ ≤ i.val),
              Y.field.coeff i z • Z i z))) ∧
      (∀ (V : Set (Cn n)) (Y : VField n),
        IsOpen V → 0 ∈ V → V ⊆ U → ContDiffOn ℝ ∞ Y V →
        B.toBoundaryData.SatisfiesTOn p μ B.hn V Y →
        (∀ i : Fin n, μ ≤ i.val → ∀ z ∈ V, Y.coeff i z = 0) →
        Y =ᶠ[nhds 0] 0) ∧
      (Λ.IsFinite → IsHomogRelativeTo Λ B →
        (∃ e : Fin n → Fin n → Cn n → ℂ,
          let Z : Fin n → VField n := fun i z =>
            Cn.e i +
              ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ), e i l z • Cn.e l
          (∀ i : Fin n, μ ≤ i.val →
            (∀ l : Fin n, l.val < μ → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
            Z i ∈ HclassVF10 Λ.recip (Λ.recip i) ∧
            B.toBoundaryData.SatisfiesTOn p μ B.hn U (Z i)) ∧
          (∀ Y : GermConvention n U 0,
            B.toBoundaryData.IsSectionT U p μ B.hn 0 Y →
            (Y.field =ᶠ[nhds 0] fun z =>
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ ≤ i.val),
                Y.field.coeff i z • Z i z))) ∧
        (∀ Y : VField n,
          (∀ k : Fin n, ∃ q : Poly (Fin n), Y.coeff k = Poly.toFn q) →
          B.toBoundaryData.SatisfiesTOn p μ B.hn U Y →
          (∀ i : Fin n, μ ≤ i.val → ∀ z : Cn n, Y.coeff i z = 0) →
          Y = 0)) := by
  obtain ⟨c₀, hc₀_dAt⟩ := hN1
  have hn_pos : 0 < n := B.hn
  have hpv_le : p + 1 ≤ v := B.hpv
  have hpn_le : p + 1 ≤ n := hWv.hypW.hp
  let i₀ : Fin n := ⟨0, B.hn⟩
  let L_levi : Fin p → VField n := fun j => B.L (leviIdx hpn_le j)
  have hLevi := leviBlock Λ hWv.hypW B.r1 hWv.r1_mem_one B.r1_zero
    (B.r1_def.dr_ne 0 B.hz₀) L_levi
    (fun j => ⟨U, B.r1_def.isOpen, B.hz₀,
      B.Lj_smooth (leviIdx hpn_le j) (leviIdx_one_le hpn_le j) (leviIdx_lt_v hpn_le hpv_le j)⟩)
    (fun j => Filter.eventually_of_mem (B.r1_def.isOpen.mem_nhds B.hz₀)
      (B.bs1_tang (leviIdx hpn_le j) (leviIdx_one_le hpn_le j) (leviIdx_le_p hpn_le j)))
    ((Matrix.isUnit_iff_isUnit_det _).mpr B.bs1_inv)
  let H : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun m q =>
      dz ⟨m.val + 1, by have := hWv.hypW.hp; omega⟩
        (dzbar ⟨q.val + 1, by have := hWv.hypW.hp; omega⟩ (cplx B.r1)) 0
  let Bmat : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun m j => (L_levi j).coeff ⟨m.val + 1, by have := hWv.hypW.hp; omega⟩ 0
  let X_coord : Fin n → VField n := fun i z =>
    Cn.e i - (dz i (cplx B.r1) z / dz i₀ (cplx B.r1) z) • Cn.e i₀
  let M_base : Cn n → Matrix (Fin p) (Fin p) ℂ := fun z =>
    Matrix.of fun j k : Fin p =>
      CVField.ddbar (cplx B.r1)
        (CVField.ofHol (X_coord (leviIdx hpn_le j)))
        (CVField.ofBar (L_levi k)) z
  let c_base : Fin n → Fin p → Cn n → ℂ := fun i j z =>
    ∑ k : Fin p,
      (-CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord i)) (CVField.ofBar (L_levi k)) z) *
        (M_base z)⁻¹ k j
  let Z_base : Fin n → VField n := fun i z =>
    X_coord i z + ∑ j : Fin p, c_base i j z • X_coord (leviIdx hpn_le j) z
  have hLevi_entry : ∀ (l : Fin n) (hl1 : 1 ≤ l.val) (j : Fin p),
      leviAt (cplx B.r1) 0 (Cn.e l) (L_levi j 0) =
        if hl : l.val ≤ p then
          (H * Bmat.map (starRingEnd ℂ)) ⟨l.val - 1, by omega⟩ j
        else 0 := by
    intro l hl1 j
    have heq1 : leviAt (cplx B.r1) 0 (Cn.e l) (L_levi j 0) =
        ∑ q : Fin n, dz l (dzbar q (cplx B.r1)) 0 * conj ((L_levi j).coeff q 0) := by
      rw [leviAt_def, Finset.sum_eq_single l]
      · simp
      · intro m _ hml
        simp [hml]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ l))
    rw [heq1]
    have hL0 : (L_levi j).coeff i₀ 0 = 0 := by
      have htang : (L_levi j).apply (cplx B.r1) =ᶠ[nhds 0] 0 :=
        Filter.eventually_of_mem (B.r1_def.isOpen.mem_nhds B.hz₀)
          (B.bs1_tang (leviIdx hpn_le j) (leviIdx_one_le hpn_le j) (leviIdx_le_p hpn_le j))
      exact hLevi.2.2.1 (L_levi j) htang
    let embP : Fin p → Fin n := leviIdx hpn_le
    have hembP_inj : Function.Injective embP := fun a b h =>
      Fin.ext (by simpa [embP] using congrArg Fin.val h)
    have hsub : (∑ q : Fin n, dz l (dzbar q (cplx B.r1)) 0 * conj ((L_levi j).coeff q 0)) =
        ∑ q ∈ Finset.univ.image embP,
          dz l (dzbar q (cplx B.r1)) 0 * conj ((L_levi j).coeff q 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not => ?_).symm
      by_cases hq0 : q.val = 0
      · have hqi : q = i₀ := Fin.ext hq0
        rw [hqi, hL0, map_zero, mul_zero]
      · by_cases hqp : q.val ≤ p
        · exfalso
          exact hq_not (Finset.mem_image.mpr
            ⟨⟨q.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [embP]; omega)⟩)
        · rw [hLevi.2.1 l q hl1 (by omega) (Or.inr (by omega)), zero_mul]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hembP_inj h)]
    split_ifs with hlp
    · simp only [Matrix.mul_apply, H, Bmat, Matrix.of_apply, Matrix.map_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hl_eq : (⟨(⟨l.val - 1, by omega⟩ : Fin p).val + 1, by have := hWv.hypW.hp; omega⟩ : Fin n) = l :=
        Fin.ext (by simp; omega)
      rw [hl_eq]
      rfl
    · refine Finset.sum_eq_zero fun q _ => ?_
      rw [hLevi.2.1 l (embP q) hl1 (leviIdx_one_le hpn_le q) (Or.inl (by omega)), zero_mul]
  -- Step 1: Identities of Y = ∑_{l < μ} y_l ∂_{z_l} form the μ × μ linear system G(z) y(z) = 0
  have step1 : ∀ (μ : ℕ) (_ : p + 1 ≤ μ) (hμv : μ ≤ v) (S : Set (Cn n)) (Y : VField n),
      B.toBoundaryData.SatisfiesTOn p μ B.hn S Y →
      (∀ i : Fin n, μ ≤ i.val → ∀ z ∈ S, Y.coeff i z = 0) →
      ∀ z ∈ S,
        (uniqSysMat B μ hμv hv z).mulVec
          (fun l : Fin μ => Y.coeff ⟨l.val, Nat.lt_of_lt_of_le l.isLt (hμv.trans hv.le)⟩ z) = 0 := by
    intro μ _ hμv S Y hYT hYge z hz
    have hμn : μ ≤ n := hμv.trans hv.le
    ext r
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, uniqSysMat, Matrix.of_apply]
    let rFin : Fin n := ⟨r.val, Nat.lt_of_lt_of_le r.isLt hμn⟩
    have hrFin_val : rFin.val = r.val := rfl
    split_ifs with hr0 hrp
    · have hsum := sum_fin_eq_sum_lt hμn (fun q => dz q (cplx B.r1) z * Y.coeff q z)
        (fun i hi => by rw [hYge i hi z hz, mul_zero])
      rw [← hsum]
      have happ := hYT.1 z hz
      rw [VField.apply_def] at happ
      rw [← happ]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    · have hcongr : (∑ l : Fin μ,
          leviAt (cplx B.r1) z (Cn.e ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩) (B.L rFin z) *
            Y.coeff ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ z) =
          ∑ l : Fin μ,
            (∑ q : Fin n, dz ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ (dzbar q (cplx B.r1)) z *
              conj (B.L rFin z q)) * Y z ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change leviAt (cplx B.r1) z (Cn.e ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩) (B.L rFin z) *
            Y z ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ = _
        congr 1
        rw [leviAt_def, Finset.sum_eq_single ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩]
        · simp
        · intro m _ hml
          simp [hml]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hcongr]
      have hsum := sum_fin_eq_sum_lt hμn
        (fun j => (∑ q : Fin n, dz j (dzbar q (cplx B.r1)) z * conj (B.L rFin z q)) * Y z j)
        (fun i hi => by
          have h0 : Y z i = 0 := hYge i hi z hz
          rw [h0, mul_zero])
      rw [← hsum]
      have hdd := hYT.2.1 rFin (by rw [hrFin_val]; omega) (by rw [hrFin_val]; exact hrp) z hz
      rw [CVField.ddbar_ofHol_ofBar, leviAt_def] at hdd
      rw [← hdd]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [BoundarySystem.r1]
      ring
    · have hsum := sum_fin_eq_sum_lt hμn (fun q => dz q (cplx (B.r rFin)) z * Y.coeff q z)
        (fun i hi => by rw [hYge i hi z hz, mul_zero])
      rw [← hsum]
      have happ := hYT.2.2 rFin (by rw [hrFin_val]; omega) (by rw [hrFin_val]; exact r.isLt) z hz
      rw [VField.apply_def] at happ
      rw [← happ]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  -- Step 2: Evaluation of G(0) at 0 gives block lower triangular form with det G(0) = c₀ det(H B̄) ≠ 0
  have step2 : c₀ ≠ 0 ∧
      (∀ q : Fin n, dz q (cplx B.r1) 0 = if q.val = 0 then c₀ else 0) ∧
      ∀ (μ : ℕ) (_ : p + 1 ≤ μ) (hμv : μ ≤ v),
        (uniqSysMat B μ hμv hv 0).det = c₀ * (H * Bmat.map (starRingEnd ℂ)).det ∧
        (uniqSysMat B μ hμv hv 0).det ≠ 0 := by
    have hdAt_e : ∀ (f : Cn n → ℂ) (q : Fin n), dAt f 0 (Cn.e q) = dz q f 0 := by
      intro f q
      rw [dAt_def, Finset.sum_eq_single q]
      · simp
      · intro k _ hkq
        simp [hkq]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ q))
    obtain ⟨c, hc_ne, hc_dAt⟩ := hLevi.1
    have hc₀_eq : c₀ = c := by
      have h1 := hc₀_dAt (Cn.e i₀)
      have h2 := hc_dAt (Cn.e i₀)
      have hi₀_eq : (⟨0, hWv.hypW.hn⟩ : Fin n) = i₀ := Fin.ext rfl
      rw [hi₀_eq] at h2
      dsimp only [i₀] at h1 h2
      simp only [Cn.e_apply, ↓reduceIte, mul_one] at h1 h2
      exact h1.symm.trans h2
    have hc₀_ne : c₀ ≠ 0 := hc₀_eq ▸ hc_ne
    have hdz_r1 : ∀ q : Fin n, dz q (cplx B.r1) 0 = if q.val = 0 then c₀ else 0 := by
      intro q
      rw [← hdAt_e, hc₀_dAt, Cn.e_apply]
      by_cases hq0 : q.val = 0
      · have hq_eq : (⟨0, B.hn⟩ : Fin n) = q := Fin.ext hq0.symm
        simp [hq0, hq_eq]
      · have hq_ne : (⟨0, B.hn⟩ : Fin n) ≠ q := fun h => hq0 (congrArg Fin.val h.symm)
        simp [hq0, hq_ne]
    refine ⟨hc₀_ne, hdz_r1, fun μ hpμ hμv => ?_⟩
    have hμn : μ ≤ n := hμv.trans hv.le
    let G0 := uniqSysMat B μ hμv hv 0
    have hsplit1 := Catlin.Cited.det_finSplit_lt_lower (R := ℂ) hpμ G0 (fun r l hr hl => by
      simp only [G0, uniqSysMat, Matrix.of_apply]
      split_ifs with hr0 hrp
      · rw [hdz_r1]
        have : ¬ l.val = 0 := by omega
        simp [this]
      · have hr_eq : (⟨r.val, Nat.lt_of_lt_of_le r.isLt hμn⟩ : Fin n) =
            leviIdx hpn_le ⟨r.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        change leviAt (cplx B.r1) 0 (Cn.e ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩)
          (B.L ⟨r.val, Nat.lt_of_lt_of_le r.isLt hμn⟩ 0) = 0
        rw [hr_eq, hLevi_entry ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ (by dsimp; omega)
          ⟨r.val - 1, by omega⟩]
        have hnlp : ¬ (⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ : Fin n).val ≤ p := by
          dsimp; omega
        simp only [hnlp, ↓reduceDIte]
      · omega)
    have hsuff1 : (G0.submatrix (fun i : Fin (μ - (p + 1)) => ⟨(p + 1) + i.val, by omega⟩)
        (fun i : Fin (μ - (p + 1)) => ⟨(p + 1) + i.val, by omega⟩)) = 1 := by
      ext a b
      have ha_lt : a.val < μ - (p + 1) := a.isLt
      have ha0 : ¬ (p + 1 + a.val) = 0 := by omega
      have hap : ¬ (p + 1 + a.val) ≤ p := by omega
      simp only [Matrix.submatrix_apply, G0, uniqSysMat, Matrix.of_apply, ha0, hap, ↓reduceIte,
        Matrix.one_apply]
      rw [← hdAt_e, hNk ⟨p + 1 + a.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), Cn.e_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨p + 1 + a.val, by omega⟩ : Fin n) ≠ ⟨p + 1 + b.val, by omega⟩ := fun h =>
          hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hab, hne]
    let P1 := G0.submatrix (fun i : Fin (p + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hpμ⟩)
      (fun i : Fin (p + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hpμ⟩)
    have hsplit2 := Catlin.Cited.det_finSplit_lt_lower (R := ℂ) (v := 1) (by omega) P1
      (fun r l hr hl => by
        have hr0 : r.val = 0 := by omega
        have hl0 : ¬ l.val = 0 := by omega
        simp only [P1, Matrix.submatrix_apply, G0, uniqSysMat, Matrix.of_apply, hr0, ↓reduceIte]
        rw [hdz_r1]
        simp [hl0])
    have hpref2 : (P1.submatrix (fun i : Fin 1 => ⟨i.val, by omega⟩)
        (fun i : Fin 1 => ⟨i.val, by omega⟩)).det = c₀ := by
      rw [Matrix.det_fin_one]
      simp only [P1, Matrix.submatrix_apply, G0, uniqSysMat, Matrix.of_apply, Fin.val_zero,
        ↓reduceIte]
      rw [hdz_r1]
      simp
    let eP : Fin p ≃ Fin (p + 1 - 1) := finCongr (by omega)
    have hsuff2 : (P1.submatrix (fun i : Fin (p + 1 - 1) => ⟨1 + i.val, by omega⟩)
        (fun i : Fin (p + 1 - 1) => ⟨1 + i.val, by omega⟩)).det =
        (H * Bmat.map (starRingEnd ℂ)).det := by
      rw [← Matrix.det_reindex_self eP.symm]
      have hmat : (P1.submatrix (fun i : Fin (p + 1 - 1) => ⟨1 + i.val, by omega⟩)
          (fun i : Fin (p + 1 - 1) => ⟨1 + i.val, by omega⟩)).reindex eP.symm eP.symm =
          (H * Bmat.map (starRingEnd ℂ)).transpose := by
        ext j m
        have hj_lt : j.val < p := j.isLt
        have hm_lt : m.val < p := m.isLt
        have hj0 : ¬ (1 + j.val) = 0 := by omega
        have hjp : 1 + j.val ≤ p := by omega
        have hm1 : 1 ≤ (⟨1 + m.val, by omega⟩ : Fin n).val := by dsimp; omega
        have hmp : (⟨1 + m.val, by omega⟩ : Fin n).val ≤ p := by dsimp; omega
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, P1, G0,
          uniqSysMat, Matrix.of_apply, eP, finCongr_apply, Fin.val_cast, hj0, hjp, ↓reduceIte,
          Matrix.transpose_apply]
        have hr_eq : (⟨1 + j.val, by omega⟩ : Fin n) = leviIdx hpn_le j :=
          Fin.ext (by simp; omega)
        change leviAt (cplx B.r1) 0 (Cn.e ⟨1 + m.val, by omega⟩) (B.L ⟨1 + j.val, by omega⟩ 0) = _
        rw [hr_eq, hLevi_entry ⟨1 + m.val, by omega⟩ hm1 j]
        simp only [hmp, ↓reduceDIte]
        have hm_eq : (⟨1 + m.val - 1, by omega⟩ : Fin p) = m := Fin.ext (by simp)
        rw [hm_eq]
      rw [hmat, Matrix.det_transpose]
    have hdet_eq : G0.det = c₀ * (H * Bmat.map (starRingEnd ℂ)).det := by
      rw [hsplit1, hsuff1, Matrix.det_one, mul_one]
      change P1.det = _
      rw [hsplit2, hpref2, hsuff2]
    have hHB_ne : (H * Bmat.map (starRingEnd ℂ)).det ≠ 0 :=
      (Catlin.Cited.matrix_isUnit_iff_det_ne_zero _).mp hLevi.2.2.2.1.2
    exact ⟨hdet_eq, hdet_eq ▸ mul_ne_zero hc₀_ne hHB_ne⟩
  -- Step 3: det G ≠ 0 near 0 yields local uniqueness (2) and global polynomial uniqueness
  have step3 : ∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v →
      (∀ (V : Set (Cn n)) (Y : VField n),
        IsOpen V → 0 ∈ V → V ⊆ U → ContDiffOn ℝ ∞ Y V →
        B.toBoundaryData.SatisfiesTOn p μ B.hn V Y →
        (∀ i : Fin n, μ ≤ i.val → ∀ z ∈ V, Y.coeff i z = 0) →
        Y =ᶠ[nhds 0] 0) ∧
      (∀ Y : VField n,
        (∀ k : Fin n, ∃ q : Poly (Fin n), Y.coeff k = Poly.toFn q) →
        B.toBoundaryData.SatisfiesTOn p μ B.hn U Y →
        (∀ i : Fin n, μ ≤ i.val → ∀ z : Cn n, Y.coeff i z = 0) →
        Y = 0) := by
    intro μ hpμ hμv
    have hμn : μ ≤ n := hμv.trans hv.le
    have hU : IsOpen U := B.r1_def.isOpen
    have hr1_sm : ContDiffOn ℝ ∞ (cplx B.r1) U := B.r1_def.smooth.cplx
    have hG_smooth : ∀ r l : Fin μ, ContDiffOn ℝ ∞ (fun z => uniqSysMat B μ hμv hv z r l) U := by
      intro r l
      let lFin : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩
      let rFin : Fin n := ⟨r.val, Nat.lt_of_lt_of_le r.isLt hμn⟩
      have hrFin_val : rFin.val = r.val := rfl
      simp only [uniqSysMat, Matrix.of_apply]
      split_ifs with hr0 hrp
      · exact hr1_sm.dz hU lFin
      · have heq : (fun z => leviAt (cplx B.r1) z (Cn.e lFin) (B.L rFin z)) =
            CVField.ddbar (cplx B.r1) (CVField.ofHol (fun _ => Cn.e lFin))
              (CVField.ofBar (B.L rFin)) := by
          funext z
          rw [CVField.ddbar_ofHol_ofBar]
        rw [heq]
        exact contDiffOn_ddbar_ofHol_ofBar hU hr1_sm contDiffOn_const
          (B.Lj_smooth rFin (by rw [hrFin_val]; omega) (by rw [hrFin_val]; omega))
      · exact (B.rk_smooth rFin (by rw [hrFin_val]; omega)
          (by rw [hrFin_val]; exact Nat.lt_of_lt_of_le r.isLt hμv)).cplx.dz hU lFin
    obtain ⟨UG, hUG_open, h0UG, hUG_sub, hUG_det, _, _⟩ :=
      Catlin.Cited.matrixInverse hU B.hz₀ hG_smooth (step2.2.2 μ hpμ hμv).2
    have hpointwise_zero : ∀ (S : Set (Cn n)) (Y : VField n),
        B.toBoundaryData.SatisfiesTOn p μ B.hn S Y →
        (∀ i : Fin n, μ ≤ i.val → ∀ z ∈ S, Y.coeff i z = 0) →
        ∀ z ∈ S, z ∈ UG → Y z = 0 := by
      intro S Y hYT hYge z hzS hzUG
      have hmul := step1 μ hpμ hμv S Y hYT hYge z hzS
      have hdet : IsUnit (uniqSysMat B μ hμv hv z).det :=
        isUnit_iff_ne_zero.mpr (hUG_det z hzUG)
      have hy0 : (fun l : Fin μ => Y.coeff ⟨l.val, Nat.lt_of_lt_of_le l.isLt hμn⟩ z) = 0 := by
        have hinv := congrArg (uniqSysMat B μ hμv hv z)⁻¹.mulVec hmul
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
      apply Cn.ext
      intro k
      by_cases hk : k.val < μ
      · have := congrFun hy0 ⟨k.val, hk⟩
        simpa [VField.coeff_apply] using this
      · exact hYge k (by omega) z hzS
    refine ⟨?_, ?_⟩
    · intro V Y hV h0V _ _ hYT hYge
      filter_upwards [(hV.inter hUG_open).mem_nhds ⟨h0V, h0UG⟩] with z hz
      exact hpointwise_zero V Y hYT hYge z hz.1 hz.2
    · intro Y hpoly hYT hYge
      have hYUG : ∀ z ∈ UG, Y z = 0 := fun z hz =>
        hpointwise_zero U Y hYT (fun i hi w _ => hYge i hi w) z (hUG_sub hz) hz
      funext z
      apply Cn.ext
      intro k
      have hk0 : ∀ w : Cn n, Y.coeff k w = 0 :=
        Catlin.Cited.w4PolyOpen_polyFn_eq_zero hUG_open ⟨0, h0UG⟩ (hpoly k) fun w hw => by
          simpa [VField.coeff_apply] using congrArg (fun v : Cn n => v k) (hYUG w hw)
      exact hk0 z
  -- Step 4: Spanning (3) follows from (1) and (2) by subtracting ∑_{i ≥ μ} dz_i(Y) Z^μ_i
  have step4 : ∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v →
      ∀ (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
        IsOpen W → 0 ∈ W → W ⊆ U →
        (∀ i : Fin n, μ ≤ i.val →
          ContDiffOn ℝ ∞ (frameFieldOfCoeff n μ e i) W ∧
          B.toBoundaryData.SatisfiesTOn p μ B.hn W (frameFieldOfCoeff n μ e i)) →
        ∀ Y : GermConvention n U 0,
          B.toBoundaryData.IsSectionT U p μ B.hn 0 Y →
          (Y.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ ≤ i.val),
              Y.field.coeff i z • frameFieldOfCoeff n μ e i z) := by
    intro μ hpμ hμv W e hW_open h0W hW_sub hZ Y hY
    let S_ge : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => μ ≤ i.val)
    let Z := frameFieldOfCoeff n μ e
    let V' : Set (Cn n) := Y.nhd ∩ W
    let D : VField n := fun z => Y.field z - ∑ i ∈ S_ge, Y.field.coeff i z • Z i z
    have hV'_open : IsOpen V' := Y.isOpen_nhd.inter hW_open
    have h0V' : (0 : Cn n) ∈ V' := ⟨Y.mem_nhd, h0W⟩
    have hV'_sub : V' ⊆ U := Set.inter_subset_left.trans Y.nhd_subset
    have hY_coeff : ∀ i : Fin n, ContDiffOn ℝ ∞ (Y.field.coeff i) Y.nhd :=
      (VField.contDiffOn_iff_coeff Y.field Y.nhd).mp Y.smooth_field
    have hD_smooth : ContDiffOn ℝ ∞ D V' := by
      refine (Y.smooth_field.mono Set.inter_subset_left).sub ?_
      exact ContDiffOn.sum fun i hi =>
        ((hY_coeff i).mono Set.inter_subset_left).smul
          ((hZ i (Finset.mem_filter.mp hi).2).1.mono Set.inter_subset_right)
    have hD_T : B.toBoundaryData.SatisfiesTOn p μ B.hn V' D := by
      rw [satisfiesTOn_iff_pointwiseT]
      intro w hw
      refine Submodule.sub_mem _
        (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hY hw.1)
        (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
          (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn
            (hZ i (Finset.mem_filter.mp hi).2).2 hw.2))
    have hD_ge : ∀ m : Fin n, μ ≤ m.val → ∀ z ∈ V', D.coeff m z = 0 := by
      intro m hm z _
      have hm_mem : m ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
      simp only [D, VField.coeff_apply, PiLp.sub_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul]
      have hsum : (∑ i ∈ S_ge, Y.field z i * Z i z m) = Y.field z m := by
        rw [Finset.sum_eq_single m]
        · rw [frameFieldOfCoeff_apply_ge e m hm z]
          simp
        · intro i _ him
          rw [frameFieldOfCoeff_apply_ge e i hm z]
          simp [him.symm]
        · intro hnot
          exact False.elim (hnot hm_mem)
      rw [hsum, sub_self]
    have hD0 := (step3 μ hpμ hμv).1 V' D hV'_open h0V' hV'_sub hD_smooth hD_T hD_ge
    exact hD0.mono fun z hz => sub_eq_zero.mp hz
  -- Step 5: Base μ = p + 1: coordinate tangential fields X_i ∈ 𝒱^{1,0}(1/λ_i) and invertibility of M near 0
  have step5 :
      (∀ i : Fin n, 1 ≤ i.val →
        X_coord i ∈ Vclass10 Λ.recip (Λ.recip i) ∧ X_coord i 0 = Cn.e i) ∧
      M_base 0 = H * Bmat.map (starRingEnd ℂ) ∧
      ∃ W₀ : Set (Cn n), IsOpen W₀ ∧ 0 ∈ W₀ ∧ W₀ ⊆ U ∧
        (∀ z ∈ W₀, dz i₀ (cplx B.r1) z ≠ 0 ∧ (M_base z).det ≠ 0) ∧
        (∀ j k : Fin p, ContDiffOn ℝ ∞ (fun z => (M_base z)⁻¹ j k) W₀) := by
    have hTC := tangentialCoeff Λ B.r1 hWv.r1_mem_one (B.r1_def.dr_ne 0 B.hz₀)
      (hWv.hypW.apply_zero B.hn) (fun j hj => hWv.hypW.two_le_of_one_le hj)
    have hX_prop : ∀ i : Fin n, 1 ≤ i.val →
        X_coord i ∈ Vclass10 Λ.recip (Λ.recip i) ∧ X_coord i 0 = Cn.e i := by
      intro i hi
      refine ⟨hTC.1 i hi, ?_⟩
      have hi0 : ¬ i.val = 0 := by omega
      simp [X_coord, step2.2.1 i, hi0]
    have hM0 : M_base 0 = H * Bmat.map (starRingEnd ℂ) := by
      ext j k
      change CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord (leviIdx hpn_le j)))
          (CVField.ofBar (L_levi k)) 0 = (H * Bmat.map (starRingEnd ℂ)) j k
      have hjp : (leviIdx hpn_le j).val ≤ p := leviIdx_le_p hpn_le j
      rw [CVField.ddbar_ofHol_ofBar, (hX_prop (leviIdx hpn_le j) (leviIdx_one_le hpn_le j)).2,
        hLevi_entry (leviIdx hpn_le j) (leviIdx_one_le hpn_le j) k]
      simp only [hjp, ↓reduceDIte]
      have hj_eq : (⟨(leviIdx hpn_le j).val - 1, by
          have := leviIdx_one_le hpn_le j; omega⟩ : Fin p) = j := Fin.ext (by simp)
      rw [hj_eq]
    have hU : IsOpen U := B.r1_def.isOpen
    have hr1_sm : ContDiffOn ℝ ∞ (cplx B.r1) U := B.r1_def.smooth.cplx
    let U₀ : Set (Cn n) := U ∩ (dz i₀ (cplx B.r1)) ⁻¹' ({0}ᶜ)
    have hU₀_open : IsOpen U₀ :=
      (hr1_sm.dz hU i₀).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have h0U₀ : (0 : Cn n) ∈ U₀ := by
      refine ⟨B.hz₀, ?_⟩
      rw [Set.mem_preimage, Set.mem_compl_singleton_iff, step2.2.1 i₀]
      simpa [i₀] using step2.1
    have hX_smooth_U₀ : ∀ i : Fin n, ContDiffOn ℝ ∞ (X_coord i) U₀ := by
      intro i
      change ContDiffOn ℝ ∞ (fun z => Cn.e i - (dz i (cplx B.r1) z / dz i₀ (cplx B.r1) z) • Cn.e i₀) U₀
      simp only [div_eq_mul_inv]
      exact contDiffOn_const.sub
        ((((hr1_sm.dz hU i).mono Set.inter_subset_left).mul
          (((hr1_sm.dz hU i₀).mono Set.inter_subset_left).inv (fun _ hz => hz.2))).smul
          contDiffOn_const)
    have hM_smooth_U₀ : ∀ j k : Fin p, ContDiffOn ℝ ∞ (fun z => M_base z j k) U₀ := by
      intro j k
      exact contDiffOn_ddbar_ofHol_ofBar hU₀_open (hr1_sm.mono Set.inter_subset_left)
        (hX_smooth_U₀ (leviIdx hpn_le j))
        ((B.Lj_smooth (leviIdx hpn_le k) (leviIdx_one_le hpn_le k)
          (leviIdx_lt_v hpn_le hpv_le k)).mono Set.inter_subset_left)
    have hM0_det : (M_base 0).det ≠ 0 := by
      rw [hM0]
      exact (Catlin.Cited.matrix_isUnit_iff_det_ne_zero _).mp hLevi.2.2.2.1.2
    obtain ⟨W₀, hW₀_open, h0W₀, hW₀_sub, hW₀_det, hW₀_inv, _⟩ :=
      Catlin.Cited.matrixInverse hU₀_open h0U₀ hM_smooth_U₀ hM0_det
    refine ⟨hX_prop, hM0, W₀, hW₀_open, h0W₀, hW₀_sub.trans Set.inter_subset_left,
      fun z hz => ⟨(hW₀_sub hz).2, hW₀_det z hz⟩, hW₀_inv⟩
  -- Step 6: Base μ = p + 1: Z^{p+1}_i = X_i + ∑_j c^i_j X_j is smooth and satisfies 𝒯_{p+2} on W₀
  have step6 : ∀ (W₀ : Set (Cn n)),
      IsOpen W₀ → W₀ ⊆ U →
      (∀ z ∈ W₀, dz i₀ (cplx B.r1) z ≠ 0 ∧ (M_base z).det ≠ 0) →
      (∀ j k : Fin p, ContDiffOn ℝ ∞ (fun z => (M_base z)⁻¹ j k) W₀) →
      ∀ i : Fin n, p + 1 ≤ i.val →
        ContDiffOn ℝ ∞ (Z_base i) W₀ ∧
        B.toBoundaryData.SatisfiesTOn p (p + 1) B.hn W₀ (Z_base i) := by
    intro W₀ hW₀_open hW₀_sub hW₀_ne hW₀_inv i _
    have hU : IsOpen U := B.r1_def.isOpen
    have hr1_W₀ : ContDiffOn ℝ ∞ (cplx B.r1) W₀ := B.r1_def.smooth.cplx.mono hW₀_sub
    have hX_smooth : ∀ m : Fin n, ContDiffOn ℝ ∞ (X_coord m) W₀ := by
      intro m
      change ContDiffOn ℝ ∞ (fun z => Cn.e m - (dz m (cplx B.r1) z / dz i₀ (cplx B.r1) z) • Cn.e i₀) W₀
      simp only [div_eq_mul_inv]
      exact contDiffOn_const.sub
        ((((B.r1_def.smooth.cplx.dz hU m).mono hW₀_sub).mul
          (((B.r1_def.smooth.cplx.dz hU i₀).mono hW₀_sub).inv
            (fun z hz => (hW₀_ne z hz).1))).smul contDiffOn_const)
    have hc_smooth : ∀ j : Fin p, ContDiffOn ℝ ∞ (c_base i j) W₀ := by
      intro j
      refine ContDiffOn.sum fun k _ => ?_
      exact (contDiffOn_ddbar_ofHol_ofBar hW₀_open hr1_W₀ (hX_smooth i)
        ((B.Lj_smooth (leviIdx hpn_le k) (leviIdx_one_le hpn_le k)
          (leviIdx_lt_v hpn_le hpv_le k)).mono hW₀_sub)).neg.mul (hW₀_inv k j)
    have hZ_smooth : ContDiffOn ℝ ∞ (Z_base i) W₀ :=
      (hX_smooth i).add (ContDiffOn.sum fun j _ =>
        (hc_smooth j).smul (hX_smooth (leviIdx hpn_le j)))
    have hX_tang : ∀ (m : Fin n) (w : Cn n), w ∈ W₀ → dzDir (X_coord m w) (cplx B.r1) w = 0 := by
      intro m w hw
      have h1 : dzDir (Cn.e m) (cplx B.r1) w = dz m (cplx B.r1) w := rfl
      have h0 : dzDir (Cn.e i₀) (cplx B.r1) w = dz i₀ (cplx B.r1) w := rfl
      have hsub : X_coord m w =
          Cn.e m + (-(dz m (cplx B.r1) w / dz i₀ (cplx B.r1) w)) • Cn.e i₀ := by
        simp [X_coord, sub_eq_add_neg, neg_smul]
      rw [hsub, dzDir_add_dir, dzDir_smul_dir, h1, h0, neg_mul,
        div_mul_cancel₀ _ (hW₀_ne w hw).1, add_neg_cancel]
    refine ⟨hZ_smooth, ?_, ?_, fun k hk1 hk2 => by omega⟩
    · intro w hw
      rw [VField.apply_eq_dzDir]
      change dzDir (Z_base i w) (cplx B.r1) w = 0
      dsimp only [Z_base]
      rw [dzDir_add_dir, hX_tang i w hw, zero_add, dzDir_sum_dir]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dzDir_smul_dir, hX_tang (leviIdx hpn_le j) w hw, mul_zero]
    · intro k hk1 hkp w hw
      let k₀ : Fin p := ⟨k.val - 1, by omega⟩
      have hk_eq : k = leviIdx hpn_le k₀ := Fin.ext (by simp [k₀]; omega)
      rw [hk_eq, CVField.ddbar_ofHol_ofBar]
      change leviAt (cplx B.r1) w (Z_base i w) (L_levi k₀ w) = 0
      dsimp only [Z_base]
      rw [leviAt_add_left, leviAt_sum_left]
      have hterm : ∀ j : Fin p,
          leviAt (cplx B.r1) w (c_base i j w • X_coord (leviIdx hpn_le j) w) (L_levi k₀ w) =
          c_base i j w * M_base w j k₀ := by
        intro j
        rw [leviAt_smul_left]
        simp [M_base, CVField.ddbar_ofHol_ofBar]
      simp_rw [hterm]
      have hdet : IsUnit (M_base w).det := isUnit_iff_ne_zero.mpr (hW₀_ne w hw).2
      have hinv_mul : (M_base w)⁻¹ * M_base w = 1 := Matrix.nonsing_inv_mul _ hdet
      have hcsum : (∑ j : Fin p, c_base i j w * M_base w j k₀) =
          -leviAt (cplx B.r1) w (X_coord i w) (L_levi k₀ w) := by
        dsimp only [c_base]
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        have hinner : ∀ k' : Fin p,
            (∑ j : Fin p, (-CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord i))
              (CVField.ofBar (L_levi k')) w) * ((M_base w)⁻¹ k' j * M_base w j k₀)) =
            (-CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord i))
              (CVField.ofBar (L_levi k')) w) * ((M_base w)⁻¹ * M_base w) k' k₀ := by
          intro k'
          rw [← Finset.mul_sum, Matrix.mul_apply]
        simp_rw [hinner, hinv_mul, Matrix.one_apply]
        rw [Finset.sum_eq_single k₀]
        · simp [CVField.ddbar_ofHol_ofBar]
        · intro k' _ hk'
          simp [hk']
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ k₀))
      rw [hcsum, add_neg_cancel]
  -- Step 7: Base μ = p + 1: weight membership c^i_j ∈ 𝒜(1/2 - 1/λ_i) = 𝒜(1/λ_j - 1/λ_i)
  have step7 : ∀ (W₀ : Set (Cn n)),
      IsOpen W₀ → 0 ∈ W₀ →
      (∀ j k : Fin p, ContDiffOn ℝ ∞ (fun z => (M_base z)⁻¹ j k) W₀) →
      ∀ i : Fin n, p + 1 ≤ i.val →
        ∀ j : Fin p, c_base i j ∈ Aclass Λ.recip (Λ.recip (leviIdx hpn_le j) - Λ.recip i) := by
    intro W₀ hW₀_open h0W₀ hW₀_inv i hi j
    have hTC := tangentialCoeff Λ B.r1 hWv.r1_mem_one (B.r1_def.dr_ne 0 B.hz₀)
      (hWv.hypW.apply_zero B.hn) (fun m hm => hWv.hypW.two_le_of_one_le hm)
    have hcalc := (Vclass.calculus Λ).1
    have hXi_V : CVField.ofHol (X_coord i) ∈ Vclass Λ.recip (Λ.recip i) :=
      ofHol_mem_Vclass_iff.mpr (hTC.1 i (by omega))
    have hrecip_j : Λ.recip (leviIdx hpn_le j) = (2 : ℝ)⁻¹ :=
      hWv.hypW.recip_of_between (leviIdx_one_le hpn_le j) (leviIdx_le_p hpn_le j)
    rw [hrecip_j]
    refine aclass_sum_fn Λ ((2 : ℝ)⁻¹ - Λ.recip i) Finset.univ _ fun k _ => ?_
    have hLk_sm : SmoothNear (L_levi k) 0 :=
      ⟨U, B.r1_def.isOpen, B.hz₀,
        B.Lj_smooth (leviIdx hpn_le k) (leviIdx_one_le hpn_le k) (leviIdx_lt_v hpn_le hpv_le k)⟩
    have hLk_tang : (L_levi k).apply (cplx B.r1) =ᶠ[nhds 0] 0 :=
      Filter.eventually_of_mem (B.r1_def.isOpen.mem_nhds B.hz₀)
        (B.bs1_tang (leviIdx hpn_le k) (leviIdx_one_le hpn_le k) (leviIdx_le_p hpn_le k))
    have hLk_V10 : L_levi k ∈ Vclass10 Λ.recip (1 / 2) :=
      (hTC.2 (L_levi k) hLk_sm hLk_tang).1
    have hLk_bar_V : CVField.ofBar (L_levi k) ∈ Vclass Λ.recip (1 / 2) :=
      (hcalc.2.2.2.2.1 (1 / 2)).2.2.2.1 (CVField.ofHol (L_levi k))
        (ofHol_mem_Vclass_iff.mpr hLk_V10)
    have hdd : CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord i))
        (CVField.ofBar (L_levi k)) ∈ Aclass Λ.recip ((2 : ℝ)⁻¹ - Λ.recip i) := by
      have h := hcalc.2.2.2.1 1 (Λ.recip i) (1 / 2) (cplx B.r1) hWv.r1_mem_one
        (CVField.ofHol (X_coord i)) hXi_V (CVField.ofBar (L_levi k)) hLk_bar_V
      have hwt : 1 - Λ.recip i - 1 / 2 = (2 : ℝ)⁻¹ - Λ.recip i := by ring
      rwa [hwt] at h
    have hinv_sm : SmoothNear (fun z => (M_base z)⁻¹ k j) 0 :=
      ⟨W₀, hW₀_open, h0W₀, hW₀_inv k j⟩
    exact ((lem31 Λ).2.2.2.2.2.2 _ hinv_sm).2 _ _ (aclass_neg Λ hdd)
  -- Step 8: Base μ = p + 1: coefficient decomposition e^{p+1,i}_l ∈ 𝒜(1/λ_l - 1/λ_i) for l < p + 1
  have step8 :
      ∃ (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
        ∀ i : Fin n, p + 1 ≤ i.val →
          ContDiffOn ℝ ∞ (frameFieldOfCoeff n (p + 1) e i) W ∧
          B.toBoundaryData.SatisfiesTOn p (p + 1) B.hn W (frameFieldOfCoeff n (p + 1) e i) ∧
          ∀ l : Fin n, l.val < p + 1 → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i) := by
    obtain ⟨W₀, hW₀_open, h0W₀, hW₀_sub, hW₀_ne, hW₀_inv⟩ := step5.2.2
    let e_base : Fin n → Fin n → Cn n → ℂ := fun i l z =>
      if hl0 : l.val = 0 then
        (X_coord i).coeff i₀ z +
          ∑ j : Fin p, c_base i j z * (X_coord (leviIdx hpn_le j)).coeff i₀ z
      else if hl : l.val ≤ p then
        c_base i ⟨l.val - 1, by omega⟩ z
      else 0
    refine ⟨W₀, e_base, hW₀_open, h0W₀, hW₀_sub, fun i hi => ?_⟩
    have hZ_eq : frameFieldOfCoeff n (p + 1) e_base i = Z_base i := by
      funext z
      apply Cn.ext
      intro q
      by_cases hq0 : q.val = 0
      · have hqi : q = i₀ := Fin.ext hq0
        subst hqi
        rw [frameFieldOfCoeff_apply_lt e_base hi (by dsimp [i₀]; omega) z]
        simp only [e_base, i₀, ↓reduceDIte, Z_base, PiLp.add_apply, cn_sum_apply,
          PiLp.smul_apply, smul_eq_mul, VField.coeff_apply]
      · by_cases hqp : q.val ≤ p
        · rw [frameFieldOfCoeff_apply_lt e_base hi (by omega) z]
          have hqi : q ≠ i := fun h => by have := congrArg Fin.val h; omega
          have hqi0 : q ≠ i₀ := fun h => hq0 (congrArg Fin.val h)
          simp only [e_base, hq0, hqp, ↓reduceDIte, Z_base, X_coord, PiLp.add_apply,
            PiLp.sub_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hqi, hqi0,
            ↓reduceIte, mul_zero, sub_zero, zero_add]
          let j₀ : Fin p := ⟨q.val - 1, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · have hq_eq : q = leviIdx hpn_le j₀ := Fin.ext (by simp [j₀]; omega)
            simp [j₀, ← hq_eq]
          · intro j _ hj
            have hne : q ≠ leviIdx hpn_le j := fun h =>
              hj (Fin.ext (by have := congrArg Fin.val h; simp [j₀] at this ⊢; omega))
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ j₀))
        · rw [frameFieldOfCoeff_apply_ge e_base i (by omega) z]
          have hqi0 : q ≠ i₀ := fun h => hq0 (congrArg Fin.val h)
          simp only [Z_base, X_coord, PiLp.add_apply, PiLp.sub_apply, cn_sum_apply,
            PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hqi0, ↓reduceIte, mul_zero, sub_zero]
          have hsum0 : (∑ j : Fin p,
              c_base i j z * (if q = leviIdx hpn_le j then (1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : q ≠ leviIdx hpn_le j := fun h => by
              have hv_eq := congrArg Fin.val h
              have hj_lt := j.isLt
              simp at hv_eq
              omega
            simp [hne]
          rw [hsum0, add_zero]
    have hs6 := step6 W₀ hW₀_open hW₀_sub hW₀_ne hW₀_inv i hi
    rw [hZ_eq]
    refine ⟨hs6.1, hs6.2, fun l hl => ?_⟩
    by_cases hl0 : l.val = 0
    · have hli0 : l = i₀ := Fin.ext hl0
      subst hli0
      have he_eq : e_base i i₀ =
          (X_coord i).coeff i₀ +
            fun z => ∑ j : Fin p, c_base i j z * (X_coord (leviIdx hpn_le j)).coeff i₀ z := by
        funext z
        simp [e_base, i₀]
      rw [he_eq]
      refine ((Aclass.basic Λ).1 _).2.1 _ ((step5.1 i (by omega)).1 i₀) _ ?_
      refine aclass_sum_fn Λ (Λ.recip i₀ - Λ.recip i) Finset.univ _ fun j _ => ?_
      have hcj := step7 W₀ hW₀_open h0W₀ hW₀_inv i hi j
      have hXj := (step5.1 (leviIdx hpn_le j) (leviIdx_one_le hpn_le j)).1 i₀
      have hmul := aclass_mul_bin Λ hcj hXj
      have hwt : (Λ.recip (leviIdx hpn_le j) - Λ.recip i) +
          (Λ.recip i₀ - Λ.recip (leviIdx hpn_le j)) = Λ.recip i₀ - Λ.recip i := by ring
      rwa [hwt] at hmul
    · have hlp : l.val ≤ p := by omega
      have he_eq : e_base i l = c_base i ⟨l.val - 1, by omega⟩ := by
        funext z
        simp [e_base, hl0, hlp]
      rw [he_eq]
      have hcj := step7 W₀ hW₀_open h0W₀ hW₀_inv i hi ⟨l.val - 1, by omega⟩
      have hl_eq : leviIdx hpn_le ⟨l.val - 1, by omega⟩ = l :=
        Fin.ext (by simp; omega)
      rwa [hl_eq] at hcj
  -- Step 9: Inductive step μ → μ + 1: Z^μ_{μ+1} r_{μ+1}(0) = 1, shrink W, and verify 𝒯_{μ+2}
  have step9 : ∀ (μ : ℕ), p + 1 ≤ μ → ∀ (hμ1v : μ + 1 ≤ v)
      (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
      IsOpen W → 0 ∈ W → W ⊆ U →
      (∀ i : Fin n, μ ≤ i.val →
        ContDiffOn ℝ ∞ (frameFieldOfCoeff n μ e i) W ∧
        B.toBoundaryData.SatisfiesTOn p μ B.hn W (frameFieldOfCoeff n μ e i)) →
      let Z := frameFieldOfCoeff n μ e
      let μIdx : Fin n := ⟨μ, Nat.lt_of_lt_of_le (Nat.lt_succ_self μ) (hμ1v.trans hv.le)⟩
      let q : Fin n → Cn n → ℂ := fun i z =>
        (Z i).apply (cplx (B.r μIdx)) z / (Z μIdx).apply (cplx (B.r μIdx)) z
      let e' : Fin n → Fin n → Cn n → ℂ := fun i l z =>
        if l = μIdx then -q i z
        else if l.val < μ then e i l z - q i z * e μIdx l z
        else 0
      (Z μIdx).apply (cplx (B.r μIdx)) 0 = 1 ∧
      ∃ W' : Set (Cn n), IsOpen W' ∧ 0 ∈ W' ∧ W' ⊆ W ∧
        ContDiffOn ℝ ∞ (fun z => ((Z μIdx).apply (cplx (B.r μIdx)) z)⁻¹) W' ∧
        ∀ i : Fin n, μ + 1 ≤ i.val →
          (∀ z : Cn n, frameFieldOfCoeff n (μ + 1) e' i z = Z i z - q i z • Z μIdx z) ∧
          ContDiffOn ℝ ∞ (frameFieldOfCoeff n (μ + 1) e' i) W' ∧
          B.toBoundaryData.SatisfiesTOn p (μ + 1) B.hn W' (frameFieldOfCoeff n (μ + 1) e' i) := by
    intro μ hpμ hμ1v W e hW_open h0W hW_sub hZ Z μIdx q e'
    have hμIdx_val : μIdx.val = μ := rfl
    have hμIdx_p : p + 1 ≤ μIdx.val := hpμ
    have hμIdx_v : μIdx.val < v := by rw [hμIdx_val]; omega
    have hZμ0 : (Z μIdx).apply (cplx (B.r μIdx)) 0 = 1 := by
      rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir, hNk μIdx hμIdx_p hμIdx_v]
      have hge := frameFieldOfCoeff_apply_ge e μIdx (m := μIdx) le_rfl 0
      simpa [Z] using hge
    let denom : Cn n → ℂ := (Z μIdx).apply (cplx (B.r μIdx))
    have hdenom_sm : ContDiffOn ℝ ∞ denom W :=
      contDiffOn_vfield_apply hW_open (hZ μIdx le_rfl).1
        ((B.rk_smooth μIdx hμIdx_p hμIdx_v).cplx.mono hW_sub)
    let W' : Set (Cn n) := W ∩ denom ⁻¹' ({0}ᶜ)
    have hW'_open : IsOpen W' :=
      hdenom_sm.continuousOn.isOpen_inter_preimage hW_open isOpen_compl_singleton
    have h0W' : (0 : Cn n) ∈ W' := ⟨h0W, by simp [denom, hZμ0]⟩
    have hW'_sub : W' ⊆ W := Set.inter_subset_left
    have hinv_sm : ContDiffOn ℝ ∞ (fun z => (denom z)⁻¹) W' :=
      (hdenom_sm.mono hW'_sub).inv (fun _ hz => hz.2)
    refine ⟨hZμ0, W', hW'_open, h0W', hW'_sub, hinv_sm, fun i hi1 => ?_⟩
    have hZ'_eq : ∀ z : Cn n, frameFieldOfCoeff n (μ + 1) e' i z = Z i z - q i z • Z μIdx z := by
      intro z
      apply Cn.ext
      intro m
      by_cases hm_lt : m.val < μ
      · have hm_ne : m ≠ μIdx := fun h => by
          have := congrArg Fin.val h; rw [hμIdx_val] at this; omega
        rw [frameFieldOfCoeff_apply_lt e' hi1 (by omega) z]
        simp only [e', hm_ne, hm_lt, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Z]
        rw [frameFieldOfCoeff_apply_lt e (by omega) hm_lt z,
          frameFieldOfCoeff_apply_lt e (by rw [hμIdx_val]) hm_lt z]
      · by_cases hm_eq : m = μIdx
        · subst hm_eq
          rw [frameFieldOfCoeff_apply_lt e' hi1 (by rw [hμIdx_val]; omega) z]
          have hμ_ne_i : μIdx ≠ i := fun h => by
            have := congrArg Fin.val h; rw [hμIdx_val] at this; omega
          simp only [e', ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Z]
          rw [frameFieldOfCoeff_apply_ge e i (by rw [hμIdx_val]) z,
            frameFieldOfCoeff_apply_ge e μIdx (by rw [hμIdx_val]) z]
          simp [hμ_ne_i]
        · have hm_ge1 : μ + 1 ≤ m.val := by
            have : m.val ≠ μ := fun h => hm_eq (Fin.ext h)
            omega
          rw [frameFieldOfCoeff_apply_ge e' i hm_ge1 z]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Z]
          rw [frameFieldOfCoeff_apply_ge e i (by omega) z,
            frameFieldOfCoeff_apply_ge e μIdx (by omega) z]
          simp [hm_eq]
    have hZ'_fun : frameFieldOfCoeff n (μ + 1) e' i = fun z => Z i z - q i z • Z μIdx z :=
      funext hZ'_eq
    have hqi_sm : ContDiffOn ℝ ∞ (q i) W' := by
      have hnum : ContDiffOn ℝ ∞ ((Z i).apply (cplx (B.r μIdx))) W :=
        contDiffOn_vfield_apply hW_open (hZ i (by omega)).1
          ((B.rk_smooth μIdx hμIdx_p hμIdx_v).cplx.mono hW_sub)
      have hdiv : q i = fun z => (Z i).apply (cplx (B.r μIdx)) z * (denom z)⁻¹ := by
        funext z; exact div_eq_mul_inv _ _
      rw [hdiv]
      exact (hnum.mono hW'_sub).mul hinv_sm
    have hZ'_sm : ContDiffOn ℝ ∞ (frameFieldOfCoeff n (μ + 1) e' i) W' := by
      rw [hZ'_fun]
      exact ((hZ i (by omega)).1.mono hW'_sub).sub (hqi_sm.smul ((hZ μIdx le_rfl).1.mono hW'_sub))
    have hTμ : B.toBoundaryData.SatisfiesTOn p μ B.hn W' (frameFieldOfCoeff n (μ + 1) e' i) := by
      rw [satisfiesTOn_iff_pointwiseT]
      intro w hw
      rw [hZ'_eq w]
      exact Submodule.sub_mem _
        (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hZ i (by omega)).2 (hW'_sub hw))
        (Submodule.smul_mem _ _
          (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hZ μIdx le_rfl).2 (hW'_sub hw)))
    refine ⟨hZ'_eq, hZ'_sm, hTμ.1, hTμ.2.1, fun k hk1 hkμ1 w hw => ?_⟩
    by_cases hkμ : k.val < μ
    · exact hTμ.2.2 k hk1 hkμ w hw
    · have hk_eq : k = μIdx := Fin.ext (by rw [hμIdx_val]; omega)
      subst hk_eq
      rw [VField.apply_eq_dzDir, hZ'_eq w]
      have hsub_add : Z i w - q i w • Z μIdx w = Z i w + (-q i w) • Z μIdx w := by
        rw [sub_eq_add_neg, neg_smul]
      rw [hsub_add, dzDir_add_dir, dzDir_smul_dir, ← VField.apply_eq_dzDir,
        ← VField.apply_eq_dzDir]
      dsimp only [q]
      rw [neg_mul, div_mul_cancel₀ _ hw.2, add_neg_cancel]
  -- Step 10: Inductive step weights e^{μ+1,i}_l ∈ 𝒜(1/λ_l - 1/λ_i) and induction closure for (1) and (3)
  have step10 : ∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v →
      ∃ (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
        let Z : Fin n → VField n := fun i z =>
          Cn.e i +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ), e i l z • Cn.e l
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
        (∀ i : Fin n, μ ≤ i.val →
          ContDiffOn ℝ ∞ (Z i) W ∧
          B.toBoundaryData.SatisfiesTOn p μ B.hn W (Z i) ∧
          ∀ l : Fin n, l.val < μ → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i)) ∧
        (∀ Y : GermConvention n U 0,
          B.toBoundaryData.IsSectionT U p μ B.hn 0 Y →
          (Y.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ ≤ i.val),
              Y.field.coeff i z • Z i z)) := by
    have hind : ∀ d : ℕ, p + 1 + d ≤ v →
        ∃ (W : Set (Cn n)) (e : Fin n → Fin n → Cn n → ℂ),
          IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
          ∀ i : Fin n, p + 1 + d ≤ i.val →
            ContDiffOn ℝ ∞ (frameFieldOfCoeff n (p + 1 + d) e i) W ∧
            B.toBoundaryData.SatisfiesTOn p (p + 1 + d) B.hn W
              (frameFieldOfCoeff n (p + 1 + d) e i) ∧
            ∀ l : Fin n, l.val < p + 1 + d → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using step8
      | succ d ih =>
        intro hd1
        let μ : ℕ := p + 1 + d
        have hpμ : p + 1 ≤ μ := by omega
        have hμ1v : μ + 1 ≤ v := by omega
        obtain ⟨W, e, hW_open, h0W, hW_sub, he⟩ := ih (by omega)
        let Z := frameFieldOfCoeff n μ e
        let μIdx : Fin n := ⟨μ, Nat.lt_of_lt_of_le (Nat.lt_succ_self μ) (hμ1v.trans hv.le)⟩
        let q : Fin n → Cn n → ℂ := fun i z =>
          (Z i).apply (cplx (B.r μIdx)) z / (Z μIdx).apply (cplx (B.r μIdx)) z
        let e' : Fin n → Fin n → Cn n → ℂ := fun i l z =>
          if l = μIdx then -q i z
          else if l.val < μ then e i l z - q i z * e μIdx l z
          else 0
        obtain ⟨_, W', hW'_open, h0W', hW'_sub, hinv_sm, hs9⟩ :=
          step9 μ hpμ hμ1v W e hW_open h0W hW_sub (fun i hi => ⟨(he i hi).1, (he i hi).2.1⟩)
        refine ⟨W', e', hW'_open, h0W', hW'_sub.trans hW_sub, fun i hi1 => ?_⟩
        have hs9i := hs9 i hi1
        refine ⟨hs9i.2.1, hs9i.2.2, fun l hl1 => ?_⟩
        have hZi_V : CVField.ofHol (Z i) ∈ Vclass Λ.recip (Λ.recip i) :=
          ofHol_mem_Vclass_iff.mpr
            (frameFieldOfCoeff_mem_Vclass10 Λ e (by omega) (he i (by omega)).2.2)
        have hrμ_mem : cplx (B.r μIdx) ∈ Aclass Λ.recip (Λ.recip μIdx) :=
          hWv.rk_mem μIdx hpμ (by change μ < v; omega)
        have hnum_mem : (Z i).apply (cplx (B.r μIdx)) ∈
            Aclass Λ.recip (Λ.recip μIdx - Λ.recip i) := by
          have h := (Vclass.calculus Λ).1.1 (Λ.recip μIdx) (Λ.recip i)
            (cplx (B.r μIdx)) hrμ_mem (CVField.ofHol (Z i)) hZi_V
          rwa [CVField.apply_ofHol] at h
        have hqi_mem : q i ∈ Aclass Λ.recip (Λ.recip μIdx - Λ.recip i) := by
          have hdiv : q i =
              (Z i).apply (cplx (B.r μIdx)) * fun z => ((Z μIdx).apply (cplx (B.r μIdx)) z)⁻¹ := by
            funext z; exact div_eq_mul_inv _ _
          rw [hdiv]
          exact ((lem31 Λ).2.2.2.2.2.2 _ ⟨W', hW'_open, h0W', hinv_sm⟩).2 _ _ hnum_mem
        by_cases hl_eq : l = μIdx
        · subst hl_eq
          have he'_eq : e' i μIdx = -q i := by funext z; simp [e']
          rw [he'_eq]
          exact aclass_neg Λ hqi_mem
        · have hl_lt : l.val < μ := by
            have : l.val ≠ μ := fun h => hl_eq (Fin.ext h)
            omega
          have he'_eq : e' i l = e i l - q i * e μIdx l := by
            funext z; simp [e', hl_eq, hl_lt]
          rw [he'_eq]
          have he_il := (he i (by omega)).2.2 l hl_lt
          have he_μl := (he μIdx le_rfl).2.2 l hl_lt
          have hmul := aclass_mul_bin Λ hqi_mem he_μl
          have hwt : (Λ.recip μIdx - Λ.recip i) + (Λ.recip l - Λ.recip μIdx) =
              Λ.recip l - Λ.recip i := by ring
          rw [hwt] at hmul
          exact aclass_sub Λ he_il hmul
    intro μ hpμ hμv
    have hμ_eq : p + 1 + (μ - (p + 1)) = μ := by omega
    obtain ⟨W, e, hW_open, h0W, hW_sub, he⟩ := hind (μ - (p + 1)) (by omega)
    rw [hμ_eq] at he
    exact ⟨W, e, hW_open, h0W, hW_sub, he,
      step4 μ hpμ hμv W e hW_open h0W hW_sub (fun i hi => ⟨(he i hi).1, (he i hi).2.1⟩)⟩
  -- Step 11: Homogeneous finite case (4): HclassFn coefficients, HclassVF10 frame, spanning, and global polynomial uniqueness
  have step11 : ∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v →
      Λ.IsFinite → IsHomogRelativeTo Λ B →
      (∃ e : Fin n → Fin n → Cn n → ℂ,
        let Z : Fin n → VField n := fun i z =>
          Cn.e i +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < μ), e i l z • Cn.e l
        (∀ i : Fin n, μ ≤ i.val →
          (∀ l : Fin n, l.val < μ → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
          Z i ∈ HclassVF10 Λ.recip (Λ.recip i) ∧
          B.toBoundaryData.SatisfiesTOn p μ B.hn U (Z i)) ∧
        (∀ Y : GermConvention n U 0,
          B.toBoundaryData.IsSectionT U p μ B.hn 0 Y →
          (Y.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ ≤ i.val),
              Y.field.coeff i z • Z i z))) ∧
      (∀ Y : VField n,
        (∀ k : Fin n, ∃ q : Poly (Fin n), Y.coeff k = Poly.toFn q) →
        B.toBoundaryData.SatisfiesTOn p μ B.hn U Y →
        (∀ i : Fin n, μ ≤ i.val → ∀ z : Cn n, Y.coeff i z = 0) →
        Y = 0) := by
    intro μ hpμ hμv hfin hhom
    refine ⟨?_, (step3 μ hpμ hμv).2⟩
    have hU : IsOpen U := B.r1_def.isOpen
    obtain ⟨Pr1, hPr1_raw, hr1_eqOn_raw⟩ := hhom.1
    have hPr1 : Pr1 ∈ Hclass Λ.recip 1 := by
      rwa [hWv.hypW.recip_zero B.hn] at hPr1_raw
    let r1H : Cn n → ℂ := Poly.toFn Pr1
    have hr1H_mem : r1H ∈ HclassFn Λ.recip 1 := ⟨Pr1, hPr1, rfl⟩
    have hr1_eqOn : Set.EqOn (cplx B.r1) r1H U := hr1_eqOn_raw
    let rkH : Fin n → Cn n → ℂ := fun k =>
      if hk : p + 1 ≤ k.val ∧ k.val < v then
        Poly.toFn (Classical.choose (hhom.2.1 k hk.1 hk.2))
      else 0
    have hrkH_prop : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        rkH k ∈ HclassFn Λ.recip (Λ.recip k) ∧ Set.EqOn (cplx (B.r k)) (rkH k) U := by
      intro k hk1 hkv
      have hk : p + 1 ≤ k.val ∧ k.val < v := ⟨hk1, hkv⟩
      have hspec := Classical.choose_spec (hhom.2.1 k hk1 hkv)
      simp only [rkH, hk]
      exact ⟨⟨_, hspec.1, rfl⟩, hspec.2⟩
    let LH : Fin n → VField n := fun m =>
      if hm : 1 ≤ m.val ∧ m.val < v then
        VField.ofCoeff fun j => Poly.toFn (Classical.choose (hhom.2.2 m hm.1 hm.2 j))
      else 0
    have hLH_prop : ∀ m : Fin n, 1 ≤ m.val → m.val < v →
        LH m ∈ HclassVF10 Λ.recip (Λ.recip m) ∧ Set.EqOn (B.L m) (LH m) U := by
      intro m hm1 hmv
      have hm : 1 ≤ m.val ∧ m.val < v := ⟨hm1, hmv⟩
      refine ⟨fun j => ?_, fun z hz => ?_⟩
      · have hspec := Classical.choose_spec (hhom.2.2 m hm1 hmv j)
        simp only [LH, hm]
        exact ⟨_, hspec.1, rfl⟩
      · apply Cn.ext
        intro j
        have hspec := Classical.choose_spec (hhom.2.2 m hm1 hmv j)
        simpa [LH, hm, VField.coeff_apply] using hspec.2 hz
    have hdz0_mem : dz i₀ r1H ∈ HclassFn Λ.recip 0 := by
      have h := ((lem31 Λ).2.2.1 1 r1H hr1H_mem i₀).1
      rwa [hWv.hypW.recip_zero B.hn, sub_self] at h
    have hdz_r1H_zero : ∀ q : Fin n, dz q r1H 0 = dz q (cplx B.r1) 0 := fun q =>
      (dz_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds B.hz₀) hr1_eqOn) q).symm
    have hdz0_const : ∀ z : Cn n, dz i₀ r1H z = c₀ := by
      intro z
      rw [hclassFn_zero_eq_const hfin hdz0_mem z, hdz_r1H_zero i₀, step2.2.1 i₀]
      simp [i₀]
    let XH : Fin n → VField n := fun i z =>
      Cn.e i - (c₀⁻¹ * dz i r1H z) • Cn.e i₀
    have hXH_mem : ∀ i : Fin n, 1 ≤ i.val → XH i ∈ HclassVF10 Λ.recip (Λ.recip i) := by
      intro i hi k
      have hi_ne0 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega
      by_cases hki0 : k = i₀
      · subst hki0
        have hc_eq : (XH i).coeff i₀ = (-c₀⁻¹) • dz i r1H := by
          funext z
          simp [XH, VField.coeff_apply, hi_ne0.symm]
        rw [hc_eq, hWv.hypW.recip_zero B.hn]
        exact hclassFn_smul Λ (-c₀⁻¹) (((lem31 Λ).2.2.1 1 r1H hr1H_mem i).1)
      · by_cases hki : k = i
        · subst hki
          have hc_eq : (XH k).coeff k = 1 := by
            funext z
            simp [XH, VField.coeff_apply, hki0]
          rw [hc_eq, sub_self]
          exact hclassFn_one_mem Λ
        · have hc_eq : (XH i).coeff k = 0 := by
            funext z
            simp [XH, VField.coeff_apply, hki, hki0]
          rw [hc_eq]
          exact hclassFn_zero_mem Λ (Λ.recip k - Λ.recip i)
    have hXH_zero : ∀ i : Fin n, 1 ≤ i.val → XH i 0 = Cn.e i := by
      intro i hi
      have hi0 : ¬ i.val = 0 := by omega
      simp [XH, hdz_r1H_zero i, step2.2.1 i, hi0]
    have hXH_tang : ∀ (m : Fin n) (w : Cn n), dzDir (XH m w) r1H w = 0 := by
      intro m w
      have h1 : dzDir (Cn.e m) r1H w = dz m r1H w := rfl
      have h0 : dzDir (Cn.e i₀) r1H w = dz i₀ r1H w := rfl
      have hsub : XH m w = Cn.e m + (-(c₀⁻¹ * dz m r1H w)) • Cn.e i₀ := by
        simp [XH, sub_eq_add_neg, neg_smul]
      rw [hsub, dzDir_add_dir, dzDir_smul_dir, h1, h0, hdz0_const w]
      have hc₀_ne : c₀ ≠ 0 := step2.1
      calc dz m r1H w + -(c₀⁻¹ * dz m r1H w) * c₀
          = dz m r1H w - dz m r1H w * (c₀⁻¹ * c₀) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hc₀_ne, mul_one, sub_self]
    let MH : Cn n → Matrix (Fin p) (Fin p) ℂ := fun z =>
      Matrix.of fun j k : Fin p =>
        CVField.ddbar r1H
          (CVField.ofHol (XH (leviIdx hpn_le j)))
          (CVField.ofBar (LH (leviIdx hpn_le k))) z
    have hcalcH := (Vclass.calculus Λ).2
    have hMH_const : ∀ z : Cn n, MH z = MH 0 := by
      intro z
      ext j k
      have hXj : CVField.ofHol (XH (leviIdx hpn_le j)) ∈ HclassVF Λ.recip (1 / 2) := by
        have h := ofHol_mem_HclassVF_iff.mpr (hXH_mem (leviIdx hpn_le j) (leviIdx_one_le hpn_le j))
        have hrj : Λ.recip (leviIdx hpn_le j) = 1 / 2 := by
          rw [hWv.hypW.recip_of_between (leviIdx_one_le hpn_le j) (leviIdx_le_p hpn_le j)]
          norm_num
        rwa [hrj] at h
      have hLk : CVField.ofBar (LH (leviIdx hpn_le k)) ∈ HclassVF Λ.recip (1 / 2) := by
        have h1 := (hLH_prop (leviIdx hpn_le k) (leviIdx_one_le hpn_le k)
          (leviIdx_lt_v hpn_le hpv_le k)).1
        have hrk : Λ.recip (leviIdx hpn_le k) = 1 / 2 := by
          rw [hWv.hypW.recip_of_between (leviIdx_one_le hpn_le k) (leviIdx_le_p hpn_le k)]
          norm_num
        rw [hrk] at h1
        exact (hcalcH.2.2.2.2.1 (1 / 2)).2.2.2.1 _ (ofHol_mem_HclassVF_iff.mpr h1)
      have hmem : (fun w => MH w j k) ∈ HclassFn Λ.recip 0 := by
        have h := hcalcH.2.2.2.1 1 (1 / 2) (1 / 2) r1H hr1H_mem _ hXj _ hLk
        have hwt : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by ring
        rwa [hwt] at h
      exact hclassFn_zero_eq_const hfin hmem z
    have hMH0_eq : MH 0 = M_base 0 := by
      ext j k
      have hLk_eqOn := (hLH_prop (leviIdx hpn_le k) (leviIdx_one_le hpn_le k)
        (leviIdx_lt_v hpn_le hpv_le k)).2
      have hdd_eq := ddbar_ofHol_ofBar_eq_of_eqOn_open hU hr1_eqOn hLk_eqOn
        (XH (leviIdx hpn_le j)) B.hz₀
      change CVField.ddbar r1H (CVField.ofHol (XH (leviIdx hpn_le j)))
          (CVField.ofBar (LH (leviIdx hpn_le k))) 0 =
        CVField.ddbar (cplx B.r1) (CVField.ofHol (X_coord (leviIdx hpn_le j)))
          (CVField.ofBar (L_levi k)) 0
      rw [← hdd_eq, CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar,
        hXH_zero (leviIdx hpn_le j) (leviIdx_one_le hpn_le j),
        (step5.1 (leviIdx hpn_le j) (leviIdx_one_le hpn_le j)).2]
    have hMH0_unit : IsUnit (MH 0).det := by
      rw [hMH0_eq, step5.2.1]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hLevi.2.2.2.1.2
    let cH_base : Fin n → Fin p → Cn n → ℂ := fun i j z =>
      ∑ k : Fin p,
        (-CVField.ddbar r1H (CVField.ofHol (XH i))
          (CVField.ofBar (LH (leviIdx hpn_le k))) z) * (MH 0)⁻¹ k j
    have hcH_mem : ∀ i : Fin n, p + 1 ≤ i.val → ∀ j : Fin p,
        cH_base i j ∈ HclassFn Λ.recip (Λ.recip (leviIdx hpn_le j) - Λ.recip i) := by
      intro i hi j
      have hrecip_j : Λ.recip (leviIdx hpn_le j) = (2 : ℝ)⁻¹ :=
        hWv.hypW.recip_of_between (leviIdx_one_le hpn_le j) (leviIdx_le_p hpn_le j)
      rw [hrecip_j]
      refine hclassFn_sum_fn Λ ((2 : ℝ)⁻¹ - Λ.recip i) Finset.univ _ fun k _ => ?_
      have hXi : CVField.ofHol (XH i) ∈ HclassVF Λ.recip (Λ.recip i) :=
        ofHol_mem_HclassVF_iff.mpr (hXH_mem i (by omega))
      have hLk : CVField.ofBar (LH (leviIdx hpn_le k)) ∈ HclassVF Λ.recip (1 / 2) := by
        have h1 := (hLH_prop (leviIdx hpn_le k) (leviIdx_one_le hpn_le k)
          (leviIdx_lt_v hpn_le hpv_le k)).1
        have hrk : Λ.recip (leviIdx hpn_le k) = 1 / 2 := by
          rw [hWv.hypW.recip_of_between (leviIdx_one_le hpn_le k) (leviIdx_le_p hpn_le k)]
          norm_num
        rw [hrk] at h1
        exact (hcalcH.2.2.2.2.1 (1 / 2)).2.2.2.1 _ (ofHol_mem_HclassVF_iff.mpr h1)
      have hdd : CVField.ddbar r1H (CVField.ofHol (XH i))
          (CVField.ofBar (LH (leviIdx hpn_le k))) ∈ HclassFn Λ.recip ((2 : ℝ)⁻¹ - Λ.recip i) := by
        have h := hcalcH.2.2.2.1 1 (Λ.recip i) (1 / 2) r1H hr1H_mem _ hXi _ hLk
        have hwt : 1 - Λ.recip i - 1 / 2 = (2 : ℝ)⁻¹ - Λ.recip i := by ring
        rwa [hwt] at h
      have hsm : (fun z => (-CVField.ddbar r1H (CVField.ofHol (XH i))
          (CVField.ofBar (LH (leviIdx hpn_le k))) z) * (MH 0)⁻¹ k j) =
          ((MH 0)⁻¹ k j) • (-CVField.ddbar r1H (CVField.ofHol (XH i))
            (CVField.ofBar (LH (leviIdx hpn_le k)))) := by
        funext z
        simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsm]
      exact hclassFn_smul Λ _ (hclassFn_neg Λ hdd)
    have hindH : ∀ d : ℕ, p + 1 + d ≤ v →
        ∃ e : Fin n → Fin n → Cn n → ℂ,
          ∀ i : Fin n, p + 1 + d ≤ i.val →
            (∀ l : Fin n, l.val < p + 1 + d →
              e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
            B.toBoundaryData.SatisfiesTOn p (p + 1 + d) B.hn U
              (frameFieldOfCoeff n (p + 1 + d) e i) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.add_zero]
        let eH_base : Fin n → Fin n → Cn n → ℂ := fun i l z =>
          if hl0 : l.val = 0 then
            (XH i).coeff i₀ z +
              ∑ j : Fin p, cH_base i j z * (XH (leviIdx hpn_le j)).coeff i₀ z
          else if hl : l.val ≤ p then
            cH_base i ⟨l.val - 1, by omega⟩ z
          else 0
        refine ⟨eH_base, fun i hi => ?_⟩
        let ZH_i : VField n := fun z =>
          XH i z + ∑ j : Fin p, cH_base i j z • XH (leviIdx hpn_le j) z
        have hZH_eq : frameFieldOfCoeff n (p + 1) eH_base i = ZH_i := by
          funext z
          apply Cn.ext
          intro q
          by_cases hq0 : q.val = 0
          · have hqi : q = i₀ := Fin.ext hq0
            subst hqi
            rw [frameFieldOfCoeff_apply_lt eH_base hi (by dsimp [i₀]; omega) z]
            simp only [eH_base, i₀, ↓reduceDIte, ZH_i, PiLp.add_apply, cn_sum_apply,
              PiLp.smul_apply, smul_eq_mul, VField.coeff_apply]
          · by_cases hqp : q.val ≤ p
            · rw [frameFieldOfCoeff_apply_lt eH_base hi (by omega) z]
              have hqi : q ≠ i := fun h => by have := congrArg Fin.val h; omega
              have hqi0 : q ≠ i₀ := fun h => hq0 (congrArg Fin.val h)
              simp only [eH_base, hq0, hqp, ↓reduceDIte, ZH_i, XH, PiLp.add_apply,
                PiLp.sub_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hqi, hqi0,
                ↓reduceIte, mul_zero, sub_zero, zero_add]
              let j₀ : Fin p := ⟨q.val - 1, by omega⟩
              rw [Finset.sum_eq_single j₀]
              · have hq_eq : q = leviIdx hpn_le j₀ := Fin.ext (by simp [j₀]; omega)
                simp [j₀, ← hq_eq]
              · intro j _ hj
                have hne : q ≠ leviIdx hpn_le j := fun h =>
                  hj (Fin.ext (by have := congrArg Fin.val h; simp [j₀] at this ⊢; omega))
                simp [hne]
              · intro hnot
                exact False.elim (hnot (Finset.mem_univ j₀))
            · rw [frameFieldOfCoeff_apply_ge eH_base i (by omega) z]
              have hqi0 : q ≠ i₀ := fun h => hq0 (congrArg Fin.val h)
              simp only [ZH_i, XH, PiLp.add_apply, PiLp.sub_apply, cn_sum_apply,
                PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hqi0, ↓reduceIte, mul_zero, sub_zero]
              have hsum0 : (∑ j : Fin p,
                  cH_base i j z * (if q = leviIdx hpn_le j then (1 : ℂ) else 0)) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have hne : q ≠ leviIdx hpn_le j := fun h => by
                  have hv_eq := congrArg Fin.val h
                  have hj_lt := j.isLt
                  simp at hv_eq
                  omega
                simp [hne]
              rw [hsum0, add_zero]
        refine ⟨fun l hl => ?_, ?_⟩
        · by_cases hl0 : l.val = 0
          · have hli0 : l = i₀ := Fin.ext hl0
            subst hli0
            have he_eq : eH_base i i₀ =
                (XH i).coeff i₀ +
                  fun z => ∑ j : Fin p, cH_base i j z * (XH (leviIdx hpn_le j)).coeff i₀ z := by
              funext z; simp [eH_base, i₀]
            rw [he_eq]
            refine hclassFn_add Λ (hXH_mem i (by omega) i₀) ?_
            refine hclassFn_sum_fn Λ (Λ.recip i₀ - Λ.recip i) Finset.univ _ fun j _ => ?_
            have hmul := hclassFn_mul_bin Λ (hcH_mem i hi j)
              (hXH_mem (leviIdx hpn_le j) (leviIdx_one_le hpn_le j) i₀)
            have hwt : (Λ.recip (leviIdx hpn_le j) - Λ.recip i) +
                (Λ.recip i₀ - Λ.recip (leviIdx hpn_le j)) = Λ.recip i₀ - Λ.recip i := by ring
            rwa [hwt] at hmul
          · have hlp : l.val ≤ p := by omega
            have he_eq : eH_base i l = cH_base i ⟨l.val - 1, by omega⟩ := by
              funext z; simp [eH_base, hl0, hlp]
            rw [he_eq]
            have hcj := hcH_mem i hi ⟨l.val - 1, by omega⟩
            have hl_eq : leviIdx hpn_le ⟨l.val - 1, by omega⟩ = l := Fin.ext (by simp; omega)
            rwa [hl_eq] at hcj
        · rw [hZH_eq]
          refine ⟨fun w hw => ?_, fun k hk1 hkp w hw => ?_, fun k hk1 hk2 => by omega⟩
          · change ZH_i.apply (cplx B.r1) w = 0
            rw [vfield_apply_eq_of_eqOn_open hU hr1_eqOn ZH_i hw, VField.apply_eq_dzDir]
            dsimp only [ZH_i]
            rw [dzDir_add_dir, hXH_tang i w, zero_add, dzDir_sum_dir]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dzDir_smul_dir, hXH_tang (leviIdx hpn_le j) w, mul_zero]
          · let k₀ : Fin p := ⟨k.val - 1, by omega⟩
            have hk_eq : k = leviIdx hpn_le k₀ := Fin.ext (by simp [k₀]; omega)
            rw [hk_eq]
            have hLk_eqOn := (hLH_prop (leviIdx hpn_le k₀) (leviIdx_one_le hpn_le k₀)
              (leviIdx_lt_v hpn_le hpv_le k₀)).2
            change CVField.ddbar (cplx B.r1) (CVField.ofHol ZH_i)
              (CVField.ofBar (B.L (leviIdx hpn_le k₀))) w = 0
            rw [ddbar_ofHol_ofBar_eq_of_eqOn_open hU hr1_eqOn hLk_eqOn ZH_i hw,
              CVField.ddbar_ofHol_ofBar]
            dsimp only [ZH_i]
            rw [leviAt_add_left, leviAt_sum_left]
            have hterm : ∀ j : Fin p,
                leviAt r1H w (cH_base i j w • XH (leviIdx hpn_le j) w)
                  (LH (leviIdx hpn_le k₀) w) = cH_base i j w * (MH 0) j k₀ := by
              intro j
              rw [leviAt_smul_left, ← hMH_const w]
              simp [MH, CVField.ddbar_ofHol_ofBar]
            simp_rw [hterm]
            have hinv_mul : (MH 0)⁻¹ * MH 0 = 1 := Matrix.nonsing_inv_mul _ hMH0_unit
            have hcsum : (∑ j : Fin p, cH_base i j w * (MH 0) j k₀) =
                -leviAt r1H w (XH i w) (LH (leviIdx hpn_le k₀) w) := by
              dsimp only [cH_base]
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              have hinner : ∀ k' : Fin p,
                  (∑ j : Fin p, (-CVField.ddbar r1H (CVField.ofHol (XH i))
                    (CVField.ofBar (LH (leviIdx hpn_le k'))) w) *
                    ((MH 0)⁻¹ k' j * (MH 0) j k₀)) =
                  (-CVField.ddbar r1H (CVField.ofHol (XH i))
                    (CVField.ofBar (LH (leviIdx hpn_le k'))) w) * ((MH 0)⁻¹ * MH 0) k' k₀ := by
                intro k'
                rw [← Finset.mul_sum, Matrix.mul_apply]
              simp_rw [hinner, hinv_mul, Matrix.one_apply]
              rw [Finset.sum_eq_single k₀]
              · simp [CVField.ddbar_ofHol_ofBar]
              · intro k' _ hk'
                simp [hk']
              · intro hnot
                exact False.elim (hnot (Finset.mem_univ k₀))
            rw [hcsum, add_neg_cancel]
      | succ d ih =>
        intro hd1
        let μ' : ℕ := p + 1 + d
        have hpμ' : p + 1 ≤ μ' := by omega
        have hμ'1v : μ' + 1 ≤ v := by omega
        obtain ⟨eH, heH⟩ := ih (by omega)
        let ZH := frameFieldOfCoeff n μ' eH
        let μIdx : Fin n := ⟨μ', Nat.lt_of_lt_of_le (Nat.lt_succ_self μ') (hμ'1v.trans hv.le)⟩
        have hμIdx_val : μIdx.val = μ' := rfl
        have hμIdx_v : μIdx.val < v := by rw [hμIdx_val]; omega
        have hrμ_prop := hrkH_prop μIdx hpμ' hμIdx_v
        have hZμ_VF : CVField.ofHol (ZH μIdx) ∈ HclassVF Λ.recip (Λ.recip μIdx) :=
          ofHol_mem_HclassVF_iff.mpr
            (frameFieldOfCoeff_mem_HclassVF10 Λ eH (by rw [hμIdx_val]) (heH μIdx (by rw [hμIdx_val])).1)
        have hdenom_mem : (ZH μIdx).apply (rkH μIdx) ∈ HclassFn Λ.recip 0 := by
          have h := hcalcH.1 (Λ.recip μIdx) (Λ.recip μIdx) (rkH μIdx) hrμ_prop.1 _ hZμ_VF
          rwa [CVField.apply_ofHol, sub_self] at h
        have hdenom_one : ∀ z : Cn n, (ZH μIdx).apply (rkH μIdx) z = 1 := by
          intro z
          rw [hclassFn_zero_eq_const hfin hdenom_mem z,
            ← vfield_apply_eq_of_eqOn_open hU hrμ_prop.2 (ZH μIdx) B.hz₀,
            VField.apply_eq_dzDir, ← dAt_eq_dzDir, hNk μIdx hpμ' hμIdx_v]
          have hge := frameFieldOfCoeff_apply_ge eH μIdx (by rw [hμIdx_val]) 0
          simpa [ZH] using hge
        let qH : Fin n → Cn n → ℂ := fun i => (ZH i).apply (rkH μIdx)
        let eH' : Fin n → Fin n → Cn n → ℂ := fun i l z =>
          if l = μIdx then -qH i z
          else if l.val < μ' then eH i l z - qH i z * eH μIdx l z
          else 0
        refine ⟨eH', fun i hi1 => ?_⟩
        have hi1' : μ' + 1 ≤ i.val := by omega
        have hZH'_eq : ∀ z : Cn n,
            frameFieldOfCoeff n (μ' + 1) eH' i z = ZH i z - qH i z • ZH μIdx z := by
          intro z
          apply Cn.ext
          intro m
          by_cases hm_lt : m.val < μ'
          · have hm_ne : m ≠ μIdx := fun h => by
              have := congrArg Fin.val h; rw [hμIdx_val] at this; omega
            rw [frameFieldOfCoeff_apply_lt eH' hi1' (by omega) z]
            simp only [eH', hm_ne, hm_lt, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, ZH]
            rw [frameFieldOfCoeff_apply_lt eH (by omega) hm_lt z,
              frameFieldOfCoeff_apply_lt eH (by rw [hμIdx_val]) hm_lt z]
          · by_cases hm_eq : m = μIdx
            · subst hm_eq
              rw [frameFieldOfCoeff_apply_lt eH' hi1' (by rw [hμIdx_val]; omega) z]
              have hμ_ne_i : μIdx ≠ i := fun h => by
                have := congrArg Fin.val h; rw [hμIdx_val] at this; omega
              simp only [eH', ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ZH]
              rw [frameFieldOfCoeff_apply_ge eH i (by rw [hμIdx_val]) z,
                frameFieldOfCoeff_apply_ge eH μIdx (by rw [hμIdx_val]) z]
              simp [hμ_ne_i]
            · have hm_ge1 : μ' + 1 ≤ m.val := by
                have : m.val ≠ μ' := fun h => hm_eq (Fin.ext h)
                omega
              rw [frameFieldOfCoeff_apply_ge eH' i hm_ge1 z]
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ZH]
              rw [frameFieldOfCoeff_apply_ge eH i (by omega) z,
                frameFieldOfCoeff_apply_ge eH μIdx (by omega) z]
              simp [hm_eq]
        have hqH_mem : qH i ∈ HclassFn Λ.recip (Λ.recip μIdx - Λ.recip i) := by
          have hZi : CVField.ofHol (ZH i) ∈ HclassVF Λ.recip (Λ.recip i) :=
            ofHol_mem_HclassVF_iff.mpr
              (frameFieldOfCoeff_mem_HclassVF10 Λ eH (by omega) (heH i (by omega)).1)
          have h := hcalcH.1 (Λ.recip μIdx) (Λ.recip i) (rkH μIdx) hrμ_prop.1 _ hZi
          rwa [CVField.apply_ofHol] at h
        refine ⟨fun l hl1 => ?_, ?_⟩
        · by_cases hl_eq : l = μIdx
          · subst hl_eq
            have he'_eq : eH' i μIdx = -qH i := by funext z; simp [eH']
            rw [he'_eq]
            exact hclassFn_neg Λ hqH_mem
          · have hl_lt : l.val < μ' := by
              have : l.val ≠ μ' := fun h => hl_eq (Fin.ext h)
              omega
            have he'_eq : eH' i l = eH i l - qH i * eH μIdx l := by
              funext z; simp [eH', hl_eq, hl_lt]
            rw [he'_eq]
            have hmul := hclassFn_mul_bin Λ hqH_mem ((heH μIdx (by rw [hμIdx_val])).1 l hl_lt)
            have hwt : (Λ.recip μIdx - Λ.recip i) + (Λ.recip l - Λ.recip μIdx) =
                Λ.recip l - Λ.recip i := by ring
            rw [hwt] at hmul
            exact hclassFn_sub Λ ((heH i (by omega)).1 l hl_lt) hmul
        · have hTμ : B.toBoundaryData.SatisfiesTOn p μ' B.hn U
              (frameFieldOfCoeff n (μ' + 1) eH' i) := by
            rw [satisfiesTOn_iff_pointwiseT]
            intro w hw
            rw [hZH'_eq w]
            exact Submodule.sub_mem _
              (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (heH i (by omega)).2 hw)
              (Submodule.smul_mem _ _
                (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn
                  (heH μIdx (by rw [hμIdx_val])).2 hw))
          refine ⟨hTμ.1, hTμ.2.1, fun k hk1 hkμ1 w hw => ?_⟩
          by_cases hkμ : k.val < μ'
          · exact hTμ.2.2 k hk1 hkμ w hw
          · have hk_eq : k = μIdx := Fin.ext (by rw [hμIdx_val]; omega)
            subst hk_eq
            change (frameFieldOfCoeff n (μ' + 1) eH' i).apply (cplx (B.r μIdx)) w = 0
            rw [vfield_apply_eq_of_eqOn_open hU hrμ_prop.2 _ hw, VField.apply_eq_dzDir, hZH'_eq w]
            have hsub_add : ZH i w - qH i w • ZH μIdx w = ZH i w + (-qH i w) • ZH μIdx w := by
              rw [sub_eq_add_neg, neg_smul]
            rw [hsub_add, dzDir_add_dir, dzDir_smul_dir, ← VField.apply_eq_dzDir,
              ← VField.apply_eq_dzDir, hdenom_one w, mul_one]
            exact add_neg_cancel (qH i w)
    have hμ_eq : p + 1 + (μ - (p + 1)) = μ := by omega
    obtain ⟨eH, heH⟩ := hindH (μ - (p + 1)) (by omega)
    rw [hμ_eq] at heH
    refine ⟨eH, fun i hi => ⟨(heH i hi).1,
      frameFieldOfCoeff_mem_HclassVF10 Λ eH hi (heH i hi).1, (heH i hi).2⟩, ?_⟩
    exact step4 μ hpμ hμv U eH hU B.hz₀ Set.Subset.rfl fun i hi =>
      ⟨contDiffOn_of_mem_HclassVF10
        (frameFieldOfCoeff_mem_HclassVF10 Λ eH hi (heH i hi).1) U, (heH i hi).2⟩
  intro μ hpμ hμv
  exact ⟨step10 μ hpμ hμv, (step3 μ hpμ hμv).1, fun hfin hhom => step11 μ hpμ hμv hfin hhom⟩

end Catlin.C84
