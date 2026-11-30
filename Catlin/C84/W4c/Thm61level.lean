import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.GammaExtend
import Catlin.C84.W4b.AdmProps
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.HomIndep
import Catlin.C84.W4b.NormalizedFacts
import Catlin.C84.W4b.NormalizedLinear
import Catlin.C84.W4b.Slice
import Catlin.C84.W4b.SliceConstants
import Catlin.C84.W4b.TopLinear
import Catlin.C84.W4c.Eq81eq82
import Catlin.C84.W4c.Eq83
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.BracketEqLevi
import Catlin.C84.W1b.Prop36
import Catlin.Cited.PolyCoeff
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem dependsOnZFrom_pderivZ_zero_of_lt {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) {j : Fin n} (hj : j.val < m) :
    Poly.pderivZ j q = 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZ, Poly.zcoeff_zero]
  by_cases hc : Poly.zcoeff q (α + Pi.single j 1) β = 0
  · simp [hc]
  · exfalso
    have h0 := (hq (α + Pi.single j 1) β hc j (by simp [hj])).1
    simp at h0

private theorem dependsOnZFrom_pderivZbar_zero_of_lt {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) {j : Fin n} (hj : j.val < m) :
    Poly.pderivZbar j q = 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZbar, Poly.zcoeff_zero]
  by_cases hc : Poly.zcoeff q α (β + Pi.single j 1) = 0
  · simp [hc]
  · exfalso
    have h0 := (hq α (β + Pi.single j 1) hc j (by simp [hj])).2
    simp at h0

private theorem dependsOnZFrom_conjPoly {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) : W2.DependsOnZFrom m (Poly.conjPoly q) := by
  intro α β hc i hi
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff q β α ≠ 0 := fun h => hc (by simp [h])
  have h := hq β α hc' i hi
  exact ⟨h.2, h.1⟩

private theorem dependsOnZFrom_pderivZbar {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) (k : Fin n) :
    W2.DependsOnZFrom m (Poly.pderivZbar k q) := by
  intro α β hc i hi
  rw [Poly.zcoeff_pderivZbar] at hc
  have hc' : Poly.zcoeff q α (β + Pi.single k 1) ≠ 0 := left_ne_zero_of_mul hc
  have h := hq α (β + Pi.single k 1) hc' i hi
  refine ⟨h.1, ?_⟩
  have h0 : β i + (Pi.single k (1 : ℕ) : Fin n → ℕ) i = 0 := h.2
  omega

private theorem projCoords_from_eq_tailProj {n m : ℕ} (z : Cn n) :
    W2.projCoords {i : Fin n | m ≤ i.val} z = tailProj m z := by
  apply Cn.ext
  intro i
  by_cases hi : m ≤ i.val
  · simp [tailProj_apply_of_ge, hi]
  · have hi_lt : i.val < m := Nat.lt_of_not_le hi
    simp [tailProj_apply_of_lt, hi_lt, hi]

private theorem leviForm_e_e {n : ℕ} (ρ : Cn n → ℝ) (z : Cn n) (m j : Fin n) :
    LeviForm ρ z (Cn.e m) (Cn.e j) = dz m (dzbar j (cplx ρ)) z := by
  rw [LeviForm_def, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [hbj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ham
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ham]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

private theorem ddbar_ofHol_ofBar_symm {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) (X Y : VField n) :
    CVField.ddbar (cplx r) (CVField.ofHol X) (CVField.ofBar Y) z =
      conj (CVField.ddbar (cplx r) (CVField.ofHol Y) (CVField.ofBar X) z) := by
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar, leviAt_def, leviAt_def]
  simp only [map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx r)) z) = dz b (dzbar a (cplx r)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx r) w)) = dz b (cplx r) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hr b a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hcoeff b a]
  ring

private theorem poly_zeval_sum {ι α : Type} (s : Finset α) (f : α → Poly ι) (z : ι → ℂ) :
    Poly.zeval (∑ a ∈ s, f a) z = ∑ a ∈ s, Poly.zeval (f a) z := by
  simp [Poly.zeval, map_sum]

private theorem word_countIdx_cons {n : ℕ} (xb : Fin n × Bool) (tl : Word n) (k : Fin n) :
    (Word.countIdx (xb :: tl) k : ℝ) = (if k = xb.1 then 1 else 0) + (Word.countIdx tl k : ℝ) := by
  simp only [Word.countIdx, _root_.List.filter_cons]
  by_cases h : xb.1 = k
  · subst h
    simp only [decide_true, ↓reduceIte, _root_.List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
  · have h' : k ≠ xb.1 := Ne.symm h
    simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

private theorem cn_sum_apply {n : ℕ} {α : Type*} (s : Finset α) (f : α → Cn n) (k : Fin n) :
    (∑ a ∈ s, f a).ofLp k = ∑ a ∈ s, (f a).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem isWeightedHomogeneous_rename_equiv {σ₁ σ₂ : Type*}
    (e : σ₁ ≃ σ₂) (w₁ : σ₁ → ℝ) (w₂ : σ₂ → ℝ) (hw : ∀ s, w₂ (e s) = w₁ s)
    {t : ℝ} {P : MvPolynomial σ₁ ℂ} (hP : MvPolynomial.IsWeightedHomogeneous w₁ P t) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.rename e P) t := by
  classical
  intro d hd
  have hsum : MvPolynomial.rename e P =
      ∑ a ∈ P.support, MvPolynomial.monomial (a.mapDomain e) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.rename_monomial]
  rw [hsum, MvPolynomial.coeff_sum] at hd
  have hex : ∃ a ∈ P.support, (MvPolynomial.monomial (a.mapDomain e) (P.coeff a)).coeff d ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hd (Finset.sum_eq_zero hnot)
  obtain ⟨a, ha_mem, ha_ne⟩ := hex
  rw [MvPolynomial.coeff_monomial] at ha_ne
  split_ifs at ha_ne with hda
  · subst hda
    have ha_coeff : P.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha_mem
    have hwa : Finsupp.weight w₁ a = t := hP ha_coeff
    have hwt : Finsupp.weight w₂ (a.mapDomain e) = Finsupp.weight w₁ a := by
      simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index_inj e.injective]
      refine Finsupp.sum_congr fun s _ => ?_
      simp [hw s]
    rw [hwt, hwa]
  · exact absurd rfl ha_ne

private def embedIdx {η n : ℕ} (hηn : η ≤ n) (i : Fin η) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt hηn⟩

private noncomputable def splitEquiv {η n : ℕ} (hηn : η ≤ n) : Fin η ⊕ Fin (n - η) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hηn))

private theorem splitEquiv_inl {η n : ℕ} (hηn : η ≤ n) (i : Fin η) :
    splitEquiv hηn (Sum.inl i) = embedIdx hηn i := by
  ext
  simp [splitEquiv, embedIdx]

private theorem splitEquiv_symm_lt {η n : ℕ} (hηn : η ≤ n) {k : Fin n} (hk : k.val < η) :
    (splitEquiv hηn).symm k = Sum.inl ⟨k.val, hk⟩ :=
  (splitEquiv hηn).symm_apply_eq.mpr ((splitEquiv_inl hηn ⟨k.val, hk⟩).trans (Fin.ext rfl)).symm

private theorem splitEquiv_inr_val {η n : ℕ} (hηn : η ≤ n) (b : Fin (n - η)) :
    (splitEquiv hηn (Sum.inr b)).val = η + b.val := by
  simp [splitEquiv]

private noncomputable def sliceEmb {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (θ : Cn (n - η)) (u : Cn η) : Cn n :=
  Cn.mk fun k => Sum.elim u.ofLp θ.ofLp (e.symm k)

private noncomputable def sliceVF {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (L : VField n) (θ : Cn (n - η)) : VField η :=
  fun u => Cn.mk fun i => (L (sliceEmb e θ u)).ofLp (e (Sum.inl i))

private noncomputable def sliceCVF {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (Z : CVField n) (θ : Cn (n - η)) : CVField η :=
  ⟨sliceVF e Z.hol θ, sliceVF e Z.bar θ⟩

private def liftWord {η n : ℕ} (hηn : η ≤ n) : Word η → Word n :=
  _root_.List.map fun xb => (embedIdx hηn xb.1, xb.2)

private def projWord {n η : ℕ} (hη0 : 0 < η) : Word n → Word η :=
  _root_.List.map fun xb => (if hk : xb.1.val < η then ⟨xb.1.val, hk⟩ else ⟨0, hη0⟩, xb.2)

private theorem projWord_tail {n η : ℕ} (hη0 : 0 < η) (w : Word n) :
    (projWord hη0 w).tail = projWord hη0 w.tail := by
  cases w <;> rfl

private noncomputable def sliceDθ {n η : ℕ} (hηn : η ≤ n) (hη0 : 0 < η)
    (B' : BoundaryData n) (θ : Cn (n - η)) : BoundaryData η :=
  { r := fun k u => B'.r (embedIdx hηn k) (sliceEmb (splitEquiv hηn) θ u)
    L := fun j => sliceVF (splitEquiv hηn) (B'.L (embedIdx hηn j)) θ
    c := fun k => B'.c (embedIdx hηn k)
    w := fun j => projWord hη0 (B'.w (embedIdx hηn j))
    useIm := fun j => B'.useIm (embedIdx hηn j) }

private theorem sliceEmb_joint_cd {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n) :
    ContDiff ℝ ∞ (fun x : Cn η × Cn (n - η) => sliceEmb e x.2 x.1) := by
  let L : (Cn η × Cn (n - η)) →ₗ[ℝ] Cn n :=
    { toFun := fun x => sliceEmb e x.2 x.1
      map_add' := fun x y => by
        apply Cn.ext; intro k; dsimp [sliceEmb]
        cases e.symm k <;> simp
      map_smul' := fun r x => by
        apply Cn.ext; intro k; dsimp [sliceEmb]
        cases e.symm k <;> simp }
  exact L.toContinuousLinearMap.contDiff

private theorem sliceEmb_cd {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n) (θ : Cn (n - η)) :
    ContDiff ℝ ∞ (sliceEmb e θ) :=
  (sliceEmb_joint_cd e).comp (contDiff_id.prodMk contDiff_const)

private theorem sliceEmb_leviPscNear {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    {r1 : Cn n → ℝ} (hpsh : IsPshOn Set.univ r1) (θ : Cn (n - η)) :
    LeviPscNear Set.univ (fun u => r1 (sliceEmb e θ u)) 0 := by
  have h0 := Catlin.Cited.w4PshRestriction_partitionSlice_leviPscNear e hpsh θ 0
  convert h0 using 3
  apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]

private theorem sliceEmb_pshParam {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    {r1 : Cn n → ℝ} (hpsh : IsPshOn Set.univ r1) :
    IsPshParam (fun x : Cn η × Cn (n - η) => r1 (sliceEmb e x.2 x.1)) := by
  have h0 := Catlin.Cited.w4PshRestriction_partitionSlice_param e hpsh
  convert h0 using 3
  apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]

private theorem sliceEmb_apply_hol {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (θ : Cn (n - η)) (L : VField n) (f : Cn n → ℝ) (u : Cn η)
    (hL : ContDiffOn ℝ ∞ L Set.univ)
    (htang : IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ L)
    (hf : ContDiffOn ℝ ∞ (cplx f) Set.univ) :
    (sliceVF e L θ).apply (cplx (f ∘ sliceEmb e θ)) u = L.apply (cplx f) (sliceEmb e θ u) := by
  have hs := (slice e isOpen_univ θ).1 (CVField.ofHol L) ⟨hL, contDiffOn_const⟩
    ⟨htang, fun _ _ _ _ => rfl⟩
  have happ := hs.2 (cplx f) hf u (Set.mem_univ u)
  have happ' : (CVField.ofHol L).apply (cplx f) (sliceEmb e θ u) =
      (CVField.ofHol (sliceVF e L θ)).apply (cplx (f ∘ sliceEmb e θ)) u := by
    convert happ using 1
    · congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
    · congr 1
      · apply CVField.ext <;> funext u' <;> apply Cn.ext <;> intro i
        · refine congrArg (fun v => (L v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
          cases h : e.symm k <;> simp [sliceEmb, h]
        · rfl
      · funext u'; simp [cplx]; congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
  change L.apply (cplx f) (sliceEmb e θ u) + (0 : VField n).applyBar (cplx f) (sliceEmb e θ u) =
    (sliceVF e L θ).apply (cplx (f ∘ sliceEmb e θ)) u +
      (0 : VField η).applyBar (cplx (f ∘ sliceEmb e θ)) u at happ'
  have h0n : (0 : VField n).applyBar (cplx f) (sliceEmb e θ u) = 0 := by simp [VField.applyBar_def]
  have h0η : (0 : VField η).applyBar (cplx (f ∘ sliceEmb e θ)) u = 0 := by simp [VField.applyBar_def]
  rw [h0n, h0η, add_zero, add_zero] at happ'
  exact happ'.symm

private theorem sliceEmb_ddbar_holBar {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (θ : Cn (n - η)) (L₁ L₂ : VField n) (f : Cn n → ℝ) (u : Cn η)
    (hL₁ : ContDiffOn ℝ ∞ L₁ Set.univ) (hL₂ : ContDiffOn ℝ ∞ L₂ Set.univ)
    (ht₁ : IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ L₁)
    (ht₂ : IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ L₂)
    (hf : ContDiffOn ℝ ∞ (cplx f) Set.univ) :
    CVField.ddbar (cplx (f ∘ sliceEmb e θ))
        (CVField.ofHol (sliceVF e L₁ θ)) (CVField.ofBar (sliceVF e L₂ θ)) u =
      CVField.ddbar (cplx f) (CVField.ofHol L₁) (CVField.ofBar L₂) (sliceEmb e θ u) := by
  have hsl := (slice e isOpen_univ θ).2.2.1 (CVField.ofHol L₁) (CVField.ofBar L₂) (cplx f)
    ⟨hL₁, contDiffOn_const⟩ ⟨contDiffOn_const, hL₂⟩
    ⟨ht₁, fun _ _ _ _ => rfl⟩ ⟨fun _ _ _ _ => rfl, ht₂⟩ hf u (Set.mem_univ u)
  have hsl' : CVField.ddbar (cplx f) (CVField.ofHol L₁) (CVField.ofBar L₂) (sliceEmb e θ u) =
      CVField.ddbar (cplx (f ∘ sliceEmb e θ))
        (CVField.ofHol (sliceVF e L₁ θ)) (CVField.ofBar (sliceVF e L₂ θ)) u := by
    convert hsl.2 using 1
    · congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
    · congr 1
      · funext u'; simp [cplx]; congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
      · apply CVField.ext <;> funext u' <;> apply Cn.ext <;> intro i
        · refine congrArg (fun v => (L₁ v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
          cases h : e.symm k <;> simp [sliceEmb, h]
        · rfl
      · apply CVField.ext <;> funext u' <;> apply Cn.ext <;> intro i
        · rfl
        · refine congrArg (fun v => (L₂ v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
          cases h : e.symm k <;> simp [sliceEmb, h]
  exact hsl'.symm

private theorem sliceEmb_evalListD {n η : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (θ : Cn (n - η)) (L : Fin n → VField n) (r1 : Cn n → ℝ) (w' : Word n) (u : Cn η)
    (hw'_sm : ∀ x ∈ w', ContDiffOn ℝ ∞ (L x.1) Set.univ)
    (hw'_tang : ∀ x ∈ w', IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ (L x.1))
    (hr1 : ContDiffOn ℝ ∞ (cplx r1) Set.univ) :
    evalListD (cplx (r1 ∘ sliceEmb e θ)) ((Word.realize L w').map (fun Z => sliceCVF e Z θ)) u =
      evalListD (cplx r1) (Word.realize L w') (sliceEmb e θ u) := by
  have hpure : ∀ Z ∈ Word.realize L w', Z.SmoothOn Set.univ ∧ Z.IsPure ∧
      (IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ Z.hol ∧
        IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ Z.bar) := by
    intro Z hZ
    have hZ_pure := Word.isPure_of_mem_realize L hZ
    rcases _root_.List.mem_map.mp hZ with ⟨⟨k, b⟩, hkb, rfl⟩
    refine ⟨?_, hZ_pure, ?_⟩
    · cases b <;> [exact ⟨hw'_sm _ hkb, contDiffOn_const⟩; exact ⟨contDiffOn_const, hw'_sm _ hkb⟩]
    · cases b <;> [exact ⟨hw'_tang _ hkb, fun _ _ _ _ => rfl⟩; exact ⟨fun _ _ _ _ => rfl, hw'_tang _ hkb⟩]
  have hsl := (slice e isOpen_univ θ).2.2.2.1 (Word.realize L w') (cplx r1) hpure hr1 u (Set.mem_univ _)
  have hsl' : evalListD (cplx r1) (Word.realize L w') (sliceEmb e θ u) =
      evalListD (cplx (r1 ∘ sliceEmb e θ)) ((Word.realize L w').map (fun Z => sliceCVF e Z θ)) u := by
    convert hsl.1 using 1
    · congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
    · congr 1
      · funext u'; simp [cplx]; congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h]
      · refine _root_.List.map_congr_left fun Z _ => ?_
        apply CVField.ext <;> funext u' <;> apply Cn.ext <;> intro i
        · refine congrArg (fun v => (Z.hol v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
          cases h : e.symm k <;> simp [sliceEmb, h]
        · refine congrArg (fun v => (Z.bar v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
          cases h : e.symm k <;> simp [sliceEmb, h]
  exact hsl'.symm

private theorem sliceEmb_li {n η m : ℕ} (e : Fin η ⊕ Fin (n - η) ≃ Fin n)
    (θ : Cn (n - η)) (Ls : Fin m → VField n)
    (htang : ∀ r : Fin m, IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ (Ls r))
    (hli : LinearIndependent ℂ (fun r => Ls r (sliceEmb e θ 0))) :
    LinearIndependent ℂ (fun r => sliceVF e (Ls r) θ 0) := by
  have hsl := (slice e isOpen_univ θ).2.2.2.2.1 m Ls 0 (Set.mem_univ _) htang (by
    convert hli using 2
    congr 1; apply Cn.ext; intro k; cases h : e.symm k <;> simp [sliceEmb, h])
  convert hsl using 2
  apply Cn.ext; intro i
  refine congrArg (fun v => (Ls _ v).ofLp (e (Sum.inl i))) (Cn.ext fun k => ?_)
  cases h : e.symm k <;> simp [sliceEmb, h]

private theorem normalForm_r1_poly {n p v : ℕ} {D : BoundaryData n}
    (W : NormalFormWitness p v D) (hf0 : W.f ⟨0, W.hn⟩ = 0) :
    ∃ P₁ : Poly (Fin n),
      Poly.toFn P₁ = cplx (D.r ⟨0, W.hn⟩) ∧
      ∀ j : Fin n, IsSpecialIdx p j → Poly.pderivZ j P₁ = Poly.zbar j + W.f j := by
  let specIdx : Fin p → Fin n := fun a =>
    ⟨a.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ a.isLt) (le_trans W.hpv W.hvn)⟩
  have hspec_inj : Function.Injective specIdx := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [specIdx] at this; omega)
  let i₀ : Fin n := ⟨0, W.hn⟩
  let P₁ : Poly (Fin n) :=
    (Poly.z i₀ + Poly.zbar i₀) +
    (∑ a : Fin p, Poly.z (specIdx a) * Poly.zbar (specIdx a)) +
    W.f i₀ +
    (∑ a : Fin p, (Poly.z (specIdx a) * W.f (specIdx a) +
      Poly.zbar (specIdx a) * Poly.conjPoly (W.f (specIdx a))))
  refine ⟨P₁, ?_, ?_⟩
  · funext z
    have hre : ∀ w : ℂ, w + conj w = ((2 * w.re : ℝ) : ℂ) := fun w => by
      apply Complex.ext <;> simp [two_mul]
    have hnsq : ∀ w : ℂ, w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have heq := W.eq_r1 z
    rw [heq]
    simp only [P₁, Poly.toFn, Poly.zeval_add, poly_zeval_sum, Poly.zeval_mul,
      Poly.zeval_z, Poly.zeval_zbar, Poly.zeval_conjPoly, ← map_mul, hre, hnsq,
      Complex.ofReal_add, Complex.ofReal_sum]
    rfl
  · intro j hj
    have hj_lt : j.val < p + 1 := by have := hj.2; omega
    have hpderiv_z : ∀ k : Fin n,
        MvPolynomial.pderiv (Sum.inl j) (Poly.z k : Poly (Fin n)) =
          if k = j then 1 else 0 := fun k => by
      change MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inl k)) = _
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hpderiv_zbar : ∀ k : Fin n,
        MvPolynomial.pderiv (Sum.inl j) (Poly.zbar k : Poly (Fin n)) = 0 := fun k => by
      change MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inr k)) = 0
      simp
    change MvPolynomial.pderiv (Sum.inl j) P₁ = Poly.zbar j + W.f j
    dsimp only [P₁]
    rw [map_add, map_add, map_add, map_sum, map_sum]
    have h1 : MvPolynomial.pderiv (Sum.inl j) (Poly.z i₀ + Poly.zbar i₀) = 0 := by
      have hi0j : i₀ ≠ j := fun h0 => by
        have hval := congrArg Fin.val h0
        have hj1 := hj.1
        have hi0val : i₀.val = 0 := rfl
        omega
      rw [map_add, hpderiv_z, hpderiv_zbar]
      simp [hi0j]
    let a₀ : Fin p := ⟨j.val - 1, by have := hj.1; have := hj.2; omega⟩
    have ha₀ : specIdx a₀ = j := Fin.ext (by dsimp [specIdx, a₀]; have := hj.1; omega)
    have h2 : (∑ a : Fin p, MvPolynomial.pderiv (Sum.inl j)
        (Poly.z (specIdx a) * Poly.zbar (specIdx a))) = Poly.zbar j := by
      rw [Finset.sum_eq_single a₀]
      · rw [MvPolynomial.pderiv_mul, hpderiv_z, hpderiv_zbar, ha₀]
        simp
      · intro a _ haa0
        have hne : specIdx a ≠ j := fun h => haa0 (hspec_inj (h.trans ha₀.symm))
        rw [MvPolynomial.pderiv_mul, hpderiv_z, hpderiv_zbar]
        simp [hne]
      · intro hm0; exact absurd (Finset.mem_univ a₀) hm0
    have h3 : MvPolynomial.pderiv (Sum.inl j) (W.f i₀) = 0 := by
      rw [hf0, map_zero]
    have h4 : (∑ a : Fin p, MvPolynomial.pderiv (Sum.inl j)
        (Poly.z (specIdx a) * W.f (specIdx a) +
          Poly.zbar (specIdx a) * Poly.conjPoly (W.f (specIdx a)))) = W.f j := by
      rw [Finset.sum_eq_single a₀]
      · have hdep_a0 := W.dep_base (specIdx a₀) (by dsimp [specIdx]; omega)
        have hf1 : MvPolynomial.pderiv (Sum.inl j) (W.f (specIdx a₀)) = 0 :=
          dependsOnZFrom_pderivZ_zero_of_lt hdep_a0 hj_lt
        have hf2 : MvPolynomial.pderiv (Sum.inl j) (Poly.conjPoly (W.f (specIdx a₀))) = 0 :=
          dependsOnZFrom_pderivZ_zero_of_lt (dependsOnZFrom_conjPoly hdep_a0) hj_lt
        rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpderiv_z, hpderiv_zbar,
          hf1, hf2, ha₀]
        simp
      · intro a _ haa0
        have hne : specIdx a ≠ j := fun h => haa0 (hspec_inj (h.trans ha₀.symm))
        have hdep_a := W.dep_base (specIdx a) (by dsimp [specIdx]; omega)
        have hf1 : MvPolynomial.pderiv (Sum.inl j) (W.f (specIdx a)) = 0 :=
          dependsOnZFrom_pderivZ_zero_of_lt hdep_a hj_lt
        have hf2 : MvPolynomial.pderiv (Sum.inl j) (Poly.conjPoly (W.f (specIdx a))) = 0 :=
          dependsOnZFrom_pderivZ_zero_of_lt (dependsOnZFrom_conjPoly hdep_a) hj_lt
        rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpderiv_z, hpderiv_zbar,
          hf1, hf2]
        simp [hne]
      · intro hm0; exact absurd (Finset.mem_univ a₀) hm0
    rw [h1, h2, h3, h4, zero_add, add_zero]

private theorem head_fst_eq_of_ordered_admissible {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {w : Word n} (hord : w.IsOrdered) (hadm : w.IsAdmissible p k c) :
    w.head?.map Prod.fst = some k := by
  cases hw : w with
  | nil =>
    have hcnt := hadm.2.1
    simp [hw, Word.countIdx] at hcnt
  | cons a tail =>
    rw [hw] at hord hadm
    have ha_le : a.1.val ≤ k.val := (hadm.1.2 a (by simp)).2
    have hmem : ∃ x ∈ a :: tail, x.1 = k := by
      by_contra hnot
      have h0 : Word.countIdx (a :: tail) k = 0 := by
        rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        exact fun hxk => hnot ⟨x, hx, hxk⟩
      have := hadm.2.1
      omega
    obtain ⟨x, hx, hxk⟩ := hmem
    have hk_le : k.val ≤ a.1.val := by
      rcases _root_.List.mem_cons.mp hx with rfl | hxtail
      · rw [hxk]
      · have hpair : ∀ j ∈ tail.map Prod.fst, a.1 ≥ j :=
          (_root_.List.pairwise_cons.mp hord).1
        have hge : a.1 ≥ x.1 := hpair x.1 (_root_.List.mem_map.mpr ⟨x, hxtail, rfl⟩)
        rw [← hxk]
        exact hge
    simp [Fin.ext (by omega : a.1.val = k.val)]

private theorem isTailFree_of_cplx {n v : ℕ} {r : Cn n → ℝ}
    (h : IsTailFree v (cplx r)) : IsTailFree v r :=
  isTailFree_cplx_iff.mp h

private theorem thm61level_partA {p n : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p (p + 1)}
    (h62 : Level62 p (p + 1)) (h : Thm61Hyp p (p + 1) Λ B) :
    ∀ k : Fin n, IsActiveSystemIdx p (p + 1) k → IsTailFree (p + 1) (B.r k) := by
  obtain ⟨W⟩ := h.isNormalized
  have h81 := eq81eq82 h h62
  have stepA1 : ∀ z ∈ tailSubspace n (p + 1), B.r1 z = 0 :=
    fun z hz => h81.1 z hz ⟨0, B.hn⟩ (zero_isActiveSystemIdx B.hn p (p + 1))
  have stepA2 : W.f ⟨0, B.hn⟩ = 0 := by
    have htoFn_zero : ∀ z : Cn n, Poly.toFn (W.f ⟨0, B.hn⟩) z = 0 := by
      intro z
      have hdep := (W.dep_base ⟨0, B.hn⟩ (Nat.zero_le p)).toFn_projCoords z
      rw [projCoords_from_eq_tailProj] at hdep
      have htz : tailProj (p + 1) z ∈ tailSubspace n (p + 1) :=
        tailProj_mem_tailSubspace (p + 1) z
      have hr0 : cplx B.r1 (tailProj (p + 1) z) = 0 := by
        simp [cplx, stepA1 _ htz]
      have heq := W.eq_r1 (tailProj (p + 1) z)
      change cplx B.r1 (tailProj (p + 1) z) = _ at heq
      have h0_coord : (tailProj (p + 1) z) ⟨0, W.hn⟩ = 0 :=
        tailProj_apply_of_lt (p + 1) z ⟨0, W.hn⟩ (Nat.zero_lt_succ p)
      have hspec_coord : ∀ j : Fin p,
          (tailProj (p + 1) z) ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ = 0 :=
        fun j => tailProj_apply_of_lt (p + 1) z _ (by dsimp; omega)
      simp only [hr0, h0_coord, Complex.zero_re, mul_zero, hspec_coord, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        add_zero, zero_mul, Complex.ofReal_zero, zero_add] at heq
      rw [← hdep, ← heq]
    exact Poly.toFn_injective (funext htoFn_zero)
  have stepA3 : ∀ z ∈ tailSubspace n (p + 1), ∀ j : Fin n, IsSpecialIdx p j →
      ∀ m : Fin n, p + 1 ≤ m.val → dz j (dzbar m (cplx B.r1)) z = 0 := by
    intro z hz j _ m hm
    have hlev : LeviForm B.r1 z (Cn.e m) (Cn.e j) = 0 := h81.2.1 z hz m hm (Cn.e j)
    rw [leviForm_e_e] at hlev
    have hsm : ContDiffAt ℝ 2 (cplx B.r1) z :=
      (((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
        B.r1_def.smooth).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).of_le (by norm_num)
    have hconj := congrArg (starRingEnd ℂ) hlev
    rw [map_zero, conj_dz] at hconj
    have hfun : (fun w => conj (dzbar j (cplx B.r1) w)) = dz j (cplx B.r1) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hsm j m] at hconj
    exact hconj
  obtain ⟨P₁, hP₁_fn, hpderiv_P₁⟩ := normalForm_r1_poly W stepA2
  have stepA4 : ∀ j : Fin n, IsSpecialIdx p j →
      ∀ m : Fin n, p + 1 ≤ m.val → Poly.pderivZbar m (W.f j) = 0 := by
    intro j hj m hm
    have hdz_eq : dz j (cplx B.r1) = Poly.toFn (Poly.zbar j + W.f j) := by
      have hr1_eq : B.r1 = B.r ⟨0, W.hn⟩ := rfl
      rw [hr1_eq, ← hP₁_fn, Poly.dz_toFn,
        show MvPolynomial.pderiv (Sum.inl j) P₁ = Poly.zbar j + W.f j from hpderiv_P₁ j hj]
    have hdzbar_eq : dzbar m (dz j (cplx B.r1)) = Poly.toFn (Poly.pderivZbar m (W.f j)) := by
      rw [hdz_eq, Poly.dzbar_toFn]
      have hm_ne_j : j ≠ m := fun h => by
        have := hj.2
        subst h
        omega
      have hzbar_zero : MvPolynomial.pderiv (Sum.inr m) (Poly.zbar j : Poly (Fin n)) = 0 := by
        change MvPolynomial.pderiv (Sum.inr m) (MvPolynomial.X (Sum.inr j)) = 0
        simp [hm_ne_j]
      change Poly.toFn (MvPolynomial.pderiv (Sum.inr m) (Poly.zbar j + W.f j)) = _
      rw [map_add, hzbar_zero, zero_add]
    have hvan_A : ∀ z ∈ tailSubspace n (p + 1),
        Poly.toFn (Poly.pderivZbar m (W.f j)) z = 0 := by
      intro z hz
      rw [← hdzbar_eq]
      have hsm : ContDiffAt ℝ 2 (cplx B.r1) z :=
        (((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
          B.r1_def.smooth).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).of_le (by norm_num)
      rw [← dz_dzbar_comm hsm j m]
      exact stepA3 z hz j hj m hm
    have hdep_deriv : W2.DependsOnZFrom (p + 1) (Poly.pderivZbar m (W.f j)) :=
      dependsOnZFrom_pderivZbar (W.dep_base j hj.2) m
    have hvan_all : ∀ z : Cn n, Poly.toFn (Poly.pderivZbar m (W.f j)) z = 0 := by
      intro z
      rw [← hdep_deriv.toFn_projCoords z, projCoords_from_eq_tailProj]
      exact hvan_A (tailProj (p + 1) z) (tailProj_mem_tailSubspace (p + 1) z)
    exact Poly.toFn_injective (funext hvan_all)
  have stepA5 : ∀ j : Fin n, IsSpecialIdx p j → W.f j = 0 := by
    intro j hj
    have hpderiv_all : ∀ m : Fin n, Poly.pderivZbar m (W.f j) = 0 := by
      intro m
      by_cases hm : p + 1 ≤ m.val
      · exact stepA4 j hj m hm
      · exact dependsOnZFrom_pderivZbar_zero_of_lt (W.dep_base j hj.2) (Nat.lt_of_not_le hm)
    have hno_bar : ∀ α β : Fin n → ℕ, Poly.zcoeff (W.f j) α β ≠ 0 → β = 0 := by
      intro α β hc
      by_contra hβ
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hβ
      have hm1 : 1 ≤ β m := Nat.pos_of_ne_zero hm
      let β' : Fin n → ℕ := Function.update β m (β m - 1)
      have hβ_eq : β = β' + Pi.single m 1 := by
        ext i
        by_cases him : i = m
        · subst him; simp [β']; omega
        · simp [β', him]
      have hc' := congrArg (fun q => Poly.zcoeff q α β') (hpderiv_all m)
      rw [Poly.zcoeff_pderivZbar, Poly.zcoeff_zero, ← hβ_eq] at hc'
      have hfac : ((β' m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (β' m))
      exact hc ((mul_eq_zero.mp hc').resolve_right hfac)
    have hconst_only : ∀ α β : Fin n → ℕ, Poly.zcoeff (W.f j) α β ≠ 0 → α = 0 ∧ β = 0 := by
      intro α β hc
      have hβ0 := hno_bar α β hc
      subst hβ0
      have hnp := (W2.withoutPureTerms_iff _).mp (W.noPure j (by have := hj.2; omega)) α 0 hc
      exact ⟨hnp.1 rfl, rfl⟩
    have hconst_zero : Poly.zcoeff (W.f j) 0 0 = 0 := by
      have h_hom := (isHomogRelativeTo_univ_iff Λ B).mp h.isHomog.2
      have hr1_H : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
        have h1 := h.isStandard.hasBaseWeights.1 B.hn
        have hrec1 : Λ.recip ⟨0, B.hn⟩ = 1 := by rw [Weight.recip_apply, h1, wtRecip_one]
        have hh := h_hom.1
        rw [hrec1] at hh
        exact hh
      have hcalc := Hcalculus Λ h.isStandard.isFinite
      have hj2 : Λ j = 2 := h.isStandard.hasBaseWeights.2 j hj.1 hj.2
      have hrecj : Λ.recip j = 1 / 2 := by
        rw [Weight.recip_apply, hj2, wtRecip_ofNat]; norm_num
      have hdz_H : dz j (cplx B.r1) ∈ HclassFn Λ.recip (1 / 2) := by
        have hd := (hcalc.2.2.1 1 j).2 (cplx B.r1) hr1_H
        have hwt : (1 : ℝ) - Λ.recip j = 1 / 2 := by rw [hrecj]; norm_num
        rw [hwt] at hd
        exact hd.1
      have hdz0 : dz j (cplx B.r1) 0 = 0 :=
        (hcalc.2.2.2.1 (1 / 2) (by norm_num)).2 _ hdz_H
      have hdz_expr : dz j (cplx B.r1) 0 = Poly.toFn (W.f j) 0 := by
        have hr1_eq : B.r1 = B.r ⟨0, W.hn⟩ := rfl
        rw [hr1_eq, ← hP₁_fn, Poly.dz_toFn,
          show MvPolynomial.pderiv (Sum.inl j) P₁ = Poly.zbar j + W.f j from hpderiv_P₁ j hj]
        simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_zbar]
        simp
      change (W.f j).coeff (Poly.biIdx 0 0) = 0
      rw [Poly.biIdx_zero, ← Poly.toFn_zero_pt, ← hdz_expr, hdz0]
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_zero]
    by_contra hc
    obtain ⟨rfl, rfl⟩ := hconst_only α β hc
    exact hc hconst_zero
  have stepA6 : IsTailFree (p + 1) B.r1 := by
    intro z
    have h1 := W.eq_r1 z
    have h2 := W.eq_r1 (headProj (p + 1) z)
    change cplx B.r1 z = _ at h1
    change cplx B.r1 (headProj (p + 1) z) = _ at h2
    have h0_eq : (headProj (p + 1) z) ⟨0, W.hn⟩ = z ⟨0, W.hn⟩ :=
      headProj_apply_of_lt (p + 1) z _ (Nat.zero_lt_succ p)
    have hspec_eq : ∀ a : Fin p,
        (headProj (p + 1) z) ⟨a.val + 1, by have := W.hpv; have := W.hvn; omega⟩ =
        z ⟨a.val + 1, by have := W.hpv; have := W.hvn; omega⟩ :=
      fun a => headProj_apply_of_lt (p + 1) z _ (by dsimp; omega)
    have hf0 : W.f ⟨0, W.hn⟩ = 0 := stepA2
    have hfa : ∀ a : Fin p,
        W.f ⟨a.val + 1, by have := W.hpv; have := W.hvn; omega⟩ = 0 :=
      fun a => stepA5 _ ⟨by dsimp; omega, by dsimp; omega⟩
    have hcmplx : cplx B.r1 z = cplx B.r1 (headProj (p + 1) z) := by
      rw [h1, h2, h0_eq]
      simp only [hf0, hfa, Poly.toFn, Poly.zeval, map_zero, mul_zero, Complex.zero_re,
        add_zero, hspec_eq]
    exact Complex.ofReal_inj.mp hcmplx
  intro k hk
  have hk0 : k.val = 0 := (isActiveSystemIdx_base p k).mp hk
  have hk_eq : k = ⟨0, B.hn⟩ := Fin.ext hk0
  rw [hk_eq]
  exact stepA6

private theorem thm61level_partB_1_3 {p η n : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p η}
    (h62 : Level62 p η) (h : Thm61Hyp p η Λ B) :
    ∃ (Ψ : Cn n ≃L[ℂ] Cn n) (B' : BoundarySystem n Set.univ 0 p η),
      B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
      B' ∈ HomogeneousSystem p η Λ ∧
      Normalized p η B'.toBoundaryData ∧
      commutatorMultitypeV B' = Λ.prefixTuple η ∧
      IsPshOn Set.univ B'.r1 ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B'.L k)) ∧
      ⇑Ψ '' tailSubspace n η = tailSubspace n η ∧
      (∀ {α : Type} (g : Cn n → α), IsTailFree η g ↔ IsTailFree η (g ∘ ⇑Ψ)) ∧
      (∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B'.r k z = 0) ∧
      (∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
          (w.countIdx k : ℝ) / Λ.toRealTuple k) < 1 →
        ∀ z ∈ tailSubspace n η, evalListD (cplx B'.r1) (Word.realize B'.L w) z = 0) := by
  have stepB1 :
      (∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B.r k z = 0) ∧
      (∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
          (w.countIdx k : ℝ) / Λ.toRealTuple k) < 1 →
        ∀ z ∈ tailSubspace n η, evalListD (cplx B.r1) (Word.realize B.L w) z = 0) :=
    ⟨(eq81eq82 h h62).1, fun w hw1 hw2 hw3 => eq83 h h62 w hw1 hw2 hw3⟩
  obtain ⟨Ψ, μ, _, _, _, _, _, ⟨B', hB'_pb, hB'_hom, hB'_norm, hB'_comm, _, hB'_psh⟩,
    hB'_tang0, hΨ_A, hΨ_tf⟩ :=
    topLinear h.hv Λ h.isStandard h.inGammaNV B h.isHomog h.isNormalized
  have hB'_comm' : commutatorMultitypeV B' = Λ.prefixTuple η := hB'_comm.trans h.commutator_eq
  have hB'_psh' : IsPshOn Set.univ B'.r1 := hB'_psh h.isPsh
  have hB'_tang : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B'.L k) := by
    intro k hk1 hkη
    have hLk : B'.L k = VField.pullback ⇑Ψ (B.L k) := by
      simpa [BoundaryData.pullback_L] using congrArg (fun D => D.L k) hB'_pb
    rw [hLk]
    exact hB'_tang0 k hk1 hkη
  have stepB3 :
      (∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B'.r k z = 0) ∧
      (∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
          (w.countIdx k : ℝ) / Λ.toRealTuple k) < 1 →
        ∀ z ∈ tailSubspace n η, evalListD (cplx B'.r1) (Word.realize B'.L w) z = 0) := by
    constructor
    · intro z hz k hk
      have hΨz : Ψ z ∈ tailSubspace n η := hΨ_A ▸ Set.mem_image_of_mem ⇑Ψ hz
      have hr_eq : B'.r k z = B.r k (Ψ z) := by
        simpa [BoundaryData.pullback_r] using congrArg (fun D => D.r k z) hB'_pb
      rw [hr_eq]
      exact stepB1.1 (Ψ z) hΨz k hk
    · intro w hw1 hw2 hw3 z hz
      have hΨz : Ψ z ∈ tailSubspace n η := hΨ_A ▸ Set.mem_image_of_mem ⇑Ψ hz
      have hLs_pure : IsPureFieldList Set.univ (Word.realize B.L w) := by
        refine ⟨by simpa [Word.length_realize] using hw1.1, fun Z hZ => ?_⟩
        refine ⟨?_, Word.isPure_of_mem_realize B.L hZ⟩
        rcases _root_.List.mem_map.mp hZ with ⟨⟨k, b⟩, hkb, rfl⟩
        have hkr := hw1.2 ⟨k, b⟩ hkb
        dsimp only at hkr
        have hk1 : 1 ≤ k.val := by have := hkr.1; omega
        have hkη : k.val < η := by have := hkr.2; omega
        have hLsm : ContDiffOn ℝ ∞ (B.L k) Set.univ := B.Lj_smooth k hk1 hkη
        cases b
        · exact ⟨hLsm, contDiffOn_const⟩
        · exact ⟨contDiffOn_const, hLsm⟩
      have hmap_realize :
          (Word.realize B.L w).map (CVField.pullback ⇑Ψ) = Word.realize B'.L w := by
        simp only [Word.realize, _root_.List.map_map]
        refine _root_.List.map_congr_left fun ⟨k, b⟩ _ => ?_
        have hLk : B'.L k = VField.pullback ⇑Ψ (B.L k) := by
          simpa [BoundaryData.pullback_L] using congrArg (fun D => D.L k) hB'_pb
        cases b
        · simp [CVField.pullback_ofHol, hLk]
        · simp [CVField.pullback_ofBar, hLk]
      have hr1_eq : cplx (B.r1 ∘ ⇑Ψ) = cplx B'.r1 := by
        funext w'
        have h1 : B'.r1 w' = B.r1 (Ψ w') := by
          change B'.r ⟨0, B'.hn⟩ w' = B.r ⟨0, B.hn⟩ (Ψ w')
          have h0 : (⟨0, B'.hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
          rw [h0]
          simpa [BoundaryData.pullback_r] using congrArg (fun D => D.r ⟨0, B.hn⟩ w') hB'_pb
        simp [cplx, h1]
      have hpb := (BoundarySystem.pullback B (IsBiholomorphOn.of_cle Ψ) (Set.mem_univ 0)
        (by simp)).1 (Word.realize B.L w) hLs_pure z (Set.mem_univ z)
      rw [hr1_eq, hmap_realize] at hpb
      rw [hpb]
      exact stepB1.2 w hw1 hw2 hw3 (Ψ z) hΨz
  exact ⟨Ψ, B', hB'_pb, hB'_hom, hB'_norm, hB'_comm', hB'_psh', hB'_tang, hΨ_A, hΨ_tf,
    stepB3.1, stepB3.2⟩

private theorem thm61level_partB_4_10 {p η n : ℕ} (hp2η : p + 2 ≤ η) (hη0 : 0 < η)
    {Λ : Weight n} {B' : BoundarySystem n Set.univ 0 p η}
    (h_hv : η < n) (h_std : IsStandardWeight p Λ)
    (hB'_hom : B' ∈ HomogeneousSystem p η Λ) (hB'_norm : Normalized p η B'.toBoundaryData)
    (hB'_comm : commutatorMultitypeV B' = Λ.prefixTuple η) (hB'_psh : IsPshOn Set.univ B'.r1)
    (hB'_tang : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B'.L k))
    (stepB3_1 : ∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B'.r k z = 0)
    (stepB3_2 : ∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
        (w.countIdx k : ℝ) / Λ.toRealTuple k) < 1 →
      ∀ z ∈ tailSubspace n η, evalListD (cplx B'.r1) (Word.realize B'.L w) z = 0)
    (h63_inst : Level63 p (η - 1)) :
    ∀ θ : Cn (n - η),
      Thm63Concl Set.univ 0 p (η - 1) (prefixWeight η Λ)
        (sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ) := by
  let hηn : η ≤ n := le_of_lt h_hv
  let e := splitEquiv hηn
  let ι := sliceEmb e
  let Dθ := sliceDθ hηn hη0 B'.toBoundaryData
  let Λη := prefixWeight η Λ
  have hι0_mem : ∀ θ : Cn (n - η), ι θ 0 ∈ tailSubspace n η := by
    intro θ k hk
    change Sum.elim (0 : Cn η).ofLp θ.ofLp (e.symm k) = 0
    cases hk' : e.symm k with
    | inl i => rfl
    | inr b =>
      exfalso
      have hk_eq : k = e (Sum.inr b) := e.symm_apply_eq.mp hk'
      have hval : k.val = η + b.val := by rw [hk_eq]; exact splitEquiv_inr_val hηn b
      omega
  have hslice_tang : ∀ L : VField n, IsTailTangent η L →
      IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ L := by
    intro L hL l hl z _
    rcases hl with ⟨b, rfl⟩
    exact hL (e (Sum.inr b)) (by rw [splitEquiv_inr_val hηn b]; omega) z
  have hι_cd : ∀ θ : Cn (n - η), ContDiff ℝ ∞ (ι θ) := fun θ => sliceEmb_cd e θ
  have stepB4 : ∀ θ : Cn (n - η),
      (∀ k : Fin η, p + 1 ≤ k.val → k.val < η → ContDiffOn ℝ ∞ ((Dθ θ).r k) Set.univ) ∧
      (∀ j : Fin η, 1 ≤ j.val → ContDiffOn ℝ ∞ ((Dθ θ).L j) Set.univ) ∧
      (∀ j : Fin η, p + 1 ≤ j.val → j.val < η → (Dθ θ).c j = Λη.toRealTuple j) := by
    intro θ
    refine ⟨fun k hk1 hkη => ?_, fun j hj1 => ?_, fun j hj1 hjη => ?_⟩
    · exact (B'.rk_smooth (embedIdx hηn k) hk1 hkη).comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _)
    · let projCLM : Cn n →L[ℂ] Cn η :=
        ({ toFun := fun v => Cn.mk fun i : Fin η => v (e (Sum.inl i))
           map_add' := fun _ _ => by apply Cn.ext; intro i; rfl
           map_smul' := fun _ _ => by apply Cn.ext; intro i; rfl } : Cn n →ₗ[ℂ] Cn η).toContinuousLinearMap
      have hL_eq : (Dθ θ).L j = fun u => projCLM (B'.L (embedIdx hηn j) (ι θ u)) := rfl
      rw [hL_eq]
      exact (projCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
        ((B'.Lj_smooth (embedIdx hηn j) hj1 j.isLt).comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _))
    · change B'.c (embedIdx hηn j) = Λη.toRealTuple j
      rw [c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm hj1 hjη]
      simp only [Λη, Weight.toRealTuple, Weight.recip, embedIdx]
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h_hv)]
  have stepB5 :
      IsStandardWeight p Λη ∧
      Λη.InGammaNV ((η - 1) + 1) ∧
      Λη ⟨0, hη0⟩ = 1 ∧
      (∀ j : Fin η, 1 ≤ j.val → j.val ≤ p → Λη j = 2) ∧
      (∀ j : Fin η, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ Λη j) := by
    have hfin_η : Λη.IsFinite := fun j => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h_hv)]
      exact h_std.isFinite ⟨j.val, lt_trans j.isLt h_hv⟩
    have h0_η : Λη ⟨0, hη0⟩ = 1 := by
      rw [prefixWeight_apply_of_lt Λ ⟨0, hη0⟩ (lt_trans hη0 h_hv)]
      exact h_std.hasBaseWeights.1 B'.hn
    have h2_η : ∀ j : Fin η, 1 ≤ j.val → j.val ≤ p → Λη j = 2 := fun j hj1 hjp => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h_hv)]
      exact h_std.hasBaseWeights.2 ⟨j.val, lt_trans j.isLt h_hv⟩ hj1 hjp
    have h3_η : ∀ j : Fin η, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ Λη j := fun j hj => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h_hv)]
      exact h_std.three_le (j := ⟨j.val, lt_trans j.isLt h_hv⟩) hj
    have hgamma_η : Λη.InGammaNV ((η - 1) + 1) := by
      have hsub : η - 1 + 1 = η := by omega
      rw [hsub]
      exact Weight.inGammaNV_self Λη
    exact ⟨⟨hfin_η, ⟨fun _ => h0_η, h2_η⟩, h3_η⟩, hgamma_η, h0_η, h2_η, h3_η⟩
  have hrealize_lift : ∀ (θ : Cn (n - η)) (w : Word η),
      (Word.realize B'.L (liftWord hηn w)).map (fun Z => sliceCVF e Z θ) =
        Word.realize (Dθ θ).L w := by
    intro θ w
    simp only [Word.realize, liftWord, _root_.List.map_map]
    refine _root_.List.map_congr_left fun ⟨i, b⟩ _ => ?_
    cases b <;> rfl
  have hcount_lift : ∀ (w : Word η) (k : Fin η),
      (liftWord hηn w).countIdx (embedIdx hηn k) = w.countIdx k := by
    intro w k
    induction w with
    | nil => rfl
    | cons xb tl ih =>
      have hdec : decide (embedIdx hηn xb.1 = embedIdx hηn k) = decide (xb.1 = k) := by
        simp only [decide_eq_decide]
        exact ⟨fun h0 => Fin.ext (by simpa [embedIdx] using congrArg Fin.val h0),
          fun h0 => by rw [h0]⟩
      dsimp only [liftWord, Word.countIdx] at ih ⊢
      simp only [_root_.List.map_cons, _root_.List.filter_cons, hdec]
      cases decide (xb.1 = k)
      · exact ih
      · simpa [_root_.List.length_cons] using congrArg Nat.succ ih
  have hproj_lift : ∀ w : Word n, (∀ x ∈ w, x.1.val < η) → liftWord hηn (projWord hη0 w) = w := by
    intro w hw
    induction w with
    | nil => rfl
    | cons x tl ih =>
      have hx := hw x (by simp)
      have htl := ih fun y hy => hw y (by simp [hy])
      simp only [projWord, liftWord, _root_.List.map_cons, hx, ↓reduceDIte]
      exact congrArg₂ List.cons (Prod.ext (Fin.ext rfl) rfl) htl
  have hcount_proj : ∀ (w : Word n) (_ : ∀ x ∈ w, x.1.val < η) (k : Fin η),
      (projWord hη0 w).countIdx k = w.countIdx (embedIdx hηn k) := by
    intro w hw k
    rw [← hcount_lift (projWord hη0 w) k, hproj_lift w hw]
  have hslice_eval : ∀ (θ : Cn (n - η)) (w' : Word n) (u : Cn η),
      (∀ x ∈ w', 1 ≤ x.1.val ∧ x.1.val < η) →
      evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
        ((Word.realize B'.L w').map (fun Z => sliceCVF e Z θ)) u =
        evalListD (cplx B'.r1) (Word.realize B'.L w') (ι θ u) := fun θ w' u hw' =>
    sliceEmb_evalListD e θ B'.L B'.r1 w' u
      (fun x hx => B'.Lj_smooth x.1 (hw' x hx).1 (hw' x hx).2)
      (fun x hx => hslice_tang (B'.L x.1) (hB'_tang x.1 (hw' x hx).1 (hw' x hx).2))
      ((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn B'.r1_def.smooth)
  have stepB6 : ∀ (θ : Cn (n - η)) (w : Word η),
      w.IsRangeWord (p + 1) (η - 1) →
      w.IsOrdered →
      (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
        (w.countIdx k : ℝ) * Λη.recip k) < 1 →
      evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩)) (Word.realize (Dθ θ).L w) 0 = 0 := by
    intro θ w hw_range hw_ord hw_wt
    have hw'_range : (liftWord hηn w).IsRangeWord (p + 1) (η - 1) := by
      refine ⟨by simpa [liftWord] using hw_range.1, fun x hx => ?_⟩
      rcases _root_.List.mem_map.mp hx with ⟨xb, hxb, rfl⟩
      exact hw_range.2 xb hxb
    have hw'_ord : (liftWord hηn w).IsOrdered := by
      dsimp only [Word.IsOrdered, liftWord]
      rw [_root_.List.map_map]
      have hmap : _root_.List.map (Prod.fst ∘ fun xb : Fin η × Bool => (embedIdx hηn xb.1, xb.2)) w =
          _root_.List.map (embedIdx hηn) (w.map Prod.fst) := by
        rw [_root_.List.map_map]; rfl
      rw [hmap, _root_.List.pairwise_map]
      exact hw_ord.imp fun hab => hab
    have hwt_eq :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
          ((liftWord hηn w).countIdx k : ℝ) / Λ.toRealTuple k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λη.recip k := by
      refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2.2⟩)
        ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin η → ℕ) heq)
      · intro i hi
        exact ⟨embedIdx hηn i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, i.isLt⟩, rfl⟩
      · intro k hk
        have hkη : k.val < η := (Finset.mem_filter.mp hk).2.2
        let i : Fin η := ⟨k.val, hkη⟩
        have hki : embedIdx hηn i = k := Fin.ext rfl
        have hcnt : (liftWord hηn w).countIdx k = w.countIdx i := by
          rw [← hki, hcount_lift]
        have hrec : (Λ.toRealTuple k)⁻¹ = Λη.recip i := by
          simp only [Λη, Weight.toRealTuple, Weight.recip, inv_inv]
          rw [prefixWeight_apply_of_lt Λ i (lt_trans hkη h_hv)]
        rw [hcnt, div_eq_mul_inv, hrec]
    have hsl := hslice_eval θ (liftWord hηn w) 0 fun x hx => by
      have hxr := hw'_range.2 x hx
      exact ⟨by have := hxr.1; omega, by have := hxr.2; omega⟩
    rw [hrealize_lift] at hsl
    rw [hsl]
    exact stepB3_2 (liftWord hηn w) hw'_range hw'_ord (hwt_eq ▸ hw_wt) (ι θ 0) (hι0_mem θ)
  have stepB7 : ∀ θ : Cn (n - η),
      (∀ k j : Fin η, IsActiveSystemIdx p (η - 1) k → 1 ≤ j.val → k.val < j.val →
        ∀ u ∈ Set.univ, ((Dθ θ).L j).apply (cplx ((Dθ θ).r k)) u = 0) ∧
      LinearIndependent ℂ (fun i : {j : Fin η // 1 ≤ j.val} => (Dθ θ).L i.1 0) := by
    intro θ
    constructor
    · intro k j hk hj1 hkj u _
      have hsm_rk : ContDiffOn ℝ ∞ (cplx (B'.r (embedIdx hηn k))) Set.univ := by
        refine (Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn ?_
        rcases hk with hk0 | ⟨hk1, _⟩
        · have hk_eq : embedIdx hηn k = ⟨0, B'.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact B'.r1_def.smooth
        · exact B'.rk_smooth (embedIdx hηn k) hk1 (by dsimp [embedIdx]; omega)
      have happ := sliceEmb_apply_hol e θ (B'.L (embedIdx hηn j)) (B'.r (embedIdx hηn k)) u
        (B'.Lj_smooth (embedIdx hηn j) hj1 j.isLt)
        (hslice_tang _ (hB'_tang (embedIdx hηn j) hj1 j.isLt)) hsm_rk
      change ((Dθ θ).L j).apply (cplx ((Dθ θ).r k)) u =
        (B'.L (embedIdx hηn j)).apply (cplx (B'.r (embedIdx hηn k))) (ι θ u) at happ
      rw [happ]
      by_cases hjp : j.val ≤ p
      · have hk0 : k.val = 0 := by
          rcases hk with h0 | ⟨hk1, _⟩
          · exact h0
          · omega
        have hk_eq : embedIdx hηn k = ⟨0, B'.hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact B'.bs1_tang (embedIdx hηn j) hj1 hjp (ι θ u) (Set.mem_univ _)
      · have hj1' : p + 1 ≤ (embedIdx hηn j).val := by dsimp [embedIdx]; omega
        have hT := B'.bs2_a (embedIdx hηn j) hj1' j.isLt
        rcases hk with hk0 | ⟨hk1, _⟩
        · have hk_eq : embedIdx hηn k = ⟨0, B'.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact hT.1 (ι θ u) (Set.mem_univ _)
        · exact hT.2.2 (embedIdx hηn k) hk1 hkj (ι θ u) (Set.mem_univ _)
    · let sysIdx : Fin (η - 1) → Fin n := fun a =>
        ⟨a.val + 1, lt_trans (by have := a.isLt; omega) h_hv⟩
      have hsc : LinearIndependent ℂ (fun a : Fin (η - 1) => B'.L (sysIdx a) (ι θ 0)) :=
        (sliceConstants Λ h_std B' hB'_hom).2.2.1.2.2 (ι θ 0)
      have htang_sys : ∀ a : Fin (η - 1),
          IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ
            (B'.L (sysIdx a)) := fun a =>
        hslice_tang (B'.L (sysIdx a))
          (hB'_tang (sysIdx a) (Nat.succ_pos a.val) (by have := a.isLt; dsimp [sysIdx]; omega))
      have hsl := sliceEmb_li e θ (fun a => B'.L (sysIdx a)) htang_sys hsc
      let eqv : {j : Fin η // 1 ≤ j.val} ≃ Fin (η - 1) :=
        { toFun := fun i => ⟨i.1.val - 1, by have := i.1.isLt; have := i.2; omega⟩
          invFun := fun a => ⟨⟨a.val + 1, by have := a.isLt; omega⟩, Nat.succ_pos _⟩
          left_inv := fun i => Subtype.ext (Fin.ext (by have := i.2; dsimp; omega))
          right_inv := fun a => Fin.ext (Nat.add_sub_cancel a.val 1) }
      have hcomp : (fun i : {j : Fin η // 1 ≤ j.val} => (Dθ θ).L i.1 0) =
          (fun a : Fin (η - 1) => sliceVF e (B'.L (sysIdx a)) θ 0) ∘ eqv := by
        funext i
        dsimp [Dθ, sliceDθ, eqv]
        congr 2
        exact Fin.ext (by have := i.2; dsimp [embedIdx, sysIdx]; omega)
      rw [hcomp]
      exact hsl.comp eqv eqv.injective
  have stepB8 : ∀ θ : Cn (n - η),
      (Dθ θ).r ⟨0, hη0⟩ 0 = 0 ∧
      IsLocalDefining Set.univ ((Dθ θ).r ⟨0, hη0⟩) ∧
      LeviPscNear Set.univ ((Dθ θ).r ⟨0, hη0⟩) 0 ∧
      IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar
          (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar ((Dθ θ).L ⟨j.val + 1, by omega⟩)) 0).det ∧
      (∀ i j : Fin η, 1 ≤ i.val → 1 ≤ j.val → (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) 0 = 0) ∧
      (∀ i j : Fin η, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ u ∈ Set.univ,
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) u = 0) := by
    intro θ
    have hr1_zero : (Dθ θ).r ⟨0, hη0⟩ 0 = 0 :=
      stepB3_1 (ι θ 0) (hι0_mem θ) ⟨0, B'.hn⟩ (zero_isActiveSystemIdx B'.hn p η)
    have hr1_def : IsLocalDefining Set.univ ((Dθ θ).r ⟨0, hη0⟩) := by
      refine ⟨isOpen_univ, B'.r1_def.smooth.comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _),
        fun u _ => ?_⟩
      obtain ⟨W'⟩ := hB'_norm
      let γ : ℝ → Cn η := fun t => u + t • Cn.e ⟨0, hη0⟩
      have hγ_deriv : HasDerivAt γ (Cn.e ⟨0, hη0⟩) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • Cn.e ⟨0, hη0⟩) (Cn.e ⟨0, hη0⟩) 0 := by
          have := (hasDerivAt_id (0 : ℝ)).smul_const (Cn.e ⟨0, hη0⟩)
          rwa [one_smul] at this
        exact h1.const_add u
      have hdiff_r : DifferentiableAt ℝ ((Dθ θ).r ⟨0, hη0⟩) u :=
        ((B'.r1_def.smooth.comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ u))
      have hcomp_deriv : HasDerivAt (fun t : ℝ => (Dθ θ).r ⟨0, hη0⟩ (γ t))
          (fderiv ℝ ((Dθ θ).r ⟨0, hη0⟩) u (Cn.e ⟨0, hη0⟩)) 0 := by
        have hγ0 : γ 0 = u := by simp [γ]
        have hfd : HasFDerivAt ((Dθ θ).r ⟨0, hη0⟩) (fderiv ℝ ((Dθ θ).r ⟨0, hη0⟩) u) (γ 0) := by
          rw [hγ0]; exact hdiff_r.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hγ_deriv
      have hι_coord_lt : ∀ (v : Cn η) (k : Fin n) (hk : k.val < η),
          ι θ v k = v ⟨k.val, hk⟩ := by
        intro v k hk
        change Sum.elim v.ofLp θ.ofLp (e.symm k) = _
        rw [splitEquiv_symm_lt hηn hk]
        rfl
      have hι_coord_ge : ∀ (v : Cn η) (k : Fin n) (hk : η ≤ k.val),
          ι θ v k = ι θ u k := by
        intro v k hk
        change Sum.elim v.ofLp θ.ofLp (e.symm k) = Sum.elim u.ofLp θ.ofLp (e.symm k)
        cases hk' : e.symm k with
        | inl i =>
          exfalso
          have hk_eq : k = e (Sum.inl i) := e.symm_apply_eq.mp hk'
          rw [hk_eq, splitEquiv_inl] at hk
          exact absurd hk (not_le.mpr i.isLt)
        | inr j => rfl
      have hproj_indep : ∀ (t : ℝ),
          W2.projCoords {m : Fin n | p + 1 ≤ m.val} (ι θ (γ t)) =
            W2.projCoords {m : Fin n | p + 1 ≤ m.val} (ι θ u) := by
        intro t
        apply Cn.ext; intro k
        by_cases hk : p + 1 ≤ k.val
        · have hmem : k ∈ {m : Fin n | p + 1 ≤ m.val} := hk
          simp only [W2.projCoords_apply, hmem, ↓reduceIte]
          by_cases hkη : k.val < η
          · rw [hι_coord_lt (γ t) k hkη, hι_coord_lt u k hkη]
            have hkne : (⟨k.val, hkη⟩ : Fin η) ≠ ⟨0, hη0⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            simp [γ, hkne]
          · exact hι_coord_ge (γ t) k (Nat.le_of_not_lt hkη)
        · simp only [W2.projCoords_apply]
          split_ifs with hmem
          · exact absurd hmem hk
          · rfl
      have hf_indep : ∀ (i : Fin n) (hi : i.val ≤ p) (t : ℝ),
          Poly.toFn (W'.f i) (ι θ (γ t)) = Poly.toFn (W'.f i) (ι θ u) := by
        intro i hi t
        rw [← (W'.dep_base i hi).toFn_projCoords (ι θ (γ t)),
          ← (W'.dep_base i hi).toFn_projCoords (ι θ u), hproj_indep t]
      have hg_eq : ∀ t : ℝ,
          (Dθ θ).r ⟨0, hη0⟩ (γ t) = (Dθ θ).r ⟨0, hη0⟩ u + 2 * t := by
        intro t
        change B'.r (embedIdx hηn ⟨0, hη0⟩) (ι θ (γ t)) =
          B'.r (embedIdx hηn ⟨0, hη0⟩) (ι θ u) + 2 * t
        have h_eq1 := (W'.r1_eq_real (ι θ (γ t))).1
        have h_eq0 := (W'.r1_eq_real (ι θ u)).1
        have h0_t : (ι θ (γ t)) ⟨0, W'.hn⟩ = u ⟨0, hη0⟩ + t := by
          rw [hι_coord_lt (γ t) ⟨0, W'.hn⟩ hη0]
          simp [γ]
        have h0_0 : (ι θ u) ⟨0, W'.hn⟩ = u ⟨0, hη0⟩ :=
          hι_coord_lt u ⟨0, W'.hn⟩ hη0
        have hspec_t : ∀ a : Fin p,
            (ι θ (γ t)) ⟨a.val + 1, by have := W'.hpv; have := W'.hvn; omega⟩ =
            (ι θ u) ⟨a.val + 1, by have := W'.hpv; have := W'.hvn; omega⟩ := by
          intro a
          have haη : a.val + 1 < η := by omega
          rw [hι_coord_lt (γ t) _ haη, hι_coord_lt u _ haη]
          have hne : (⟨a.val + 1, haη⟩ : Fin η) ≠ ⟨0, hη0⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          simp [γ, hne]
        have hf_spec : ∀ a : Fin p,
            Poly.toFn (W'.f ⟨a.val + 1, by have := W'.hpv; have := W'.hvn; omega⟩) (ι θ (γ t)) =
              Poly.toFn (W'.f ⟨a.val + 1, by have := W'.hpv; have := W'.hvn; omega⟩) (ι θ u) :=
          fun a => hf_indep _ (by dsimp; omega) t
        have hre_0 : ((ι θ (γ t)) ⟨0, W'.hn⟩).re = ((ι θ u) ⟨0, W'.hn⟩).re + t := by
          rw [h0_t, h0_0]
          simp
        change B'.r ⟨0, W'.hn⟩ (ι θ (γ t)) = B'.r ⟨0, W'.hn⟩ (ι θ u) + 2 * t
        rw [h_eq1, h_eq0, hre_0, hf_indep ⟨0, W'.hn⟩ (Nat.zero_le p) t]
        simp only [hspec_t, hf_spec]
        ring
      have hlin_deriv : HasDerivAt (fun t : ℝ => (Dθ θ).r ⟨0, hη0⟩ (γ t)) 2 0 := by
        have hfun : (fun t : ℝ => (Dθ θ).r ⟨0, hη0⟩ (γ t)) =
            fun t : ℝ => (Dθ θ).r ⟨0, hη0⟩ u + 2 * t := funext hg_eq
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
          have := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
          rwa [mul_one] at this
        exact h1.const_add ((Dθ θ).r ⟨0, hη0⟩ u)
      have heq2 : fderiv ℝ ((Dθ θ).r ⟨0, hη0⟩) u (Cn.e ⟨0, hη0⟩) = 2 :=
        hcomp_deriv.unique hlin_deriv
      intro hf0
      rw [hf0] at heq2
      norm_num at heq2
    have hr1_psc : LeviPscNear Set.univ ((Dθ θ).r ⟨0, hη0⟩) 0 :=
      sliceEmb_leviPscNear e hB'_psh θ
    have hddbar_slice : ∀ (i j : Fin η) (hi1 : 1 ≤ i.val) (hj1 : 1 ≤ j.val) (u : Cn η),
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) u =
        CVField.ddbar (cplx B'.r1)
          (CVField.ofHol (B'.L (embedIdx hηn i))) (CVField.ofBar (B'.L (embedIdx hηn j))) (ι θ u) := by
      intro i j hi1 hj1 u
      exact sliceEmb_ddbar_holBar e θ (B'.L (embedIdx hηn i)) (B'.L (embedIdx hηn j)) B'.r1 u
        (B'.Lj_smooth (embedIdx hηn i) hi1 i.isLt) (B'.Lj_smooth (embedIdx hηn j) hj1 j.isLt)
        (hslice_tang _ (hB'_tang (embedIdx hηn i) hi1 i.isLt))
        (hslice_tang _ (hB'_tang (embedIdx hηn j) hj1 j.isLt))
        ((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn B'.r1_def.smooth)
    have hsc := sliceConstants Λ h_std B' hB'_hom
    have hlevi_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar
          (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar ((Dθ θ).L ⟨j.val + 1, by omega⟩)) 0).det := by
      have hmat :
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar
              (cplx ((Dθ θ).r ⟨0, hη0⟩))
              (CVField.ofHol ((Dθ θ).L ⟨i.val + 1, by omega⟩))
              (CVField.ofBar ((Dθ θ).L ⟨j.val + 1, by omega⟩)) 0) =
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx B'.r1)
              (CVField.ofHol (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩))
              (CVField.ofBar (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩)) 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply,
          hddbar_slice ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
            (Nat.succ_pos _) (Nat.succ_pos _) 0]
        let m₁ : Fin n := embedIdx hηn ⟨i.val + 1, by omega⟩
        let m₂ : Fin n := embedIdx hηn ⟨j.val + 1, by omega⟩
        exact hsc.1.1 m₁ m₂ ⟨Nat.succ_pos _, i.isLt⟩ ⟨Nat.succ_pos _, j.isLt⟩ (ι θ 0)
      rw [hmat]
      exact B'.bs1_inv
    have hlevi_mixed : ∀ i j : Fin η, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ u ∈ Set.univ,
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) u = 0 := by
      intro i j hi hj1 hjp u _
      rw [hddbar_slice i j (by omega) hj1 u]
      exact hsc.2.2.2.2.1.2.2 (embedIdx hηn i) (embedIdx hηn j) hi i.isLt ⟨hj1, hjp⟩ (ι θ u)
    have hlevi_nonspec_ge : ∀ i j : Fin η, p + 1 ≤ i.val → p + 1 ≤ j.val → j.val ≤ i.val →
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) 0 = 0 := by
      intro i j hi hj hji
      have hw_range : Word.IsRangeWord (p + 1) (η - 1) [(i, false), (j, true)] := by
        refine ⟨by simp, fun x hx => ?_⟩
        rcases _root_.List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hi, by omega⟩
        · rcases _root_.List.mem_singleton.mp hx' with rfl
          exact ⟨hj, by omega⟩
      have hw_ord : Word.IsOrdered [(i, false), (j, true)] := by
        simp [Word.IsOrdered, show j ≤ i from hji]
      have hw_wt : (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
          (Word.countIdx [(i, false), (j, true)] k : ℝ) * Λη.recip k) < 1 := by
        have hsum_le : (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
            (Word.countIdx [(i, false), (j, true)] k : ℝ) * Λη.recip k) ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
              (Word.countIdx [(i, false), (j, true)] k : ℝ) * (3 : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left
            (stepB5.1.recip_le_third (Finset.mem_filter.mp hk).2) (Nat.cast_nonneg _)
        rw [← Finset.sum_mul, ← Nat.cast_sum] at hsum_le
        have hcnt : (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
            Word.countIdx [(i, false), (j, true)] k) ≤ 2 := by
          have hstep : ∀ k : Fin η,
              Word.countIdx [(i, false), (j, true)] k =
                (if i = k then 1 else 0) + (if j = k then 1 else 0) := fun k => by
            by_cases hki : i = k <;> by_cases hkj : j = k <;> simp [Word.countIdx, hki, hkj]
          simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq]
          split_ifs <;> omega
        have hcnt_r : ((∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val),
            Word.countIdx [(i, false), (j, true)] k : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast hcnt
        linarith
      have hB6 := stepB6 θ [(i, false), (j, true)] hw_range hw_ord hw_wt
      simp only [Word.realize_cons, Word.realize_nil, Bool.false_eq_true, ↓reduceIte,
        evalListD_pair] at hB6
      have hsm_r1 : ContDiffOn ℝ ∞ (cplx ((Dθ θ).r ⟨0, hη0⟩)) Set.univ :=
        (Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn hr1_def.smooth
      have hL_hol_sm : (CVField.ofHol ((Dθ θ).L i)).SmoothOn Set.univ :=
        ⟨(stepB4 θ).2.1 i (by omega), contDiffOn_const⟩
      have hL_bar_sm : (CVField.ofBar ((Dθ θ).L j)).SmoothOn Set.univ :=
        ⟨contDiffOn_const, (stepB4 θ).2.1 j (by omega)⟩
      have hL_hol_ann : (CVField.ofHol ((Dθ θ).L i)).IsHol →
          ∀ u ∈ Set.univ, (CVField.ofHol ((Dθ θ).L i)).apply
            (cplx ((Dθ θ).r ⟨0, hη0⟩)) u = 0 := by
        intro _ u hu
        change ((Dθ θ).L i).apply (cplx ((Dθ θ).r ⟨0, hη0⟩)) u +
          (0 : VField η).applyBar (cplx ((Dθ θ).r ⟨0, hη0⟩)) u = 0
        have happ := (stepB7 θ).1 ⟨0, hη0⟩ i (zero_isActiveSystemIdx hη0 p (η - 1))
          (by omega) (by dsimp; omega) u hu
        simp [VField.applyBar_def, happ]
      have hL_bar_ann : (CVField.ofBar ((Dθ θ).L j)).IsHol →
          ∀ u ∈ Set.univ, (CVField.ofBar ((Dθ θ).L j)).apply
            (cplx ((Dθ θ).r ⟨0, hη0⟩)) u = 0 := by
        intro hhol u _
        have hbar0 : (Dθ θ).L j = 0 := hhol
        simp [CVField.apply, CVField.ofBar, hbar0, VField.apply_def, VField.applyBar_def]
      have hbr := (bracketEqLevi isOpen_univ hsm_r1).1
        (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j))
        hL_hol_sm hL_bar_sm (CVField.isPure_ofHol _) (CVField.isPure_ofBar _)
        hL_hol_ann hL_bar_ann 0 (Set.mem_univ 0)
      rw [← hbr]
      exact hB6
    have hlevi_nonspec : ∀ i j : Fin η, 1 ≤ i.val → 1 ≤ j.val →
        (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
        CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (CVField.ofHol ((Dθ θ).L i)) (CVField.ofBar ((Dθ θ).L j)) 0 = 0 := by
      intro i j hi1 hj1 hij
      have hsm : ContDiffAt ℝ 2 (cplx ((Dθ θ).r ⟨0, hη0⟩)) 0 :=
        (((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
          hr1_def.smooth).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le (by norm_num)
      by_cases hi : p + 1 ≤ i.val
      · by_cases hj : p + 1 ≤ j.val
        · by_cases hji : j.val ≤ i.val
          · exact hlevi_nonspec_ge i j hi hj hji
          · rw [ddbar_ofHol_ofBar_symm hsm, hlevi_nonspec_ge j i hj hi (by omega), map_zero]
        · exact hlevi_mixed i j hi hj1 (by omega) 0 (Set.mem_univ 0)
      · have hj : p + 1 ≤ j.val := hij.resolve_left hi
        rw [ddbar_ofHol_ofBar_symm hsm, hlevi_mixed j i hj hi1 (by omega) 0 (Set.mem_univ 0),
          map_zero]
    exact ⟨hr1_zero, hr1_def, hr1_psc, hlevi_inv, hlevi_nonspec, hlevi_mixed⟩
  have stepB9 : ∀ (θ : Cn (n - η)) (j : Fin η), p + 1 ≤ j.val → j.val < η - 1 →
      (((Dθ θ).w j).IsStepWord p j ∧
        ((Dθ θ).w j).IsOrdered ∧
        ((Dθ θ).w j).head?.map Prod.fst = some j ∧
        (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val),
          (((Dθ θ).w j).countIdx k : ℝ) * Λη.recip k) = 1) ∧
      evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
        (Word.realize (Dθ θ).L ((Dθ θ).w j)) 0 ≠ 0 ∧
      (∀ u ∈ Set.univ, (Dθ θ).r j u = realPartChoice ((Dθ θ).useIm j)
        (evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (Word.realize (Dθ θ).L ((Dθ θ).w j).tail) u)) ∧
      ((Dθ θ).L j).apply (cplx ((Dθ θ).r j)) 0 ≠ 0 := by
    intro θ j hj1 hjη1
    have hjη : (embedIdx hηn j).val < η := j.isLt
    obtain ⟨hlen, hord, hadm, hcval, heval⟩ := B'.bs2_b (embedIdx hηn j) hj1 hjη
    have hw_lt : ∀ x ∈ B'.w (embedIdx hηn j), x.1.val < η := fun x hx =>
      lt_of_le_of_lt (hadm.1.2 x hx).2 hjη
    have hsc := sliceConstants Λ h_std B' hB'_hom
    have hw_step : ((Dθ θ).w j).IsStepWord p j := by
      refine ⟨by simpa [Dθ, sliceDθ, projWord] using (show 2 ≤ (B'.w (embedIdx hηn j)).length by omega), ?_⟩
      intro x hx
      rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy_lt : y.1.val < η := hw_lt y hy
      have hyr := hadm.1.2 y hy
      have hyr2 : y.1.val ≤ j.val := hyr.2
      simp [hy_lt, hyr.1, hyr2]
    have hw_ord : ((Dθ θ).w j).IsOrdered := by
      dsimp only [Dθ, sliceDθ, Word.IsOrdered, projWord]
      rw [_root_.List.map_map, _root_.List.pairwise_map]
      have hsub : ((B'.w (embedIdx hηn j)).map Prod.fst).Pairwise (· ≥ ·) := hord
      rw [_root_.List.pairwise_iff_getElem] at hsub ⊢
      intro a b ha hb hab
      have ha' : a < (B'.w (embedIdx hηn j)).length := by simpa using ha
      have hb' : b < (B'.w (embedIdx hηn j)).length := by simpa using hb
      have hlt_a : (B'.w (embedIdx hηn j))[a].1.val < η := hw_lt _ (List.getElem_mem _)
      have hlt_b : (B'.w (embedIdx hηn j))[b].1.val < η := hw_lt _ (List.getElem_mem _)
      have hrel := hsub a b (by simpa using ha') (by simpa using hb') hab
      simp only [Function.comp_apply, List.getElem_map] at hrel ⊢
      change Fin.val (if hk : (B'.w (embedIdx hηn j))[b].1.val < η then ⟨_, hk⟩ else ⟨0, hη0⟩) ≤
        Fin.val (if hk : (B'.w (embedIdx hηn j))[a].1.val < η then ⟨_, hk⟩ else ⟨0, hη0⟩)
      simp [hlt_a, hlt_b]
      exact hrel
    have hw_sum1 :
        (∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val),
          (((Dθ θ).w j).countIdx k : ℝ) * Λη.recip k) = 1 := by
      have hadd1 := Word.lowerWeightSum_add_div_cVal_eq_one hadm
      rw [hcval] at hadd1
      have hlow_eq : (B'.w (embedIdx hηn j)).lowerWeightSum p (embedIdx hηn j) B'.c =
          ∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val < j.val),
            (((Dθ θ).w j).countIdx k : ℝ) * Λη.recip k := by
        unfold Word.lowerWeightSum
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k hk => ⟨k.val, lt_trans (Finset.mem_filter.mp hk).2.2 hjη⟩)
          ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin η → ℕ) heq)
        · intro i hi
          exact ⟨embedIdx hηn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
            rfl⟩
        · intro k hk
          have hk1 := (Finset.mem_filter.mp hk).2.1
          have hkj := (Finset.mem_filter.mp hk).2.2
          have hkη : k.val < η := lt_trans hkj hjη
          let i : Fin η := ⟨k.val, hkη⟩
          have hki : embedIdx hηn i = k := Fin.ext rfl
          dsimp only [Dθ, sliceDθ]
          rw [hcount_proj _ hw_lt i, hki,
            c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm hk1 hkη,
            div_eq_mul_inv]
          congr 1
          simp only [Λη, Weight.toRealTuple, Weight.recip, inv_inv]
          rw [prefixWeight_apply_of_lt Λ i (lt_trans hkη h_hv), ← hki]
          rfl
      have hlast_eq : ((B'.w (embedIdx hηn j)).countIdx (embedIdx hηn j) : ℝ) / B'.c (embedIdx hηn j) =
          (((Dθ θ).w j).countIdx j : ℝ) * Λη.recip j := by
        dsimp only [Dθ, sliceDθ]
        rw [hcount_proj _ hw_lt j,
          c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm hj1 hjη,
          div_eq_mul_inv]
        congr 1
        simp only [Λη, Weight.toRealTuple, Weight.recip, inv_inv]
        rw [prefixWeight_apply_of_lt Λ j (lt_trans hjη h_hv)]
        rfl
      have hset : Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val) =
          insert j (Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val < j.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hk1, hkj⟩
          rcases eq_or_lt_of_le hkj with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hk1, hlt⟩
        · rintro (rfl | ⟨hk1, hlt⟩)
          · exact ⟨hj1, le_rfl⟩
          · exact ⟨hk1, le_of_lt hlt⟩
      have hj_not : j ∉ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val < j.val) := by
        simp
      rw [hset, Finset.sum_insert hj_not, add_comm, ← hlow_eq, ← hlast_eq]
      exact hadd1
    have hw_adm : ((Dθ θ).w j).IsAdmissible p j (Dθ θ).c := by
      refine ⟨hw_step, ?_, ?_⟩
      · dsimp only [Dθ, sliceDθ]
        rw [hcount_proj _ hw_lt j]
        exact hadm.2.1
      · have hlow_eq : ((Dθ θ).w j).lowerWeightSum p j (Dθ θ).c =
            (B'.w (embedIdx hηn j)).lowerWeightSum p (embedIdx hηn j) B'.c := by
          unfold Word.lowerWeightSum
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => embedIdx hηn i) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ heq
            exact Fin.ext (by simpa [embedIdx] using congrArg Fin.val heq)
          · intro k hk
            have hkj := (Finset.mem_filter.mp hk).2.2
            exact ⟨⟨k.val, lt_trans hkj hjη⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩
          · intro i _
            dsimp only [Dθ, sliceDθ]
            rw [hcount_proj _ hw_lt i]
        rw [hlow_eq]
        exact hadm.2.2
    have hw_head : ((Dθ θ).w j).head?.map Prod.fst = some j :=
      head_fst_eq_of_ordered_admissible hw_ord hw_adm
    have hsl_word : ∀ (w' : Word n), 2 ≤ w'.length → (∀ x ∈ w', 1 ≤ x.1.val ∧ x.1.val < η) →
        ∀ u : Cn η,
          evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
            (Word.realize (Dθ θ).L (projWord hη0 w')) u =
          evalListD (cplx B'.r1) (Word.realize B'.L w') (ι θ u) := by
      intro w' _ hw'_range u
      have hlift : liftWord hηn (projWord hη0 w') = w' :=
        hproj_lift w' fun x hx => (hw'_range x hx).2
      have hsl := hslice_eval θ w' u hw'_range
      have hmap_eq : (Word.realize B'.L w').map (fun Z => sliceCVF e Z θ) =
          Word.realize (Dθ θ).L (projWord hη0 w') := by
        conv_lhs => rw [← hlift]
        exact hrealize_lift θ (projWord hη0 w')
      rw [hmap_eq] at hsl
      exact hsl
    have heval_θ : evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
        (Word.realize (Dθ θ).L ((Dθ θ).w j)) 0 ≠ 0 := by
      change evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
        (Word.realize (Dθ θ).L (projWord hη0 (B'.w (embedIdx hηn j)))) 0 ≠ 0
      rw [hsl_word (B'.w (embedIdx hηn j)) (by omega)
        (fun x hx => ⟨by have := (hadm.1.2 x hx).1; omega, hw_lt x hx⟩) 0]
      let Ls := Word.realize B'.L (B'.w (embedIdx hηn j))
      have hLs_len : 2 ≤ Ls.length := by simp [Ls, Word.length_realize]; omega
      let idx : Fin Ls.length → Fin n := fun i =>
        ((B'.w (embedIdx hηn j)).get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
      have hidx_props : ∀ i : Fin Ls.length, 1 ≤ (idx i).val ∧ (idx i).val < η ∧
          (Ls.get i = CVField.ofHol (B'.L (idx i)) ∨
            Ls.get i = CVField.ofBar (B'.L (idx i))) := by
        intro i
        have hi_len : i.val < (B'.w (embedIdx hηn j)).length := by
          simpa [Ls, Word.length_realize] using i.isLt
        have hmem : (B'.w (embedIdx hηn j)).get ⟨i.val, hi_len⟩ ∈ B'.w (embedIdx hηn j) :=
          _root_.List.get_mem _ _
        have hr := hadm.1.2 _ hmem
        refine ⟨by dsimp only [idx]; have := hr.1; omega,
          by dsimp only [idx]; exact lt_of_le_of_lt hr.2 hjη, ?_⟩
        have hget : Ls.get i =
            (if ((B'.w (embedIdx hηn j)).get ⟨i.val, hi_len⟩).2 then
              CVField.ofBar (B'.L (idx i))
            else CVField.ofHol (B'.L (idx i))) := by
          rw [_root_.List.get_eq_getElem]
          simp only [Ls, Word.realize, idx, _root_.List.get_eq_getElem, _root_.List.getElem_map]
        cases hb : ((B'.w (embedIdx hηn j)).get ⟨i.val, hi_len⟩).2
        · rw [hb] at hget
          exact Or.inl (by simpa only [Bool.false_eq_true, ↓reduceIte] using hget)
        · rw [hb] at hget
          exact Or.inr (by simpa only [↓reduceIte] using hget)
      have hsum_idx : (∑ i : Fin Ls.length, Λ.recip (idx i)) = 1 := by
        have hlen_eq : Ls.length = (B'.w (embedIdx hηn j)).length := Word.length_realize _ _
        have hsum_list : (∑ i : Fin Ls.length, Λ.recip (idx i)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val),
              (((Dθ θ).w j).countIdx k : ℝ) * Λη.recip k := by
          have hrec : ∀ w0 : Word n, (∀ x ∈ w0, p + 1 ≤ x.1.val ∧ x.1.val ≤ j.val) →
              (∑ i : Fin w0.length, Λ.recip (w0.get i).1) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val),
                  ((projWord hη0 w0).countIdx k : ℝ) * Λη.recip k := by
            intro w0 hw0
            induction w0 with
            | nil => simp [projWord, Word.countIdx]
            | cons xb tl ih =>
              have hxb := hw0 xb (by simp)
              have hxbη : xb.1.val < η := lt_of_le_of_lt hxb.2 hjη
              let xbη : Fin η := ⟨xb.1.val, hxbη⟩
              have hxbη_mem : xbη ∈ Finset.univ.filter (fun k : Fin η => p + 1 ≤ k.val ∧ k.val ≤ j.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb.1, hxb.2⟩
              dsimp only [_root_.List.length_cons]
              rw [Fin.sum_univ_succ]
              simp only [_root_.List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ]
              have ih' := ih fun y hy => hw0 y (by simp [hy])
              simp only [_root_.List.get_eq_getElem] at ih'
              rw [ih']
              have hcnt_step : ∀ k : Fin η,
                  ((projWord hη0 (xb :: tl)).countIdx k : ℝ) =
                    (if k = xbη then 1 else 0) + ((projWord hη0 tl).countIdx k : ℝ) := by
                intro k
                have hproj_eq : projWord hη0 (xb :: tl) = (xbη, xb.2) :: projWord hη0 tl := by
                  simp [projWord, xbη, hxbη]
                rw [hproj_eq]
                exact word_countIdx_cons (xbη, xb.2) (projWord hη0 tl) k
              simp only [hcnt_step, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
                Finset.sum_ite_eq', hxbη_mem, ↓reduceIte]
              congr 1
              simp only [Λη, Weight.recip]
              rw [prefixWeight_apply_of_lt Λ xbη (lt_trans hxbη h_hv)]
          have hleft : (∑ i : Fin Ls.length, Λ.recip (idx i)) =
              ∑ i : Fin (B'.w (embedIdx hηn j)).length, Λ.recip ((B'.w (embedIdx hηn j)).get i).1 :=
            Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun _ => rfl
          rw [hleft]
          exact hrec (B'.w (embedIdx hηn j)) fun x hx => hadm.1.2 x hx
        rw [hsum_list]
        exact hw_sum1
      rw [(hsc.2.2.2.1 Ls hLs_len idx hidx_props).1 hsum_idx (ι θ 0)]
      exact heval
    have hrj_θ : ∀ u ∈ Set.univ, (Dθ θ).r j u = realPartChoice ((Dθ θ).useIm j)
        (evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (Word.realize (Dθ θ).L ((Dθ θ).w j).tail) u) := by
      intro u _
      have htail_eq : ((Dθ θ).w j).tail = projWord hη0 (B'.w (embedIdx hηn j)).tail :=
        projWord_tail hη0 _
      have htail_len : 2 ≤ (B'.w (embedIdx hηn j)).tail.length := by
        rw [_root_.List.length_tail]; omega
      rw [htail_eq, hsl_word (B'.w (embedIdx hηn j)).tail htail_len
        (fun x hx => by
          have hx' := _root_.List.mem_of_mem_tail hx
          exact ⟨by have := (hadm.1.2 x hx').1; omega, hw_lt x hx'⟩) u]
      exact B'.bs2_d (embedIdx hηn j) hj1 hjη (ι θ u) (Set.mem_univ _)
    have hpivot_θ : ((Dθ θ).L j).apply (cplx ((Dθ θ).r j)) 0 ≠ 0 := by
      have hj1' : 1 ≤ (embedIdx hηn j).val := by dsimp [embedIdx]; omega
      have hsm_rj : ContDiffOn ℝ ∞ (cplx (B'.r (embedIdx hηn j))) Set.univ :=
        (Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
          (B'.rk_smooth (embedIdx hηn j) hj1 hjη)
      have happ := sliceEmb_apply_hol e θ (B'.L (embedIdx hηn j)) (B'.r (embedIdx hηn j)) 0
        (B'.Lj_smooth (embedIdx hηn j) hj1' hjη)
        (hslice_tang _ (hB'_tang (embedIdx hηn j) hj1' hjη)) hsm_rj
      change ((Dθ θ).L j).apply (cplx ((Dθ θ).r j)) 0 =
        (B'.L (embedIdx hηn j)).apply (cplx (B'.r (embedIdx hηn j))) (ι θ 0) at happ
      rw [happ, (hsc.2.1 (embedIdx hηn j) hj1 hjη).2 (ι θ 0)]
      exact (hsc.2.1 (embedIdx hηn j) hj1 hjη).1
    exact ⟨⟨hw_step, hw_ord, hw_head, hw_sum1⟩, heval_θ, hrj_θ, hpivot_θ⟩
  intro θ
  have hB4 := stepB4 θ
  have hB7 := stepB7 θ
  have hB8 := stepB8 θ
  have hB9 := stepB9 θ
  refine h63_inst Set.univ 0 Λη (Dθ θ) ⟨by omega, by omega, Set.mem_univ 0,
    fun k hk1 hkη1 => hB4.1 k hk1 (by omega),
    hB4.2.1,
    stepB5.2.1, stepB5.1,
    fun j hj1 hjη1 => hB4.2.2 j hj1 (by omega),
    hB8.1, hB8.2.1, hB8.2.2.1, hB8.2.2.2.1, hB8.2.2.2.2.1, hB8.2.2.2.2.2,
    hB7.1, hB7.2,
    fun j hj1 hjη1 => (hB9 j hj1 hjη1).1,
    fun j hj1 hjη1 => (hB9 j hj1 hjη1).2.1,
    fun j hj1 hjη1 => (hB9 j hj1 hjη1).2.2.1,
    fun j hj1 hjη1 => (hB9 j hj1 hjη1).2.2.2,
    stepB6 θ⟩

private theorem thm61level_partB_11_13 {p η n : ℕ} (hp2η : p + 2 ≤ η) (hη0 : 0 < η)
    {Λ : Weight n} {B' : BoundarySystem n Set.univ 0 p η}
    (h_hv : η < n) (h_std : IsStandardWeight p Λ) (h_gamma : Λ.InGammaNV (η + 1))
    (hB'_hom : B' ∈ HomogeneousSystem p η Λ) (hB'_norm : Normalized p η B'.toBoundaryData)
    (hB'_comm : commutatorMultitypeV B' = Λ.prefixTuple η) (hB'_psh : IsPshOn Set.univ B'.r1)
    (hB'_tang : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B'.L k))
    (hB4 : ∀ (θ : Cn (n - η)),
      (∀ k : Fin η, p + 1 ≤ k.val → k.val < η →
        ContDiffOn ℝ ∞ ((sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ).r k) Set.univ) ∧
      (∀ j : Fin η, 1 ≤ j.val →
        ContDiffOn ℝ ∞ ((sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ).L j) Set.univ) ∧
      (∀ j : Fin η, p + 1 ≤ j.val → j.val < η →
        (sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ).c j = (prefixWeight η Λ).toRealTuple j))
    (hB5_std : IsStandardWeight p (prefixWeight η Λ))
    (hB5_0 : (prefixWeight η Λ) ⟨0, hη0⟩ = 1)
    (hB5_2 : ∀ j : Fin η, 1 ≤ j.val → j.val ≤ p → (prefixWeight η Λ) j = 2)
    (hB5_3 : ∀ j : Fin η, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ (prefixWeight η Λ) j)
    (h63_concl : ∀ θ : Cn (n - η),
      Thm63Concl Set.univ 0 p (η - 1) (prefixWeight η Λ)
        (sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ))
    (h64 : ∀ κ : ℕ, p + 1 ≤ κ → κ ≤ η - 1 → Level64 p κ) :
    (∀ θ : Cn (n - η), ∃ Bθ : BoundarySystem η Set.univ 0 p η,
      Bθ.toBoundaryData = sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ ∧
      commutatorMultitypeV Bθ = (prefixWeight η Λ).prefixTuple η) ∧
    (∀ θ : Cn (n - η),
      cplx ((sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ).r ⟨0, hη0⟩) ∈
        Aclass (prefixWeight η Λ).recip 1) := by
  let hηn : η ≤ n := le_of_lt h_hv
  let e := splitEquiv hηn
  let ι := sliceEmb e
  let Dθ := sliceDθ hηn hη0 B'.toBoundaryData
  let Λη := prefixWeight η Λ
  have hslice_tang : ∀ L : VField n, IsTailTangent η L →
      IsTangentToSlices (Set.range (fun b : Fin (n - η) => e (Sum.inr b))) Set.univ L := by
    intro L hL l hl z _
    rcases hl with ⟨b, rfl⟩
    exact hL (e (Sum.inr b)) (by rw [splitEquiv_inr_val hηn b]; omega) z
  have stepB11 : ∀ θ : Cn (n - η),
      ∃ Bθ : BoundarySystem η Set.univ 0 p η,
        Bθ.toBoundaryData = Dθ θ ∧
        commutatorMultitypeV Bθ = Λη.prefixTuple η := by
    intro θ
    obtain ⟨B_prev, hBp_data, _, hBp_cstar⟩ := h63_concl θ
    have hBp_cstar' : Λη ⟨η - 1, by omega⟩ ≤ (Dθ θ).cStar Set.univ p (η - 1) 0 :=
      hBp_cstar (by omega)
    let η₀ : Fin η := ⟨η - 1, by omega⟩
    let η₀' : Fin n := embedIdx hηn η₀
    have hη₀'_bounds : p + 1 ≤ η₀'.val ∧ η₀'.val < η :=
      ⟨by dsimp [η₀', embedIdx, η₀]; omega, by dsimp [η₀', embedIdx, η₀]; omega⟩
    obtain ⟨hlen_η, hord_η, hadm_η, hcval_η, heval_η⟩ :=
      B'.bs2_b η₀' hη₀'_bounds.1 hη₀'_bounds.2
    have hw_lt_η : ∀ x ∈ B'.w η₀', x.1.val < η := fun x hx =>
      lt_of_le_of_lt (hadm_η.1.2 x hx).2 hη₀'_bounds.2
    have hsc := sliceConstants Λ h_std B' hB'_hom
    have hproj_lift : ∀ w : Word n, (∀ x ∈ w, x.1.val < η) → liftWord hηn (projWord hη0 w) = w := by
      intro w hw
      induction w with
      | nil => rfl
      | cons x tl ih =>
        have hx := hw x (by simp)
        have htl := ih fun y hy => hw y (by simp [hy])
        simp only [projWord, liftWord, _root_.List.map_cons, hx, ↓reduceDIte]
        exact congrArg₂ List.cons (Prod.ext (Fin.ext rfl) rfl) htl
    have hcount_lift : ∀ (w : Word η) (k : Fin η),
        (liftWord hηn w).countIdx (embedIdx hηn k) = w.countIdx k := by
      intro w k
      induction w with
      | nil => rfl
      | cons xb tl ih =>
        have hdec : decide (embedIdx hηn xb.1 = embedIdx hηn k) = decide (xb.1 = k) := by
          simp only [decide_eq_decide]
          exact ⟨fun h0 => Fin.ext (by simpa [embedIdx] using congrArg Fin.val h0),
            fun h0 => by rw [h0]⟩
        dsimp only [liftWord, Word.countIdx] at ih ⊢
        simp only [_root_.List.map_cons, _root_.List.filter_cons, hdec]
        cases decide (xb.1 = k)
        · exact ih
        · simpa [_root_.List.length_cons] using congrArg Nat.succ ih
    have hcount_proj : ∀ (w : Word n) (_ : ∀ x ∈ w, x.1.val < η) (k : Fin η),
        (projWord hη0 w).countIdx k = w.countIdx (embedIdx hηn k) := by
      intro w hw k
      rw [← hcount_lift (projWord hη0 w) k, hproj_lift w hw]
    have hrealize_lift : ∀ (w : Word η),
        (Word.realize B'.L (liftWord hηn w)).map (fun Z => sliceCVF e Z θ) =
          Word.realize (Dθ θ).L w := by
      intro w
      simp only [Word.realize, liftWord, _root_.List.map_map]
      refine _root_.List.map_congr_left fun ⟨i, b⟩ _ => ?_
      cases b <;> rfl
    have hB_η_props :
        (Dθ θ).SatisfiesTOn p (η - 1) hη0 Set.univ ((Dθ θ).L η₀) ∧
        3 ≤ ((Dθ θ).w η₀).length ∧
        ((Dθ θ).w η₀).IsOrdered ∧
        ((Dθ θ).w η₀).IsAdmissible p η₀ (Dθ θ).c ∧
        ((Dθ θ).w η₀).cVal p η₀ (Dθ θ).c = (Dθ θ).c η₀ ∧
        evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (Word.realize (Dθ θ).L ((Dθ θ).w η₀)) 0 ≠ 0 ∧
        ((Dθ θ).c η₀ : WithTop ℝ) = (Dθ θ).cStar Set.univ p (η - 1) 0 ∧
        (∀ u ∈ Set.univ, (Dθ θ).r η₀ u = realPartChoice ((Dθ θ).useIm η₀)
          (evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
            (Word.realize (Dθ θ).L ((Dθ θ).w η₀).tail) u)) ∧
        ((Dθ θ).L η₀).apply (cplx ((Dθ θ).r η₀)) 0 ≠ 0 := by
      have hT : (Dθ θ).SatisfiesTOn p (η - 1) hη0 Set.univ ((Dθ θ).L η₀) := by
        have hT' := B'.bs2_a η₀' hη₀'_bounds.1 hη₀'_bounds.2
        have htang_η := hslice_tang _ (hB'_tang η₀' (by omega) hη₀'_bounds.2)
        have hLj_sm : ContDiffOn ℝ ∞ (B'.L η₀') Set.univ :=
          B'.Lj_smooth η₀' (by omega) hη₀'_bounds.2
        refine ⟨fun u _ => ?_, fun m hm1 hmp u _ => ?_, fun k hk1 hkη1 u _ => ?_⟩
        · have happ := sliceEmb_apply_hol e θ (B'.L η₀') B'.r1 u hLj_sm htang_η
            ((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn B'.r1_def.smooth)
          change ((Dθ θ).L η₀).apply (cplx ((Dθ θ).r ⟨0, hη0⟩)) u =
            (B'.L η₀').apply (cplx B'.r1) (ι θ u) at happ
          rw [happ]
          exact hT'.1 (ι θ u) (Set.mem_univ _)
        · have hLm_sm := B'.Lj_smooth (embedIdx hηn m) hm1 m.isLt
          have htang_m := hslice_tang _ (hB'_tang (embedIdx hηn m) hm1 m.isLt)
          have hdd := sliceEmb_ddbar_holBar e θ (B'.L η₀') (B'.L (embedIdx hηn m)) B'.r1 u
            hLj_sm hLm_sm htang_η htang_m
            ((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn B'.r1_def.smooth)
          change CVField.ddbar (cplx ((Dθ θ).r ⟨0, hη0⟩))
              (CVField.ofHol ((Dθ θ).L η₀)) (CVField.ofBar ((Dθ θ).L m)) u =
            CVField.ddbar (cplx B'.r1) (CVField.ofHol (B'.L η₀'))
              (CVField.ofBar (B'.L (embedIdx hηn m))) (ι θ u) at hdd
          rw [hdd]
          exact hT'.2.1 (embedIdx hηn m) hm1 hmp (ι θ u) (Set.mem_univ _)
        · have hsm_rk : ContDiffOn ℝ ∞ (cplx (B'.r (embedIdx hηn k))) Set.univ :=
            (Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
              (B'.rk_smooth (embedIdx hηn k) hk1 (by dsimp [embedIdx]; omega))
          have happ := sliceEmb_apply_hol e θ (B'.L η₀') (B'.r (embedIdx hηn k)) u
            hLj_sm htang_η hsm_rk
          change ((Dθ θ).L η₀).apply (cplx ((Dθ θ).r k)) u =
            (B'.L η₀').apply (cplx (B'.r (embedIdx hηn k))) (ι θ u) at happ
          rw [happ]
          exact hT'.2.2 (embedIdx hηn k) hk1 hkη1 (ι θ u) (Set.mem_univ _)
      have hw_len_θ : 3 ≤ ((Dθ θ).w η₀).length := by
        simpa [Dθ, sliceDθ, projWord] using hlen_η
      have hw_ord_θ : ((Dθ θ).w η₀).IsOrdered := by
        dsimp only [Dθ, sliceDθ, Word.IsOrdered, projWord]
        rw [_root_.List.map_map, _root_.List.pairwise_map]
        have hsub : ((B'.w η₀').map Prod.fst).Pairwise (· ≥ ·) := hord_η
        rw [_root_.List.pairwise_iff_getElem] at hsub ⊢
        intro a b ha hb hab
        have ha' : a < (B'.w η₀').length := by simpa using ha
        have hb' : b < (B'.w η₀').length := by simpa using hb
        have hlt_a : (B'.w η₀')[a].1.val < η := hw_lt_η _ (List.getElem_mem _)
        have hlt_b : (B'.w η₀')[b].1.val < η := hw_lt_η _ (List.getElem_mem _)
        have hrel := hsub a b (by simpa using ha') (by simpa using hb') hab
        simp only [Function.comp_apply, List.getElem_map] at hrel ⊢
        change Fin.val (if hk : (B'.w η₀')[b].1.val < η then ⟨_, hk⟩ else ⟨0, hη0⟩) ≤
          Fin.val (if hk : (B'.w η₀')[a].1.val < η then ⟨_, hk⟩ else ⟨0, hη0⟩)
        simp [hlt_a, hlt_b]
        exact hrel
      have hlow_eq : ((Dθ θ).w η₀).lowerWeightSum p η₀ (Dθ θ).c =
          (B'.w η₀').lowerWeightSum p η₀' B'.c := by
        unfold Word.lowerWeightSum
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => embedIdx hηn i) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by simpa [embedIdx] using congrArg Fin.val heq)
        · intro k hk
          have hkj := (Finset.mem_filter.mp hk).2.2
          exact ⟨⟨k.val, lt_trans hkj hη₀'_bounds.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩
        · intro i _
          dsimp only [Dθ, sliceDθ]
          rw [hcount_proj _ hw_lt_η i]
      have hw_adm_θ : ((Dθ θ).w η₀).IsAdmissible p η₀ (Dθ θ).c := by
        refine ⟨⟨by simpa [Dθ, sliceDθ, projWord] using (show 2 ≤ (B'.w η₀').length by omega),
            fun x hx => ?_⟩, ?_, ?_⟩
        · rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy_lt := hw_lt_η y hy
          have hyr := hadm_η.1.2 y hy
          have hyr2 : y.1.val ≤ η₀.val := hyr.2
          simp [hy_lt, hyr.1, hyr2]
        · dsimp only [Dθ, sliceDθ]
          rw [hcount_proj _ hw_lt_η η₀]
          exact hadm_η.2.1
        · rw [hlow_eq]
          exact hadm_η.2.2
      have hw_cval_θ : ((Dθ θ).w η₀).cVal p η₀ (Dθ θ).c = (Dθ θ).c η₀ := by
        unfold Word.cVal
        rw [hlow_eq]
        dsimp only [Dθ, sliceDθ]
        rw [hcount_proj _ hw_lt_η η₀]
        exact hcval_η
      have hsl_word_η : ∀ (w' : Word n), 2 ≤ w'.length → (∀ x ∈ w', 1 ≤ x.1.val ∧ x.1.val < η) →
          ∀ u : Cn η,
            evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
              (Word.realize (Dθ θ).L (projWord hη0 w')) u =
            evalListD (cplx B'.r1) (Word.realize B'.L w') (ι θ u) := by
        intro w' _ hw'_range u
        have hlift : liftWord hηn (projWord hη0 w') = w' :=
          hproj_lift w' fun x hx => (hw'_range x hx).2
        have hsl := sliceEmb_evalListD e θ B'.L B'.r1 w' u
          (fun x hx => B'.Lj_smooth x.1 (hw'_range x hx).1 (hw'_range x hx).2)
          (fun x hx => hslice_tang (B'.L x.1) (hB'_tang x.1 (hw'_range x hx).1 (hw'_range x hx).2))
          ((Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn B'.r1_def.smooth)
        have hmap_eq : (Word.realize B'.L w').map (fun Z => sliceCVF e Z θ) =
            Word.realize (Dθ θ).L (projWord hη0 w') := by
          conv_lhs => rw [← hlift]
          exact hrealize_lift (projWord hη0 w')
        rw [hmap_eq] at hsl
        exact hsl
      have heval_θ : evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (Word.realize (Dθ θ).L ((Dθ θ).w η₀)) 0 ≠ 0 := by
        change evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
          (Word.realize (Dθ θ).L (projWord hη0 (B'.w (embedIdx hηn η₀)))) 0 ≠ 0
        rw [hsl_word_η (B'.w η₀') (by omega)
          (fun x hx => ⟨by have := (hadm_η.1.2 x hx).1; omega, hw_lt_η x hx⟩) 0]
        let Ls := Word.realize B'.L (B'.w η₀')
        have hLs_len : 2 ≤ Ls.length := by simp [Ls, Word.length_realize]; omega
        let idx : Fin Ls.length → Fin n := fun i =>
          ((B'.w η₀').get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
        have hidx_props : ∀ i : Fin Ls.length, 1 ≤ (idx i).val ∧ (idx i).val < η ∧
            (Ls.get i = CVField.ofHol (B'.L (idx i)) ∨
              Ls.get i = CVField.ofBar (B'.L (idx i))) := by
          intro i
          have hi_len : i.val < (B'.w η₀').length := by
            simpa [Ls, Word.length_realize] using i.isLt
          have hmem : (B'.w η₀').get ⟨i.val, hi_len⟩ ∈ B'.w η₀' := _root_.List.get_mem _ _
          have hr := hadm_η.1.2 _ hmem
          refine ⟨by dsimp only [idx]; have := hr.1; omega,
            by dsimp only [idx]; exact lt_of_le_of_lt hr.2 hη₀'_bounds.2, ?_⟩
          have hget : Ls.get i =
              (if ((B'.w η₀').get ⟨i.val, hi_len⟩).2 then
                CVField.ofBar (B'.L (idx i))
              else CVField.ofHol (B'.L (idx i))) := by
            rw [_root_.List.get_eq_getElem]
            simp only [Ls, Word.realize, idx, _root_.List.get_eq_getElem, _root_.List.getElem_map]
          cases hb : ((B'.w η₀').get ⟨i.val, hi_len⟩).2
          · rw [hb] at hget
            exact Or.inl (by simpa only [Bool.false_eq_true, ↓reduceIte] using hget)
          · rw [hb] at hget
            exact Or.inr (by simpa only [↓reduceIte] using hget)
        have hsum_idx : (∑ i : Fin Ls.length, Λ.recip (idx i)) = 1 := by
          have hlen_eq : Ls.length = (B'.w η₀').length := Word.length_realize _ _
          have hleft : (∑ i : Fin Ls.length, Λ.recip (idx i)) =
              ∑ i : Fin (B'.w η₀').length, Λ.recip ((B'.w η₀').get i).1 :=
            Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun _ => rfl
          rw [hleft]
          have hrec : ∀ w0 : Word n, (∀ x ∈ w0, p + 1 ≤ x.1.val ∧ x.1.val ≤ η₀'.val) →
              (∑ i : Fin w0.length, Λ.recip (w0.get i).1) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ η₀'.val),
                  (w0.countIdx k : ℝ) * Λ.recip k := by
            intro w0 hw0
            induction w0 with
            | nil => simp [Word.countIdx]
            | cons xb tl ih =>
              have hxb := hw0 xb (by simp)
              have hxb_mem : xb.1 ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ η₀'.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb.1, hxb.2⟩
              dsimp only [_root_.List.length_cons]
              rw [Fin.sum_univ_succ]
              simp only [_root_.List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ]
              have ih' := ih fun y hy => hw0 y (by simp [hy])
              simp only [_root_.List.get_eq_getElem] at ih'
              rw [ih']
              have hcnt_step : ∀ k : Fin n,
                  (Word.countIdx (xb :: tl) k : ℝ) =
                    (if k = xb.1 then 1 else 0) + (Word.countIdx tl k : ℝ) :=
                word_countIdx_cons xb tl
              simp only [hcnt_step, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
                Finset.sum_ite_eq', hxb_mem, ↓reduceIte]
          rw [hrec (B'.w η₀') fun x hx => hadm_η.1.2 x hx]
          have hadd1 := Word.lowerWeightSum_add_div_cVal_eq_one hadm_η
          rw [hcval_η] at hadd1
          have hset : Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ η₀'.val) =
              insert η₀' (Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η₀'.val)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hk1, hkη⟩
              rcases eq_or_lt_of_le hkη with heq | hlt
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr ⟨hk1, hlt⟩
            · rintro (rfl | ⟨hk1, hlt⟩)
              · exact ⟨hη₀'_bounds.1, le_rfl⟩
              · exact ⟨hk1, le_of_lt hlt⟩
          have hnot : η₀' ∉ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η₀'.val) := by
            simp
          rw [hset, Finset.sum_insert hnot, add_comm]
          have hlow_eq' : (B'.w η₀').lowerWeightSum p η₀' B'.c =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η₀'.val),
                ((B'.w η₀').countIdx k : ℝ) * Λ.recip k := by
            unfold Word.lowerWeightSum
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 := (Finset.mem_filter.mp hk).2.1
            have hkη := lt_trans (Finset.mem_filter.mp hk).2.2 hη₀'_bounds.2
            rw [c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm hk1 hkη,
              div_eq_mul_inv]
            simp [Weight.toRealTuple]
          have hlast_eq : ((B'.w η₀').countIdx η₀' : ℝ) / B'.c η₀' =
              ((B'.w η₀').countIdx η₀' : ℝ) * Λ.recip η₀' := by
            rw [c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm
              hη₀'_bounds.1 hη₀'_bounds.2, div_eq_mul_inv]
            simp [Weight.toRealTuple]
          rw [← hlow_eq', ← hlast_eq]
          exact hadd1
        rw [(hsc.2.2.2.1 Ls hLs_len idx hidx_props).1 hsum_idx (ι θ 0)]
        exact heval_η
      have hcstar_eq : ((Dθ θ).c η₀ : WithTop ℝ) = (Dθ θ).cStar Set.univ p (η - 1) 0 := by
        have hc_eq_lam : ((Dθ θ).c η₀ : WithTop ℝ) = Λη η₀ := by
          change ((B'.c η₀' : ℝ) : WithTop ℝ) = Λη η₀
          rw [c_eq_toRealTuple_of_commutatorMultitypeV h_std.isFinite hB'_comm
            hη₀'_bounds.1 hη₀'_bounds.2,
            Λ.coe_toRealTuple_of_ne_top (h_std.isFinite η₀')]
          exact (prefixWeight_apply_of_lt Λ η₀ (lt_trans η₀.isLt h_hv)).symm
        have hle1 : (Dθ θ).cStar Set.univ p (η - 1) 0 ≤ ((Dθ θ).c η₀ : WithTop ℝ) := by
          let g : GermConvention η Set.univ 0 :=
            { nhd := Set.univ
              field := (Dθ θ).L η₀
              isOpen_nhd := isOpen_univ
              mem_nhd := Set.mem_univ 0
              nhd_subset := Set.Subset.rfl
              smooth_field := (hB4 θ).2.1 η₀ (by dsimp [η₀]; omega) }
          have hg_sec : (Dθ θ).IsSectionT Set.univ p (η - 1) hη0 0 g := hT
          have hreal_self : Word.realizeWith (Dθ θ).L η₀ g.field ((Dθ θ).w η₀) =
              Word.realize (Dθ θ).L ((Dθ θ).w η₀) :=
            Word.realizeWith_self (Dθ θ).L η₀ ((Dθ θ).w η₀)
          have hle_w := BoundaryData.cStar_le_of_witness (Dθ θ) hη0 (by omega : η - 1 < η)
            hw_ord_θ hw_adm_θ hg_sec (by rw [hreal_self]; exact heval_θ)
          rw [hw_cval_θ] at hle_w
          exact hle_w
        exact le_antisymm (hc_eq_lam ▸ hBp_cstar') hle1
      have hrj_θ : ∀ u ∈ Set.univ, (Dθ θ).r η₀ u = realPartChoice ((Dθ θ).useIm η₀)
          (evalListD (cplx ((Dθ θ).r ⟨0, hη0⟩))
            (Word.realize (Dθ θ).L ((Dθ θ).w η₀).tail) u) := by
        intro u _
        have htail_eq : ((Dθ θ).w η₀).tail = projWord hη0 (B'.w η₀').tail :=
          projWord_tail hη0 _
        have htail_len : 2 ≤ (B'.w η₀').tail.length := by
          rw [_root_.List.length_tail]; omega
        rw [htail_eq, hsl_word_η (B'.w η₀').tail htail_len
          (fun x hx => by
            have hx' := _root_.List.mem_of_mem_tail hx
            exact ⟨by have := (hadm_η.1.2 x hx').1; omega, hw_lt_η x hx'⟩) u]
        exact B'.bs2_d η₀' hη₀'_bounds.1 hη₀'_bounds.2 (ι θ u) (Set.mem_univ _)
      have hpivot_θ : ((Dθ θ).L η₀).apply (cplx ((Dθ θ).r η₀)) 0 ≠ 0 := by
        have hsm_rη : ContDiffOn ℝ ∞ (cplx (B'.r η₀')) Set.univ :=
          (Complex.ofRealCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
            (B'.rk_smooth η₀' hη₀'_bounds.1 hη₀'_bounds.2)
        have happ := sliceEmb_apply_hol e θ (B'.L η₀') (B'.r η₀') 0
          (B'.Lj_smooth η₀' (by omega) hη₀'_bounds.2)
          (hslice_tang _ (hB'_tang η₀' (by omega) hη₀'_bounds.2)) hsm_rη
        change ((Dθ θ).L η₀).apply (cplx ((Dθ θ).r η₀)) 0 =
          (B'.L η₀').apply (cplx (B'.r η₀')) (ι θ 0) at happ
        rw [happ, (hsc.2.1 η₀' hη₀'_bounds.1 hη₀'_bounds.2).2 (ι θ 0)]
        exact (hsc.2.1 η₀' hη₀'_bounds.1 hη₀'_bounds.2).1
      exact ⟨hT, hw_len_θ, hw_ord_θ, hw_adm_θ, hw_cval_θ, heval_θ, hcstar_eq, hrj_θ, hpivot_θ⟩
    have hB4θ := hB4 θ
    let Bθ : BoundarySystem η Set.univ 0 p η :=
      { toBoundaryData := Dθ θ
        hn := hη0
        hpv := by omega
        hvn := le_rfl
        hz₀ := Set.mem_univ 0
        r1_def := by
          have h0 : B_prev.r1 = (Dθ θ).r ⟨0, hη0⟩ := by
            change B_prev.toBoundaryData.r ⟨0, B_prev.hn⟩ = (Dθ θ).r ⟨0, hη0⟩
            rw [hBp_data]
          rw [← h0]; exact B_prev.r1_def
        r1_zero := by
          have h0 : B_prev.r1 = (Dθ θ).r ⟨0, hη0⟩ := by
            change B_prev.toBoundaryData.r ⟨0, B_prev.hn⟩ = (Dθ θ).r ⟨0, hη0⟩
            rw [hBp_data]
          rw [← h0]; exact B_prev.r1_zero
        rank_eq := by
          have h0 : B_prev.r1 = (Dθ θ).r ⟨0, hη0⟩ := by
            change B_prev.toBoundaryData.r ⟨0, B_prev.hn⟩ = (Dθ θ).r ⟨0, hη0⟩
            rw [hBp_data]
          rw [← h0]; exact B_prev.rank_eq
        rk_smooth := fun k hk1 hkη => hB4θ.1 k hk1 hkη
        Lj_smooth := fun j hj1 _ => hB4θ.2.1 j hj1
        ck_pos := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have hc := B_prev.ck_pos k hk1 hkη1
            rwa [hBp_data] at hc
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact B'.ck_pos η₀' hη₀'_bounds.1 hη₀'_bounds.2
        bs1_tang := fun j hj1 hjp z hz => by
          have := B_prev.bs1_tang j hj1 hjp z hz
          rwa [hBp_data] at this
        bs1_inv := by
          have hinv := B_prev.bs1_inv
          change IsUnit (Matrix.of fun i j : Fin p =>
            CVField.ddbar (cplx (B_prev.toBoundaryData.r ⟨0, B_prev.hn⟩))
              (CVField.ofHol (B_prev.toBoundaryData.L ⟨i.val + 1, by have := B_prev.hpv; have := B_prev.hvn; omega⟩))
              (CVField.ofBar (B_prev.toBoundaryData.L ⟨j.val + 1, by have := B_prev.hpv; have := B_prev.hvn; omega⟩)) 0).det at hinv
          rwa [hBp_data] at hinv
        bs2_a := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have := B_prev.bs2_a k hk1 hkη1
            rwa [hBp_data] at this
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact hB_η_props.1
        bs2_b := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have := B_prev.bs2_b k hk1 hkη1
            rwa [hBp_data] at this
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact ⟨hB_η_props.2.1, hB_η_props.2.2.1, hB_η_props.2.2.2.1,
              hB_η_props.2.2.2.2.1, hB_η_props.2.2.2.2.2.1⟩
        bs2_c := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have := B_prev.bs2_c k hk1 hkη1
            rwa [hBp_data] at this
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact hB_η_props.2.2.2.2.2.2.1
        bs2_d := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have := B_prev.bs2_d k hk1 hkη1
            rwa [hBp_data] at this
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact hB_η_props.2.2.2.2.2.2.2.1
        bs2_e := fun k hk1 hkη => by
          by_cases hkη1 : k.val < η - 1
          · have := B_prev.bs2_e k hk1 hkη1
            rwa [hBp_data] at this
          · have hk_eq : k = η₀ := Fin.ext (by dsimp [η₀]; omega)
            rw [hk_eq]
            exact hB_η_props.2.2.2.2.2.2.2.2 }
    refine ⟨Bθ, rfl, ?_⟩
    apply WeightTuple.ext
    intro i
    rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt Λη i i.isLt]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hη0⟩ from Fin.ext hi0, commutatorEntry_zero, hB5_0]
    · by_cases hip : i.val ≤ p
      · rw [commutatorEntry_of_le_p Bθ (Nat.pos_of_ne_zero hi0) hip,
          hB5_2 i (Nat.pos_of_ne_zero hi0) hip]
      · have hi1 : p + 1 ≤ i.val := by omega
        rw [commutatorEntry_of_between Bθ i hi1 i.isLt]
        change ((Dθ θ).c i : WithTop ℝ) = Λη i
        rw [hB4θ.2.2 i hi1 i.isLt, Λη.coe_toRealTuple_of_ne_top (hB5_std.isFinite i)]
  have stepB12 :
      ∃ κ : ℕ, p + 1 ≤ κ ∧ κ ≤ η - 1 ∧
        (∀ i : Fin η, κ ≤ i.val → Λη i = Λη ⟨η - 1, by omega⟩) ∧
        (∀ θ : Cn (n - η), (Dθ θ).IsSystemAt Set.univ 0 p κ ∧
          Λη ⟨η - 1, by omega⟩ ≤ (Dθ θ).cStar Set.univ p κ 0) := by
    let S : Finset (Fin η) := Finset.univ.filter fun i : Fin η =>
      p ≤ i.val ∧ i.val < η - 1 ∧ Λη i < Λη ⟨η - 1, by omega⟩
    have hp_mem : ⟨p, by omega⟩ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega, ?_⟩
      have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λη ⟨η - 1, by omega⟩ :=
        hB5_3 ⟨η - 1, by omega⟩ (by dsimp; omega)
      by_cases hp0 : p = 0
      · have h1 : Λη ⟨p, by omega⟩ = 1 := by
          convert hB5_0 using 2; exact Fin.ext hp0
        rw [h1]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) h3
      · have h2 : Λη ⟨p, by omega⟩ = 2 :=
          hB5_2 ⟨p, by omega⟩ (Nat.pos_of_ne_zero hp0) le_rfl
        rw [h2]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) h3
    let m : Fin η := S.max' ⟨⟨p, by omega⟩, hp_mem⟩
    have hm_mem := Finset.mem_filter.mp (S.max'_mem ⟨⟨p, by omega⟩, hp_mem⟩)
    let κ : ℕ := m.val + 1
    have hpκ : p + 1 ≤ κ := by dsimp [κ]; omega
    have hκη : κ ≤ η - 1 := by dsimp [κ]; omega
    have htail_eq : ∀ i : Fin η, κ ≤ i.val → Λη i = Λη ⟨η - 1, by omega⟩ := by
      intro i hi
      by_cases hi1 : i.val = η - 1
      · exact congrArg Λη (Fin.ext hi1)
      · have hi_lt : i.val < η - 1 := by omega
        have hi_not_S : i ∉ S := fun hmem => by
          have hle := Finset.le_max' S i hmem
          change i.val ≤ m.val at hle
          dsimp [κ] at hi
          omega
        have hnot_lt : ¬ Λη i < Λη ⟨η - 1, by omega⟩ := fun hlt =>
          hi_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [κ] at hi; omega, hi_lt, hlt⟩)
        exact le_antisymm (Λη.mono (show i ≤ ⟨η - 1, by omega⟩ from by change i.val ≤ η - 1; omega))
          (not_lt.mp hnot_lt)
    refine ⟨κ, hpκ, hκη, htail_eq, fun θ => ?_⟩
    obtain ⟨Bθ, hBθ_data, _⟩ := stepB11 θ
    have htrunc := (Bθ.trunc hpκ (by omega : κ ≤ η)).1
    have hsys : (Dθ θ).IsSystemAt Set.univ 0 p κ := by
      rcases htrunc with ⟨Bκ, hBκ_eq⟩
      exact ⟨Bκ, hBκ_eq.trans hBθ_data⟩
    refine ⟨hsys, ?_⟩
    have hbc := Bθ.bs2_c ⟨κ, by omega⟩ hpκ (by omega)
    rw [hBθ_data] at hbc
    rw [← hbc, ← htail_eq ⟨κ, by omega⟩ le_rfl]
    have hceq := (hB4 θ).2.2 ⟨κ, by omega⟩ hpκ (by omega)
    rw [hceq, Λη.coe_toRealTuple_of_ne_top (hB5_std.isFinite ⟨κ, by omega⟩)]
  have stepB13 : ∀ θ : Cn (n - η), cplx ((Dθ θ).r ⟨0, hη0⟩) ∈ Aclass Λη.recip 1 := by
    obtain ⟨κ, hpκ, hκη, htail_eq, hsys_κ⟩ := stepB12
    let ε : ℝ := Λ.toRealTuple ⟨η, h_hv⟩
    have hε_pos : 0 < ε := by
      have h1 := Λ.one_le_toRealTuple (h_std.isFinite ⟨η, h_hv⟩)
      linarith
    let lam : ℝ := Λη.toRealTuple ⟨η - 1, by omega⟩
    have hlam_ge : Λη.toRealTuple ⟨κ - 1, by omega⟩ ≤ lam :=
      (W2.isCnWeight_toRealTuple hB5_std.isFinite).2
        (show (⟨κ - 1, by omega⟩ : Fin η) ≤ ⟨η - 1, by omega⟩ from by change κ - 1 ≤ η - 1; omega)
    have hΛη_eq : ∀ i : Fin η, Λη i = if i.val < κ then Λη i else (lam : WithTop ℝ) := by
      intro i
      by_cases hi : i.val < κ
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rw [htail_eq i (not_lt.mp hi), ← Λη.coe_toRealTuple_of_ne_top (hB5_std.isFinite _)]
    have hι_joint : ContDiff ℝ ∞ (fun x : Cn η × Cn (n - η) => ι x.2 x.1) :=
      sliceEmb_joint_cd e
    let projCLM : Cn n →L[ℂ] Cn η :=
      ({ toFun := fun v => Cn.mk fun i : Fin η => v (e (Sum.inl i))
         map_add' := fun _ _ => by apply Cn.ext; intro i; rfl
         map_smul' := fun _ _ => by apply Cn.ext; intro i; rfl } : Cn n →ₗ[ℂ] Cn η).toContinuousLinearMap
    let F : ParamFamily η (n - η) p κ :=
      { r := fun k x => B'.r (embedIdx hηn k) (ι x.2 x.1)
        L := fun j x => sliceVF e (B'.L (embedIdx hηn j)) x.2 x.1
        c := fun _ k => B'.c (embedIdx hηn k)
        w := fun _ j => projWord hη0 (B'.w (embedIdx hηn j))
        useIm := fun _ j => B'.useIm (embedIdx hηn j)
        hn := hη0
        hpv := hpκ
        hvn := by omega
        r1_smooth := (contDiffOn_univ.mp B'.r1_def.smooth).comp hι_joint
        rk_smooth := fun k hk1 hkκ =>
          (contDiffOn_univ.mp (B'.rk_smooth (embedIdx hηn k) hk1 (by dsimp [embedIdx]; omega))).comp
            hι_joint
        Lj_smooth := fun j hj1 hjκ =>
          (projCLM.restrictScalars ℝ).contDiff.comp
            ((contDiffOn_univ.mp (B'.Lj_smooth (embedIdx hηn j) hj1 (by dsimp [embedIdx]; omega))).comp
              hι_joint)
        slice_isSystem := fun θ => (hsys_κ θ).1 }
    have hhom_param : F ∈ HomogParamFamily η (n - η) p κ Λη.recip ε := by
      have hhom' := (isHomogRelativeTo_univ_iff Λ B').mp hB'_hom.2
      let reidx : Poly (Fin n) → Poly (Fin η ⊕ Fin (n - η)) :=
        MvPolynomial.rename (Equiv.sumCongr e.symm e.symm)
      have hreidx_fn : ∀ (P : Poly (Fin n)) (u : Cn η) (θ : Cn (n - η)),
          Poly.toFnParam (reidx P) (u, θ) = Poly.toFn P (ι θ u) := by
        intro P u θ
        simp only [Poly.toFnParam, Poly.toFn, Poly.zeval, reidx, MvPolynomial.eval_rename]
        refine congrArg (fun f => MvPolynomial.eval f P) (funext fun s => ?_)
        rcases s with k | k
        · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, ι, sliceEmb]
          cases h : e.symm k <;> simp [h]
        · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, ι, sliceEmb]
          cases h : e.symm k <;> simp [h]
      have hreidx_hom : ∀ (P : Poly (Fin n)) (t : ℝ),
          P ∈ Hclass Λ.recip t → reidx P ∈ HclassParam (N := n - η) Λη.recip ε t := by
        intro P t hP
        change MvPolynomial.IsWeightedHomogeneous (Sum.elim (paramWt Λη.recip ε) (paramWt Λη.recip ε))
          (MvPolynomial.rename (Equiv.sumCongr e.symm e.symm) P) t
        have hwt_one : ∀ k : Fin n, paramWt Λη.recip ε (e.symm k) = Λ.recip k := by
          intro k
          cases hk' : e.symm k with
          | inl i =>
            have hk_eq : k = e (Sum.inl i) := e.symm_apply_eq.mp hk'
            rw [hk_eq, splitEquiv_inl]
            simp only [paramWt, Sum.elim_inl, Λη, Weight.recip]
            rw [prefixWeight_apply_of_lt Λ i (lt_trans i.isLt h_hv)]
            rfl
          | inr b =>
            have hk_eq : k = e (Sum.inr b) := e.symm_apply_eq.mp hk'
            have hkη : η ≤ k.val := by rw [hk_eq, splitEquiv_inr_val hηn b]; omega
            simp only [paramWt, Sum.elim_inr, one_div]
            have hε_eq : ε⁻¹ = Λ.recip ⟨η, h_hv⟩ := by
              simp [ε, Weight.toRealTuple, Weight.recip]
            rw [hε_eq, Weight.recip_apply, Weight.recip_apply,
              h_gamma k ⟨η, h_hv⟩ (by omega) (by dsimp; omega)]
        have hwt_eq : ∀ s : Fin n ⊕ Fin n,
            Sum.elim (paramWt Λη.recip ε) (paramWt Λη.recip ε) (Equiv.sumCongr e.symm e.symm s) =
              Sum.elim Λ.recip Λ.recip s := fun s => by
          rcases s with k | k <;> simp [hwt_one k]
        exact isWeightedHomogeneous_rename_equiv (Equiv.sumCongr e.symm e.symm)
          (Sum.elim Λ.recip Λ.recip) (Sum.elim (paramWt Λη.recip ε) (paramWt Λη.recip ε))
          hwt_eq hP
      refine ⟨?_, fun k hk1 hkκ => ?_, fun k hk1 hkκ j => ?_⟩
      · obtain ⟨P, hP_hom, hP_fn⟩ := hhom'.1
        have hrec0 : Λη.recip ⟨0, hη0⟩ = Λ.recip ⟨0, B'.hn⟩ := by
          simp only [Λη, Weight.recip]
          rw [prefixWeight_apply_of_lt Λ ⟨0, hη0⟩ (lt_trans hη0 h_hv)]
        refine ⟨reidx P, hrec0 ▸ hreidx_hom P _ hP_hom, ?_⟩
        funext ⟨u, θ⟩
        rw [hreidx_fn]
        exact congrFun hP_fn (ι θ u)
      · obtain ⟨P, hP_hom, hP_fn⟩ := hhom'.2.1 (embedIdx hηn k) hk1 (by dsimp [embedIdx]; omega)
        have hreck : Λη.recip k = Λ.recip (embedIdx hηn k) := by
          simp only [Λη, Weight.recip, embedIdx]
          rw [prefixWeight_apply_of_lt Λ k (lt_trans k.isLt h_hv)]
        refine ⟨reidx P, hreck ▸ hreidx_hom P _ hP_hom, ?_⟩
        funext ⟨u, θ⟩
        rw [hreidx_fn]
        exact congrFun hP_fn (ι θ u)
      · obtain ⟨P, hP_hom, hP_fn⟩ := hhom'.2.2 (embedIdx hηn k) hk1 (by dsimp [embedIdx]; omega) (embedIdx hηn j)
        have hreck : Λη.recip k = Λ.recip (embedIdx hηn k) := by
          simp only [Λη, Weight.recip, embedIdx]
          rw [prefixWeight_apply_of_lt Λ k (lt_trans k.isLt h_hv)]
        have hrecj : Λη.recip j = Λ.recip (embedIdx hηn j) := by
          simp only [Λη, Weight.recip, embedIdx]
          rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h_hv)]
        refine ⟨reidx P, hrecj ▸ hreck ▸ hreidx_hom P _ hP_hom, ?_⟩
        funext ⟨u, θ⟩
        rw [hreidx_fn]
        have hL_coeff : F.L k (u, θ) j = (B'.L (embedIdx hηn k)).coeff (embedIdx hηn j) (ι θ u) := by
          change sliceVF e (B'.L (embedIdx hηn k)) θ u j = _
          simp [sliceVF]
          rfl
        rw [hL_coeff]
        exact congrFun hP_fn (ι θ u)
    have hnorm_param : F.IsNormalized := by
      let emb' : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
      let emb'' : Fin (n - η) ↪ Fin n :=
        ⟨fun b => ⟨η + b.val, by have := h_hv; have := b.isLt; omega⟩, fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp at this; omega)⟩
      have hDisj : Disjoint (Set.range emb') (Set.range emb'') := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, _⟩
        exact Fin.elim0 a
      have hnl := (normalizedLinear h_hv Λ h_std h_gamma B' hB'_hom hB'_norm).2
        0 (n - η) emb' emb'' (fun a => Fin.elim0 a)
        (fun b => by change η ≤ η + b.val; omega) hDisj
      have hembed_eq : ∀ (u : Cn (η + 0)) (θ : Cn (n - η)),
          ((∑ i : Fin η, u ⟨i.val, Nat.lt_add_right 0 i.isLt⟩ • Cn.e ⟨i.val, lt_trans i.isLt h_hv⟩) +
            (∑ a : Fin 0, u ⟨η + a.val, Nat.add_lt_add_left a.isLt η⟩ • Cn.e (emb' a)) +
            (∑ b : Fin (n - η), θ b • Cn.e (emb'' b))) = ι θ u := by
        intro u θ
        apply Cn.ext
        intro k
        simp only [Fin.sum_univ_zero, add_zero, PiLp.add_apply, cn_sum_apply]
        by_cases hk : k.val < η
        · have h1 : (∑ i : Fin η, (u ⟨i.val, Nat.lt_add_right 0 i.isLt⟩ •
              (Cn.e ⟨i.val, lt_trans i.isLt h_hv⟩ : Cn n)).ofLp k) = u ⟨k.val, hk⟩ := by
            rw [Finset.sum_eq_single (⟨k.val, hk⟩ : Fin η)]
            · simp
            · intro i _ hi
              have hne : (⟨i.val, lt_trans i.isLt h_hv⟩ : Fin n) ≠ k := fun h0 => by
                have hv : i.val = k.val := congrArg Fin.val h0
                exact hi (Fin.ext hv)
              simp [hne]
            · intro hm0; exact absurd (Finset.mem_univ _) hm0
          have h2 : (∑ b : Fin (n - η), (θ b • (Cn.e (emb'' b) : Cn n)).ofLp k) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : emb'' b ≠ k := fun h0 => by
              have h0' : η + b.val = k.val := congrArg Fin.val h0
              omega
            simp [hne]
          rw [h1, h2, add_zero]
          dsimp [ι, sliceEmb]
          rw [splitEquiv_symm_lt hηn hk]
          rfl
        · have hk_ge : η ≤ k.val := Nat.le_of_not_lt hk
          have h1 : (∑ i : Fin η, (u ⟨i.val, Nat.lt_add_right 0 i.isLt⟩ •
              (Cn.e ⟨i.val, lt_trans i.isLt h_hv⟩ : Cn n)).ofLp k) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : (⟨i.val, lt_trans i.isLt h_hv⟩ : Fin n) ≠ k := fun h0 => by
              have := congrArg Fin.val h0; dsimp at this; omega
            simp [hne]
          let b₀ : Fin (n - η) := ⟨k.val - η, by have := h_hv; have := k.isLt; omega⟩
          have hb₀ : emb'' b₀ = k := Fin.ext (by change η + (k.val - η) = k.val; omega)
          have h2 : (∑ b : Fin (n - η), (θ b • (Cn.e (emb'' b) : Cn n)).ofLp k) = θ b₀ := by
            rw [Finset.sum_eq_single b₀]
            · simp [hb₀]
            · intro b _ hb
              have hne : emb'' b ≠ k := fun h0 => hb (emb''.injective (h0.trans hb₀.symm))
              simp [hne]
            · intro hm0; exact absurd (Finset.mem_univ b₀) hm0
          rw [h1, zero_add, h2]
          have he_symm_ge : e.symm k = Sum.inr b₀ := by
            refine e.symm_apply_eq.mpr ?_
            apply Fin.ext
            rw [splitEquiv_inr_val hηn b₀]
            dsimp [b₀]
            omega
          dsimp [ι, sliceEmb]
          rw [he_symm_ge]
          rfl
      let F_η : ParamData (η + 0) (n - η) := F.toParamData
      have hF_η_norm : IsNormalizedParam p η F_η := by
        refine hnl.1 F_η fun k hk u θ => ?_
        change B'.r (embedIdx hηn k) (ι θ u) = _
        rw [← hembed_eq u θ]
        rfl
      obtain ⟨W_η⟩ := hF_η_norm
      exact ⟨{
        hpv := hpκ
        hvn := by omega
        f := W_η.f
        noPure := fun i hi => W_η.noPure i (by omega)
        dep_base := W_η.dep_base
        eq_rk := fun k hk1 hkκ => W_η.eq_rk k hk1 (by omega)
        eq_r1 := W_η.eq_r1
      }⟩
    have hpsh_param : IsPshParam (F.r ⟨0, F.hn⟩) :=
      sliceEmb_pshParam e hB'_psh
    have h64_hyp : Thm64Hyp p κ Λη ε F lam Λη :=
      { hv := by omega
        isStandard := hB5_std
        eps_pos := hε_pos
        isHomog := hhom_param
        lam_ge := hlam_ge
        Λ_eq := hΛη_eq
        slice_commutator := fun θ => by
          apply WeightTuple.ext
          intro i
          rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt Λη i (lt_of_lt_of_le i.isLt (by omega))]
          by_cases hi0 : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, commutatorEntry_zero, hB5_0]
          · by_cases hip : i.val ≤ p
            · rw [commutatorEntry_of_le_p (F.slice θ) (Nat.pos_of_ne_zero hi0) hip,
                hB5_2 ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ (Nat.pos_of_ne_zero hi0) hip]
            · have hi1 : p + 1 ≤ i.val := by omega
              have hiκ : i.val < κ := i.isLt
              have hlt : i.val < η := lt_of_lt_of_le hiκ (by omega)
              rw [commutatorEntry_of_between (F.slice θ) ⟨i.val, hlt⟩ hi1 hiκ]
              change ((Dθ θ).c ⟨i.val, hlt⟩ : WithTop ℝ) = Λη ⟨i.val, hlt⟩
              rw [(hB4 θ).2.2 ⟨i.val, hlt⟩ hi1 hlt, Λη.coe_toRealTuple_of_ne_top (hB5_std.isFinite _)]
        slice_cStar := fun θ => by
          have hle := (hsys_κ θ).2
          have heq_lam : (lam : WithTop ℝ) = Λη ⟨η - 1, by omega⟩ :=
            Λη.coe_toRealTuple_of_ne_top (hB5_std.isFinite _)
          rw [heq_lam]
          exact hle
        isNormalized := hnorm_param
        isPsh := hpsh_param }
    have h64_concl := h64 κ hpκ hκη Λη ε F lam Λη h64_hyp
    intro θ
    have hmem := (h64_concl θ).2.1
    have hrec0 : Λη.recip ⟨0, hη0⟩ = 1 := by
      rw [Weight.recip_apply, hB5_0, wtRecip_one]
    rw [hrec0] at hmem
    exact hmem
  exact ⟨stepB11, stepB13⟩

private theorem thm61level_partB_14_16 {p η n : ℕ} (hη0 : 0 < η) (hp1η : p + 1 ≤ η)
    {Λ : Weight n} {B B' : BoundarySystem n Set.univ 0 p η}
    (Ψ : Cn n ≃L[ℂ] Cn n)
    (hB'_pb : B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ)
    (h_hv : η < n) (h_std : IsStandardWeight p Λ) (h_gamma : Λ.InGammaNV (η + 1))
    (hB'_hom : B' ∈ HomogeneousSystem p η Λ)
    (hΨ_tf : ∀ {α : Type} (g : Cn n → α), IsTailFree η g ↔ IsTailFree η (g ∘ ⇑Ψ))
    (hB5_std : IsStandardWeight p (prefixWeight η Λ))
    (hB5_0 : (prefixWeight η Λ) ⟨0, hη0⟩ = 1)
    (hB5_2 : ∀ j : Fin η, 1 ≤ j.val → j.val ≤ p → (prefixWeight η Λ) j = 2)
    (hB5_3 : ∀ j : Fin η, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ (prefixWeight η Λ) j)
    (stepB11 : ∀ θ : Cn (n - η), ∃ Bθ : BoundarySystem η Set.univ 0 p η,
      Bθ.toBoundaryData = sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ ∧
      commutatorMultitypeV Bθ = (prefixWeight η Λ).prefixTuple η)
    (stepB13 : ∀ θ : Cn (n - η),
      cplx ((sliceDθ (le_of_lt h_hv) hη0 B'.toBoundaryData θ).r ⟨0, hη0⟩) ∈
        Aclass (prefixWeight η Λ).recip 1) :
    ∀ k : Fin n, IsActiveSystemIdx p η k → IsTailFree η (B.r k) := by
  let hηn : η ≤ n := le_of_lt h_hv
  let e := splitEquiv hηn
  let ι := sliceEmb e
  let Dθ := sliceDθ hηn hη0 B'.toBoundaryData
  let Λη := prefixWeight η Λ
  have stepB14 : ∀ (θ : Cn (n - η)) (k : Fin η), IsActiveSystemIdx p η k →
      cplx ((Dθ θ).r k) ∈ Aclass Λη.recip (Λη.recip k) := by
    intro θ k hk
    obtain ⟨Bθ, hBθ_data, hBθ_comm⟩ := stepB11 θ
    have hW_η : HypW p Λη :=
      ⟨hp1η, hB5_0, hB5_2, fun j hj => by
        have h1 := hB5_3 j hj
        exact_mod_cast h1⟩
    have hr1_A : cplx Bθ.r1 ∈ Aclass Λη.recip 1 := by
      have h0 : Bθ.r1 = (Dθ θ).r ⟨0, hη0⟩ := by
        change Bθ.toBoundaryData.r ⟨0, Bθ.hn⟩ = _
        rw [hBθ_data]
      rw [h0]
      exact stepB13 θ
    have hp36 := (prop36 Λη Bθ hW_η hr1_A hBθ_comm).1
    rcases hk with hk0 | ⟨hk1, hkη⟩
    · have hk_eq : k = ⟨0, hη0⟩ := Fin.ext hk0
      have hrec0 : Λη.recip ⟨0, hη0⟩ = 1 := by
        rw [Weight.recip_apply, hB5_0, wtRecip_one]
      rw [hk_eq, hrec0]
      exact stepB13 θ
    · have hA := hp36 k hk1 hkη
      have hrk : Bθ.r k = (Dθ θ).r k := congrArg (fun D => D.r k) hBθ_data
      rwa [hrk] at hA
  have stepB15 : ∀ k : Fin n, IsActiveSystemIdx p η k → IsTailFree η (B'.r k) := by
    intro k hk
    have hkη : k.val < η := by
      rcases hk with hk0 | ⟨_, hkη⟩
      · omega
      · exact hkη
    have hhom' := (isHomogRelativeTo_univ_iff Λ B').mp hB'_hom.2
    have hrk_H : cplx (B'.r k) ∈ HclassFn Λ.recip (Λ.recip k) := by
      rcases hk with hk0 | ⟨hk1, hkη'⟩
      · have hk_eq : k = ⟨0, B'.hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact hhom'.1
      · exact hhom'.2.1 k hk1 hkη'
    obtain ⟨P, hP_hom, hP_fn⟩ := hrk_H
    have hsum_dim : n = η + 0 + (n - η) := by omega
    let eqDim : Fin n ≃ Fin (η + 0 + (n - η)) :=
      e.symm.trans (Equiv.sumCongr (finCongr (by omega : η = η + 0)) (Equiv.refl _)) |>.trans
        finSumFinEquiv
    let F_poly : Poly (Fin (η + 0 + (n - η))) :=
      MvPolynomial.rename (Equiv.sumCongr eqDim eqDim) P
    have heqDim_inl : ∀ i : Fin η, eqDim (embedIdx hηn i) = ⟨i.val, by omega⟩ := by
      intro i
      dsimp [eqDim]
      rw [← splitEquiv_inl hηn i, e.symm_apply_apply]
      apply Fin.ext
      simp
    have heqDim_inr : ∀ b : Fin (n - η), eqDim (e (Sum.inr b)) = ⟨η + b.val, by omega⟩ := by
      intro b
      dsimp [eqDim]
      rw [e.symm_apply_apply]
      apply Fin.ext
      simp
    let μ : Fin η → ℝ := Λη.toRealTuple
    have hμ_pos : ∀ i : Fin η, 0 < μ i := fun i =>
      lt_of_lt_of_le zero_lt_one (Λη.one_le_toRealTuple (hB5_std.isFinite i))
    let ε : ℝ := Λ.toRealTuple ⟨η, h_hv⟩
    have hε_pos : 0 < ε :=
      lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (h_std.isFinite ⟨η, h_hv⟩))
    have hF_hom : F_poly ∈ Hclass (fun i : Fin (η + 0 + (n - η)) =>
        if hi : i.val < η then (μ ⟨i.val, hi⟩)⁻¹ else ε⁻¹) (Λ.recip k) := by
      change MvPolynomial.IsWeightedHomogeneous _ (MvPolynomial.rename (Equiv.sumCongr eqDim eqDim) P) _
      have hwt_one : ∀ m : Fin n,
          (if hi : (eqDim m).val < η then (μ ⟨(eqDim m).val, hi⟩)⁻¹ else ε⁻¹) =
            Λ.recip m := by
        intro m
        by_cases hm : m.val < η
        · have hm_eq : m = embedIdx hηn ⟨m.val, hm⟩ := Fin.ext rfl
          rw [hm_eq, heqDim_inl]
          simp only [hm, ↓reduceDIte, μ, Λη, Weight.toRealTuple, Weight.recip, inv_inv]
          rw [prefixWeight_apply_of_lt Λ ⟨m.val, hm⟩ (lt_trans hm h_hv)]
          rfl
        · obtain ⟨b, hb⟩ : ∃ b : Fin (n - η), m = e (Sum.inr b) := by
            cases hms : e.symm m with
            | inl i =>
              exfalso
              have h1 : m = e (Sum.inl i) := e.symm_apply_eq.mp hms
              rw [h1, splitEquiv_inl] at hm
              exact hm i.isLt
            | inr b => exact ⟨b, e.symm_apply_eq.mp hms⟩
          rw [hb, heqDim_inr]
          have hnot : ¬ η + b.val < η := by omega
          simp only [hnot, ↓reduceDIte]
          have hmη : η ≤ m.val := Nat.le_of_not_lt hm
          rw [← hb]
          have hε_eq : ε⁻¹ = Λ.recip ⟨η, h_hv⟩ := by
            simp [ε, Weight.toRealTuple, Weight.recip]
          rw [hε_eq, Weight.recip_apply, Weight.recip_apply,
            h_gamma m ⟨η, h_hv⟩ (by omega) (by dsimp; omega)]
      have hwt_eq : ∀ s : Fin n ⊕ Fin n,
          Sum.elim
            (fun i : Fin (η + 0 + (n - η)) =>
              if hi : i.val < η then (μ ⟨i.val, hi⟩)⁻¹ else ε⁻¹)
            (fun i : Fin (η + 0 + (n - η)) =>
              if hi : i.val < η then (μ ⟨i.val, hi⟩)⁻¹ else ε⁻¹)
            (Equiv.sumCongr eqDim eqDim s) =
            Sum.elim Λ.recip Λ.recip s := fun s => by
        rcases s with m | m <;> simp [hwt_one m]
      exact isWeightedHomogeneous_rename_equiv (Equiv.sumCongr eqDim eqDim) _ _ hwt_eq hP_hom
    have hslice_A : ∀ (y : Cn (n - η)) (lam : ℝ), lam ∈ Set.Ioi (0 : ℝ) →
        (fun ux : Cn (η + 0) =>
          Poly.toFn F_poly (Cn.mk fun m : Fin (η + 0 + (n - η)) =>
            if hm : m.val < η + 0 then ux ⟨m.val, hm⟩
            else y ⟨m.val - (η + 0), by have := m.isLt; omega⟩)) ∈
          Aclass (fun m : Fin (η + 0) =>
            if hm : m.val < η then (μ ⟨m.val, hm⟩)⁻¹ else lam⁻¹) (Λ.recip k) := by
      intro y lam _
      have hfn_eq :
          (fun ux : Cn (η + 0) =>
            Poly.toFn F_poly (Cn.mk fun m : Fin (η + 0 + (n - η)) =>
              if hm : m.val < η + 0 then ux ⟨m.val, hm⟩
              else y ⟨m.val - (η + 0), by have := m.isLt; omega⟩)) =
          cplx ((Dθ y).r ⟨k.val, hkη⟩) := by
        funext ux
        have hP_eval : Poly.toFn F_poly
            (Cn.mk fun m : Fin (η + 0 + (n - η)) =>
              if hm : m.val < η + 0 then ux ⟨m.val, hm⟩
              else y ⟨m.val - (η + 0), by have := m.isLt; omega⟩) =
            Poly.toFn P (ι y ux) := by
          have hcoord : ∀ a : Fin n,
              (if hm : (eqDim a).val < η + 0 then ux.ofLp ⟨(eqDim a).val, hm⟩
                else y.ofLp ⟨(eqDim a).val - (η + 0), by have := (eqDim a).isLt; omega⟩) =
                (ι y ux).ofLp a := by
            intro a
            by_cases ha : a.val < η
            · have ha_eq : a = embedIdx hηn ⟨a.val, ha⟩ := Fin.ext rfl
              have hval : (eqDim (embedIdx hηn ⟨a.val, ha⟩)).val = a.val :=
                congrArg Fin.val (heqDim_inl ⟨a.val, ha⟩)
              rw [ha_eq]
              split_ifs with hm
              · dsimp [ι, sliceEmb]
                rw [splitEquiv_symm_lt hηn (k := embedIdx hηn ⟨a.val, ha⟩) ha]
                exact congrArg ux.ofLp (Fin.ext hval)
              · exfalso; omega
            · obtain ⟨b, hb⟩ : ∃ b : Fin (n - η), a = e (Sum.inr b) := by
                cases has : e.symm a with
                | inl i =>
                  exfalso
                  have h1 : a = e (Sum.inl i) := e.symm_apply_eq.mp has
                  rw [h1, splitEquiv_inl] at ha
                  exact ha i.isLt
                | inr b => exact ⟨b, e.symm_apply_eq.mp has⟩
              have hval : (eqDim (e (Sum.inr b))).val = η + b.val :=
                congrArg Fin.val (heqDim_inr b)
              rw [hb]
              split_ifs with hm
              · exfalso; omega
              · dsimp [ι, sliceEmb]
                rw [e.symm_apply_apply]
                exact congrArg y.ofLp (Fin.ext (show (eqDim (e (Sum.inr b))).val - (η + 0) = b.val by rw [hval]; omega))
          simp only [Poly.toFn, Poly.zeval, F_poly, MvPolynomial.eval_rename]
          refine congrArg (fun f => MvPolynomial.eval f P) (funext fun s => ?_)
          rcases s with a | a <;> simp only [Function.comp_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, hcoord a]
        rw [hP_eval]
        exact (congrFun hP_fn (ι y ux)).symm
      have hwt_eq : (fun m : Fin (η + 0) =>
          if hm : m.val < η then (μ ⟨m.val, hm⟩)⁻¹ else lam⁻¹) = Λη.recip := by
        funext m
        have hm : m.val < η := m.isLt
        simp only [hm, ↓reduceDIte, μ, Λη, Weight.toRealTuple, Weight.recip, inv_inv]
        congr 2
      have hrec_eq : Λ.recip k = Λη.recip ⟨k.val, hkη⟩ := by
        simp only [Λη, Weight.recip]
        rw [prefixWeight_apply_of_lt Λ ⟨k.val, hkη⟩ (lt_trans hkη h_hv)]
      rw [hfn_eq, hwt_eq, hrec_eq]
      have hk_act : IsActiveSystemIdx p η ⟨k.val, hkη⟩ := by
        rcases hk with hk0 | ⟨hk1, hkη'⟩
        · exact Or.inl hk0
        · exact Or.inr ⟨hk1, hkη'⟩
      exact stepB14 y ⟨k.val, hkη⟩ hk_act
    have h_homIndep := homIndep hμ_pos hε_pos (Λ.recip k) F_poly hF_hom
      (Set.Subset.rfl) (not_bddAbove_Ioi (0 : ℝ)) hslice_A
    refine isTailFree_of_cplx fun z => ?_
    let u : Cn η := Cn.mk fun i => z (embedIdx hηn i)
    let y : Cn (n - η) := Cn.mk fun b => z (e (Sum.inr b))
    have hz_eq : (Cn.mk fun m : Fin (η + 0 + (n - η)) =>
        if hm1 : m.val < η then u ⟨m.val, hm1⟩
        else if hm2 : m.val < η + 0 then (0 : Cn 0) ⟨m.val - η, by omega⟩
        else y ⟨m.val - (η + 0), by have := m.isLt; omega⟩) =
        Cn.mk fun m => z (eqDim.symm m) := by
      apply Cn.ext; intro m
      by_cases hm : m.val < η
      · simp only [hm, ↓reduceDIte]
        have hsym : eqDim.symm m = embedIdx hηn ⟨m.val, hm⟩ :=
          eqDim.symm_apply_eq.mpr ((heqDim_inl ⟨m.val, hm⟩).trans (Fin.ext rfl)).symm
        rw [hsym]
      · simp only [hm, ↓reduceDIte, Nat.add_zero]
        let b : Fin (n - η) := ⟨m.val - η, by have := m.isLt; omega⟩
        have hsym : eqDim.symm m = e (Sum.inr b) := by
          refine eqDim.symm_apply_eq.mpr ?_
          rw [heqDim_inr b]
          exact Fin.ext (by dsimp [b]; omega)
        rw [hsym]
    have hhead_eq : (Cn.mk fun m : Fin (η + 0 + (n - η)) =>
        if hm1 : m.val < η then u ⟨m.val, hm1⟩
        else if hm2 : m.val < η + 0 then (0 : Cn 0) ⟨m.val - η, by omega⟩
        else (0 : Cn (n - η)) ⟨m.val - (η + 0), by have := m.isLt; omega⟩) =
        Cn.mk fun m => (headProj η z) (eqDim.symm m) := by
      apply Cn.ext; intro m
      by_cases hm : m.val < η
      · simp only [hm, ↓reduceDIte]
        have hsym : eqDim.symm m = embedIdx hηn ⟨m.val, hm⟩ :=
          eqDim.symm_apply_eq.mpr ((heqDim_inl ⟨m.val, hm⟩).trans (Fin.ext rfl)).symm
        rw [hsym, headProj_apply_of_lt η z _ hm]
      · have hnot : ¬ m.val < η + 0 := by omega
        simp only [hm, hnot, ↓reduceDIte]
        let b : Fin (n - η) := ⟨m.val - η, by have := m.isLt; omega⟩
        have hsym : eqDim.symm m = e (Sum.inr b) := by
          refine eqDim.symm_apply_eq.mpr ?_
          rw [heqDim_inr b]
          exact Fin.ext (by dsimp [b]; omega)
        rw [hsym, headProj_apply_of_ge η z _ (by rw [splitEquiv_inr_val hηn b]; omega)]
        rfl
    have hhi := h_homIndep u 0 y
    have hF_eval : ∀ w : Cn n,
        Poly.toFn F_poly (Cn.mk fun m => w (eqDim.symm m)) = Poly.toFn P w := by
      intro w
      simp only [Poly.toFn, Poly.zeval, F_poly, MvPolynomial.eval_rename]
      refine congrArg (fun f => MvPolynomial.eval f P) (funext fun s => ?_)
      rcases s with a | a <;> simp [eqDim.symm_apply_apply]
    rw [hP_fn, ← hF_eval z, ← hF_eval (headProj η z), ← hz_eq, ← hhead_eq]
    exact hhi
  intro k hk
  have hr_eq : B'.r k = B.r k ∘ ⇑Ψ := by
    funext w
    simpa [BoundaryData.pullback_r] using congrArg (fun D => D.r k w) hB'_pb
  exact (hΨ_tf (B.r k)).mpr (hr_eq ▸ stepB15 k hk)

/-- [c84:aux:W4-61-level] Level statement `(6.1)_η` follows for `η ≥ p + 1` from `(6.2)_η`, together (when `η ≥ p + 2`) with `(6.3)_{η-1}` and `(6.4)_κ` for all `p + 1 ≤ κ ≤ η - 1` (Catlin 1984, §8). -/
theorem thm61level {p η : ℕ} (hη : p + 1 ≤ η)
    (h62 : Level62 p η)
    (h63 : p + 2 ≤ η → Level63 p (η - 1))
    (h64 : ∀ κ : ℕ, p + 1 ≤ κ → κ ≤ η - 1 → Level64 p κ) :
    Level61 p η := by
  intro n Λ B h
  rcases eq_or_lt_of_le hη with rfl | hp_lt
  · exact thm61level_partA h62 h
  · have hp2η : p + 2 ≤ η := hp_lt
    have hη0 : 0 < η := by omega
    obtain ⟨Ψ, B', hB'_pb, hB'_hom, hB'_norm, hB'_comm, hB'_psh, hB'_tang, _, hΨ_tf,
      stepB3_1, stepB3_2⟩ := thm61level_partB_1_3 h62 h
    have h63_concl := thm61level_partB_4_10 hp2η hη0 h.hv h.isStandard hB'_hom hB'_norm
      hB'_comm hB'_psh hB'_tang stepB3_1 stepB3_2 (h63 hp2η)
    let hηn : η ≤ n := le_of_lt h.hv
    let e := splitEquiv hηn
    let ι := sliceEmb e
    let Dθ := sliceDθ hηn hη0 B'.toBoundaryData
    let Λη := prefixWeight η Λ
    have hι_cd : ∀ θ : Cn (n - η), ContDiff ℝ ∞ (ι θ) := fun θ => sliceEmb_cd e θ
    have hB4 : ∀ θ : Cn (n - η),
        (∀ k : Fin η, p + 1 ≤ k.val → k.val < η → ContDiffOn ℝ ∞ ((Dθ θ).r k) Set.univ) ∧
        (∀ j : Fin η, 1 ≤ j.val → ContDiffOn ℝ ∞ ((Dθ θ).L j) Set.univ) ∧
        (∀ j : Fin η, p + 1 ≤ j.val → j.val < η → (Dθ θ).c j = Λη.toRealTuple j) := by
      intro θ
      refine ⟨fun k hk1 hkη => ?_, fun j hj1 => ?_, fun j hj1 hjη => ?_⟩
      · exact (B'.rk_smooth (embedIdx hηn k) hk1 hkη).comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _)
      · let projCLM : Cn n →L[ℂ] Cn η :=
          ({ toFun := fun v => Cn.mk fun i : Fin η => v (e (Sum.inl i))
             map_add' := fun _ _ => by apply Cn.ext; intro i; rfl
             map_smul' := fun _ _ => by apply Cn.ext; intro i; rfl } : Cn n →ₗ[ℂ] Cn η).toContinuousLinearMap
        have hL_eq : (Dθ θ).L j = fun u => projCLM (B'.L (embedIdx hηn j) (ι θ u)) := rfl
        rw [hL_eq]
        exact (projCLM.restrictScalars ℝ).contDiff.comp_contDiffOn
          ((B'.Lj_smooth (embedIdx hηn j) hj1 j.isLt).comp (hι_cd θ).contDiffOn (Set.mapsTo_univ _ _))
      · change B'.c (embedIdx hηn j) = Λη.toRealTuple j
        rw [c_eq_toRealTuple_of_commutatorMultitypeV h.isStandard.isFinite hB'_comm hj1 hjη]
        simp only [Λη, Weight.toRealTuple, Weight.recip, embedIdx]
        rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h.hv)]
    have hfin_η : Λη.IsFinite := fun j => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h.hv)]
      exact h.isStandard.isFinite ⟨j.val, lt_trans j.isLt h.hv⟩
    have h0_η : Λη ⟨0, hη0⟩ = 1 := by
      rw [prefixWeight_apply_of_lt Λ ⟨0, hη0⟩ (lt_trans hη0 h.hv)]
      exact h.isStandard.hasBaseWeights.1 B'.hn
    have h2_η : ∀ j : Fin η, 1 ≤ j.val → j.val ≤ p → Λη j = 2 := fun j hj1 hjp => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h.hv)]
      exact h.isStandard.hasBaseWeights.2 ⟨j.val, lt_trans j.isLt h.hv⟩ hj1 hjp
    have h3_η : ∀ j : Fin η, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ Λη j := fun j hj => by
      rw [prefixWeight_apply_of_lt Λ j (lt_trans j.isLt h.hv)]
      exact h.isStandard.three_le (j := ⟨j.val, lt_trans j.isLt h.hv⟩) hj
    have hB5_std : IsStandardWeight p Λη := ⟨hfin_η, ⟨fun _ => h0_η, h2_η⟩, h3_η⟩
    obtain ⟨stepB11, stepB13⟩ := thm61level_partB_11_13 hp2η hη0 h.hv h.isStandard h.inGammaNV
      hB'_hom hB'_norm hB'_comm hB'_psh hB'_tang hB4 hB5_std h0_η h2_η h3_η h63_concl h64
    exact thm61level_partB_14_16 hη0 hη Ψ hB'_pb h.hv h.isStandard h.inGammaNV hB'_hom hΨ_tf
      hB5_std h0_η h2_η h3_η stepB11 stepB13

end Catlin.C84.W4
