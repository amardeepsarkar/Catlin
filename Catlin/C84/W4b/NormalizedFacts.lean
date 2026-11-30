import Mathlib
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.Hcalculus

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem z_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.z k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.z] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))

private theorem zbar_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.zbar k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.zbar] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr k))

private theorem hclass_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  have hsub : p - q = p + (-1 : ℂ) • q := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact Hclass.add hp (Hclass.smul (-1 : ℂ) hq)

private theorem toFn_zero_eq {n : ℕ} (p : Poly (Fin n)) :
    Poly.toFn p 0 = Poly.zcoeff p 0 0 := by
  rw [Poly.toFn_zero_pt, ← Poly.zeval_zero, Poly.zeval_zero_eq_zcoeff]

private theorem toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ j ∈ s, f j) z = ∑ j ∈ s, Poly.toFn (f j) z := by
  simp [Poly.toFn, Poly.zeval]

private theorem zcoeff_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ j ∈ s, f j) α β = ∑ j ∈ s, Poly.zcoeff (f j) α β := by
  unfold Poly.zcoeff
  exact MvPolynomial.coeff_sum s f (Poly.biIdx α β)

private theorem dz_toFn_zero {n : ℕ} (i : Fin n) (p : Poly (Fin n)) :
    dz i (Poly.toFn p) 0 = Poly.zcoeff p (Pi.single i 1) 0 := by
  rw [Poly.dz_toFn, toFn_zero_eq, Poly.zcoeff_pderivZ, zero_add]
  simp

private theorem dz_dzbar_toFn_zero {n : ℕ} (i l : Fin n) (p : Poly (Fin n)) :
    dz i (dzbar l (Poly.toFn p)) 0 = Poly.zcoeff p (Pi.single i 1) (Pi.single l 1) := by
  rw [Poly.dzbar_toFn, dz_toFn_zero, Poly.zcoeff_pderivZbar, zero_add]
  simp

private theorem pi_single_one_eq_iff {n : ℕ} (a b : Fin n) :
    (Pi.single a (1 : ℕ) : Fin n → ℕ) = Pi.single b 1 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hb := congrFun h b
    simp [Ne.symm hab] at hb
  · rintro rfl
    rfl

private theorem z_eq_zmono {n : ℕ} (k : Fin n) :
    (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
  unfold Poly.z Poly.zmono
  rw [Poly.biIdx_single_inl, MvPolynomial.X]

private theorem zbar_eq_zmono {n : ℕ} (k : Fin n) :
    (Poly.zbar k : Poly (Fin n)) = Poly.zmono 0 (Pi.single k 1) := by
  unfold Poly.zbar Poly.zmono
  rw [Poly.biIdx_single_inr, MvPolynomial.X]

private theorem z_mul_zbar_eq_zmono {n : ℕ} (k : Fin n) :
    (Poly.z k * Poly.zbar k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) (Pi.single k 1) := by
  rw [z_eq_zmono, zbar_eq_zmono]
  unfold Poly.zmono
  rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Poly.biIdx_add, add_zero, zero_add]

private theorem zcoeff_z_mul_of_eq_zero {n : ℕ} (m : Fin n) (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hα : α m = 0) :
    Poly.zcoeff (Poly.z m * q) α β = 0 := by
  unfold Poly.zcoeff Poly.z
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  have hnot : Sum.inl m ∉ (Poly.biIdx α β).support := by
    rw [Finsupp.mem_support_iff, Poly.biIdx_inl]
    exact not_not.mpr hα
  simp [hnot]

private theorem zcoeff_z_mul_single_self {n : ℕ} (i : Fin n) (q : Poly (Fin n))
    (β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z i * q) (Pi.single i 1) β = Poly.zcoeff q 0 β := by
  unfold Poly.zcoeff Poly.z
  have hbi : Poly.biIdx (Pi.single i 1) β = Poly.biIdx 0 β + Finsupp.single (Sum.inl i) 1 := by
    rw [← Poly.biIdx_single_inl, ← Poly.biIdx_add, zero_add, add_zero]
  rw [mul_comm, hbi, MvPolynomial.coeff_mul_X]

private theorem zcoeff_zbar_mul_of_eq_zero {n : ℕ} (m : Fin n) (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hβ : β m = 0) :
    Poly.zcoeff (Poly.zbar m * q) α β = 0 := by
  unfold Poly.zcoeff Poly.zbar
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  have hnot : Sum.inr m ∉ (Poly.biIdx α β).support := by
    rw [Finsupp.mem_support_iff, Poly.biIdx_inr]
    exact not_not.mpr hβ
  simp [hnot]

private theorem zcoeff_zbar_mul_single_self {n : ℕ} (l : Fin n) (q : Poly (Fin n))
    (α : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar l * q) α (Pi.single l 1) = Poly.zcoeff q α 0 := by
  unfold Poly.zcoeff Poly.zbar
  have hbi : Poly.biIdx α (Pi.single l 1) = Poly.biIdx α 0 + Finsupp.single (Sum.inr l) 1 := by
    rw [← Poly.biIdx_single_inr, ← Poly.biIdx_add, add_zero, zero_add]
  rw [mul_comm, hbi, MvPolynomial.coeff_mul_X]

private theorem zcoeff_single_zero_of_withoutPureTerms {n : ℕ} {q : Poly (Fin n)}
    (hq : W2.WithoutPureTerms q) (i : Fin n) :
    Poly.zcoeff q (Pi.single i 1) 0 = 0 := by
  by_contra hc
  apply hq (Pi.single i 1) 0 hc
  refine Or.inl ⟨rfl, fun h0 => ?_⟩
  have := congrFun h0 i
  simp at this

private theorem zcoeff_zero_single_of_withoutPureTerms {n : ℕ} {q : Poly (Fin n)}
    (hq : W2.WithoutPureTerms q) (l : Fin n) :
    Poly.zcoeff q 0 (Pi.single l 1) = 0 := by
  by_contra hc
  apply hq 0 (Pi.single l 1) hc
  refine Or.inr ⟨rfl, fun h0 => ?_⟩
  have := congrFun h0 l
  simp at this

private theorem wt_single_zero {n : ℕ} (μ : Fin n → ℝ) (i : Fin n) :
    wt μ (Pi.single i 1) 0 = μ i := by
  unfold wt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem wt_single_single {n : ℕ} (μ : Fin n → ℝ) (i l : Fin n) :
    wt μ (Pi.single i 1) (Pi.single l 1) = μ i + μ l := by
  have h := wt_add μ (Pi.single i 1) 0 0 (Pi.single l 1)
  rw [add_zero, zero_add, wt_single_zero, wt_comm μ 0 (Pi.single l 1), wt_single_zero] at h
  exact h

private theorem leviAt_sum_basis {n p : ℕ} (f : Cn n → ℂ) (idx : Fin p → Fin n)
    (u v : Fin p → ℂ) :
    leviAt f 0 (∑ b : Fin p, u b • (Cn.e (idx b) : Cn n))
      (∑ b' : Fin p, v b' • (Cn.e (idx b') : Cn n)) =
    ∑ b : Fin p, ∑ b' : Fin p,
      u b * dz (idx b) (dzbar (idx b') f) 0 * conj (v b') := by
  rw [leviAt_def]
  simp_rw [cn_sum_apply, PiLp.smul_apply, smul_eq_mul, map_sum, map_mul, Cn.e_apply]
  have hinner : ∀ j : Fin n,
      (∑ k : Fin n, dz j (dzbar k f) 0 *
        (∑ b : Fin p, u b * if j = idx b then 1 else 0) *
        (∑ b' : Fin p, conj (v b') * conj (if k = idx b' then (1 : ℂ) else 0))) =
      ∑ b : Fin p, u b * (if j = idx b then (1 : ℂ) else 0) *
        (∑ b' : Fin p, dz j (dzbar (idx b') f) 0 * conj (v b')) := by
    intro j
    have hconj_ite : ∀ (k : Fin n) (b' : Fin p),
        conj (if k = idx b' then (1 : ℂ) else 0) = if k = idx b' then 1 else 0 := by
      intro k b'
      split_ifs <;> simp
    simp_rw [hconj_ite]
    trans ∑ b' : Fin p, ∑ k : Fin n,
        dz j (dzbar k f) 0 *
          (∑ b : Fin p, u b * if j = idx b then 1 else 0) *
          (conj (v b') * if k = idx b' then 1 else 0)
    · rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · trans ∑ b' : Fin p,
          (∑ b : Fin p, u b * if j = idx b then 1 else 0) *
            (dz j (dzbar (idx b') f) 0 * conj (v b'))
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single (idx b')]
        · simp [mul_left_comm, mul_comm]
        · intro k _ hk
          simp [hk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · rw [← Finset.mul_sum, Finset.sum_mul]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (idx b)]
  · simp only [↓reduceIte, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by ring
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- [c84:aux:W4-normalized-facts] Structure of special and higher vector fields of a homogeneous
boundary system `ℬ_v ∈ ℋ_{p, n-v}(Λ)` at `0`, and weight/jet consequences when `ℬ_v` is normalized. -/
theorem normalizedFacts {n p v : ℕ} (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ) :
    let specIdx : Fin p → Fin n := fun a =>
      ⟨a.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ a.isLt) (le_trans B.hpv B.hvn)⟩
    let C : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun a b : Fin p => B.L (specIdx a) 0 (specIdx b)
    let H₀ : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun b b' : Fin p => dz (specIdx b) (dzbar (specIdx b') (cplx B.r1)) 0
    ((∀ a : Fin p,
        (B.L (specIdx a)).coeff ⟨0, B.hn⟩ ∈ HclassFn Λ.recip (1 / 2) ∧
        (∀ b : Fin p, ∀ z : Cn n, B.L (specIdx a) z (specIdx b) = C a b) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → ∀ z : Cn n, B.L (specIdx a) z i = 0)) ∧
      IsUnit C ∧
      LinearIndependent ℂ (fun a : Fin p => B.L (specIdx a) 0) ∧
      Submodule.span ℂ (Set.range (fun a : Fin p => B.L (specIdx a) 0)) =
        Submodule.span ℂ (Set.range (fun b : Fin p => (Cn.e (specIdx b) : Cn n))) ∧
      (Matrix.of fun a a' : Fin p =>
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
            (CVField.ofBar (B.L (specIdx a'))) 0) =
        C * H₀ * C.conjTranspose) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      B.L k 0 ∈ Submodule.span ℂ ((fun i : Fin n => (Cn.e i : Cn n)) '' {i : Fin n | Λ i = Λ k})) ∧
    (Normalized p v B.toBoundaryData →
      (∀ (W : NormalFormWitness p v B.toBoundaryData) (k : Fin n),
        p + 1 ≤ k.val → k.val < v →
        (∀ α β : Fin n → ℕ, Poly.zcoeff (W.f k) α β ≠ 0 →
          ∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ k < Λ i ∧ k < i) ∧
        (Λ k = Λ ⟨n - 1, by have := B.hn; omega⟩ → W.f k = 0)) ∧
      (∀ k : Fin n, IsActiveSystemIdx p v k →
        ∀ i : Fin n, dz i (cplx (B.r k)) 0 = if i = k then 1 else 0) ∧
      ((∀ i l : Fin n,
          dz i (dzbar l (cplx B.r1)) 0 =
            if (1 ≤ i.val ∧ i.val ≤ p) ∧ i = l then 1 else 0) ∧
        (Matrix.of fun a a' : Fin p =>
            CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
              (CVField.ofBar (B.L (specIdx a'))) 0) =
          C * C.conjTranspose)) := by
  have _ := hgamma
  intro specIdx C H₀
  let i₀ : Fin n := ⟨0, B.hn⟩
  have hfin : Λ.IsFinite := hstd.isFinite
  have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Λ.isFinite_iff_recip_pos).mp hfin
  have hcalc := Hcalculus Λ hfin
  have hcalc_neg := hcalc.1.2.1
  have hcalc_zero := hcalc.1.2.2
  have hcalc_pos := hcalc.2.2.2.1
  obtain ⟨hr1_hom, hrk_hom, hL_hom⟩ := (isHomogRelativeTo_univ_iff Λ B).mp hhom.2
  have hΛ0 : Λ i₀ = 1 := hstd.hasBaseWeights.1 B.hn
  have hrecip0 : Λ.recip i₀ = 1 := by
    rw [Weight.recip_apply, hΛ0, wtRecip_one]
  have hrecip_spec_idx : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ.recip j = 1 / 2 := by
    intro j hj1 hjp
    rw [Weight.recip_apply, hstd.hasBaseWeights.2 j hj1 hjp, wtRecip_ofNat]
    norm_num
  have hspec_bounds : ∀ a : Fin p, 1 ≤ (specIdx a).val ∧ (specIdx a).val ≤ p ∧ (specIdx a).val < v := by
    intro a
    have hpv := B.hpv
    exact ⟨by dsimp [specIdx]; omega, by dsimp [specIdx]; omega, by dsimp [specIdx]; omega⟩
  have hrecip_spec : ∀ a : Fin p, Λ.recip (specIdx a) = 1 / 2 := fun a =>
    hrecip_spec_idx (specIdx a) (hspec_bounds a).1 (hspec_bounds a).2.1
  have hspec_inj : Function.Injective specIdx := by
    intro a b h
    exact Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp [specIdx] at hv
      omega)
  -- Step 1: (a) Coefficient classes of L_m for special m (a^m_1 ∈ H(1/2), constants on 2..p+1, 0 on ≥ p+2)
  have step1 :
      ∀ a : Fin p,
        (B.L (specIdx a)).coeff i₀ ∈ HclassFn Λ.recip (1 / 2) ∧
        (∀ b : Fin p, ∀ z : Cn n, B.L (specIdx a) z (specIdx b) = C a b) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → ∀ z : Cn n, B.L (specIdx a) z i = 0) := by
    intro a
    have hLa := hL_hom (specIdx a) (hspec_bounds a).1 (hspec_bounds a).2.2
    refine ⟨?_, ?_, ?_⟩
    · have hm := hLa i₀
      have hwt : Λ.recip i₀ - Λ.recip (specIdx a) = 1 / 2 := by
        rw [hrecip0, hrecip_spec a]
        norm_num
      rwa [hwt] at hm
    · intro b z
      have hm := hLa (specIdx b)
      have hwt : Λ.recip (specIdx b) - Λ.recip (specIdx a) = 0 := by
        rw [hrecip_spec b, hrecip_spec a, sub_self]
      rw [hwt, hcalc_zero.2] at hm
      obtain ⟨c, hc⟩ := hm
      have hz := congrFun hc z
      have h0 := congrFun hc 0
      dsimp [VField.coeff] at hz h0
      exact hz.symm.trans h0
    · intro i hi z
      have hm := hLa i
      have hlt : Λ.recip i - Λ.recip (specIdx a) < 0 := by
        have h3 := hstd.recip_le_third hi
        rw [hrecip_spec a]
        linarith
      rw [(hcalc_neg _ hlt).2, Set.mem_singleton_iff] at hm
      exact congrFun hm z
  -- Step 2: (a) Expansion of L_m(0), Gram matrix G = C H₀ C*, invertibility of C, independence, and span
  have step2 :
      IsUnit C ∧
      LinearIndependent ℂ (fun a : Fin p => B.L (specIdx a) 0) ∧
      Submodule.span ℂ (Set.range (fun a : Fin p => B.L (specIdx a) 0)) =
        Submodule.span ℂ (Set.range (fun b : Fin p => (Cn.e (specIdx b) : Cn n))) ∧
      (Matrix.of fun a a' : Fin p =>
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
            (CVField.ofBar (B.L (specIdx a'))) 0) =
        C * H₀ * C.conjTranspose := by
    have hL0_eq : ∀ a : Fin p,
        B.L (specIdx a) 0 = ∑ b : Fin p, C a b • (Cn.e (specIdx b) : Cn n) := by
      intro a
      apply Cn.ext
      intro i
      rw [cn_sum_apply]
      by_cases hi0 : i.val = 0
      · have hieq : i = i₀ := Fin.ext hi0
        subst hieq
        have ha0 : B.L (specIdx a) 0 i₀ = 0 :=
          (hcalc_pos (1 / 2) (by norm_num)).2 _ (step1 a).1
        rw [ha0]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : i₀ ≠ specIdx b := fun h => by
          have hv := congrArg Fin.val h
          dsimp [i₀, specIdx] at hv
          omega
        simp [hne]
      · by_cases hip : i.val ≤ p
        · let b₀ : Fin p := ⟨i.val - 1, by omega⟩
          have hb₀ : specIdx b₀ = i := Fin.ext (by dsimp [specIdx, b₀]; omega)
          rw [← hb₀, Finset.sum_eq_single b₀]
          · simp [C]
          · intro b _ hne
            have hne' : specIdx b₀ ≠ specIdx b := fun h => hne (hspec_inj h).symm
            simp [hne']
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ b₀))
        · have hge : p + 1 ≤ i.val := by omega
          rw [(step1 a).2.2 i hge 0]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : i ≠ specIdx b := fun h => by
            have hv := congrArg Fin.val h
            dsimp [specIdx] at hv
            omega
          simp [hne]
    let G : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun a a' : Fin p =>
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
          (CVField.ofBar (B.L (specIdx a'))) 0
    have hG_eq : G = C * H₀ * C.conjTranspose := by
      ext a a'
      change CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
          (CVField.ofBar (B.L (specIdx a'))) 0 =
        (C * H₀ * C.conjTranspose) a a'
      rw [CVField.ddbar_ofHol_ofBar, hL0_eq a, hL0_eq a',
        leviAt_sum_basis (cplx B.r1) specIdx (fun b => C a b) (fun b' => C a' b')]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, H₀,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
    have hdetG : IsUnit G.det := B.bs1_inv
    have hdetC : IsUnit C.det := by
      rw [hG_eq, Matrix.mul_assoc, Matrix.det_mul] at hdetG
      exact isUnit_of_mul_isUnit_left hdetG
    have hC_unit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hdetC
    have hLI : LinearIndependent ℂ (fun a : Fin p => B.L (specIdx a) 0) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hmul : C.transpose.mulVec g = 0 := by
        funext b
        have hb := congrArg (fun z : Cn n => z (specIdx b)) hg
        rw [cn_sum_apply] at hb
        change (∑ a : Fin p, g a * B.L (specIdx a) 0 (specIdx b)) = 0 at hb
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C, Matrix.of_apply,
          Pi.zero_apply, mul_comm] using hb
      have hdetCT : IsUnit C.transpose.det := by
        rwa [Matrix.det_transpose]
      have hinv := congrArg C.transpose⁻¹.mulVec hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C.transpose hdetCT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact congrFun hinv
    have hSpan :
        Submodule.span ℂ (Set.range (fun a : Fin p => B.L (specIdx a) 0)) =
          Submodule.span ℂ (Set.range (fun b : Fin p => (Cn.e (specIdx b) : Cn n))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        dsimp only
        rw [hL0_eq a]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        dsimp only
        have he_eq : (Cn.e (specIdx b) : Cn n) =
            ∑ a : Fin p, C⁻¹ b a • B.L (specIdx a) 0 := by
          apply Cn.ext
          intro i
          rw [cn_sum_apply]
          simp_rw [hL0_eq, PiLp.smul_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          have hsum_b' :
              (∑ x : Fin p, ∑ y : Fin p, C⁻¹ b y * C y x * (Cn.e (specIdx x) : Cn n) i) =
              ∑ x : Fin p, (C⁻¹ * C) b x * (Cn.e (specIdx x) : Cn n) i := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_mul, ← Matrix.mul_apply]
          rw [hsum_b', Matrix.nonsing_inv_mul C hdetC, Finset.sum_eq_single b]
          · simp
          · intro x _ hxb
            have hbx : b ≠ x := hxb.symm
            simp [hbx]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ b))
        rw [he_eq]
        exact Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨hC_unit, hLI, hSpan, hG_eq⟩
  -- Step 3: (b) Higher fields satisfy L_k(0) ∈ span{∂_{z_i} : λ_i = λ_k} for p + 2 ≤ k ≤ v
  have step3 :
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        B.L k 0 ∈ Submodule.span ℂ ((fun i : Fin n => (Cn.e i : Cn n)) '' {i : Fin n | Λ i = Λ k}) := by
    intro k hk1 hkv
    have hLk := hL_hom k (by omega) hkv
    rw [Cn.eq_sum_smul_e (B.L k 0)]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy (Λ i) (Λ k) with hlt | heq | hgt
    · have hrec_lt : Λ.recip k < Λ.recip i :=
        (wtRecip_lt_wtRecip_iff (Λ.one_le i) (Λ.one_le k)).mpr hlt
      have h0 : B.L k 0 i = 0 :=
        (hcalc_pos _ (sub_pos.mpr hrec_lt)).2 _ (hLk i)
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, heq, rfl⟩)
    · have hrec_gt : Λ.recip i < Λ.recip k :=
        (wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le i)).mpr hgt
      have hmem := hLk i
      rw [(hcalc_neg _ (sub_neg.mpr hrec_gt)).2, Set.mem_singleton_iff] at hmem
      have h0 : B.L k 0 i = 0 := congrFun hmem 0
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  -- Step 4: (c) Weight and index lower bounds on monomials of f_k, and vanishing at top weight
  have step4 :
      ∀ (W : NormalFormWitness p v B.toBoundaryData) (k : Fin n),
        p + 1 ≤ k.val → k.val < v →
        (∀ α β : Fin n → ℕ, Poly.zcoeff (W.f k) α β ≠ 0 →
          ∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ k < Λ i ∧ k < i) ∧
        (Λ k = Λ ⟨n - 1, by have := B.hn; omega⟩ → W.f k = 0) := by
    intro W k hk1 hkv
    have hfk_hom : W.f k ∈ Hclass Λ.recip (Λ.recip k) := by
      obtain ⟨P, hP_hom, hP_fn⟩ := hrk_hom k hk1 hkv
      have hfn_eq : Poly.toFn P = Poly.toFn (Poly.z k + Poly.zbar k + W.f k) := by
        funext z
        rw [← congrFun hP_fn z, W.eq_rk k hk1 hkv z]
        simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
      have hP_eq : P = Poly.z k + Poly.zbar k + W.f k := Poly.toFn_injective hfn_eq
      have hfk_eq : W.f k = P - (Poly.z k + Poly.zbar k) := by
        rw [hP_eq]
        abel
      rw [hfk_eq]
      exact hclass_sub hP_hom
        (Hclass.add (z_mem_Hclass Λ.recip k) (zbar_mem_Hclass Λ.recip k))
    have hnp := (W2.withoutPureTerms_iff (W.f k)).mp (W.noPure k hkv)
    have hmonom :
        ∀ α β : Fin n → ℕ, Poly.zcoeff (W.f k) α β ≠ 0 →
          ∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ k < Λ i ∧ k < i := by
      classical
      intro α β hc i hi
      have hwt : wt Λ.recip α β = Λ.recip k := (mem_Hclass_iff.mp hfk_hom) α β hc
      have hα_ne : α ≠ 0 := by
        intro hα0
        have hβ0 : β = 0 := (hnp α β hc).2 hα0
        rcases hi with hαi | hβi
        · exact hαi (congrFun hα0 i)
        · exact hβi (congrFun hβ0 i)
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        have hα0 : α = 0 := (hnp α β hc).1 hβ0
        rcases hi with hαi | hβi
        · exact hαi (congrFun hα0 i)
        · exact hβi (congrFun hβ0 i)
      have hnonneg : ∀ m : Fin n, 0 ≤ ((α m : ℝ) + (β m : ℝ)) * Λ.recip m :=
        fun m => mul_nonneg (by positivity) (le_of_lt (hpos m))
      have hi_deg : 1 ≤ α i + β i := by
        rcases hi with hαi | hβi <;> omega
      have hrec_lt : Λ.recip i < Λ.recip k := by
        by_cases hi2 : 2 ≤ α i + β i
        · have hsingle : ((α i : ℝ) + (β i : ℝ)) * Λ.recip i ≤ wt Λ.recip α β :=
            Finset.single_le_sum (fun m _ => hnonneg m) (Finset.mem_univ i)
          have h2le : (2 : ℝ) ≤ (α i : ℝ) + (β i : ℝ) := by exact_mod_cast hi2
          have h2μ : 2 * Λ.recip i ≤ ((α i : ℝ) + (β i : ℝ)) * Λ.recip i :=
            mul_le_mul_of_nonneg_right h2le (le_of_lt (hpos i))
          linarith [hpos i]
        · have hex : ∃ m : Fin n, m ≠ i ∧ 1 ≤ α m + β m := by
            have hi0 : α i = 0 ∨ β i = 0 := by omega
            rcases hi0 with hαi0 | hβi0
            · obtain ⟨m, hm⟩ := Function.ne_iff.mp hα_ne
              have hmi : m ≠ i := fun h => hm (by simpa [h] using hαi0)
              exact ⟨m, hmi, by change α m ≠ 0 at hm; omega⟩
            · obtain ⟨m, hm⟩ := Function.ne_iff.mp hβ_ne
              have hmi : m ≠ i := fun h => hm (by simpa [h] using hβi0)
              exact ⟨m, hmi, by change β m ≠ 0 at hm; omega⟩
          obtain ⟨m, hmi, hm_deg⟩ := hex
          have hpair :
              ∑ x ∈ ({i, m} : Finset (Fin n)), ((α x : ℝ) + (β x : ℝ)) * Λ.recip x ≤
                wt Λ.recip α β :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hnonneg x)
          rw [Finset.sum_pair hmi.symm] at hpair
          have hi1 : (1 : ℝ) ≤ (α i : ℝ) + (β i : ℝ) := by exact_mod_cast hi_deg
          have hm1 : (1 : ℝ) ≤ (α m : ℝ) + (β m : ℝ) := by exact_mod_cast hm_deg
          have hiμ : Λ.recip i ≤ ((α i : ℝ) + (β i : ℝ)) * Λ.recip i := by
            simpa using mul_le_mul_of_nonneg_right hi1 (le_of_lt (hpos i))
          have hmμ : Λ.recip m ≤ ((α m : ℝ) + (β m : ℝ)) * Λ.recip m := by
            simpa using mul_le_mul_of_nonneg_right hm1 (le_of_lt (hpos m))
          linarith [hpos m]
      have hΛ_lt : Λ k < Λ i :=
        (wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le i)).mp hrec_lt
      have hk_lt_i : k < i := by
        by_contra hnot
        exact not_le_of_gt hΛ_lt (Λ.mono (not_lt.mp hnot))
      exact ⟨hΛ_lt, hk_lt_i⟩
    refine ⟨hmonom, fun hmax => ?_⟩
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_zero]
    by_contra hc
    have hwt : wt Λ.recip α β = Λ.recip k := (mem_Hclass_iff.mp hfk_hom) α β hc
    have hnot0 : ¬ (α = 0 ∧ β = 0) := by
      rintro ⟨rfl, rfl⟩
      rw [wt_zero] at hwt
      linarith [hpos k]
    have hex_i : ∃ i : Fin n, α i ≠ 0 ∨ β i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot0 ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i, hi⟩ := hex_i
    have hΛ_lt := (hmonom α β hc i hi).1
    let i_last : Fin n := ⟨n - 1, by have := B.hn; omega⟩
    have hi_le : i ≤ i_last := Fin.le_iff_val_le_val.mpr (by dsimp [i_last]; omega)
    exact not_le_of_gt hΛ_lt (hmax ▸ Λ.mono hi_le)
  -- Helper polynomial decomposition of r_1 for any witness W (used in Steps 5 and 6)
  have hr1_poly :
      ∀ W : NormalFormWitness p v B.toBoundaryData,
        let P₁ : Poly (Fin n) :=
          (Poly.z i₀ + Poly.zbar i₀) +
          (∑ j : Fin p, Poly.z (specIdx j) * Poly.zbar (specIdx j)) +
          W.f i₀ +
          ∑ j : Fin p, (Poly.z (specIdx j) * W.f (specIdx j) +
            Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j)))
        cplx B.r1 = Poly.toFn P₁ ∧ P₁ ∈ Hclass Λ.recip 1 := by
    intro W P₁
    have hfn : cplx B.r1 = Poly.toFn P₁ := by
      funext z
      have heq := W.eq_r1 z
      change cplx B.r1 z = _ at heq
      rw [heq]
      dsimp only [P₁]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
      rw [add_conj_eq_two_re, Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · congr 1
        · congr 1
          have hsum1 := toFn_sum Finset.univ
            (fun j : Fin p => Poly.z (specIdx j) * Poly.zbar (specIdx j)) z
          dsimp only [Poly.toFn] at hsum1
          rw [hsum1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar, ← mul_conj_eq_norm_sq]
      · have hsum2 := toFn_sum Finset.univ
          (fun j : Fin p => Poly.z (specIdx j) * W.f (specIdx j) +
            Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j))) z
        dsimp only [Poly.toFn] at hsum2
        rw [hsum2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Poly.zeval_add, Poly.zeval_mul, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
          Poly.zeval_conjPoly, ← map_mul, ← add_conj_eq_two_re]
    refine ⟨hfn, ?_⟩
    obtain ⟨Q, hQ_hom, hQ_fn⟩ := hr1_hom
    rw [hrecip0] at hQ_hom
    change cplx B.r1 = Poly.toFn Q at hQ_fn
    have hPQ : P₁ = Q := Poly.toFn_injective (hfn.symm.trans hQ_fn)
    rwa [hPQ]
  -- Step 5: (d) First-order Wirtinger derivatives ∂_{z_i} r_k(0) = δ_{ik} for active indices k
  have step5 :
      Normalized p v B.toBoundaryData →
      ∀ k : Fin n, IsActiveSystemIdx p v k →
        ∀ i : Fin n, dz i (cplx (B.r k)) 0 = if i = k then 1 else 0 := by
    rintro ⟨W⟩ k hk i
    rcases hk with hk0 | ⟨hk1, hkv⟩
    · have hkeq : k = i₀ := Fin.ext hk0
      subst hkeq
      obtain ⟨hfn1, hP1_hom⟩ := hr1_poly W
      change dz i (cplx B.r1) 0 = if i = i₀ then 1 else 0
      rw [hfn1, dz_toFn_zero]
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte]
        rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add,
          zcoeff_sum_finset, zcoeff_sum_finset]
        have hz : Poly.zcoeff (Poly.z i₀) (Pi.single i₀ 1) 0 = 1 := by
          rw [z_eq_zmono, Poly.zcoeff_zmono]
          simp
        have hzbar : Poly.zcoeff (Poly.zbar i₀) (Pi.single i₀ 1) 0 = 0 := by
          rw [zbar_eq_zmono, Poly.zcoeff_zmono]
          have hne : (0 : Fin n → ℕ) ≠ Pi.single i₀ 1 := fun h => by
            have := congrFun h i₀
            simp at this
          simp [hne]
        have hquad : ∑ j : Fin p,
            Poly.zcoeff (Poly.z (specIdx j) * Poly.zbar (specIdx j)) (Pi.single i₀ 1) 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [z_mul_zbar_eq_zmono, Poly.zcoeff_zmono]
          have hne : Pi.single (specIdx j) 1 ≠ (0 : Fin n → ℕ) := fun h => by
            have := congrFun h (specIdx j)
            simp at this
          simp [hne]
        have hf0 : Poly.zcoeff (W.f i₀) (Pi.single i₀ 1) 0 = 0 :=
          zcoeff_single_zero_of_withoutPureTerms (W.noPure i₀ (by have := B.hpv; omega)) i₀
        have htail : ∑ j : Fin p,
            Poly.zcoeff (Poly.z (specIdx j) * W.f (specIdx j) +
              Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j))) (Pi.single i₀ 1) 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Poly.zcoeff_add]
          have hne : specIdx j ≠ i₀ := fun h => by
            have hv := congrArg Fin.val h
            dsimp [specIdx, i₀] at hv
            omega
          rw [zcoeff_z_mul_of_eq_zero (specIdx j) _ (by simp [hne]),
            zcoeff_zbar_mul_of_eq_zero (specIdx j) _ rfl, add_zero]
        rw [hz, hzbar, hquad, hf0, htail]
        ring
      · simp only [hi, ↓reduceIte]
        by_contra hc
        have hwt := (mem_Hclass_iff.mp hP1_hom) (Pi.single i 1) 0 hc
        rw [wt_single_zero] at hwt
        have hi1 : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        by_cases hip : i.val ≤ p
        · rw [hrecip_spec_idx i hi1 hip] at hwt
          norm_num at hwt
        · have h3 := hstd.recip_le_third (show p + 1 ≤ i.val by omega)
          linarith
    · have hrk_fn : cplx (B.r k) = Poly.toFn (Poly.z k + Poly.zbar k + W.f k) := by
        funext z
        rw [W.eq_rk k hk1 hkv z]
        simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
      rw [hrk_fn, dz_toFn_zero, Poly.zcoeff_add, Poly.zcoeff_add]
      have hz : Poly.zcoeff (Poly.z k) (Pi.single i 1) 0 = if i = k then 1 else 0 := by
        rw [z_eq_zmono, Poly.zcoeff_zmono, pi_single_one_eq_iff]
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp [hik, hki]
      have hzbar : Poly.zcoeff (Poly.zbar k) (Pi.single i 1) 0 = 0 := by
        rw [zbar_eq_zmono, Poly.zcoeff_zmono]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single i 1 := fun h => by
          have := congrFun h i
          simp at this
        simp [hne]
      have hfk : Poly.zcoeff (W.f k) (Pi.single i 1) 0 = 0 :=
        zcoeff_single_zero_of_withoutPureTerms (W.noPure k hkv) i
      rw [hz, hzbar, hfk, add_zero, add_zero]
  -- Step 6: (e) Mixed second derivatives r_{1, i l̄}(0) and Gram matrix formula C C*
  have step6 :
      Normalized p v B.toBoundaryData →
      (∀ i l : Fin n,
        dz i (dzbar l (cplx B.r1)) 0 =
          if (1 ≤ i.val ∧ i.val ≤ p) ∧ i = l then 1 else 0) ∧
      (Matrix.of fun a a' : Fin p =>
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
            (CVField.ofBar (B.L (specIdx a'))) 0) =
        C * C.conjTranspose := by
    rintro ⟨W⟩
    obtain ⟨hfn1, hP1_hom⟩ := hr1_poly W
    have hhess : ∀ i l : Fin n,
        dz i (dzbar l (cplx B.r1)) 0 =
          if (1 ≤ i.val ∧ i.val ≤ p) ∧ i = l then 1 else 0 := by
      intro i l
      rw [hfn1, dz_dzbar_toFn_zero]
      by_cases hbox : (1 ≤ i.val ∧ i.val ≤ p) ∧ (1 ≤ l.val ∧ l.val ≤ p)
      · obtain ⟨⟨hi1, hip⟩, ⟨hl1, hlp⟩⟩ := hbox
        have hcond_iff : ((1 ≤ i.val ∧ i.val ≤ p) ∧ i = l) ↔ i = l := by
          simp [hi1, hip]
        simp only [hcond_iff]
        rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add,
          zcoeff_sum_finset, zcoeff_sum_finset]
        have hz : Poly.zcoeff (Poly.z i₀) (Pi.single i 1) (Pi.single l 1) = 0 := by
          rw [z_eq_zmono, Poly.zcoeff_zmono]
          have hne : (0 : Fin n → ℕ) ≠ Pi.single l 1 := fun h => by
            have := congrFun h l; simp at this
          simp [hne]
        have hzbar : Poly.zcoeff (Poly.zbar i₀) (Pi.single i 1) (Pi.single l 1) = 0 := by
          rw [zbar_eq_zmono, Poly.zcoeff_zmono]
          have hne : (0 : Fin n → ℕ) ≠ Pi.single i 1 := fun h => by
            have := congrFun h i; simp at this
          simp [hne]
        have hquad : ∑ j : Fin p,
            Poly.zcoeff (Poly.z (specIdx j) * Poly.zbar (specIdx j))
              (Pi.single i 1) (Pi.single l 1) = if i = l then 1 else 0 := by
          let j₀ : Fin p := ⟨i.val - 1, by omega⟩
          have hj₀ : specIdx j₀ = i := Fin.ext (by dsimp [specIdx, j₀]; omega)
          rw [Finset.sum_eq_single j₀]
          · rw [hj₀, z_mul_zbar_eq_zmono, Poly.zcoeff_zmono, pi_single_one_eq_iff,
              pi_single_one_eq_iff]
            simp
          · intro j _ hjj₀
            rw [z_mul_zbar_eq_zmono, Poly.zcoeff_zmono, pi_single_one_eq_iff, pi_single_one_eq_iff]
            have hne_idx : specIdx j ≠ i := by
              rw [← hj₀]
              exact fun h => hjj₀ (hspec_inj h)
            simp [hne_idx]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j₀))
        have hf0 : Poly.zcoeff (W.f i₀) (Pi.single i 1) (Pi.single l 1) = 0 := by
          by_contra hc
          have hdep := W.dep_base i₀ (by simp [i₀]) (Pi.single i 1) (Pi.single l 1) hc i
            (by simp; omega)
          have := hdep.1
          simp at this
        have htail : ∑ j : Fin p,
            Poly.zcoeff (Poly.z (specIdx j) * W.f (specIdx j) +
              Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j)))
              (Pi.single i 1) (Pi.single l 1) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Poly.zcoeff_add]
          have h1 : Poly.zcoeff (Poly.z (specIdx j) * W.f (specIdx j))
              (Pi.single i 1) (Pi.single l 1) = 0 := by
            by_cases hji : specIdx j = i
            · rw [hji, zcoeff_z_mul_single_self]
              rw [← hji]
              exact zcoeff_zero_single_of_withoutPureTerms
                (W.noPure (specIdx j) (hspec_bounds j).2.2) l
            · exact zcoeff_z_mul_of_eq_zero (specIdx j) _ (by simp [hji])
          have h2 : Poly.zcoeff (Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j)))
              (Pi.single i 1) (Pi.single l 1) = 0 := by
            by_cases hjl : specIdx j = l
            · rw [hjl, zcoeff_zbar_mul_single_self, Poly.zcoeff_conjPoly]
              rw [← hjl]
              rw [zcoeff_zero_single_of_withoutPureTerms
                (W.noPure (specIdx j) (hspec_bounds j).2.2) i, map_zero]
            · exact zcoeff_zbar_mul_of_eq_zero (specIdx j) _ (by simp [hjl])
          rw [h1, h2, add_zero]
        rw [hz, hzbar, hquad, hf0, htail]
        ring
      · have hcond_false : ¬ ((1 ≤ i.val ∧ i.val ≤ p) ∧ i = l) := by
          rintro ⟨hi_sp, rfl⟩
          exact hbox ⟨hi_sp, hi_sp⟩
        simp only [hcond_false, ↓reduceIte]
        by_contra hc
        have hwt := (mem_Hclass_iff.mp hP1_hom) (Pi.single i 1) (Pi.single l 1) hc
        rw [wt_single_single] at hwt
        have hrecip_le_half : ∀ x : Fin n, 1 ≤ x.val → Λ.recip x ≤ 1 / 2 := by
          intro x hx1
          by_cases hxp : x.val ≤ p
          · exact le_of_eq (hrecip_spec_idx x hx1 hxp)
          · have h3 := hstd.recip_le_third (show p + 1 ≤ x.val by omega)
            linarith
        by_cases hi0 : i.val = 0
        · have hieq : i = i₀ := Fin.ext hi0
          rw [hieq, hrecip0] at hwt
          linarith [hpos l]
        · by_cases hl0 : l.val = 0
          · have hleq : l = i₀ := Fin.ext hl0
            rw [hleq, hrecip0] at hwt
            linarith [hpos i]
          · have hi1 : 1 ≤ i.val := by omega
            have hl1 : 1 ≤ l.val := by omega
            by_cases hip : i.val ≤ p
            · have hlp : ¬ l.val ≤ p := fun h => hbox ⟨⟨hi1, hip⟩, ⟨hl1, h⟩⟩
              have hl3 := hstd.recip_le_third (show p + 1 ≤ l.val by omega)
              have hi2 := hrecip_le_half i hi1
              linarith
            · have hi3 := hstd.recip_le_third (show p + 1 ≤ i.val by omega)
              have hl2 := hrecip_le_half l hl1
              linarith
    have hH₀_one : H₀ = 1 := by
      ext b b'
      change dz (specIdx b) (dzbar (specIdx b') (cplx B.r1)) 0 = (1 : Matrix (Fin p) (Fin p) ℂ) b b'
      rw [hhess (specIdx b) (specIdx b')]
      have hb := hspec_bounds b
      have heq_iff : specIdx b = specIdx b' ↔ b = b' :=
        ⟨fun h => hspec_inj h, fun h => congrArg specIdx h⟩
      simp [hb.1, hb.2.1, heq_iff, Matrix.one_apply]
    refine ⟨hhess, ?_⟩
    rw [step2.2.2.2, hH₀_one, Matrix.mul_one]
  exact ⟨⟨step1, step2.1, step2.2.1, step2.2.2.1, step2.2.2.2⟩, step3,
    fun hnorm => ⟨step4, step5 hnorm, step6 hnorm⟩⟩

end Catlin.C84.W4
