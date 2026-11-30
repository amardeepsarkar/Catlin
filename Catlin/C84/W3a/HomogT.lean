import Mathlib
import Catlin.C84.W4a.Notation
import Catlin.C84.W2a.Normalized
import Catlin.C84.W1a.Multitype
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W1b.Lem31

set_option autoImplicit false

open scoped ComplexConjugate Matrix
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem ite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (t e : α) :
    @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P) (t e : α) :
    @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem hclass_neg {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) : -p ∈ Hclass μ t := by
  rw [← neg_one_smul ℂ p]
  exact Hclass.smul (-1 : ℂ) hp

private theorem hclass_sum {n : ℕ} {ι : Type*} {μ : Fin n → ℝ} {t : ℝ}
    (s : Finset ι) (g : ι → Poly (Fin n)) (hg : ∀ i ∈ s, g i ∈ Hclass μ t) :
    (∑ i ∈ s, g i) ∈ Hclass μ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_Hclass μ t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Hclass.add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem toFn_zero_poly {n : ℕ} (z : Cn n) :
    Poly.toFn (0 : Poly (Fin n)) z = 0 := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_one_poly {n : ℕ} (z : Cn n) :
    Poly.toFn (1 : Poly (Fin n)) z = 1 := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_C {n : ℕ} (c : ℂ) (z : Cn n) :
    Poly.toFn (MvPolynomial.C c : Poly (Fin n)) z = c := by
  simp [Poly.toFn]

private theorem toFn_neg {n : ℕ} (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (-p) z = -Poly.toFn p z := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_add {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_mul {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p * q) z = Poly.toFn p z * Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_z {n : ℕ} (i : Fin n) (z : Cn n) :
    Poly.toFn (Poly.z i) z = z i := by
  simp [Poly.toFn]

private theorem toFn_zbar {n : ℕ} (i : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zbar i) z = conj (z i) := by
  simp [Poly.toFn]

private theorem toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ j ∈ s, g j) z = ∑ j ∈ s, Poly.toFn (g j) z := by
  simp [Poly.toFn, Poly.zeval]

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Cn n) (m : Fin n) :
    (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem sum_fin_split_zero {n : ℕ} (hn : 0 < n) (g : Fin n → ℂ) :
    (∑ m : Fin n, g m) =
      g ⟨0, hn⟩ + ∑ m ∈ Finset.univ.filter (fun m : Fin n => 1 ≤ m.val), g m := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  constructor
  · intro hm
    have hval : m.val ≠ 0 := fun h0 => hm (Fin.ext h0)
    omega
  · intro hm heq
    have hval := congrArg Fin.val heq
    simp at hval
    omega

private theorem sum_fin_split_base {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n) (g : Fin n → ℂ) :
    (∑ m : Fin n, g m) =
      g ⟨0, hn⟩ +
      (∑ i : Fin p, g ⟨i.val + 1, by omega⟩) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val), g m) := by
  classical
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by omega⟩
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxP] at this; omega)
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun m : Fin n => p + 1 ≤ m.val)]
  congr 1
  let S_le : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => ¬ p + 1 ≤ m.val)
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ S_le := by simp [S_le]
  rw [← Finset.add_sum_erase S_le g h0_mem]
  congr 1
  have himg : S_le.erase ⟨0, hn⟩ = Finset.univ.image idxP := by
    ext m
    simp only [S_le, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hm0, hlt⟩
      have hm_pos : 1 ≤ m.val := by
        by_contra hle0
        exact hm0 (Fin.ext (Nat.eq_zero_of_not_pos hle0))
      exact ⟨⟨m.val - 1, by omega⟩, Fin.ext (by dsimp [idxP]; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by intro heq; have := congrArg Fin.val heq; simp [idxP] at this,
        not_le.mpr (Nat.succ_lt_succ i.isLt)⟩
  change (∑ m ∈ S_le.erase ⟨0, hn⟩, g m) = _
  rw [himg, Finset.sum_image (fun i₁ _ i₂ _ h => hidxP_inj h)]

private theorem sum_fin_split_at {n : ℕ} (q : Fin n) (g : Fin n → ℂ) :
    (∑ m : Fin n, g m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < q.val), g m) +
      g q +
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => q.val < m.val), g m) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ q)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase q) (fun m : Fin n => m.val < q.val)]
  have hlt : (Finset.univ.erase q).filter (fun m : Fin n => m.val < q.val) =
      Finset.univ.filter (fun m : Fin n => m.val < q.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨fun heq => by subst heq; omega, h⟩
  have hgt : (Finset.univ.erase q).filter (fun m : Fin n => ¬ m.val < q.val) =
      Finset.univ.filter (fun m : Fin n => q.val < m.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hmq, h⟩
      have hne : m.val ≠ q.val := fun hval => hmq (Fin.ext hval)
      omega
    · intro h
      exact ⟨fun heq => by subst heq; omega, by omega⟩
  rw [hlt, hgt]
  ring

private theorem dz_dzbar_zero_of_dz_zero_eq_one {n : ℕ} (hn : 0 < n) (r : Cn n → ℝ)
    (h1 : ∀ w : Cn n, dz ⟨0, hn⟩ (cplx r) w = 1) (a : Fin n) (z : Cn n) :
    dz a (dzbar ⟨0, hn⟩ (cplx r)) z = 0 := by
  have hbar : dzbar ⟨0, hn⟩ (cplx r) = Poly.toFn (1 : Poly (Fin n)) := by
    funext w
    have hconj : (fun y : Cn n => conj (cplx r y)) = cplx r := by
      funext y
      simp [cplx]
    have hdz := (conj_dz ⟨0, hn⟩ (cplx r) w).symm
    rw [hconj, h1 w, map_one] at hdz
    rw [hdz, toFn_one_poly]
  rw [hbar, Poly.dz_toFn, MvPolynomial.pderiv_one, toFn_zero_poly]

private theorem dz_rk_props {n : ℕ} (Λ : Weight n) {q : Fin n} (rq : Cn n → ℝ)
    (fq : Poly (Fin n))
    (hrq : ∀ z : Cn n, cplx rq z = ((2 * (z q).re : ℝ) : ℂ) + Poly.toFn fq z)
    (hdep : W2.DependsOnZ {i : Fin n | Λ q < Λ i} fq) :
    (∀ m : Fin n, m.val < q.val → ∀ z : Cn n, dz m (cplx rq) z = 0) ∧
    (∀ z : Cn n, dz q (cplx rq) z = 1) ∧
    (∀ m : Fin n, q.val < m.val → ∀ z : Cn n, dz m (cplx rq) z = dz m (Poly.toFn fq) z) := by
  have hr_poly : cplx rq = Poly.toFn (Poly.z q + Poly.zbar q + fq) := by
    funext z
    rw [hrq z, toFn_add, toFn_add, toFn_z, toFn_zbar, add_conj_eq_two_re]
  have hfq_zero : ∀ m : Fin n, m.val ≤ q.val → MvPolynomial.pderiv (Sum.inl m) fq = 0 := by
    intro m hm
    rw [Poly.pderivZ_eq_zero_iff]
    intro α β hc
    have hle : Λ m ≤ Λ q := Λ.mono (Fin.le_iff_val_le_val.mpr hm)
    have hnot : m ∉ {i : Fin n | Λ q < Λ i} := fun hlt => not_lt_of_ge hle hlt
    exact (hdep α β hc m hnot).1
  refine ⟨fun m hm z => ?_, fun z => ?_, fun m hm z => ?_⟩
  · have hmq : m ≠ q := fun heq => by subst heq; omega
    rw [hr_poly, Poly.dz_toFn, map_add, map_add, hfq_zero m (le_of_lt hm)]
    simp [Poly.z, Poly.zbar, hmq, toFn_zero_poly]
  · rw [hr_poly, Poly.dz_toFn, map_add, map_add, hfq_zero q le_rfl]
    simp [Poly.z, Poly.zbar, toFn_one_poly]
  · have hmq : m ≠ q := fun heq => by subst heq; omega
    rw [hr_poly, Poly.dz_toFn, map_add, map_add, toFn_add, toFn_add, Poly.dz_toFn]
    have hzp : MvPolynomial.pderiv (Sum.inl m) (Poly.z q) = 0 := by simp [Poly.z, hmq]
    have hzb : MvPolynomial.pderiv (Sum.inl m) (Poly.zbar q) = 0 := by simp [Poly.zbar]
    rw [hzp, hzb, toFn_zero_poly, zero_add, zero_add]

private theorem mulVec_eq_zero_iff_of_isUnit {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsUnit C) (v : Fin p → ℂ) : C *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    obtain ⟨U, hU⟩ := hC
    calc
      v = (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) * ↑U) *ᵥ v := by rw [Units.inv_mul]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ (C *ᵥ v) := by
        rw [hU, Matrix.mulVec_mulVec]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ 0 := by rw [hv]
      _ = 0 := Matrix.mulVec_zero _
  · intro hv
    rw [hv, Matrix.mulVec_zero]

/-- [c84:aux:W3-homog-T] Uniqueness, existence, and value-at-`0` characterization of homogeneous
`(1,0)` sections of `𝒯_{k}` (`p + 2 ≤ k ≤ v + 1`, `0`-based `p + 1 ≤ k.val ≤ v`) under
`(T1)`–`(T4)` and `(T6)`. -/
theorem homogT {n p v : ℕ} (hv : v < n)
    (B : BoundarySystem n Set.univ 0 p v)
    (Λ : Weight n)
    (hGamma : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (hHomog : B ∈ HomogeneousSystem p v Λ)
    (hNorm : Normalized p v B.toBoundaryData)
    (hComm : commutatorMultitypeV B = Λ.prefixTuple v)
    (hPsh : IsPshOn Set.univ B.r1)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val ≤ v) :
    (∀ L L' : VField n,
      L ∈ HclassVF10 Λ.recip (Λ.recip k) →
      B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L →
      L' ∈ HclassVF10 Λ.recip (Λ.recip k) →
      B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L' →
      L 0 = L' 0 → L = L') ∧
    (∀ a : Cn n,
      (∀ j : Fin n, ¬(k.val ≤ j.val ∧ Λ j = Λ k) → a j = 0) →
      ∃ L : VField n,
        L ∈ HclassVF10 Λ.recip (Λ.recip k) ∧
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L ∧
        L 0 = a ∧
        (∀ j : Fin n, k.val ≤ j.val → ∀ z : Cn n, L z j = a j) ∧
        (∀ K : ℕ, k.val ≤ K → (∀ j : Fin n, K < j.val → a j = 0) →
          ∀ j : Fin n, K < j.val → ∀ z : Cn n, L z j = 0)) ∧
    (∀ L : VField n,
      L ∈ HclassVF10 Λ.recip (Λ.recip k) →
      B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L →
      ∀ j : Fin n, ¬(k.val ≤ j.val ∧ Λ j = Λ k) → L 0 j = 0) := by
  obtain ⟨f, C, h_rk, h_r1, h_dzr1, h_d0, hC, h_Lk⟩ :=
    normalForm hv B Λ hGamma hStd hHomog hNorm hComm hPsh
  obtain ⟨P1, hP1_hom, hP1_fn⟩ :=
    ((isHomogRelativeTo_univ_iff Λ B).mp hHomog.2).1
  have hp_le_n : p + 1 ≤ n := le_trans B.hpv B.hvn
  let i₀ : Fin n := ⟨0, B.hn⟩
  let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by have := B.hpv; omega⟩
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp hStd.isFinite
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  have hrecip_i₀ : Λ.recip i₀ = 1 := by
    simp [Weight.recip_apply, hStd.hasBaseWeights.1 B.hn, i₀]
  have hrecip_idxP : ∀ j : Fin p, Λ.recip (idxP j) = 1 / 2 := by
    intro j
    have h2 : Λ (idxP j) = 2 :=
      hStd.hasBaseWeights.2 (idxP j) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt j.isLt)
    rw [Weight.recip_apply, h2]
    change (2 : ℝ)⁻¹ = 1 / 2
    norm_num
  have hBL_coord :
      (∀ (l m : Fin p) (z : Cn n), B.L (idxP l) z (idxP m) = C l m) ∧
      (∀ (l : Fin p) (b : Fin n), p + 1 ≤ b.val → ∀ z : Cn n, B.L (idxP l) z b = 0) := by
    refine ⟨fun l m z => ?_, fun l b hb z => ?_⟩
    · rw [hC.2 l z, cn_sum_apply]
      have hne0 : idxP m ≠ i₀ := fun heq => by
        have := congrArg Fin.val heq; dsimp [idxP, i₀] at this; omega
      have hsingle :
          (∑ i : Fin p, (C l i • (Cn.e (idxP i) - dz (idxP i) (cplx B.r1) z • Cn.e i₀)) (idxP m)) =
            (C l m • (Cn.e (idxP m) - dz (idxP m) (cplx B.r1) z • Cn.e i₀)) (idxP m) := by
        refine Finset.sum_eq_single m (fun i _ him => ?_) (fun hm => absurd (Finset.mem_univ m) hm)
        change C l i * ((Cn.e (idxP i) : Cn n) (idxP m) -
          dz (idxP i) (cplx B.r1) z * (Cn.e i₀ : Cn n) (idxP m)) = 0
        have hne : idxP m ≠ idxP i := fun heq => him (Fin.ext (by
          have := congrArg Fin.val heq; dsimp [idxP] at this; omega)).symm
        simp [hne0, hne]
      rw [hsingle]
      change C l m * ((Cn.e (idxP m) : Cn n) (idxP m) -
        dz (idxP m) (cplx B.r1) z * (Cn.e i₀ : Cn n) (idxP m)) = C l m
      simp [hne0]
    · rw [hC.2 l z, cn_sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      change C l i * ((Cn.e (idxP i) : Cn n) b -
        dz (idxP i) (cplx B.r1) z * (Cn.e i₀ : Cn n) b) = 0
      have hne0 : b ≠ i₀ := fun heq => by
        have := congrArg Fin.val heq; dsimp [i₀] at this; omega
      have hnei : b ≠ idxP i := fun heq => by
        have := congrArg Fin.val heq; dsimp [idxP] at this; have := i.isLt; omega
      simp [hne0, hnei]
  -- Step 1: Tail coefficients (j ≥ k) are constants (0 if λ_j > λ_k), and L^j(0) = 0 for j < k; gives (c)
  have step1 :
      ∀ L : VField n,
        L ∈ HclassVF10 Λ.recip (Λ.recip k) →
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L →
        (∀ j : Fin n, k.val ≤ j.val → ∀ z : Cn n, L z j = L 0 j) ∧
        (∀ j : Fin n, ¬(k.val ≤ j.val ∧ Λ j = Λ k) → L 0 j = 0) := by
    intro L hL hT
    have htail : ∀ j : Fin n, k.val ≤ j.val →
        (∀ z : Cn n, L z j = L 0 j) ∧ (Λ j ≠ Λ k → L 0 j = 0) := by
      intro j hjk
      obtain ⟨q, hq_hom, hq_fn⟩ := hL j
      have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
        rw [hinv_lam]; exact hq_hom
      have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr hjk
      by_cases hΛ : Λ j = Λ k
      · have hw0 : Λ.recip j - Λ.recip k = 0 := by
          simp [Weight.recip_apply, hΛ]
        obtain ⟨c, rfl⟩ := (weightVars hlam_pos hq_hom').1.2 hw0
        have hz : ∀ z : Cn n, L z j = c := fun z => by
          have h := congrFun hq_fn z
          simpa [VField.coeff, toFn_C] using h
        refine ⟨fun z => (hz z).trans (hz 0).symm, fun hne => absurd hΛ hne⟩
      · have hlt : Λ k < Λ j := lt_of_le_of_ne (Λ.mono hkj) (Ne.symm hΛ)
        have hw_lt : Λ.recip j - Λ.recip k < 0 :=
          sub_lt_zero.mpr ((wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le j)).mpr hlt)
        have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hw_lt
        have hz : ∀ z : Cn n, L z j = 0 := fun z => by
          have h := congrFun hq_fn z
          simpa [VField.coeff, hq0, toFn_zero_poly] using h
        refine ⟨fun z => (hz z).trans (hz 0).symm, fun _ => hz 0⟩
    have hhead : ∀ j : Fin n, j.val < k.val → L 0 j = 0 := by
      intro j hjk
      by_cases hj0 : j.val = 0
      · have hji₀ : j = i₀ := Fin.ext hj0
        rw [hji₀, ← h_d0.1 i₀ (W4.zero_isActiveSystemIdx B.hn p v) (L 0),
          dAt_eq_dzDir, ← VField.apply_eq_dzDir]
        exact hT.1 0 (Set.mem_univ 0)
      · by_cases hjp : j.val ≤ p
        · let j₀ : Fin p := ⟨j.val - 1, by omega⟩
          have hj_eq : j = idxP j₀ := Fin.ext (by dsimp [idxP, j₀]; omega)
          let vec : Fin p → ℂ := fun i => conj (L 0 (idxP i))
          have hC_mul : C *ᵥ vec = 0 := by
            funext l
            have hdd := hT.2.1 (idxP l) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt l.isLt)
              0 (Set.mem_univ 0)
            change CVField.ddbar (cplx B.r1) (CVField.ofHol L)
              (CVField.ofBar (B.L (idxP l))) 0 = 0 at hdd
            rw [CVField.ddbar_ofHol_ofBar, h_d0.2] at hdd
            have hconj := congrArg (starRingEnd ℂ) hdd
            simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at hconj
            change (∑ i : Fin p, C l i * vec i) = 0
            refine (Finset.sum_congr rfl fun i _ => ?_).trans hconj
            rw [hBL_coord.1 l i 0, mul_comm]
          have hvec0 : vec = 0 := (mulVec_eq_zero_iff_of_isUnit hC.1 vec).mp hC_mul
          have hvj : conj (L 0 (idxP j₀)) = 0 := congrFun hvec0 j₀
          rw [hj_eq]
          exact (starRingEnd ℂ).injective (by simpa using hvj)
        · have hj1 : p + 1 ≤ j.val := by omega
          have hjv : j.val < v := lt_of_lt_of_le hjk hkv
          rw [← h_d0.1 j (W4.isActiveSystemIdx_of_between hj1 hjv) (L 0),
            dAt_eq_dzDir, ← VField.apply_eq_dzDir]
          exact hT.2.2 j hj1 hjk 0 (Set.mem_univ 0)
    refine ⟨fun j hjk => (htail j hjk).1, fun j hnot => ?_⟩
    by_cases hjk : k.val ≤ j.val
    · have hne : Λ j ≠ Λ k := fun hΛ => hnot ⟨hjk, hΛ⟩
      exact (htail j hjk).2 hne
    · exact hhead j (lt_of_not_ge hjk)
  -- Step 2: Triangular system characterization of SatisfiesTOn p k.val
  have step2 :
      ∀ D : VField n,
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ D ↔
          (∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val → ∀ z : Cn n,
            D z q = - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
              D z i * dz i (Poly.toFn (f q)) z) ∧
          (∀ j : Fin p, ∀ z : Cn n,
            D z (idxP j) =
              - ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
                D z i * dz i (Poly.toFn (Poly.conjPoly (f (idxP j)))) z) ∧
          (∀ z : Cn n,
            D z i₀ =
              - ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
                D z i * dz i (cplx B.r1) z) := by
    intro D
    have hr1_iff :
        (∀ z ∈ (Set.univ : Set (Cn n)), D.apply (cplx (B.toBoundaryData.r ⟨0, B.hn⟩)) z = 0) ↔
          (∀ z : Cn n, D z i₀ =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
              D z i * dz i (cplx B.r1) z) := by
      refine ⟨fun h z => ?_, fun h z _ => ?_⟩
      · have hz := h z (Set.mem_univ z)
        change D.apply (cplx B.r1) z = 0 at hz
        rw [VField.apply_def, sum_fin_split_zero B.hn] at hz
        change D z i₀ * dz i₀ (cplx B.r1) z +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
            D z i * dz i (cplx B.r1) z = 0 at hz
        rw [h_dzr1.1 z, mul_one] at hz
        exact eq_neg_of_add_eq_zero_left hz
      · change D.apply (cplx B.r1) z = 0
        rw [VField.apply_def, sum_fin_split_zero B.hn]
        change D z i₀ * dz i₀ (cplx B.r1) z +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
            D z i * dz i (cplx B.r1) z = 0
        rw [h_dzr1.1 z, mul_one, h z, neg_add_cancel]
    have hrk_iff :
        (∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val →
            ∀ z ∈ (Set.univ : Set (Cn n)), D.apply (cplx (B.toBoundaryData.r q)) z = 0) ↔
          (∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val → ∀ z : Cn n,
            D z q = - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
              D z i * dz i (Poly.toFn (f q)) z) := by
      refine forall₃_congr fun q hq1 hqk => ?_
      have hqv : q.val < v := lt_of_lt_of_le hqk hkv
      obtain ⟨hrq_eq, _, _, hdep, _, _⟩ := h_rk q hq1 hqv
      obtain ⟨hlt0, hself1, hgtf⟩ := dz_rk_props Λ (B.r q) (f q) hrq_eq hdep
      have happly : ∀ z : Cn n, D.apply (cplx (B.r q)) z =
          D z q + ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
            D z i * dz i (Poly.toFn (f q)) z := by
        intro z
        rw [VField.apply_def, sum_fin_split_at q]
        have h1 : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < q.val),
            D z m * dz m (cplx (B.r q)) z) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [hlt0 m (Finset.mem_filter.mp hm).2 z, mul_zero]
        have h2 : (∑ m ∈ Finset.univ.filter (fun m : Fin n => q.val < m.val),
            D z m * dz m (cplx (B.r q)) z) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => q.val < m.val),
              D z m * dz m (Poly.toFn (f q)) z := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hgtf m (Finset.mem_filter.mp hm).2 z]
        rw [h1, zero_add, hself1 z, mul_one, h2]
      constructor
      · intro h z
        have hz := h z (Set.mem_univ z)
        change D.apply (cplx (B.r q)) z = 0 at hz
        rw [happly z] at hz
        exact eq_neg_of_add_eq_zero_left hz
      · intro h z _
        rw [happly z, h z, neg_add_cancel]
    have hddbar_iff :
        (∀ l : Fin n, 1 ≤ l.val → l.val ≤ p → ∀ z ∈ (Set.univ : Set (Cn n)),
            CVField.ddbar (cplx (B.toBoundaryData.r ⟨0, B.hn⟩)) (CVField.ofHol D)
              (CVField.ofBar (B.toBoundaryData.L l)) z = 0) ↔
          (∀ j : Fin p, ∀ z : Cn n,
            D z (idxP j) =
              - ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
                D z i * dz i (Poly.toFn (Poly.conjPoly (f (idxP j)))) z) := by
      have hdd_eq : ∀ (l : Fin p) (z : Cn n),
          CVField.ddbar (cplx B.r1) (CVField.ofHol D) (CVField.ofBar (B.L (idxP l))) z =
            ∑ m : Fin p, conj (C l m) *
              (D z (idxP m) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
                D z i * dz i (Poly.toFn (Poly.conjPoly (f (idxP m)))) z) := by
        intro l z
        rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
        have hinner : ∀ a : Fin n,
            (∑ b : Fin n, dz a (dzbar b (cplx B.r1)) z * D z a * conj (B.L (idxP l) z b)) =
              ∑ m : Fin p, conj (C l m) * (dz a (dzbar (idxP m) (cplx B.r1)) z * D z a) := by
          intro a
          rw [sum_fin_split_base B.hn hp_le_n]
          have hb0 : dz a (dzbar i₀ (cplx B.r1)) z * D z a * conj (B.L (idxP l) z i₀) = 0 := by
            rw [dz_dzbar_zero_of_dz_zero_eq_one B.hn B.r1 h_dzr1.1 a z, zero_mul, zero_mul]
          have hbtail : (∑ b ∈ Finset.univ.filter (fun b : Fin n => p + 1 ≤ b.val),
              dz a (dzbar b (cplx B.r1)) z * D z a * conj (B.L (idxP l) z b)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [hBL_coord.2 l b (Finset.mem_filter.mp hb).2 z, map_zero, mul_zero]
          rw [hb0, zero_add, hbtail, add_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hBL_coord.1 l m z]
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [sum_fin_split_base B.hn hp_le_n]
        have ha0 : dz i₀ (dzbar (idxP m) (cplx B.r1)) z * D z i₀ = 0 := by
          rw [h_dzr1.2.1 (idxP m) z, zero_mul]
        have hamid : (∑ j : Fin p, dz (idxP j) (dzbar (idxP m) (cplx B.r1)) z * D z (idxP j)) =
            D z (idxP m) := by
          have hterm : ∀ j : Fin p,
              dz (idxP j) (dzbar (idxP m) (cplx B.r1)) z * D z (idxP j) =
                if j = m then D z (idxP j) else 0 := by
            intro j
            have hj_sp : W4.IsSpecialIdx p (idxP j) := ⟨by dsimp [idxP]; omega, Nat.succ_le_of_lt j.isLt⟩
            have hm_sp : W4.IsSpecialIdx p (idxP m) := ⟨by dsimp [idxP]; omega, Nat.succ_le_of_lt m.isLt⟩
            rw [h_dzr1.2.2.1 (idxP j) (idxP m) hj_sp hm_sp z]
            by_cases hjm : j = m
            · subst hjm; simp
            · have hne : idxP j ≠ idxP m := fun heq => hjm (Fin.ext (by
                have := congrArg Fin.val heq; dsimp [idxP] at this; omega))
              simp [hjm, hne]
          simp_rw [hterm]
          simp [Finset.sum_ite_eq']
        have hatail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
            dz i (dzbar (idxP m) (cplx B.r1)) z * D z i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
              D z i * dz i (Poly.toFn (Poly.conjPoly (f (idxP m)))) z := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [h_dzr1.2.2.2 i m (Finset.mem_filter.mp hi).2 z]
          have hconj_fn : (fun w : Cn n => conj (Poly.toFn (f (idxP m)) w)) =
              Poly.toFn (Poly.conjPoly (f (idxP m))) :=
            funext fun w => (Poly.toFn_conjPoly (f (idxP m)) w).symm
          rw [hconj_fn, mul_comm]
        rw [ha0, zero_add, hamid, hatail]
      constructor
      · intro h j z
        let err : Fin p → ℂ := fun m =>
          D z (idxP m) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
            D z i * dz i (Poly.toFn (Poly.conjPoly (f (idxP m)))) z
        have hC_mul : C *ᵥ (fun m => conj (err m)) = 0 := by
          funext l
          have hl := h (idxP l) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt l.isLt) z (Set.mem_univ z)
          change CVField.ddbar (cplx B.r1) (CVField.ofHol D) (CVField.ofBar (B.L (idxP l))) z = 0 at hl
          rw [hdd_eq l z] at hl
          have hconj := congrArg (starRingEnd ℂ) hl
          simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at hconj
          exact hconj
        have herr0 : (fun m => conj (err m)) = 0 :=
          (mulVec_eq_zero_iff_of_isUnit hC.1 _).mp hC_mul
        have hj0 : conj (err j) = 0 := congrFun herr0 j
        have herrj : err j = 0 := (starRingEnd ℂ).injective (by simpa using hj0)
        exact eq_neg_of_add_eq_zero_left herrj
      · intro h l hl1 hlp z _
        let l₀ : Fin p := ⟨l.val - 1, by omega⟩
        have hl_eq : l = idxP l₀ := Fin.ext (by dsimp [idxP, l₀]; omega)
        rw [hl_eq]
        change CVField.ddbar (cplx B.r1) (CVField.ofHol D) (CVField.ofBar (B.L (idxP l₀))) z = 0
        rw [hdd_eq l₀ z]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [h m z, neg_add_cancel, mul_zero]
    unfold BoundaryData.SatisfiesTOn
    rw [hr1_iff, hddbar_iff, hrk_iff]
    tauto
  -- Explicit polynomial solution constructor for Steps 3 and 5
  let highPoly : Cn n → ℕ → Fin n → Poly (Fin n) := fun a =>
    Nat.rec
      (fun q => if k.val ≤ q.val then MvPolynomial.C (a q) else 0)
      (fun d prev q =>
        if d < k.val ∧ q.val = k.val - (d + 1) then
          - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
              prev i * MvPolynomial.pderiv (Sum.inl i) (f q)
        else prev q)
  have highPoly_inv : ∀ (a : Cn n) (d₁ m : ℕ) (q : Fin n),
      k.val - d₁ ≤ q.val → highPoly a (d₁ + m) q = highPoly a d₁ q := by
    intro a d₁ m q hq
    induction m with
    | zero => rfl
    | succ m ih =>
      change (if d₁ + m < k.val ∧ q.val = k.val - (d₁ + m + 1) then _ else highPoly a (d₁ + m) q) = _
      have hnot : ¬ (d₁ + m < k.val ∧ q.val = k.val - (d₁ + m + 1)) := by
        rintro ⟨hlt, heq⟩
        omega
      simp only [hnot, ↓reduceIte]
      exact ih
  let dHigh : Cn n → Fin n → Poly (Fin n) := fun a => highPoly a k.val
  let dMid : Cn n → Fin n → Poly (Fin n) := fun a q =>
    if p + 1 ≤ q.val then dHigh a q
    else if 1 ≤ q.val then
      - ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
          dHigh a i * MvPolynomial.pderiv (Sum.inl i) (Poly.conjPoly (f q))
    else 0
  let dPoly : Cn n → Fin n → Poly (Fin n) := fun a q =>
    if 1 ≤ q.val then dMid a q
    else
      - ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
          dMid a i * MvPolynomial.pderiv (Sum.inl i) P1
  -- Step 3: Uniqueness from tail components and polynomial solution of the triangular system
  have step3 :
      (∀ D₁ D₂ : VField n,
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ D₁ →
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ D₂ →
        (∀ j : Fin n, k.val ≤ j.val → ∀ z : Cn n, D₁ z j = D₂ z j) →
        D₁ = D₂) ∧
      (∀ a : Cn n,
        (∀ j : Fin n, k.val ≤ j.val → dPoly a j = MvPolynomial.C (a j)) ∧
        (∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val →
          dPoly a q = - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
            dPoly a i * MvPolynomial.pderiv (Sum.inl i) (f q)) ∧
        (∀ j : Fin p,
          dPoly a (idxP j) =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
              dPoly a i * MvPolynomial.pderiv (Sum.inl i) (Poly.conjPoly (f (idxP j)))) ∧
        (dPoly a i₀ =
          - ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
            dPoly a i * MvPolynomial.pderiv (Sum.inl i) P1)) := by
    refine ⟨?_, ?_⟩
    · intro D₁ D₂ hT₁ hT₂ htail
      obtain ⟨h1_rk, h1_mid, h1_0⟩ := (step2 D₁).mp hT₁
      obtain ⟨h2_rk, h2_mid, h2_0⟩ := (step2 D₂).mp hT₂
      have h_rk_eq : ∀ d : ℕ, ∀ q : Fin n, p + 1 ≤ q.val → k.val - d ≤ q.val →
          ∀ z : Cn n, D₁ z q = D₂ z q := by
        intro d
        induction d with
        | zero =>
          intro q _ hqk z
          exact htail q (by simpa using hqk) z
        | succ d ih =>
          intro q hq1 hqk z
          by_cases hle : k.val - d ≤ q.val
          · exact ih q hq1 hle z
          · have hqk' : q.val < k.val := by omega
            rw [h1_rk q hq1 hqk' z, h2_rk q hq1 hqk' z]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hqi : q.val < i.val := (Finset.mem_filter.mp hi).2
            have hi1 : p + 1 ≤ i.val := by omega
            have hik : k.val - d ≤ i.val := by omega
            rw [ih i hi1 hik z]
      have h_ge_p1 : ∀ q : Fin n, p + 1 ≤ q.val → ∀ z : Cn n, D₁ z q = D₂ z q :=
        fun q hq1 z => h_rk_eq k.val q hq1 (by simp) z
      have h_mid : ∀ j : Fin p, ∀ z : Cn n, D₁ z (idxP j) = D₂ z (idxP j) := by
        intro j z
        rw [h1_mid j z, h2_mid j z]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h_ge_p1 i (Finset.mem_filter.mp hi).2 z]
      have h_pos : ∀ q : Fin n, 1 ≤ q.val → ∀ z : Cn n, D₁ z q = D₂ z q := by
        intro q hq1 z
        by_cases hqp : p + 1 ≤ q.val
        · exact h_ge_p1 q hqp z
        · let j : Fin p := ⟨q.val - 1, by omega⟩
          have hj_eq : q = idxP j := Fin.ext (by dsimp [idxP, j]; omega)
          rw [hj_eq]
          exact h_mid j z
      have h_i0 : ∀ z : Cn n, D₁ z i₀ = D₂ z i₀ := by
        intro z
        rw [h1_0 z, h2_0 z]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h_pos i (Finset.mem_filter.mp hi).2 z]
      funext z
      apply Cn.ext
      intro q
      by_cases hq0 : q.val = 0
      · rw [show q = i₀ from Fin.ext hq0]
        exact h_i0 z
      · exact h_pos q (Nat.pos_of_ne_zero hq0) z
    · intro a
      have hdHigh_ge : ∀ q : Fin n, k.val ≤ q.val → dHigh a q = MvPolynomial.C (a q) := by
        intro q hq
        have heq := highPoly_inv a 0 k.val q (by simpa using hq)
        rw [zero_add] at heq
        change highPoly a k.val q = _
        rw [heq]
        change (if k.val ≤ q.val then MvPolynomial.C (a q) else 0) = _
        simp only [hq, ↓reduceIte]
      have hdHigh_rec : ∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val →
          dHigh a q = - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
            dHigh a i * MvPolynomial.pderiv (Sum.inl i) (f q) := by
        intro q hq1 hqk
        let d₀ := k.val - q.val - 1
        have hd₀_lt : d₀ < k.val := by omega
        have hd₀_add : d₀ + 1 ≤ k.val := by omega
        have hq_eq : q.val = k.val - (d₀ + 1) := by omega
        have hinv_q : dHigh a q = highPoly a (d₀ + 1) q := by
          have := highPoly_inv a (d₀ + 1) (k.val - (d₀ + 1)) q (by omega)
          rwa [Nat.add_sub_of_le hd₀_add] at this
        rw [hinv_q]
        change (if d₀ < k.val ∧ q.val = k.val - (d₀ + 1) then
          - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
            highPoly a d₀ i * MvPolynomial.pderiv (Sum.inl i) (f q)
          else highPoly a d₀ q) = _
        have hcond : d₀ < k.val ∧ q.val = k.val - (d₀ + 1) := ⟨hd₀_lt, hq_eq⟩
        rw [ite_true hcond]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hqi : q.val < i.val := (Finset.mem_filter.mp hi).2
        have hik : k.val - d₀ ≤ i.val := by omega
        have hinv_i : dHigh a i = highPoly a d₀ i := by
          have := highPoly_inv a d₀ (k.val - d₀) i hik
          rwa [Nat.add_sub_of_le (le_of_lt hd₀_lt)] at this
        rw [hinv_i]
      have hdPoly_ge_p1 : ∀ q : Fin n, p + 1 ≤ q.val → dPoly a q = dHigh a q := by
        intro q hq
        have h1 : 1 ≤ q.val := by omega
        simp only [dPoly, dMid, h1, hq, ↓reduceIte]
      have hdPoly_ge_1 : ∀ q : Fin n, 1 ≤ q.val → dPoly a q = dMid a q := by
        intro q hq
        simp only [dPoly, hq, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hjk
        rw [hdPoly_ge_p1 j (le_trans hk1 hjk)]
        exact hdHigh_ge j hjk
      · intro q hq1 hqk
        rw [hdPoly_ge_p1 q hq1, hdHigh_rec q hq1 hqk]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hqi : q.val < i.val := (Finset.mem_filter.mp hi).2
        rw [hdPoly_ge_p1 i (by omega)]
      · intro j
        have h1 : 1 ≤ (idxP j).val := by dsimp [idxP]; omega
        have hnot : ¬ p + 1 ≤ (idxP j).val := by dsimp [idxP]; have := j.isLt; omega
        have hmid_j : dMid a (idxP j) =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin n => p + 1 ≤ i.val),
              dHigh a i * MvPolynomial.pderiv (Sum.inl i) (Poly.conjPoly (f (idxP j))) := by
          change (if p + 1 ≤ (idxP j).val then _ else if 1 ≤ (idxP j).val then _ else _) = _
          simp only [hnot, h1, ↓reduceIte]
        rw [hdPoly_ge_1 (idxP j) h1, hmid_j]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hdPoly_ge_p1 i (Finset.mem_filter.mp hi).2]
      · have hnot1 : ¬ 1 ≤ i₀.val := by simp [i₀]
        have h0_eq : dPoly a i₀ =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
              dMid a i * MvPolynomial.pderiv (Sum.inl i) P1 := by
          change (if 1 ≤ i₀.val then _ else _) = _
          simp only [hnot1, ↓reduceIte]
        rw [h0_eq]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hdPoly_ge_1 i (Finset.mem_filter.mp hi).2]
  -- Step 4: Part (a) from Steps 1 and 3
  have step4 :
      ∀ L L' : VField n,
        L ∈ HclassVF10 Λ.recip (Λ.recip k) →
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L →
        L' ∈ HclassVF10 Λ.recip (Λ.recip k) →
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L' →
        L 0 = L' 0 → L = L' := by
    intro L L' hL hT hL' hT' h0
    apply step3.1 L L' hT hT'
    intro j hjk z
    rw [(step1 L hL hT).1 j hjk z, (step1 L' hL' hT').1 j hjk z, h0]
  -- Step 5: Weight check via lem31 and Part (b)
  have step5 :
      ∀ a : Cn n,
        (∀ j : Fin n, ¬(k.val ≤ j.val ∧ Λ j = Λ k) → a j = 0) →
        ∃ L : VField n,
          L ∈ HclassVF10 Λ.recip (Λ.recip k) ∧
          B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L ∧
          L 0 = a ∧
          (∀ j : Fin n, k.val ≤ j.val → ∀ z : Cn n, L z j = a j) ∧
          (∀ K : ℕ, k.val ≤ K → (∀ j : Fin n, K < j.val → a j = 0) →
            ∀ j : Fin n, K < j.val → ∀ z : Cn n, L z j = 0) := by
    intro a ha
    have hlem31 := (lem31 Λ).2.1
    have hhigh_hom : ∀ d : ℕ, ∀ q : Fin n, p + 1 ≤ q.val → k.val - d ≤ q.val →
        highPoly a d q ∈ Hclass Λ.recip (Λ.recip q - Λ.recip k) := by
      intro d
      induction d with
      | zero =>
        intro q _ hqk
        have hkq : k.val ≤ q.val := by simpa using hqk
        change (if k.val ≤ q.val then MvPolynomial.C (a q) else 0) ∈ _
        rw [ite_true hkq]
        by_cases hΛ : Λ q = Λ k
        · have hw0 : Λ.recip q - Λ.recip k = 0 := by simp [Weight.recip_apply, hΛ]
          rw [hw0, mem_Hclass_iff]
          intro α β hc
          by_cases h0 : α = 0 ∧ β = 0
          · rcases h0 with ⟨rfl, rfl⟩; exact wt_zero _
          · exfalso
            apply hc
            rw [Poly.zcoeff_C]
            split_ifs
            rfl
        · have haq : a q = 0 := ha q (fun h => hΛ h.2)
          rw [haq, map_zero]
          exact zero_mem_Hclass _ _
      | succ d ih =>
        intro q hq1 hqk
        change (if d < k.val ∧ q.val = k.val - (d + 1) then
          - ∑ i ∈ Finset.univ.filter (fun i : Fin n => q.val < i.val),
            highPoly a d i * MvPolynomial.pderiv (Sum.inl i) (f q)
          else highPoly a d q) ∈ _
        by_cases hcond : d < k.val ∧ q.val = k.val - (d + 1)
        · rw [ite_true hcond]
          apply hclass_neg
          apply hclass_sum
          intro i hi
          have hqi : q.val < i.val := (Finset.mem_filter.mp hi).2
          have hi_hom : highPoly a d i ∈ Hclass Λ.recip (Λ.recip i - Λ.recip k) :=
            ih i (by omega) (by omega)
          have hqv : q.val < v := by omega
          have hfq_hom : f q ∈ Hclass Λ.recip (Λ.recip q) := (h_rk q hq1 hqv).2.1
          have hder_hom : MvPolynomial.pderiv (Sum.inl i) (f q) ∈
              Hclass Λ.recip (Λ.recip q - Λ.recip i) :=
            (hlem31 (Λ.recip q) (f q) hfq_hom i).1
          have hw_eq : (Λ.recip i - Λ.recip k) + (Λ.recip q - Λ.recip i) =
              Λ.recip q - Λ.recip k := by ring
          rw [← hw_eq]
          exact Hclass.mul hi_hom hder_hom
        · rw [ite_false hcond]
          exact ih q hq1 (by omega)
    have hdHigh_hom : ∀ q : Fin n, p + 1 ≤ q.val →
        dHigh a q ∈ Hclass Λ.recip (Λ.recip q - Λ.recip k) :=
      fun q hq1 => hhigh_hom k.val q hq1 (by simp)
    have hdMid_hom : ∀ q : Fin n, 1 ≤ q.val →
        dMid a q ∈ Hclass Λ.recip (Λ.recip q - Λ.recip k) := by
      intro q hq1
      by_cases hqp : p + 1 ≤ q.val
      · simp only [dMid, hqp, ↓reduceIte]
        exact hdHigh_hom q hqp
      · simp only [dMid, hqp, hq1, ↓reduceIte]
        apply hclass_neg
        apply hclass_sum
        intro i hi
        have hi_p1 : p + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        have hi_hom := hdHigh_hom i hi_p1
        let j : Fin p := ⟨q.val - 1, by omega⟩
        have hj_eq : q = idxP j := Fin.ext (by dsimp [idxP, j]; omega)
        have hfq_hom : f q ∈ Hclass Λ.recip (1 / 2 : ℝ) := by
          rw [hj_eq]; exact h_r1.2.2.1 j
        have hq_recip : Λ.recip q = (1 / 2 : ℝ) := by
          rw [hj_eq]; exact hrecip_idxP j
        have hcfq_hom : Poly.conjPoly (f q) ∈ Hclass Λ.recip (Λ.recip q) := by
          rw [hq_recip]
          exact Poly.IsHomog.conjPoly hfq_hom
        have hder_hom : MvPolynomial.pderiv (Sum.inl i) (Poly.conjPoly (f q)) ∈
            Hclass Λ.recip (Λ.recip q - Λ.recip i) :=
          (hlem31 (Λ.recip q) (Poly.conjPoly (f q)) hcfq_hom i).1
        have hw_eq : (Λ.recip i - Λ.recip k) + (Λ.recip q - Λ.recip i) =
            Λ.recip q - Λ.recip k := by ring
        rw [← hw_eq]
        exact Hclass.mul hi_hom hder_hom
    have hdPoly_hom : ∀ q : Fin n, dPoly a q ∈ Hclass Λ.recip (Λ.recip q - Λ.recip k) := by
      intro q
      by_cases hq1 : 1 ≤ q.val
      · simp only [dPoly, hq1, ↓reduceIte]
        exact hdMid_hom q hq1
      · have hq0 : q = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp only [dPoly, hq1, ↓reduceIte]
        apply hclass_neg
        apply hclass_sum
        intro i hi
        have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        have hi_hom := hdMid_hom i hi1
        have hP1_hom' : P1 ∈ Hclass Λ.recip (Λ.recip q) := by
          rw [hq0]
          exact hP1_hom
        have hder_hom : MvPolynomial.pderiv (Sum.inl i) P1 ∈
            Hclass Λ.recip (Λ.recip q - Λ.recip i) :=
          (hlem31 (Λ.recip q) P1 hP1_hom' i).1
        have hw_eq : (Λ.recip i - Λ.recip k) + (Λ.recip q - Λ.recip i) =
            Λ.recip q - Λ.recip k := by ring
        rw [← hw_eq]
        exact Hclass.mul hi_hom hder_hom
    let L : VField n := VField.ofCoeff (fun q => Poly.toFn (dPoly a q))
    have hL_mem : L ∈ HclassVF10 Λ.recip (Λ.recip k) :=
      fun q => ⟨dPoly a q, hdPoly_hom q, rfl⟩
    obtain ⟨h_ge, h_rk_eq, h_mid_eq, h_0_eq⟩ := step3.2 a
    have hL_sat : B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ L := by
      rw [step2 L]
      refine ⟨fun q hq1 hqk z => ?_, fun j z => ?_, fun z => ?_⟩
      · change Poly.toFn (dPoly a q) z = _
        rw [h_rk_eq q hq1 hqk, toFn_neg, toFn_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toFn_mul, Poly.dz_toFn]
        rfl
      · change Poly.toFn (dPoly a (idxP j)) z = _
        rw [h_mid_eq j, toFn_neg, toFn_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toFn_mul, Poly.dz_toFn]
        rfl
      · have hP1_r1 : cplx B.r1 = Poly.toFn P1 := hP1_fn
        change Poly.toFn (dPoly a i₀) z = _
        rw [h_0_eq, toFn_neg, toFn_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toFn_mul, hP1_r1, Poly.dz_toFn]
        rfl
    have hL_tail : ∀ j : Fin n, k.val ≤ j.val → ∀ z : Cn n, L z j = a j := by
      intro j hjk z
      change Poly.toFn (dPoly a j) z = a j
      rw [h_ge j hjk, toFn_C]
    have hL_zero : L 0 = a := by
      apply Cn.ext
      intro j
      by_cases hjk : k.val ≤ j.val
      · exact hL_tail j hjk 0
      · have hL0j : L 0 j = 0 := (step1 L hL_mem hL_sat).2 j (fun h => hjk h.1)
        have haj : a j = 0 := ha j (fun h => hjk h.1)
        exact hL0j.trans haj.symm
    refine ⟨L, hL_mem, hL_sat, hL_zero, hL_tail, ?_⟩
    intro K hK haK j hKj z
    rw [hL_tail j (le_trans hK (le_of_lt hKj)) z, haK j hKj]
  exact ⟨step4, step5, fun L hL hT => (step1 L hL hT).2⟩

end Catlin.C84.W3
