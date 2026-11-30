import Mathlib
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.DetWeight
import Catlin.C84.W4b.FieldWeight
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.ListWeight
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

private theorem coord_mem_HclassFn {n : ℕ} (μ : Fin n → ℝ) (m : Fin n) :
    (fun z : Cn n => z m) ∈ HclassFn μ (μ m) := by
  refine ⟨Poly.z m, ?_, ?_⟩
  · simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl m))
  · funext z
    simp [Poly.toFn, Poly.zeval_z]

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

private theorem eq_at_zero_of_mem_HclassFn_zero {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip 0) (z : Cn n) : f z = f 0 := by
  rw [(Hcalculus Λ hfin).1.2.2.2] at hf
  rcases hf with ⟨c, rfl⟩
  rfl

private theorem dz_coord_zero {n : ℕ} (j m : Fin n) :
    dz j (fun z : Cn n => z m) 0 = if j = m then 1 else 0 := by
  have hfn : (fun z : Cn n => z m) = Poly.toFn (Poly.z m) := by
    funext z
    simp [Poly.toFn, Poly.zeval_z]
  have hdz : dz j (Poly.toFn (Poly.z m)) 0 = Poly.zcoeff (Poly.z m) (Pi.single j 1) 0 := by
    rw [Poly.dz_toFn, Poly.toFn_zero_pt, ← Poly.zeval_zero, Poly.zeval_zero_eq_zcoeff,
      Poly.zcoeff_pderivZ, zero_add]
    simp
  have hz : (Poly.z m : Poly (Fin n)) = Poly.zmono (Pi.single m 1) 0 := by
    unfold Poly.z Poly.zmono
    rw [Poly.biIdx_single_inl, MvPolynomial.X]
  rw [hfn, hdz, hz, Poly.zcoeff_zmono]
  by_cases hjm : j = m
  · subst hjm
    simp
  · have hne : (Pi.single m (1 : ℕ) : Fin n → ℕ) ≠ Pi.single j 1 := by
      intro h
      have hb := congrFun h j
      simp [Ne.symm hjm] at hb
    simp [hjm, hne]

private theorem apply_coord_zero {n : ℕ} (L : VField n) (m : Fin n) :
    L.apply (fun z : Cn n => z m) 0 = L 0 m := by
  rw [VField.apply_def, Finset.sum_eq_single m]
  · rw [dz_coord_zero]
    simp
  · intro j _ hjm
    rw [dz_coord_zero]
    simp [hjm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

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

/-- [c84:aux:W4-slice-constants] Global constancy, nonvanishing determinants, pointwise linear
independence, list constancy/vanishing, and global `(BS1)`/`(BS2)(a)` identities on `ℂⁿ` for a
homogeneous boundary system `ℬ_v ∈ ℋ_{p, n-v}(Λ)`. -/
theorem sliceConstants {n p v : ℕ} (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ) :
    let specIdx : Fin p → Fin n := fun a =>
      ⟨a.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ a.isLt) (le_trans B.hpv B.hvn)⟩
    let sysIdx : Fin (v - 1) → Fin n := fun a =>
      ⟨a.val + 1, lt_of_lt_of_le (by have := B.hpv; omega) B.hvn⟩
    let φ : Fin n → Cn n → ℂ := fun m =>
      if m.val ≤ p then (fun z => z m) else cplx (B.r m)
    let Dmat : Cn n → Matrix (Fin (v - 1)) (Fin (v - 1)) ℂ := fun z =>
      Matrix.of fun a b : Fin (v - 1) => (B.L (sysIdx a)).apply (φ (sysIdx b)) z
    ((∀ m m' : Fin n, IsSpecialIdx p m → IsSpecialIdx p m' →
        ∀ z : Cn n,
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L m)) (CVField.ofBar (B.L m')) z =
            CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L m)) (CVField.ofBar (B.L m')) 0) ∧
      IsUnit (Matrix.of fun a a' : Fin p =>
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
          (CVField.ofBar (B.L (specIdx a'))) 0)) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (B.L k).apply (cplx (B.r k)) 0 ≠ 0 ∧
      ∀ z : Cn n, (B.L k).apply (cplx (B.r k)) z = (B.L k).apply (cplx (B.r k)) 0) ∧
    ((Dmat 0).det ≠ 0 ∧
      (∀ z : Cn n, (Dmat z).det = (Dmat 0).det) ∧
      (∀ z : Cn n, LinearIndependent ℂ (fun a : Fin (v - 1) => B.L (sysIdx a) z))) ∧
    (∀ (Ls : _root_.List (CVField n)) (_ : 2 ≤ Ls.length) (idx : Fin Ls.length → Fin n),
      (∀ i : Fin Ls.length,
        1 ≤ (idx i).val ∧ (idx i).val < v ∧
        (Ls.get i = CVField.ofHol (B.L (idx i)) ∨ Ls.get i = CVField.ofBar (B.L (idx i)))) →
      (((∑ i : Fin Ls.length, Λ.recip (idx i)) = 1 →
          ∀ z : Cn n, evalListD (cplx B.r1) Ls z = evalListD (cplx B.r1) Ls 0) ∧
        ((∑ i : Fin Ls.length, Λ.recip (idx i)) < 1 →
          evalListD (cplx B.r1) Ls 0 = 0))) ∧
    ((∀ m : Fin n, IsSpecialIdx p m → ∀ z : Cn n, (B.L m).apply (cplx B.r1) z = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ (B.L k)) ∧
      (∀ k m : Fin n, p + 1 ≤ k.val → k.val < v → IsSpecialIdx p m →
        ∀ z : Cn n,
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L k)) (CVField.ofBar (B.L m)) z = 0)) ∧
    (∀ k k' : Fin n, p + 1 ≤ k.val → k.val < v → p + 1 ≤ k'.val → k'.val < v →
      CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L k)) (CVField.ofBar (B.L k')) 0 = 0) := by
  intro specIdx sysIdx φ Dmat
  let i₀ : Fin n := ⟨0, B.hn⟩
  have hfin : Λ.IsFinite := hstd.isFinite
  have hcalc := Hcalculus Λ hfin
  have hcalc_neg := hcalc.1.2.1
  have hcalc_pos := hcalc.2.2.2.1
  obtain ⟨hr1_hom, hrk_hom, hL_hom⟩ := (isHomogRelativeTo_univ_iff Λ B).mp hhom.2
  have hΛ0 : Λ i₀ = 1 := hstd.hasBaseWeights.1 B.hn
  have hrecip0 : Λ.recip i₀ = 1 := by
    rw [Weight.recip_apply, hΛ0, wtRecip_one]
  have hr1 : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
    change cplx (B.r i₀) ∈ HclassFn Λ.recip 1
    rwa [← hrecip0]
  have hrecip_spec_idx : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ.recip j = 1 / 2 := by
    intro j hj1 hjp
    rw [Weight.recip_apply, hstd.hasBaseWeights.2 j hj1 hjp, wtRecip_ofNat]
    norm_num
  -- Step 1: (a) ∂∂̄r_1(L_m, L̄_{m'}) ∈ ℋ(0) is constant for special m, m', with invertible matrix at 0
  have step1 :
      (∀ m m' : Fin n, IsSpecialIdx p m → IsSpecialIdx p m' →
        ∀ z : Cn n,
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L m)) (CVField.ofBar (B.L m')) z =
            CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L m)) (CVField.ofBar (B.L m')) 0) ∧
      IsUnit (Matrix.of fun a a' : Fin p =>
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (specIdx a)))
          (CVField.ofBar (B.L (specIdx a'))) 0) := by
    refine ⟨?_, (Matrix.isUnit_iff_isUnit_det _).mpr B.bs1_inv⟩
    intro m m' hm hm' z
    have hmv : m.val < v := by have := hm.2; have := B.hpv; omega
    have hm'v : m'.val < v := by have := hm'.2; have := B.hpv; omega
    have hLm : CVField.ofHol (B.L m) ∈ HclassVF Λ.recip (1 / 2) := by
      rw [← hrecip_spec_idx m hm.1 hm.2]
      exact ofHol_mem_HclassVF (hL_hom m hm.1 hmv)
    have hLm' : CVField.ofBar (B.L m') ∈ HclassVF Λ.recip (1 / 2) := by
      rw [← hrecip_spec_idx m' hm'.1 hm'.2]
      exact ofBar_mem_HclassVF (hL_hom m' hm'.1 hm'v)
    have hdd := ((fieldWeight Λ hfin hLm (CVField.isPure_ofHol _)
      hLm' (CVField.isPure_ofBar _)).2.2 (cplx B.r1) hr1).2
    have hmem0 : CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L m))
        (CVField.ofBar (B.L m')) ∈ HclassFn Λ.recip 0 := by
      have hwt : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by norm_num
      rwa [hwt] at hdd
    exact eq_at_zero_of_mem_HclassFn_zero Λ hfin hmem0 z
  -- Step 2: (b) L_k r_k ∈ ℋ(0) is a nonzero constant for p + 2 ≤ k ≤ v
  have step2 :
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (B.L k).apply (cplx (B.r k)) 0 ≠ 0 ∧
        ∀ z : Cn n, (B.L k).apply (cplx (B.r k)) z = (B.L k).apply (cplx (B.r k)) 0 := by
    intro k hk1 hkv
    refine ⟨B.bs2_e k hk1 hkv, fun z => ?_⟩
    have hLk : CVField.ofHol (B.L k) ∈ HclassVF Λ.recip (Λ.recip k) :=
      ofHol_mem_HclassVF (hL_hom k (by omega) hkv)
    have happ := (fieldWeight Λ hfin hLk (CVField.isPure_ofHol _)
      hLk (CVField.isPure_ofHol _)).1 (Λ.recip k) (cplx (B.r k)) (hrk_hom k hk1 hkv)
    rw [CVField.apply_ofHol, sub_self] at happ
    exact eq_at_zero_of_mem_HclassFn_zero Λ hfin happ z
  -- Step 3: (c) det(L_k φ_m)_{2 ≤ k, m ≤ v} is constant on ℂⁿ via detWeight
  have step3 : ∀ z : Cn n, (Dmat z).det = (Dmat 0).det := by
    by_cases hm : 1 ≤ v - 1
    · have hφ_hom : ∀ b : Fin (v - 1), φ (sysIdx b) ∈ HclassFn Λ.recip (Λ.recip (sysIdx b)) := by
        intro b
        dsimp only [φ]
        split_ifs with hbp
        · exact coord_mem_HclassFn Λ.recip (sysIdx b)
        · exact hrk_hom (sysIdx b) (by omega) (by dsimp [sysIdx]; omega)
      let u : Fin (v - 1) → ℝ := fun a => -Λ.recip (sysIdx a)
      have hentry : ∀ a b : Fin (v - 1),
          (B.L (sysIdx a)).apply (φ (sysIdx b)) ∈ HclassFn Λ.recip (u a - u b) := by
        intro a b
        have hLa : CVField.ofHol (B.L (sysIdx a)) ∈ HclassVF Λ.recip (Λ.recip (sysIdx a)) :=
          ofHol_mem_HclassVF
            (hL_hom (sysIdx a) (by dsimp [sysIdx]; omega) (by dsimp [sysIdx]; omega))
        have happ := (fieldWeight Λ hfin hLa (CVField.isPure_ofHol _)
          hLa (CVField.isPure_ofHol _)).1 (Λ.recip (sysIdx b)) (φ (sysIdx b)) (hφ_hom b)
        rw [CVField.apply_ofHol] at happ
        have hwt : Λ.recip (sysIdx b) - Λ.recip (sysIdx a) = u a - u b := by
          dsimp [u]
          ring
        rwa [hwt] at happ
      classical
      let M : Matrix (Fin (v - 1)) (Fin (v - 1)) (Poly (Fin n)) :=
        Matrix.of fun a b => (hentry a b).choose
      have hM_hom : ∀ a b : Fin (v - 1), M a b ∈ Hclass Λ.recip (u a - u b) :=
        fun a b => (hentry a b).choose_spec.1
      have hM_fn : ∀ (z : Cn n) (a b : Fin (v - 1)), Poly.toFn (M a b) z = Dmat z a b := by
        intro z a b
        exact (congrFun (hentry a b).choose_spec.2 z).symm
      have hdet_hom : M.det ∈ Hclass Λ.recip 0 := by
        simpa [sub_self] using (detWeight Λ hfin hm u u M hM_hom).1
      have hdet_fn0 : Poly.toFn M.det ∈ HclassFn Λ.recip 0 := ⟨M.det, hdet_hom, rfl⟩
      intro z
      have hconst := eq_at_zero_of_mem_HclassFn_zero Λ hfin hdet_fn0 z
      rw [Catlin.Cited.detLeibniz_toFn_det M z, Catlin.Cited.detLeibniz_toFn_det M 0] at hconst
      have hMz : (Matrix.of fun r i => Poly.toFn (M r i) z) = Dmat z := by
        ext a b
        exact hM_fn z a b
      have hM0 : (Matrix.of fun r i => Poly.toFn (M r i) 0) = Dmat 0 := by
        ext a b
        exact hM_fn 0 a b
      rwa [hMz, hM0] at hconst
    · intro z
      have : IsEmpty (Fin (v - 1)) := ⟨fun x => by have := x.isLt; omega⟩
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  -- Step 4: (c) Block-upper-triangular structure of Dmat 0 gives det(Dmat 0) ≠ 0
  have step4 : (Dmat 0).det ≠ 0 := by
    let C : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun a b : Fin p => B.L (specIdx a) 0 (specIdx b)
    let H₀ : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun b b' : Fin p => dz (specIdx b) (dzbar (specIdx b') (cplx B.r1)) 0
    have hspec_bounds : ∀ a : Fin p,
        1 ≤ (specIdx a).val ∧ (specIdx a).val ≤ p ∧ (specIdx a).val < v := by
      intro a
      have hpv := B.hpv
      exact ⟨by dsimp [specIdx]; omega, by dsimp [specIdx]; omega, by dsimp [specIdx]; omega⟩
    have hspec_inj : Function.Injective specIdx := by
      intro a b h
      exact Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp [specIdx] at hv
        omega)
    have hL0_eq : ∀ a : Fin p,
        B.L (specIdx a) 0 = ∑ b : Fin p, C a b • (Cn.e (specIdx b) : Cn n) := by
      intro a
      have hLa := hL_hom (specIdx a) (hspec_bounds a).1 (hspec_bounds a).2.2
      have hrec_a : Λ.recip (specIdx a) = 1 / 2 :=
        hrecip_spec_idx (specIdx a) (hspec_bounds a).1 (hspec_bounds a).2.1
      apply Cn.ext
      intro i
      rw [cn_sum_apply]
      by_cases hi0 : i.val = 0
      · have hieq : i = i₀ := Fin.ext hi0
        subst hieq
        have hm := hLa i₀
        have hwt : Λ.recip i₀ - Λ.recip (specIdx a) = 1 / 2 := by
          rw [hrecip0, hrec_a]
          norm_num
        rw [hwt] at hm
        have ha0 : B.L (specIdx a) 0 i₀ = 0 := (hcalc_pos (1 / 2) (by norm_num)).2 _ hm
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
          have hm := hLa i
          have hlt : Λ.recip i - Λ.recip (specIdx a) < 0 := by
            have h3 := hstd.recip_le_third hge
            rw [hrec_a]
            linarith
          rw [(hcalc_neg _ hlt).2, Set.mem_singleton_iff] at hm
          have h0 : B.L (specIdx a) 0 i = 0 := congrFun hm 0
          rw [h0]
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
    have hC_ne : C.det ≠ 0 := by
      have hdetG : IsUnit G.det := B.bs1_inv
      rw [hG_eq, Matrix.mul_assoc, Matrix.det_mul] at hdetG
      exact (isUnit_of_mul_isUnit_left hdetG).ne_zero
    let q : ℕ := v - 1 - p
    have hpq : p + q = v - 1 := by have := B.hpv; omega
    let e : Fin p ⊕ Fin q ≃ Fin (v - 1) := finSumFinEquiv.trans (finCongr hpq)
    have he_inl : ∀ a : Fin p, sysIdx (e (Sum.inl a)) = specIdx a := by
      intro a
      apply Fin.ext
      simp [e, sysIdx, specIdx]
    have he_inr_val : ∀ j : Fin q, (sysIdx (e (Sum.inr j))).val = p + j.val + 1 :=
      fun _ => rfl
    let B₁₂ : Matrix (Fin p) (Fin q) ℂ :=
      Matrix.of fun a j => Dmat 0 (e (Sum.inl a)) (e (Sum.inr j))
    let R : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of fun i j => Dmat 0 (e (Sum.inr i)) (e (Sum.inr j))
    have hsub : (Dmat 0).submatrix e e = Matrix.fromBlocks C B₁₂ 0 R := by
      ext (a | i) (b | j)
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Dmat, C, Matrix.of_apply,
          he_inl]
        have hbp : (specIdx b).val ≤ p := (hspec_bounds b).2.1
        dsimp only [φ]
        simp only [hbp, ↓reduceIte]
        exact apply_coord_zero (B.L (specIdx a)) (specIdx b)
      · rfl
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Dmat,
          Matrix.of_apply, he_inl]
        have hbp : (specIdx b).val ≤ p := (hspec_bounds b).2.1
        dsimp only [φ]
        simp only [hbp, ↓reduceIte]
        rw [apply_coord_zero]
        let k : Fin n := sysIdx (e (Sum.inr i))
        have hk_val : k.val = p + i.val + 1 := he_inr_val i
        have hk1 : p + 1 ≤ k.val := by omega
        have hkv : k.val < v := by have := i.isLt; have := B.hpv; omega
        have hLk_b : (B.L k).coeff (specIdx b) ∈
            HclassFn Λ.recip (Λ.recip (specIdx b) - Λ.recip k) :=
          hL_hom k (by omega) hkv (specIdx b)
        have hpos_wt : 0 < Λ.recip (specIdx b) - Λ.recip k := by
          have hb_rec : Λ.recip (specIdx b) = 1 / 2 :=
            hrecip_spec_idx (specIdx b) (hspec_bounds b).1 hbp
          have hk_rec : Λ.recip k ≤ (3 : ℝ)⁻¹ := hstd.recip_le_third hk1
          linarith
        exact (hcalc_pos _ hpos_wt).2 _ hLk_b
      · rfl
    have hR_up : R.IsUpperTriangular := by
      intro i j hij
      change Dmat 0 (e (Sum.inr i)) (e (Sum.inr j)) = 0
      dsimp only [Dmat, Matrix.of_apply, φ]
      have hnot_le : ¬ (sysIdx (e (Sum.inr j))).val ≤ p := by
        rw [he_inr_val j]
        omega
      simp only [hnot_le, ↓reduceIte]
      let ki : Fin n := sysIdx (e (Sum.inr i))
      let kj : Fin n := sysIdx (e (Sum.inr j))
      have hki_val : ki.val = p + i.val + 1 := he_inr_val i
      have hkj_val : kj.val = p + j.val + 1 := he_inr_val j
      have hki1 : p + 1 ≤ ki.val := by omega
      have hkiv : ki.val < v := by have := i.isLt; have := B.hpv; omega
      have hkj1 : p + 1 ≤ kj.val := by omega
      have hkj_lt_ki : kj.val < ki.val := by have : j.val < i.val := hij; omega
      exact (B.bs2_a ki hki1 hkiv).2.2 kj hkj1 hkj_lt_ki 0 (Set.mem_univ 0)
    have hR_ne : R.det ≠ 0 := by
      rw [Catlin.Cited.detLeibniz_upperTriangular hR_up]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      change Dmat 0 (e (Sum.inr i)) (e (Sum.inr i)) ≠ 0
      dsimp only [Dmat, Matrix.of_apply, φ]
      have hnot_le : ¬ (sysIdx (e (Sum.inr i))).val ≤ p := by
        rw [he_inr_val i]
        omega
      simp only [hnot_le, ↓reduceIte]
      let ki : Fin n := sysIdx (e (Sum.inr i))
      have hki_val : ki.val = p + i.val + 1 := he_inr_val i
      exact (step2 ki (by omega) (by have := i.isLt; have := B.hpv; omega)).1
    have hdet_eq : (Dmat 0).det = C.det * R.det := by
      rw [← Matrix.det_submatrix_equiv_self e (Dmat 0), hsub, ← Matrix.det_transpose]
      have htr : (Matrix.fromBlocks C B₁₂ (0 : Matrix (Fin q) (Fin p) ℂ) R).transpose =
          Matrix.fromBlocks C.transpose 0 B₁₂.transpose R.transpose := by
        ext (a | i) (b | j) <;> rfl
      rw [htr, Catlin.Cited.detLeibniz_fromBlocks_lower, Matrix.det_transpose,
        Matrix.det_transpose]
    rw [hdet_eq]
    exact mul_ne_zero hC_ne hR_ne
  -- Step 5: (c) Nonvanishing of det(Dmat z) implies pointwise linear independence of L_2(z), …, L_v(z)
  have step5 : ∀ z : Cn n, LinearIndependent ℂ (fun a : Fin (v - 1) => B.L (sysIdx a) z) := by
    intro z
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hmul : (Dmat z).transpose.mulVec g = 0 := by
      funext b
      change ∑ a : Fin (v - 1), Dmat z a b * g a = 0
      have hsum :
          (∑ a : Fin (v - 1), Dmat z a b * g a) =
            ∑ j : Fin n, (∑ a : Fin (v - 1), g a * B.L (sysIdx a) z j) *
              dz j (φ (sysIdx b)) z := by
        trans ∑ a : Fin (v - 1), ∑ j : Fin n,
            g a * B.L (sysIdx a) z j * dz j (φ (sysIdx b)) z
        · refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [Dmat, Matrix.of_apply]
          rw [VField.apply_def, mul_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrArg (fun w : Cn n => w j) hg
      rw [cn_sum_apply] at hj
      change (∑ a : Fin (v - 1), g a * B.L (sysIdx a) z j) = 0 at hj
      rw [hj, zero_mul]
    have hdetT : IsUnit (Dmat z).transpose.det := by
      rw [Matrix.det_transpose, step3 z]
      exact isUnit_iff_ne_zero.mpr step4
    have hinv := congrArg (Dmat z).transpose⁻¹.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Dmat z).transpose hdetT,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congrFun hinv
  -- Step 6: (d) List constancy/vanishing via listWeight; (e) global (BS1)/(BS2)(a); (f) vanishing at 0
  have step6 :
      (∀ (Ls : _root_.List (CVField n)) (_ : 2 ≤ Ls.length) (idx : Fin Ls.length → Fin n),
        (∀ i : Fin Ls.length,
          1 ≤ (idx i).val ∧ (idx i).val < v ∧
          (Ls.get i = CVField.ofHol (B.L (idx i)) ∨ Ls.get i = CVField.ofBar (B.L (idx i)))) →
        (((∑ i : Fin Ls.length, Λ.recip (idx i)) = 1 →
            ∀ z : Cn n, evalListD (cplx B.r1) Ls z = evalListD (cplx B.r1) Ls 0) ∧
          ((∑ i : Fin Ls.length, Λ.recip (idx i)) < 1 →
            evalListD (cplx B.r1) Ls 0 = 0))) ∧
      ((∀ m : Fin n, IsSpecialIdx p m → ∀ z : Cn n, (B.L m).apply (cplx B.r1) z = 0) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          B.toBoundaryData.SatisfiesTOn p k.val B.hn Set.univ (B.L k)) ∧
        (∀ k m : Fin n, p + 1 ≤ k.val → k.val < v → IsSpecialIdx p m →
          ∀ z : Cn n,
            CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L k)) (CVField.ofBar (B.L m)) z = 0)) ∧
      (∀ k k' : Fin n, p + 1 ≤ k.val → k.val < v → p + 1 ≤ k'.val → k'.val < v →
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L k)) (CVField.ofBar (B.L k')) 0 = 0) := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Ls hlen idx hLs_idx
      let σ : Fin Ls.length → ℝ := fun i => Λ.recip (idx i)
      have hLs : ∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure := by
        intro i
        obtain ⟨hi1, hiv, hget⟩ := hLs_idx i
        have hLi := hL_hom (idx i) hi1 hiv
        rcases hget with hhol | hbar
        · rw [hhol]
          exact ⟨ofHol_mem_HclassVF hLi, CVField.isPure_ofHol _⟩
        · rw [hbar]
          exact ⟨ofBar_mem_HclassVF hLi, CVField.isPure_ofBar _⟩
      have hlw := listWeight Λ hfin hr1 Ls hlen σ hLs
      refine ⟨fun heq z => ?_, fun hlt => (hlw.2.2.1 hlt).1⟩
      obtain ⟨c, hc⟩ := (hlw.2.2.2.2 heq).1
      exact (hc z).trans (hc 0).symm
    · exact fun m hm z => B.bs1_tang m hm.1 hm.2 z (Set.mem_univ z)
    · exact fun k hk1 hkv => B.bs2_a k hk1 hkv
    · exact fun k m hk1 hkv hm z => (B.bs2_a k hk1 hkv).2.1 m hm.1 hm.2 z (Set.mem_univ z)
    · intro k k' hk1 hkv hk1' hkv'
      have hLk : CVField.ofHol (B.L k) ∈ HclassVF Λ.recip (Λ.recip k) :=
        ofHol_mem_HclassVF (hL_hom k (by omega) hkv)
      have hLk' : CVField.ofBar (B.L k') ∈ HclassVF Λ.recip (Λ.recip k') :=
        ofBar_mem_HclassVF (hL_hom k' (by omega) hkv')
      have hdd := (fieldWeight Λ hfin hLk (CVField.isPure_ofHol _)
        hLk' (CVField.isPure_ofBar _)).2.2 (cplx B.r1) hr1
      have hpos_wt : 0 < 1 - Λ.recip k - Λ.recip k' := by
        have h3k := hstd.recip_le_third hk1
        have h3k' := hstd.recip_le_third hk1'
        linarith
      exact (hcalc_pos _ hpos_wt).2 _ hdd.2
  exact ⟨step1, step2, ⟨step4, step3, step5⟩, step6⟩

end Catlin.C84.W4
