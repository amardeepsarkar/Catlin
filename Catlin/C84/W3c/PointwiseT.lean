import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.NormalForm

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Matrix
open Catlin Catlin.C84

namespace Catlin.C84.W3

/-- [c84:aux:W3-pointwise-T] Pointwise triangularity of `𝒯_k(z)` (`p + 2 ≤ k ≤ n`): the tail coordinate projection `A ↦ (A_j)_{j ≥ k}` is injective on `𝒯_k(z)` for `ℬ`, and `𝒯_k(w) = dΦ(w)⁻¹ 𝒯_k(Φ(w))` for `ℬ'`. -/
theorem pointwiseT {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let D' := bPrimeData B.toBoundaryData Λ.recip L_n
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Φinv := mapPhiInv B.toBoundaryData Λ.recip L_n
    (∀ (z : Cn n) (k : Fin n), p + 1 ≤ k.val →
      ∀ A₁ ∈ B.toBoundaryData.pointwiseT p k.val z,
      ∀ A₂ ∈ B.toBoundaryData.pointwiseT p k.val z,
        (∀ j : Fin n, k.val ≤ j.val → A₁ j = A₂ j) → A₁ = A₂) ∧
    (∀ (w : Cn n) (k : Fin n), p + 1 ≤ k.val →
      D'.pointwiseT p k.val w =
        (B.toBoundaryData.pointwiseT p k.val (Φ w)).map (fderiv ℂ Φinv (Φ w)).toLinearMap ∧
      ∀ A : Cn n,
        A ∈ D'.pointwiseT p k.val w ↔
          fderiv ℂ Φ w A ∈ B.toBoundaryData.pointwiseT p k.val (Φ w)) := by
  have _ := hLn; have _ := hm
  intro D' Φ Φinv
  have step1 :
      ∀ (z : Cn n) (k : Fin n), p + 1 ≤ k.val →
        ∀ A₁ ∈ B.toBoundaryData.pointwiseT p k.val z,
        ∀ A₂ ∈ B.toBoundaryData.pointwiseT p k.val z,
          (∀ j : Fin n, k.val ≤ j.val → A₁ j = A₂ j) → A₁ = A₂ := by
    obtain ⟨f, C, h_rk, _, h_dzr1, _, hC, _⟩ :=
      normalForm hT.hv B Λ hT.inGammaNV hT.isStandard hT.isHomog hT.isNormalized
        hT.commutator_eq hT.isPsh
    have hp_le_n : p + 1 ≤ n := le_trans B.hpv B.hvn
    let i₀ : Fin n := ⟨0, B.hn⟩
    let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
    have toFn_zero_poly : ∀ y : Cn n, Poly.toFn (0 : Poly (Fin n)) y = 0 := fun _ => by
      simp [Poly.toFn, Poly.zeval]
    have toFn_one_poly : ∀ y : Cn n, Poly.toFn (1 : Poly (Fin n)) y = 1 := fun _ => by
      simp [Poly.toFn, Poly.zeval]
    have toFn_add : ∀ (p₁ q₁ : Poly (Fin n)) (y : Cn n),
        Poly.toFn (p₁ + q₁) y = Poly.toFn p₁ y + Poly.toFn q₁ y := fun _ _ _ => by
      simp [Poly.toFn]
    have toFn_z : ∀ (i : Fin n) (y : Cn n), Poly.toFn (Poly.z i) y = y i := fun _ _ => by
      simp [Poly.toFn]
    have toFn_zbar : ∀ (i : Fin n) (y : Cn n), Poly.toFn (Poly.zbar i) y = conj (y i) := fun _ _ => by
      simp [Poly.toFn]
    have add_conj_eq_two_re : ∀ w : ℂ, w + conj w = ((2 * w.re : ℝ) : ℂ) := fun w => by
      apply Complex.ext <;> simp [two_mul]
    have cn_sum_apply : ∀ (s : Finset (Fin p)) (g : Fin p → Cn n) (m : Fin n),
        (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
      classical
      intro s g m
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    have sum_fin_split_base : ∀ g : Fin n → ℂ,
        (∑ m : Fin n, g m) =
          g i₀ +
          (∑ i : Fin p, g (idxP i)) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val), g m) := by
      classical
      intro g
      have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [idxP] at this; omega)
      rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun m : Fin n => p + 1 ≤ m.val)]
      congr 1
      let S_le : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => ¬ p + 1 ≤ m.val)
      have h0_mem : i₀ ∈ S_le := by simp [S_le, i₀]
      rw [← Finset.add_sum_erase S_le g h0_mem]
      congr 1
      have himg : S_le.erase i₀ = Finset.univ.image idxP := by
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
          exact ⟨by intro heq; have := congrArg Fin.val heq; simp [idxP, i₀] at this,
            not_le.mpr (Nat.succ_lt_succ i.isLt)⟩
      change (∑ m ∈ S_le.erase i₀, g m) = _
      rw [himg, Finset.sum_image (fun i₁ _ i₂ _ h => hidxP_inj h)]
    have h_dz_dzbar_i0 : ∀ (a : Fin n) (y : Cn n),
        dz a (dzbar i₀ (cplx B.r1)) y = 0 := by
      intro a y
      have hbar : dzbar i₀ (cplx B.r1) = Poly.toFn (1 : Poly (Fin n)) := by
        funext w
        have hconj : (fun u : Cn n => conj (cplx B.r1 u)) = cplx B.r1 := by
          funext u; simp [cplx]
        have hdz := (conj_dz i₀ (cplx B.r1) w).symm
        rw [hconj, h_dzr1.1 w, map_one] at hdz
        rw [hdz, toFn_one_poly]
      rw [hbar, Poly.dz_toFn, MvPolynomial.pderiv_one, toFn_zero_poly]
    have hBL_coord :
        (∀ (l m : Fin p) (y : Cn n), B.L (idxP l) y (idxP m) = C l m) ∧
        (∀ (l : Fin p) (b : Fin n), p + 1 ≤ b.val → ∀ y : Cn n, B.L (idxP l) y b = 0) := by
      refine ⟨fun l m y => ?_, fun l b hb y => ?_⟩
      · rw [hC.2 l y, cn_sum_apply]
        have hne0 : idxP m ≠ i₀ := fun heq => by
          have := congrArg Fin.val heq; dsimp [idxP, i₀] at this; omega
        have hsingle :
            (∑ i : Fin p, (C l i • (Cn.e (idxP i) - dz (idxP i) (cplx B.r1) y • Cn.e i₀))
                (idxP m)) =
              (C l m • (Cn.e (idxP m) - dz (idxP m) (cplx B.r1) y • Cn.e i₀)) (idxP m) := by
          refine Finset.sum_eq_single m (fun i _ him => ?_)
            (fun hm => absurd (Finset.mem_univ m) hm)
          change C l i * ((Cn.e (idxP i) : Cn n) (idxP m) -
            dz (idxP i) (cplx B.r1) y * (Cn.e i₀ : Cn n) (idxP m)) = 0
          have hne : idxP m ≠ idxP i := fun heq => him (Fin.ext (by
            have := congrArg Fin.val heq; dsimp [idxP] at this; omega)).symm
          simp [hne0, hne]
        rw [hsingle]
        change C l m * ((Cn.e (idxP m) : Cn n) (idxP m) -
          dz (idxP m) (cplx B.r1) y * (Cn.e i₀ : Cn n) (idxP m)) = C l m
        simp [hne0]
      · rw [hC.2 l y, cn_sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        change C l i * ((Cn.e (idxP i) : Cn n) b -
          dz (idxP i) (cplx B.r1) y * (Cn.e i₀ : Cn n) b) = 0
        have hne0 : b ≠ i₀ := fun heq => by
          have := congrArg Fin.val heq; dsimp [i₀] at this; omega
        have hnei : b ≠ idxP i := fun heq => by
          have := congrArg Fin.val heq; dsimp [idxP] at this; have := i.isLt; omega
        simp [hne0, hnei]
    intro z k hk1 A₁ hA₁ A₂ hA₂ htail
    let A : Cn n := A₁ - A₂
    have hA_mem : A ∈ B.toBoundaryData.pointwiseT p k.val z :=
      (B.toBoundaryData.pointwiseT p k.val z).sub_mem hA₁ hA₂
    have hA_tail : ∀ j : Fin n, k.val ≤ j.val → A j = 0 := fun j hj => by
      change (A₁ - A₂) j = 0
      rw [PiLp.sub_apply, htail j hj, sub_self]
    have h_upper_d : ∀ d : ℕ, ∀ q : Fin n, p + 1 ≤ q.val → k.val - d ≤ q.val → A q = 0 := by
      intro d
      induction d with
      | zero =>
        intro q _ hqk
        exact hA_tail q (by simpa using hqk)
      | succ d ih =>
        intro q hq1 hqk
        by_cases hle : k.val - d ≤ q.val
        · exact ih q hq1 hle
        · have hqk_lt : q.val < k.val := by omega
          have hqv : q.val < n - 1 := by
            have hklt : k.val < n := k.isLt
            omega
          obtain ⟨hrq_eq, _, _, hdep, _, _⟩ := h_rk q hq1 hqv
          have hr_poly : cplx (B.r q) = Poly.toFn (Poly.z q + Poly.zbar q + f q) := by
            funext y
            rw [hrq_eq y, toFn_add, toFn_add, toFn_z, toFn_zbar, add_conj_eq_two_re]
          have hfq_zero : ∀ m : Fin n, m.val ≤ q.val →
              MvPolynomial.pderiv (Sum.inl m) (f q) = 0 := by
            intro m hm
            rw [Poly.pderivZ_eq_zero_iff]
            intro α β hc
            have hle_wt : Λ m ≤ Λ q := Λ.mono (Fin.le_iff_val_le_val.mpr hm)
            have hnot : m ∉ {i : Fin n | Λ q < Λ i} := fun hlt => not_lt_of_ge hle_wt hlt
            exact (hdep α β hc m hnot).1
          have hdz_lt : ∀ m : Fin n, m.val < q.val → dz m (cplx (B.r q)) z = 0 := by
            intro m hm
            have hmq : m ≠ q := fun heq => by subst heq; omega
            rw [hr_poly, Poly.dz_toFn, map_add, map_add, hfq_zero m (le_of_lt hm)]
            simp [Poly.z, Poly.zbar, hmq, toFn_zero_poly]
          have hdz_self : dz q (cplx (B.r q)) z = 1 := by
            rw [hr_poly, Poly.dz_toFn, map_add, map_add, hfq_zero q le_rfl]
            simp [Poly.z, Poly.zbar, toFn_one_poly]
          have hdq : dAt (cplx (B.r q)) z A = 0 := hA_mem.2.2 q hq1 hqk_lt
          rw [dAt_def] at hdq
          have hsingle : (∑ m : Fin n, dz m (cplx (B.r q)) z * A m) =
              dz q (cplx (B.r q)) z * A q := by
            refine Finset.sum_eq_single q (fun m _ hmq => ?_)
              (fun hqmem => absurd (Finset.mem_univ q) hqmem)
            have hne_val : m.val ≠ q.val := fun hval => hmq (Fin.ext hval)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [hdz_lt m hlt, zero_mul]
            · have hm1 : p + 1 ≤ m.val := by omega
              have hmk : k.val - d ≤ m.val := by omega
              rw [ih m hm1 hmk, mul_zero]
          rw [hsingle, hdz_self, one_mul] at hdq
          exact hdq
    have h_upper : ∀ q : Fin n, p + 1 ≤ q.val → A q = 0 := fun q hq1 =>
      h_upper_d k.val q hq1 (by simp)
    have h_mid : ∀ j : Fin p, A (idxP j) = 0 := by
      intro j
      let vec : Fin p → ℂ := fun m => conj (A (idxP m))
      have hC_mul : C *ᵥ vec = 0 := by
        funext l
        have hdd := hA_mem.2.1 B.hn (idxP l) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt l.isLt)
        change LeviForm B.r1 z A (B.L (idxP l) z) = 0 at hdd
        rw [LeviForm_def] at hdd
        have hinner : ∀ a : Fin n,
            (∑ b : Fin n, dz a (dzbar b (cplx B.r1)) z * A a * conj (B.L (idxP l) z b)) =
              ∑ m : Fin p, conj (C l m) * (dz a (dzbar (idxP m) (cplx B.r1)) z * A a) := by
          intro a
          rw [sum_fin_split_base]
          have hb0 : dz a (dzbar i₀ (cplx B.r1)) z * A a * conj (B.L (idxP l) z i₀) = 0 := by
            rw [h_dz_dzbar_i0 a z, zero_mul, zero_mul]
          have hbtail : (∑ b ∈ Finset.univ.filter (fun b : Fin n => p + 1 ≤ b.val),
              dz a (dzbar b (cplx B.r1)) z * A a * conj (B.L (idxP l) z b)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [hBL_coord.2 l b (Finset.mem_filter.mp hb).2 z, map_zero, mul_zero]
          rw [hb0, zero_add, hbtail, add_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hBL_coord.1 l m z]
          ring
        simp_rw [hinner] at hdd
        rw [Finset.sum_comm] at hdd
        have hsum_eq : (∑ m : Fin p, conj (C l m) * A (idxP m)) = 0 := by
          refine (Finset.sum_congr rfl fun m _ => ?_).trans hdd
          rw [← Finset.mul_sum]
          congr 1
          rw [sum_fin_split_base]
          have ha0 : dz i₀ (dzbar (idxP m) (cplx B.r1)) z * A i₀ = 0 := by
            rw [h_dzr1.2.1 (idxP m) z, zero_mul]
          have hatail : (∑ a ∈ Finset.univ.filter (fun a : Fin n => p + 1 ≤ a.val),
              dz a (dzbar (idxP m) (cplx B.r1)) z * A a) = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            rw [h_upper a (Finset.mem_filter.mp ha).2, mul_zero]
          have hamid : (∑ i : Fin p, dz (idxP i) (dzbar (idxP m) (cplx B.r1)) z * A (idxP i)) =
              A (idxP m) := by
            have hterm : ∀ i : Fin p,
                dz (idxP i) (dzbar (idxP m) (cplx B.r1)) z * A (idxP i) =
                  if i = m then A (idxP i) else 0 := by
              intro i
              have hi_sp : W4.IsSpecialIdx p (idxP i) :=
                ⟨by dsimp [idxP]; omega, Nat.succ_le_of_lt i.isLt⟩
              have hm_sp : W4.IsSpecialIdx p (idxP m) :=
                ⟨by dsimp [idxP]; omega, Nat.succ_le_of_lt m.isLt⟩
              rw [h_dzr1.2.2.1 (idxP i) (idxP m) hi_sp hm_sp z]
              by_cases him : i = m
              · subst him; simp
              · have hne : idxP i ≠ idxP m := fun heq => him (Fin.ext (by
                  have := congrArg Fin.val heq; dsimp [idxP] at this; omega))
                simp [him, hne]
            simp_rw [hterm]
            simp [Finset.sum_ite_eq']
          rw [ha0, zero_add, hatail, add_zero, hamid]
        have hconj := congrArg (starRingEnd ℂ) hsum_eq
        simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at hconj
        exact hconj
      have hvec0 : vec = 0 := by
        obtain ⟨U, hU⟩ := hC.1
        calc
          vec = (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ vec := (Matrix.one_mulVec vec).symm
          _ = ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) * ↑U) *ᵥ vec := by rw [Units.inv_mul]
          _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ (C *ᵥ vec) := by
            rw [hU, Matrix.mulVec_mulVec]
          _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ 0 := by rw [hC_mul]
          _ = 0 := Matrix.mulVec_zero _
      have hvj : conj (A (idxP j)) = 0 := congrFun hvec0 j
      exact (starRingEnd ℂ).injective (by simpa using hvj)
    have h_pos : ∀ i : Fin n, 1 ≤ i.val → A i = 0 := by
      intro i hi1
      by_cases hip : p + 1 ≤ i.val
      · exact h_upper i hip
      · let j : Fin p := ⟨i.val - 1, by omega⟩
        have hj_eq : i = idxP j := Fin.ext (by dsimp [idxP, j]; omega)
        rw [hj_eq]
        exact h_mid j
    have h_i0 : A i₀ = 0 := by
      have hr1 := hA_mem.1 B.hn
      change dAt (cplx B.r1) z A = 0 at hr1
      rw [dAt_def] at hr1
      have hsingle : (∑ i : Fin n, dz i (cplx B.r1) z * A i) = dz i₀ (cplx B.r1) z * A i₀ := by
        refine Finset.sum_eq_single i₀ (fun i _ hi0 => ?_)
          (fun h0 => absurd (Finset.mem_univ i₀) h0)
        have hi1 : 1 ≤ i.val := by
          by_contra hlt
          exact hi0 (Fin.ext (by dsimp [i₀]; omega))
        rw [h_pos i hi1, mul_zero]
      rw [hsingle, h_dzr1.1 z, one_mul] at hr1
      exact hr1
    have hA0 : A = 0 := by
      apply Cn.ext
      intro i
      by_cases hi1 : 1 ≤ i.val
      · exact h_pos i hi1
      · have hi0 : i = i₀ := Fin.ext (by simp [i₀]; omega)
        rw [hi0, h_i0]
        rfl
    exact sub_eq_zero.mp hA0
  have step2 :
      ∀ (w : Cn n) (k : Fin n), p + 1 ≤ k.val →
        D'.pointwiseT p k.val w =
          (B.toBoundaryData.pointwiseT p k.val (Φ w)).map (fderiv ℂ Φinv (Φ w)).toLinearMap ∧
        ∀ A : Cn n,
          A ∈ D'.pointwiseT p k.val w ↔
            fderiv ℂ Φ w A ∈ B.toBoundaryData.pointwiseT p k.val (Φ w) := by
    intro w k hk1
    have hBiΦ : IsBiholomorphOn Φ Set.univ Set.univ :=
      isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    have hBiΦinv : IsBiholomorphOn Φinv Set.univ Set.univ :=
      isBiholomorphOn_mapPhiInv B.toBoundaryData Λ.recip L_n
    have hDiffΦ : DifferentiableOn ℂ Φ Set.univ := hBiΦ.differentiableOn
    have hDiffΦinv : DifferentiableOn ℂ Φinv Set.univ := hBiΦinv.differentiableOn
    have hLeft : ∀ y ∈ (Set.univ : Set (Cn n)), Φinv (Φ y) = y := fun y _ =>
      mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y
    have hRight : ∀ z ∈ (Set.univ : Set (Cn n)), Φ (Φinv z) = z := fun z _ =>
      mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z
    have hΦw_diff : DifferentiableAt ℂ Φ w :=
      hDiffΦ.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ w))
    have hΦinv_diff : DifferentiableAt ℂ Φinv (Φ w) :=
      hDiffΦinv.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))
    have hL_comp :
        (fderiv ℂ Φinv (Φ w)).comp (fderiv ℂ Φ w) = ContinuousLinearMap.id ℂ (Cn n) := by
      have hev : (Φinv ∘ Φ) = id := funext fun y => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y
      have h1 := hΦinv_diff.hasFDerivAt.comp w hΦw_diff.hasFDerivAt
      rw [hev] at h1
      exact h1.unique (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt
    have hR_comp :
        (fderiv ℂ Φ w).comp (fderiv ℂ Φinv (Φ w)) = ContinuousLinearMap.id ℂ (Cn n) := by
      have hev : (Φ ∘ Φinv) = id := funext fun z => mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z
      have hinv_eq : Φinv (Φ w) = w := hLeft w (Set.mem_univ w)
      have hΦ_at : HasFDerivAt Φ (fderiv ℂ Φ w) (Φinv (Φ w)) := by
        rw [hinv_eq]
        exact hΦw_diff.hasFDerivAt
      have h1 := hΦ_at.comp (Φ w) hΦinv_diff.hasFDerivAt
      rw [hev] at h1
      exact h1.unique (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt
    have hL_apply : ∀ v : Cn n, fderiv ℂ Φinv (Φ w) (fderiv ℂ Φ w v) = v := fun v => by
      have h := DFunLike.congr_fun hL_comp v
      simpa using h
    have hR_apply : ∀ v : Cn n, fderiv ℂ Φ w (fderiv ℂ Φinv (Φ w) v) = v := fun v => by
      have h := DFunLike.congr_fun hR_comp v
      simpa using h
    have hr1_cplx : ContDiffOn ℝ ∞ (cplx (B.r ⟨0, B.hn⟩)) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn B.r1_def.smooth
    have hiff : ∀ A : Cn n,
        A ∈ D'.pointwiseT p k.val w ↔
          fderiv ℂ Φ w A ∈ B.toBoundaryData.pointwiseT p k.val (Φ w) := by
      intro A
      have hd_r1 : ∀ hn : 0 < n,
          dAt (cplx (D'.r ⟨0, hn⟩)) w A =
            dAt (cplx (B.r ⟨0, hn⟩)) (Φ w) (fderiv ℂ Φ w A) := by
        intro hn
        have hr1_diff : DifferentiableAt ℝ (cplx (B.r ⟨0, hn⟩)) (Φ w) :=
          (hr1_cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))).differentiableAt
            (by simp)
        change dAt (cplx (B.r ⟨0, hn⟩) ∘ Φ) w A = _
        exact dAt_comp_holomorphic hr1_diff hΦw_diff A
      have hlevi_r1 : ∀ (hn : 0 < n) (j : Fin n), 1 ≤ j.val → j.val ≤ p →
          LeviForm (D'.r ⟨0, hn⟩) w A (D'.L j w) =
            LeviForm (B.r ⟨0, hn⟩) (Φ w) (fderiv ℂ Φ w A) (B.L j (Φ w)) := by
        intro hn j _ _
        have hr1_c2 : ContDiffAt ℝ 2 (cplx (B.r ⟨0, hn⟩)) (Φ w) :=
          ((hr1_cplx.of_le (by simp)).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ (Φ w))))
        have hL_pull : D'.L j w = fderiv ℂ Φinv (Φ w) (B.L j (Φ w)) := by
          change VField.pullback Φ (B.L j) w = _
          exact VField.pullback_eq_of_inv isOpen_univ isOpen_univ hDiffΦ hDiffΦinv
            (Set.mapsTo_univ _ _) hLeft hRight (B.L j) (Set.mem_univ w)
        change leviAt (cplx (B.r ⟨0, hn⟩) ∘ Φ) w A (D'.L j w) =
          leviAt (cplx (B.r ⟨0, hn⟩)) (Φ w) (fderiv ℂ Φ w A) (B.L j (Φ w))
        rw [leviAt_comp_holomorphic isOpen_univ hDiffΦ (Set.mem_univ w) hr1_c2 A (D'.L j w),
          hL_pull, hR_apply]
      have hd_rk : ∀ q : Fin n, p + 1 ≤ q.val → q.val < k.val →
          dAt (cplx (D'.r q)) w A =
            dAt (cplx (B.r q)) (Φ w) (fderiv ℂ Φ w A) := by
        intro q hq1 hqk
        have hqv : q.val < n - 1 := by
          have hklt : k.val < n := k.isLt
          omega
        have hrq_cplx : ContDiffOn ℝ ∞ (cplx (B.r q)) Set.univ :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (B.rk_smooth q hq1 hqv)
        have hrq_diff : DifferentiableAt ℝ (cplx (B.r q)) (Φ w) :=
          (hrq_cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))).differentiableAt
            (by simp)
        change dAt (cplx (B.r q) ∘ Φ) w A = _
        exact dAt_comp_holomorphic hrq_diff hΦw_diff A
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun q hq1 hqk => ?_⟩
        · rw [← hd_r1 hn]; exact h1 hn
        · rw [← hlevi_r1 hn j hj1 hjp]; exact h2 hn j hj1 hjp
        · rw [← hd_rk q hq1 hqk]; exact h3 q hq1 hqk
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun q hq1 hqk => ?_⟩
        · rw [hd_r1 hn]; exact h1 hn
        · rw [hlevi_r1 hn j hj1 hjp]; exact h2 hn j hj1 hjp
        · rw [hd_rk q hq1 hqk]; exact h3 q hq1 hqk
    refine ⟨?_, hiff⟩
    ext A
    rw [hiff A, Submodule.mem_map]
    constructor
    · intro hA
      exact ⟨fderiv ℂ Φ w A, hA, hL_apply A⟩
    · rintro ⟨B₀, hB₀, hAB⟩
      change fderiv ℂ Φinv (Φ w) B₀ = A at hAB
      rw [← hAB, hR_apply]
      exact hB₀
  exact ⟨step1, step2⟩

end Catlin.C84.W3
