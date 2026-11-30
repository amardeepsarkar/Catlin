import Catlin.C84.W4a.LevelPredicate
import Catlin.Cited.Hermitian

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

section Helpers

open scoped ContDiff ComplexConjugate

private theorem leviForm_symm {n : ℕ} {ρ : Cn n → ℝ} {z : Cn n}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) z) (x y : Cn n) :
    LeviForm ρ z y x = conj (LeviForm ρ z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx ρ)) z) = dz b (dzbar a (cplx ρ)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx ρ) w)) = dz b (cplx ρ) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hρ b a]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private noncomputable def leviHermitianForm {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    (holTangent r z) →ₗ[ℂ] (holTangent r z) →ₗ⋆[ℂ] ℂ :=
  Catlin.Standard.Algebra.mkHermitianForm
    (fun x y : holTangent r z => LeviForm r z x.1 y.1)
    (fun x₁ x₂ y => LeviForm_add_left r z x₁.1 x₂.1 y.1)
    (fun c x y => LeviForm_smul_left r z c x.1 y.1)
    (fun x y => leviForm_symm hr x.1 y.1)

private theorem leviRank_eq_hermitian_rank {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    leviRank r z =
      Module.finrank ℂ (holTangent r z) -
        Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) := by
  have heq : Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) =
      Module.finrank ℂ (leviNull r z) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x =>
          ⟨x.1.1, x.1.2, fun η hη =>
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff
              (leviHermitianForm r z hr) x.1).mp x.2 ⟨η, hη⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩,
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff
              (leviHermitianForm r z hr) ⟨y.1, y.2.1⟩).mpr fun η =>
              y.2.2 η.1 η.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [leviRank, heq]

private noncomputable def dAtLin {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dAt f z ξ
  map_add' ξ₁ ξ₂ := by simp only [dAt_eq_dzDir, dzDir_add_dir]
  map_smul' c ξ := by simp only [dAt_eq_dzDir, dzDir_smul_dir, RingHom.id_apply, smul_eq_mul]

private theorem rank_of_isUnit_sq {p : ℕ} {H : Matrix (Fin p) (Fin p) ℂ} (hH : IsUnit H) :
    H.rank = p := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hsurj : Function.Surjective H.mulVecLin := fun y =>
    ⟨H⁻¹.mulVec y, by
      change H.mulVec (H⁻¹.mulVec y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]⟩
  change Module.finrank ℂ ↥(LinearMap.range H.mulVecLin) = p
  rw [LinearMap.range_eq_top.mpr hsurj, Submodule.topEquiv.finrank_eq,
    Module.finrank_pi (R := ℂ), Fintype.card_fin]

end Helpers

/-- [c84:aux:W4-63-partI] First part of Theorem 6.3 at level `η` (Catlin 1984, pp. 582–583): assuming `(6.3)_{η-1}` when `η ≥ p + 2`, any data `D` satisfying the hypotheses of Theorem 6.3 at level `η` on `U` around `z₀` form a boundary system `B` of rank `p` and codimension `n - η` with `𝒞^η(B) = Λ_η`, and each `L_i` (`i ≥ η + 1`) satisfies the identities of `𝒯_{η+1}(B)` on `U`. -/
theorem thm63partI {n p η : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {Λ : Weight n}
    {D : BoundaryData n} (hHyp : Thm63Hyp U z₀ p η Λ D)
    (hPrev : p + 2 ≤ η → Level63 p (η - 1)) :
    ∃ B : BoundarySystem n U z₀ p η,
      B.toBoundaryData = D ∧
      commutatorMultitypeV B = Λ.prefixTuple η ∧
      ∀ i : Fin n, η ≤ i.val → B.toBoundaryData.SatisfiesTOn p η B.hn U (D.L i) := by
  have step1 : leviRank (D.r ⟨0, hHyp.hn⟩) z₀ = p := by
    let r₁ : Cn n → ℝ := D.r ⟨0, hHyp.hn⟩
    have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) z₀ :=
      (hHyp.r1_def.smooth.cplx.contDiffAt (hHyp.r1_def.isOpen.mem_nhds hHyp.hz₀)).of_le (by simp)
    have hfin_W : Module.finrank ℂ (holTangent r₁ z₀) = n - 1 := by
      have hker : LinearMap.ker (dAtLin (cplx r₁) z₀) = holTangent r₁ z₀ := rfl
      obtain ⟨q, hq⟩ :=
        (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ z₀).mp (hHyp.r1_def.dr_ne z₀ hHyp.hz₀)
      have hsurj : Function.Surjective (dAtLin (cplx r₁) z₀) := by
        intro c
        refine ⟨(c / dz q (cplx r₁) z₀) • Cn.e q, ?_⟩
        have hqe : dAtLin (cplx r₁) z₀ (Cn.e q) = dz q (cplx r₁) z₀ := by
          simp [dAtLin, dAt_def]
        rw [map_smul, hqe, smul_eq_mul, div_mul_cancel₀ c hq]
      have hrn := LinearMap.finrank_range_add_finrank_ker (dAtLin (cplx r₁) z₀)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        finrank_Cn, hker] at hrn
      omega
    have hpn : p + 1 ≤ n := le_trans hHyp.hpv hHyp.hvn
    let idx : Fin p ⊕ Fin (n - 1 - p) → Fin n :=
      Sum.elim
        (fun i : Fin p => ⟨i.val + 1, by omega⟩)
        (fun j : Fin (n - 1 - p) => ⟨p + 1 + j.val, by omega⟩)
    have hidx_pos : ∀ a, 1 ≤ (idx a).val := by
      rintro (i | j) <;> dsimp [idx] <;> omega
    have hidx_inj : Function.Injective idx := by
      rintro (i₁ | j₁) (i₂ | j₂) h <;>
        simp only [idx, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    let toSub : Fin p ⊕ Fin (n - 1 - p) → {j : Fin n // 1 ≤ j.val} :=
      fun a => ⟨idx a, hidx_pos a⟩
    have htoSub_inj : Function.Injective toSub := fun a₁ a₂ h =>
      hidx_inj (congrArg Subtype.val h)
    have hmem : ∀ a : Fin p ⊕ Fin (n - 1 - p), D.L (idx a) z₀ ∈ holTangent r₁ z₀ := by
      intro a
      rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact hHyp.tang_lower ⟨0, hHyp.hn⟩ (idx a) (zero_isActiveSystemIdx hHyp.hn p η)
        (hidx_pos a) (hidx_pos a) z₀ hHyp.hz₀
    let vec : Fin p ⊕ Fin (n - 1 - p) → holTangent r₁ z₀ :=
      fun a => ⟨D.L (idx a) z₀, hmem a⟩
    have hli_vec : LinearIndependent ℂ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hsub : (∑ x, c x • D.L (idx x) z₀) = 0 := by
        have := congrArg (holTangent r₁ z₀).subtype hc
        simpa [vec] using this
      exact Fintype.linearIndependent_iff.mp
        (hHyp.fields_linIndep.comp toSub htoSub_inj) c hsub a
    have hspan_vec : ⊤ ≤ Submodule.span ℂ (Set.range vec) := by
      have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range vec)) =
          Module.finrank ℂ (holTangent r₁ z₀) := by
        rw [finrank_span_eq_card hli_vec, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          hfin_W]
        omega
      exact (Submodule.eq_top_of_finrank_eq hfin_span).ge
    let b : Module.Basis (Fin p ⊕ Fin (n - 1 - p)) ℂ (holTangent r₁ z₀) :=
      Module.Basis.mk hli_vec hspan_vec
    let H : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx r₁)
          (CVField.ofHol (D.L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (D.L ⟨j.val + 1, by omega⟩)) z₀
    have hb_mat : Matrix.of (fun x y => leviHermitianForm r₁ z₀ hr₁_c2 (b x) (b y)) =
        Matrix.fromBlocks H 0 0 0 := by
      ext x y
      have hxy : leviHermitianForm r₁ z₀ hr₁_c2 (b x) (b y) =
          CVField.ddbar (cplx r₁)
            (CVField.ofHol (D.L (idx x))) (CVField.ofBar (D.L (idx y))) z₀ := by
        simp [b, vec, leviHermitianForm, LeviForm, CVField.ddbar_ofHol_ofBar]
      rw [Matrix.of_apply, hxy]
      rcases x with i | r <;> rcases y with j | s
      · rfl
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact hHyp.levi_nonspecial_zero_at (idx (Sum.inl i)) (idx (Sum.inr s))
          (hidx_pos _) (hidx_pos _) (Or.inr (by dsimp [idx]; omega))
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hHyp.levi_nonspecial_zero_at (idx (Sum.inr r)) (idx (Sum.inl j))
          (hidx_pos _) (hidx_pos _) (Or.inl (by dsimp [idx]; omega))
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        exact hHyp.levi_nonspecial_zero_at (idx (Sum.inr r)) (idx (Sum.inr s))
          (hidx_pos _) (hidx_pos _) (Or.inl (by dsimp [idx]; omega))
    have hhc := Catlin.Cited.hermitian_c (leviHermitianForm r₁ z₀ hr₁_c2) b H hb_mat
    have hH_unit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr hHyp.levi_special_inv
    rw [leviRank_eq_hermitian_rank hr₁_c2, hhc, rank_of_isUnit_sq hH_unit]
  have step2 : ∀ hη : p + 2 ≤ η,
      ∃ Λ' : Weight n,
        (∀ i : Fin n, Λ' i = if i.val < η - 1 then Λ i
          else Λ ⟨η - 1, by have := hHyp.hvn; omega⟩) ∧
        Thm63Hyp U z₀ p (η - 1) Λ' D := by
    intro hη
    have hlt_n : η - 1 < n := by have := hHyp.hvn; omega
    let kEta : Fin n := ⟨η - 1, hlt_n⟩
    let π : Weight (η - 1) := prefixWeight (η - 1) Λ
    let μ : ℝ := Λ.toRealTuple kEta
    have hμ : μ ∈ adm π :=
      toRealTuple_mem_adm_prefixWeight Λ hlt_n (hHyp.isStandard.isFinite kEta)
    let Λ' : Weight n := extendWeight n π hμ
    have hΛ'_eq : ∀ i : Fin n, Λ' i = if i.val < η - 1 then Λ i else Λ kEta := by
      intro i
      by_cases hi : i.val < η - 1
      · simp only [hi, ↓reduceIte, Λ', extendWeight_apply_of_lt π hμ i hi]
        rw [prefixWeight_apply_of_lt Λ ⟨i.val, hi⟩ i.isLt]
      · simp only [hi, ↓reduceIte, Λ', extendWeight_apply_of_ge π hμ i (not_lt.mp hi)]
        exact Λ.coe_toRealTuple_of_ne_top (hHyp.isStandard.isFinite kEta)
    have hΛ'_le : ∀ i : Fin n, Λ' i ≤ Λ i := by
      intro i
      rw [hΛ'_eq i]
      split_ifs with hi
      · exact le_rfl
      · exact Λ.mono (Fin.mk_le_mk.mpr (by omega))
    have hΛ'_recip_ge : ∀ i : Fin n, Λ.recip i ≤ Λ'.recip i := by
      intro i
      exact (wtRecip_le_wtRecip_iff (Λ'.one_le i) (Λ.one_le i)).mpr (hΛ'_le i)
    have hΛ'_recip_eq_lt : ∀ i : Fin n, i.val < η - 1 → Λ'.recip i = Λ.recip i := by
      intro i hi
      rw [Weight.recip_apply, Weight.recip_apply, hΛ'_eq i, ite_eq_left hi]
    have hΛ'_toReal_eq_lt : ∀ i : Fin n, i.val < η - 1 → Λ'.toRealTuple i = Λ.toRealTuple i := by
      intro i hi
      simp only [Weight.toRealTuple, hΛ'_recip_eq_lt i hi]
    have hΛ'_std : IsStandardWeight p Λ' := by
      refine ⟨extendWeight_isFinite π hμ, ⟨fun hn' => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
      · have h0lt : (⟨0, hn'⟩ : Fin n).val < η - 1 := by change 0 < η - 1; omega
        rw [hΛ'_eq ⟨0, hn'⟩, ite_eq_left h0lt]
        exact hHyp.isStandard.hasBaseWeights.1 hn'
      · have hjlt : j.val < η - 1 := by omega
        rw [hΛ'_eq j, ite_eq_left hjlt]
        exact hHyp.isStandard.hasBaseWeights.2 j hj1 hjp
      · rw [hΛ'_eq j]
        split_ifs with hjlt
        · exact hHyp.isStandard.three_le hj
        · exact hHyp.isStandard.three_le (by dsimp [kEta]; omega)
    have hNV' : Λ'.InGammaNV ((η - 1) + 1) := extendWeight_inGammaNV π hμ
    refine ⟨Λ', hΛ'_eq, {
      hpv := by omega
      hvn := by have := hHyp.hvn; omega
      hz₀ := hHyp.hz₀
      rk_smooth := fun k hk1 hk => hHyp.rk_smooth k hk1 (by omega)
      Lj_smooth := hHyp.Lj_smooth
      inGammaNV := hNV'
      isStandard := hΛ'_std
      c_eq := fun j hj1 hj => by
        rw [hΛ'_toReal_eq_lt j hj]
        exact hHyp.c_eq j hj1 (by omega)
      r1_zero := hHyp.r1_zero
      r1_def := hHyp.r1_def
      r1_psc := hHyp.r1_psc
      levi_special_inv := hHyp.levi_special_inv
      levi_nonspecial_zero_at := hHyp.levi_nonspecial_zero_at
      levi_mixed_zero_on := hHyp.levi_mixed_zero_on
      tang_lower := fun k j hk hj1 hkj z hz => by
        have hk' : IsActiveSystemIdx p η k := by
          rcases hk with h0 | ⟨hk1, hk2⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hk1, by omega⟩
        exact hHyp.tang_lower k j hk' hj1 hkj z hz
      fields_linIndep := hHyp.fields_linIndep
      word_props := fun j hj1 hj => by
        rcases hHyp.word_props j hj1 (by omega) with ⟨hstep, hord, hhead, hsum⟩
        refine ⟨hstep, hord, hhead, ?_⟩
        rw [← hsum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k.val ≤ j.val := (Finset.mem_filter.mp hk).2.2
        rw [hΛ'_recip_eq_lt k (lt_of_le_of_lt hkj hj)]
      word_eval_ne_zero := fun j hj1 hj => hHyp.word_eval_ne_zero j hj1 (by omega)
      rj_eq := fun j hj1 hj z hz => hHyp.rj_eq j hj1 (by omega) z hz
      pivot_ne_zero := fun j hj1 hj => hHyp.pivot_ne_zero j hj1 (by omega)
      subweight_lists_zero := fun w hrange hord hsum' => by
        have hsum_le :
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λ.recip k) ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λ'.recip k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hΛ'_recip_ge k) (Nat.cast_nonneg _)
        exact hHyp.subweight_lists_zero w hrange hord (lt_of_le_of_lt hsum_le hsum')
    }⟩
  have step3 : ∀ hη : p + 2 ≤ η,
      ∃ Bprev : BoundarySystem n U z₀ p (η - 1),
        Bprev.toBoundaryData = D ∧
        Λ ⟨η - 1, by have := hHyp.hvn; omega⟩ ≤ D.cStar U p (η - 1) z₀ := by
    intro hη
    obtain ⟨Λ', hΛ'_eq, hHyp'⟩ := step2 hη
    obtain ⟨Bprev, hBprev_data, _, hcStar⟩ := hPrev hη U z₀ Λ' D hHyp'
    have hlt : η - 1 < n := by have := hHyp.hvn; omega
    have hge := hcStar hlt
    have hΛ'_k : Λ' ⟨η - 1, hlt⟩ = Λ ⟨η - 1, hlt⟩ := by
      rw [hΛ'_eq ⟨η - 1, hlt⟩]
      simp
    rw [hΛ'_k] at hge
    exact ⟨Bprev, hBprev_data, hge⟩
  have step4 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
      D.SatisfiesTOn p k.val hHyp.hn U (D.L k) ∧
      (3 ≤ (D.w k).length ∧ (D.w k).IsOrdered ∧ (D.w k).IsAdmissible p k D.c ∧
        (D.w k).cVal p k D.c = D.c k ∧
        evalListD (cplx (D.r ⟨0, hHyp.hn⟩)) (Word.realize D.L (D.w k)) z₀ ≠ 0) ∧
      ((D.c k : ℝ) : WithTop ℝ) = D.cStar U p k.val z₀ ∧
      (∀ z ∈ U, D.r k z = realPartChoice (D.useIm k)
        (evalListD (cplx (D.r ⟨0, hHyp.hn⟩)) (Word.realize D.L (D.w k).tail) z)) ∧
      (D.L k).apply (cplx (D.r k)) z₀ ≠ 0 := by
    intro k hk1 hkη
    have h_a : D.SatisfiesTOn p k.val hHyp.hn U (D.L k) := by
      refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun m hm1 hmk w hw => ?_⟩
      · exact hHyp.tang_lower ⟨0, hHyp.hn⟩ k (zero_isActiveSystemIdx hHyp.hn p η)
          (by omega) (by change 0 < k.val; omega) w hw
      · exact hHyp.levi_mixed_zero_on k j hk1 hj1 hjp w hw
      · exact hHyp.tang_lower m k (isActiveSystemIdx_of_between hm1 (lt_trans hmk hkη))
          (by omega) hmk w hw
    have h_b := hHyp.word_bs2_b hk1 hkη
    have h_c : ((D.c k : ℝ) : WithTop ℝ) = D.cStar U p k.val z₀ := by
      have hη : p + 2 ≤ η := by omega
      obtain ⟨Bprev, hBprev_data, hΛ_le⟩ := step3 hη
      by_cases hk_prev : k.val < η - 1
      · have hbs2c := Bprev.bs2_c k hk1 hk_prev
        simpa [hBprev_data] using hbs2c
      · have hk_eq_val : k.val = η - 1 := by omega
        have hk_eq : k = ⟨η - 1, by have := hHyp.hvn; omega⟩ := Fin.ext hk_eq_val
        have hle : ((D.c k : ℝ) : WithTop ℝ) ≤ D.cStar U p k.val z₀ := by
          rw [hHyp.c_eq k hk1 hkη, Λ.coe_toRealTuple_of_ne_top (hHyp.isStandard.isFinite k),
            hk_eq]
          exact hΛ_le
        have hge : D.cStar U p k.val z₀ ≤ ((D.c k : ℝ) : WithTop ℝ) := by
          let g : GermConvention n U z₀ :=
            GermConvention.ofGlobal hHyp.r1_def.isOpen hHyp.hz₀ (D.L k)
              (hHyp.Lj_smooth k (by omega))
          have hsec : D.IsSectionT U p k.val hHyp.hn z₀ g := h_a
          have hne : evalListD (cplx (D.r ⟨0, hHyp.hn⟩))
              (Word.realizeWith D.L k g.field (D.w k)) z₀ ≠ 0 := by
            change evalListD (cplx (D.r ⟨0, hHyp.hn⟩))
              (Word.realizeWith D.L k (D.L k) (D.w k)) z₀ ≠ 0
            rw [Word.realizeWith_self]
            exact h_b.2.2.2.2
          have hcval_le := D.cStar_le_of_witness hHyp.hn k.isLt h_b.2.1 h_b.2.2.1 hsec hne
          rwa [h_b.2.2.2.1] at hcval_le
        exact le_antisymm hle hge
    exact ⟨h_a, h_b, h_c, hHyp.rj_eq k hk1 hkη, hHyp.pivot_ne_zero k hk1 hkη⟩
  have step5 :
      ∃ B : BoundarySystem n U z₀ p η,
        B.toBoundaryData = D ∧
        commutatorMultitypeV B = Λ.prefixTuple η ∧
        ∀ i : Fin n, η ≤ i.val → B.toBoundaryData.SatisfiesTOn p η B.hn U (D.L i) := by
    let B : BoundarySystem n U z₀ p η := {
      toBoundaryData := D
      hn := hHyp.hn
      hpv := hHyp.hpv
      hvn := hHyp.hvn
      hz₀ := hHyp.hz₀
      r1_def := hHyp.r1_def
      r1_zero := hHyp.r1_zero
      rank_eq := step1
      rk_smooth := hHyp.rk_smooth
      Lj_smooth := fun j hj1 _ => hHyp.Lj_smooth j hj1
      ck_pos := fun k hk1 hkη => by
        rw [hHyp.c_eq k hk1 hkη]
        exact lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hHyp.isStandard.isFinite k))
      bs1_tang := fun j hj1 _ z hz =>
        hHyp.tang_lower ⟨0, hHyp.hn⟩ j (zero_isActiveSystemIdx hHyp.hn p η) hj1 hj1 z hz
      bs1_inv := hHyp.levi_special_inv
      bs2_a := fun k hk1 hkη => (step4 k hk1 hkη).1
      bs2_b := fun k hk1 hkη => (step4 k hk1 hkη).2.1
      bs2_c := fun k hk1 hkη => (step4 k hk1 hkη).2.2.1
      bs2_d := fun k hk1 hkη => (step4 k hk1 hkη).2.2.2.1
      bs2_e := fun k hk1 hkη => (step4 k hk1 hkη).2.2.2.2
    }
    refine ⟨B, rfl, ?_, ?_⟩
    · apply WeightTuple.ext
      intro i
      have hin : i.val < n := lt_of_lt_of_le i.isLt hHyp.hvn
      rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt Λ i hin]
      by_cases hi0 : i.val = 0
      · have hidx : (⟨i.val, hin⟩ : Fin n) = ⟨0, hHyp.hn⟩ := Fin.ext hi0
        conv_lhs => rw [hi0, commutatorEntry_zero]
        rw [hidx]
        exact (hHyp.isStandard.hasBaseWeights.1 hHyp.hn).symm
      · by_cases hip : i.val ≤ p
        · rw [commutatorEntry_of_le_p B (by omega) hip]
          exact (hHyp.isStandard.hasBaseWeights.2 ⟨i.val, hin⟩ (by change 1 ≤ i.val; omega) hip).symm
        · have hi1 : p + 1 ≤ i.val := by omega
          rw [commutatorEntry_of_between B ⟨i.val, hin⟩ hi1 i.isLt]
          change ((D.c ⟨i.val, hin⟩ : ℝ) : WithTop ℝ) = Λ ⟨i.val, hin⟩
          rw [hHyp.c_eq ⟨i.val, hin⟩ hi1 i.isLt,
            Λ.coe_toRealTuple_of_ne_top (hHyp.isStandard.isFinite ⟨i.val, hin⟩)]
    · intro i hi
      refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkη w hw => ?_⟩
      · exact hHyp.tang_lower ⟨0, B.hn⟩ i (zero_isActiveSystemIdx B.hn p η)
          (by have := hHyp.hpv; omega) (by change 0 < i.val; have := hHyp.hpv; omega) w hw
      · exact hHyp.levi_mixed_zero_on i j (le_trans hHyp.hpv hi) hj1 hjp w hw
      · exact hHyp.tang_lower k i (isActiveSystemIdx_of_between hk1 hkη)
          (by have := hHyp.hpv; omega) (lt_of_lt_of_le hkη hi) w hw
  exact step5

end Catlin.C84.W4
