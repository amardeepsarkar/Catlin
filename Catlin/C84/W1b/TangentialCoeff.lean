import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def dzDirLin {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dzDir ξ f z
  map_add' ξ₁ ξ₂ := dzDir_add_dir ξ₁ ξ₂ f z
  map_smul' c ξ := by simp only [dzDir_smul_dir, RingHom.id_apply, smul_eq_mul]

private theorem aclass_sum {n : ℕ} {ι : Type*} (Λ : Weight n) (t : ℝ)
    (s : Finset ι) (f : ι → Cn n → ℂ) (hf : ∀ i ∈ s, f i ∈ Aclass Λ.recip t) :
    (∑ i ∈ s, f i) ∈ Aclass Λ.recip t := by
  classical
  have hbasic := (Aclass.basic Λ).1 t
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hbasic.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hbasic.2.1 _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- [c84:aux:W1-tangential-coeff] Every tangential `(1,0)` field near the origin has weight shift `1/2` and decomposes into weighted coordinate tangential fields. -/
theorem tangentialCoeff {n : ℕ} {hn : 0 < n} (Λ : Weight n)
    (r₁ : Cn n → ℝ) (hr1 : cplx r₁ ∈ Aclass Λ.recip 1)
    (hdr1 : fderiv ℝ r₁ 0 ≠ 0)
    (h0 : Λ ⟨0, hn⟩ = 1)
    (h2 : ∀ j : Fin n, 1 ≤ j.val → (2 : WithTop ℝ) ≤ Λ j) :
    let X_coord : Fin n → VField n := fun i z =>
      Cn.e i - (dz i (cplx r₁) z / dz ⟨0, hn⟩ (cplx r₁) z) • Cn.e ⟨0, hn⟩
    (∀ i : Fin n, 1 ≤ i.val → X_coord i ∈ Vclass10 Λ.recip (Λ.recip i)) ∧
    (∀ X : VField n, SmoothNear X 0 → X.apply (cplx r₁) =ᶠ[nhds 0] 0 →
      X ∈ Vclass10 Λ.recip (1 / 2) ∧
      (∀ j : Fin n, X.coeff j ∈ Aclass Λ.recip (Λ.recip j - 1 / 2)) ∧
      (X =ᶠ[nhds 0] fun z =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
          X.coeff i z • X_coord i z)) := by
  intro X_coord
  let i₀ : Fin n := ⟨0, hn⟩
  have hlem31 := lem31 Λ
  have hbasic := Aclass.basic Λ
  have hrecip0 : Λ.recip i₀ = 1 := by
    rw [Weight.recip_apply, h0, wtRecip_one]
  have hrecip_le : ∀ j : Fin n, 1 ≤ j.val → Λ.recip j ≤ 1 / 2 := by
    intro j hj
    have h12 : (1 : WithTop ℝ) ≤ (2 : WithTop ℝ) := by
      change ((1 : ℝ) : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by norm_num)
    have hw := (wtRecip_le_wtRecip_iff h12 (Λ.one_le j)).mpr (h2 j hj)
    rw [← Weight.recip_apply, wtRecip_ofNat] at hw
    linarith
  have hXcoord_val : ∀ (i k : Fin n) (z : Cn n),
      X_coord i z k =
        (if k = i then (1 : ℂ) else 0) -
          (dz i (cplx r₁) z / dz i₀ (cplx r₁) z) * (if k = i₀ then 1 else 0) := by
    intro i k z
    simp only [X_coord, i₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
  -- Step 1: r_{1,1}(0) ≠ 0, shrink so that r_{1,1} ≠ 0 near 0, and 1 / r_{1,1} is smooth near 0
  have step1 : dz i₀ (cplx r₁) 0 ≠ 0 ∧
      (∀ᶠ z in nhds 0, dz i₀ (cplx r₁) z ≠ 0) ∧
      SmoothNear (fun z => (dz i₀ (cplx r₁) z)⁻¹) 0 := by
    have hdz_ge : ∀ j : Fin n, 1 ≤ j.val → dz j (cplx r₁) 0 = 0 := by
      intro j hj
      have hj_mem : dz j (cplx r₁) ∈ Aclass Λ.recip (1 - Λ.recip j) :=
        (hlem31.1 1 (cplx r₁) hr1 j).1
      have hpos : 0 < 1 - Λ.recip j := by linarith [hrecip_le j hj]
      exact Aclass.eval_zero_eq_zero hpos hj_mem
    have hdz0_ne : dz i₀ (cplx r₁) 0 ≠ 0 := by
      obtain ⟨j, hj_ne⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ 0).mp hdr1
      have hj0 : j.val = 0 := by
        by_contra hne
        exact hj_ne (hdz_ge j (by omega))
      have hjeq : j = i₀ := Fin.ext hj0
      rwa [← hjeq]
    obtain ⟨U, hUopen, h0U, hgU⟩ := (hlem31.1 1 (cplx r₁) hr1 i₀).1.1
    let U' : Set (Cn n) := U ∩ (dz i₀ (cplx r₁)) ⁻¹' ({0}ᶜ)
    have hU'open : IsOpen U' :=
      hgU.continuousOn.isOpen_inter_preimage hUopen isOpen_compl_singleton
    have h0U' : (0 : Cn n) ∈ U' := ⟨h0U, hdz0_ne⟩
    refine ⟨hdz0_ne, ?_, ?_⟩
    · exact Filter.eventually_of_mem (hU'open.mem_nhds h0U') fun _ hz => hz.2
    · exact ⟨U', hU'open, h0U', (hgU.mono Set.inter_subset_left).inv fun _ hz => hz.2⟩
  -- Step 2: For i ≥ 2 (1 ≤ i.val), X_coord i ∈ Vclass10 Λ.recip (Λ.recip i)
  have step2 : ∀ i : Fin n, 1 ≤ i.val → X_coord i ∈ Vclass10 Λ.recip (Λ.recip i) := by
    intro i hi k
    have hi_ne : i ≠ i₀ := fun h => by
      have : i.val = 0 := congrArg Fin.val h
      omega
    by_cases hk0 : k = i₀
    · subst hk0
      have hcoeff : (X_coord i).coeff i₀ =
          (-1 : ℂ) • (dz i (cplx r₁) * fun z => (dz i₀ (cplx r₁) z)⁻¹) := by
        funext z
        rw [VField.coeff_apply, hXcoord_val]
        simp only [hi_ne.symm, ↓reduceIte, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
          div_eq_mul_inv]
        ring
      rw [hcoeff, hrecip0]
      have hdzi : dz i (cplx r₁) ∈ Aclass Λ.recip (1 - Λ.recip i) :=
        (hlem31.1 1 (cplx r₁) hr1 i).1
      have hprod : (dz i (cplx r₁) * fun z => (dz i₀ (cplx r₁) z)⁻¹) ∈
          Aclass Λ.recip (1 - Λ.recip i) :=
        (hlem31.2.2.2.2.2.2 _ step1.2.2).2 (1 - Λ.recip i) _ hdzi
      exact (hbasic.1 (1 - Λ.recip i)).2.2.1 (-1 : ℂ) _ hprod
    · by_cases hki : k = i
      · subst hki
        have hcoeff : (X_coord k).coeff k = fun _ => (1 : ℂ) := by
          funext z
          rw [VField.coeff_apply, hXcoord_val]
          simp only [hk0, ↓reduceIte]
          ring
        rw [hcoeff]
        exact hbasic.2.2.1 (Λ.recip k - Λ.recip k) (by linarith) _
          (SmoothNear.of_contDiff contDiff_const 0)
      · have hcoeff : (X_coord i).coeff k = 0 := by
          funext z
          rw [VField.coeff_apply, hXcoord_val]
          simp only [hki, hk0, ↓reduceIte, Pi.zero_apply]
          ring
        rw [hcoeff]
        exact (hbasic.1 (Λ.recip k - Λ.recip i)).1
  -- Step 3: Decomposition X = ∑_{i ≥ 2} b_i X_i near 0 and X ∈ Vclass10 Λ.recip (1 / 2)
  have step3 : ∀ X : VField n, SmoothNear X 0 → X.apply (cplx r₁) =ᶠ[nhds 0] 0 →
      X ∈ Vclass10 Λ.recip (1 / 2) ∧
      (∀ j : Fin n, X.coeff j ∈ Aclass Λ.recip (Λ.recip j - 1 / 2)) ∧
      (X =ᶠ[nhds 0] fun z =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val),
          X.coeff i z • X_coord i z) := by
    intro X hXsmooth hXtang
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 ≤ i.val)
    let Y : VField n := fun z => ∑ i ∈ S, X.coeff i z • X_coord i z
    have hXcoord_apply : ∀ (i : Fin n) (z : Cn n), dz i₀ (cplx r₁) z ≠ 0 →
        (X_coord i).apply (cplx r₁) z = 0 := by
      intro i z hne
      rw [VField.apply_eq_dzDir]
      change dzDirLin (cplx r₁) z
        (Cn.e i - (dz i (cplx r₁) z / dz i₀ (cplx r₁) z) • Cn.e i₀) = 0
      rw [map_sub, map_smul, smul_eq_mul]
      change dz i (cplx r₁) z -
        (dz i (cplx r₁) z / dz i₀ (cplx r₁) z) * dz i₀ (cplx r₁) z = 0
      rw [div_mul_cancel₀ _ hne, sub_self]
    have hY_ge : ∀ (z : Cn n) (k : Fin n), 1 ≤ k.val → Y z k = X z k := by
      intro z k hk
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hk0 : k ≠ i₀ := fun h => by
        have : k.val = 0 := congrArg Fin.val h
        omega
      dsimp only [Y]
      rw [cn_sum_apply, Finset.sum_eq_single k]
      · rw [PiLp.smul_apply, smul_eq_mul, VField.coeff_apply, hXcoord_val]
        simp only [hk0, ↓reduceIte]
        ring
      · intro i _ hik
        rw [PiLp.smul_apply, smul_eq_mul, VField.coeff_apply, hXcoord_val]
        simp only [hik.symm, hk0, ↓reduceIte]
        ring
      · intro hk_not
        exact False.elim (hk_not hkS)
    have hdiff_eq : ∀ z : Cn n, X z - Y z = (X z i₀ - Y z i₀) • Cn.e i₀ := by
      intro z
      apply Cn.ext
      intro k
      by_cases hk0 : k = i₀
      · subst hk0
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte, mul_one]
      · have hk1 : 1 ≤ k.val := by
          have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          omega
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hk0, ↓reduceIte,
          hY_ge z k hk1, sub_self, mul_zero]
    have hXY : X =ᶠ[nhds 0] Y := by
      filter_upwards [hXtang, step1.2.1] with z hz_tang hz_ne
      have hY_tang : dzDirLin (cplx r₁) z (Y z) = 0 := by
        dsimp only [Y]
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        have hi0 : dzDirLin (cplx r₁) z (X_coord i z) = 0 := by
          have := hXcoord_apply i z hz_ne
          rwa [VField.apply_eq_dzDir] at this
        rw [hi0, mul_zero]
      have hX_dir : dzDirLin (cplx r₁) z (X z) = 0 := by
        change dzDir (X z) (cplx r₁) z = 0
        rw [← VField.apply_eq_dzDir]
        exact hz_tang
      have hsub_dir : dzDirLin (cplx r₁) z (X z - Y z) = 0 := by
        rw [map_sub, hX_dir, hY_tang, sub_zero]
      rw [hdiff_eq z, map_smul, smul_eq_mul] at hsub_dir
      change (X z i₀ - Y z i₀) * dz i₀ (cplx r₁) z = 0 at hsub_dir
      have hh0 : X z i₀ - Y z i₀ = 0 := (mul_eq_zero.mp hsub_dir).resolve_right hz_ne
      have hsub0 : X z - Y z = 0 := by rw [hdiff_eq z, hh0, zero_smul]
      exact sub_eq_zero.mp hsub0
    have hXcoeff_smooth : ∀ j : Fin n, SmoothNear (X.coeff j) 0 := by
      obtain ⟨UX, hUXopen, h0UX, hXcd⟩ := hXsmooth
      exact fun j => ⟨UX, hUXopen, h0UX, (VField.contDiffOn_iff_coeff X UX).mp hXcd j⟩
    have hcoeff_mem : ∀ j : Fin n, X.coeff j ∈ Aclass Λ.recip (Λ.recip j - 1 / 2) := by
      intro j
      by_cases hj0 : j = i₀
      · subst hj0
        have hY_coeff0 : Y.coeff i₀ = ∑ i ∈ S, X.coeff i * (X_coord i).coeff i₀ := by
          funext z
          simp only [Y, VField.coeff_apply, cn_sum_apply, Finset.sum_apply, Pi.mul_apply,
            PiLp.smul_apply, smul_eq_mul]
        have hY0_mem : Y.coeff i₀ ∈ Aclass Λ.recip (Λ.recip i₀ - 1 / 2) := by
          rw [hY_coeff0, hrecip0]
          refine aclass_sum Λ (1 - 1 / 2) S _ fun i hi => ?_
          have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          have hXi0 : (X_coord i).coeff i₀ ∈ Aclass Λ.recip (1 - Λ.recip i) := by
            have hmem := step2 i hi1 i₀
            rwa [hrecip0] at hmem
          have hXi_half : (X_coord i).coeff i₀ ∈ Aclass Λ.recip (1 - 1 / 2) :=
            hbasic.2.1 (1 - Λ.recip i) (1 - 1 / 2) (by linarith [hrecip_le i hi1]) hXi0
          have hmul := (hlem31.2.2.2.2.2.2 (X.coeff i) (hXcoeff_smooth i)).2
            (1 - 1 / 2) ((X_coord i).coeff i₀) hXi_half
          rwa [mul_comm] at hmul
        have hYX0 : Y.coeff i₀ =ᶠ[nhds 0] X.coeff i₀ :=
          hXY.symm.mono fun z hz => congrArg (fun v : Cn n => v i₀) hz
        exact Aclass.congr_of_eventuallyEq hYX0 (hXcoeff_smooth i₀) hY0_mem
      · have hj1 : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        exact hbasic.2.2.1 (Λ.recip j - 1 / 2) (by linarith [hrecip_le j hj1])
          (X.coeff j) (hXcoeff_smooth j)
    exact ⟨hcoeff_mem, hcoeff_mem, hXY⟩
  exact ⟨step2, step3⟩

end Catlin.C84
