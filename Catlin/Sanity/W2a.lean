import Mathlib
import Catlin.Sanity.W1a
import Catlin.C84.W2a.Conventions
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Normalized
import Catlin.C84.W2a.ParamFamily

/-!
# Catlin.Sanity.W2a

Non-vacuity and regression checks for all four definition modules of chapter `W2a`
(Catlin 1984 §§5–6: weighted maps, parameter families, normalized systems):

1. `Conventions`: `Catlin.C84.W2.Conventions`, `CnWeight`, `ParamWeight` (including rejection of
   non-positive `ε ≤ 0`), and the contrast between `WithoutPureTerms` and `IsZMixed` /
   `IsZMixedParam` on `z_1`, `|z_2|²`, `z_2 θ̄_1`, and `z_2 θ_1`.
2. `Kmaps`: identity map, linear triangular shear on `(1, 1)`, and nonlinear weighted triangular
   shear automorphism `Φ(z_1, z_2) = (z_1 + z_2², z_2) ∈ 𝒦(1, 2)` together with its inverse
   `Φ⁻¹(w_1, w_2) = (w_1 − w_2², w_2) ∈ 𝒦(1, 2)`.
3. `Normalized`: `siegelBS ∈ NormalizedSystem 1 2 weight12`, non-triviality proof that the sheared
   system `siegelBS.pullback shearPhi` is NOT normalized while pulling back again by `shearPhiInv`
   restores `Normalized 1 2`, plus a `ℂ³` normal-form example with nonzero quartic tail
   `f_1(z_3) = |z_3|⁴`.
4. `ParamFamily`: homogeneous normalized `1`-parameter Siegel family in
   `ℋ_{1,0}(1, 2; 4)` with `IsPshParam`, and genuinely `(z, θ)`-dependent map
   `Ψ(z_1, z_2, θ) = (z_1 + z_2² + θ² z_2, z_2) ∈ 𝒦(1, 2; 4)`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.Sanity.W1a

namespace Catlin.Sanity.W2a

/-! ## 1. `Conventions`, `ParamWeight`, and pure vs `z`-mixed polynomials -/

/-- Bundled parameter weight `Λ* = (1, 2; 4)` on `ℂ²`. -/
noncomputable def siegelParamWt : W2.ParamWeight 2 :=
  W2.ParamWeight.ofWeight weight12_isFinite (ε := 4) (by norm_num)

theorem conventions_siegel :
    W2.Conventions 2 1 weight12.toRealTuple 4 ∧
      ¬ W2.IsParamWeight weight12.toRealTuple 0 ∧
      ¬ W2.IsParamWeight weight12.toRealTuple (-1) := by
  have hcn : W2.IsCnWeight weight12.toRealTuple := W2.isCnWeight_toRealTuple weight12_isFinite
  refine ⟨⟨le_rfl, hcn.1, hcn.2, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨_, hpos⟩; linarith
  · rintro ⟨_, hpos⟩; linarith

/-- `z_1` is pure; `|z_2|²` is `z`-mixed (hence without pure terms). -/
theorem pure_vs_zmixed_cn2 :
    ¬ W2.WithoutPureTerms (Poly.z (0 : Fin 2)) ∧
      W2.IsZMixed (Poly.z (1 : Fin 2) * Poly.zbar 1) ∧
      W2.WithoutPureTerms (Poly.z (1 : Fin 2) * Poly.zbar 1) := by
  have hz0_eq : (Poly.z (0 : Fin 2) : Poly (Fin 2)) = Poly.zmono ![1, 0] ![0, 0] := by
    apply Poly.toFn_injective
    funext z
    simp [Poly.toFn, Poly.zeval_mono, Fin.prod_univ_two]
  have hzm : W2.IsZMixed (Poly.z (1 : Fin 2) * Poly.zbar 1) := by
    have hm : (Poly.z (1 : Fin 2) * Poly.zbar 1 : Poly (Fin 2)) =
        Poly.zmono ![0, 1] ![0, 1] := by
      apply Poly.toFn_injective
      funext z
      simp [Poly.toFn, Poly.zeval_mono, Fin.prod_univ_two]
    rw [hm]
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 1] : Fin 2 → ℕ) = α ∧ (![0, 1] : Fin 2 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun ha => ?_, fun hb => ?_⟩
      · have := congrFun ha 1; simp at this
      · have := congrFun hb 1; simp at this
    · simp [h] at hc
  refine ⟨?_, hzm, hzm.withoutPureTerms⟩
  intro hnp
  rw [hz0_eq] at hnp
  have hc1 : Poly.zcoeff (Poly.zmono (![1, 0] : Fin 2 → ℕ) ![0, 0]) ![1, 0] ![0, 0] ≠ 0 := by
    rw [Poly.zcoeff_zmono]; simp
  refine hnp ![1, 0] ![0, 0] hc1 (Or.inl ⟨?_, ?_⟩)
  · funext i; fin_cases i <;> rfl
  · intro ha
    have := congrFun ha 0; simp at this

/-- On `ℂ² × ℂ¹`, `z_2 θ̄_1` has no pure terms yet is not `z`-mixed, whereas `z_2 θ_1` is pure. -/
theorem withoutPureTerms_vs_zMixedParam :
    let pMix : Poly (Fin 2 ⊕ Fin 1) := Poly.zParam 1 * Poly.thetabar 0
    let pPure : Poly (Fin 2 ⊕ Fin 1) := Poly.zParam 1 * Poly.theta 0
    W2.WithoutPureTerms pMix ∧ ¬ W2.IsZMixedParam pMix ∧ ¬ W2.WithoutPureTerms pPure := by
  intro pMix pPure
  have hpMix : pMix = Poly.zmonoParam ![0, 1] ![0, 0] ![0] ![1] := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    simp [pMix, Poly.toFnParam_zmonoParam, Fin.prod_univ_two]
  have hpPure : pPure = Poly.zmonoParam ![0, 1] ![0, 0] ![1] ![0] := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    simp [pPure, Poly.toFnParam_zmonoParam, Fin.prod_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpMix, W2.withoutPureTerms_param_iff]
    intro α β γ δ hc
    rw [Poly.zcoeffParam_zmonoParam] at hc
    by_cases h : (![0, 1] : Fin 2 → ℕ) = α ∧ (![0, 0] : Fin 2 → ℕ) = β ∧
        (![0] : Fin 1 → ℕ) = γ ∧ (![1] : Fin 1 → ℕ) = δ
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rintro (⟨_, hd0, _⟩ | ⟨ha0, _, _⟩)
      · have := congrFun hd0 0; simp at this
      · have := congrFun ha0 1; simp at this
    · simp [h] at hc
  · intro hzm
    rw [hpMix] at hzm
    have hc : Poly.zcoeffParam (Poly.zmonoParam (![0, 1] : Fin 2 → ℕ) ![0, 0]
        (![0] : Fin 1 → ℕ) ![1]) ![0, 1] ![0, 0] ![0] ![1] ≠ 0 := by
      rw [Poly.zcoeffParam_zmonoParam]; simp
    have hb := (hzm ![0, 1] ![0, 0] ![0] ![1] hc).2
    exact hb (funext fun i => by fin_cases i <;> rfl)
  · intro hnp
    rw [hpPure, W2.withoutPureTerms_param_iff] at hnp
    have hc : Poly.zcoeffParam (Poly.zmonoParam (![0, 1] : Fin 2 → ℕ) ![0, 0]
        (![1] : Fin 1 → ℕ) ![0]) ![0, 1] ![0, 0] ![1] ![0] ≠ 0 := by
      rw [Poly.zcoeffParam_zmonoParam]; simp
    refine hnp ![0, 1] ![0, 0] ![1] ![0] hc (Or.inl ⟨?_, ?_, Or.inl ?_⟩)
    · funext i; fin_cases i <;> rfl
    · funext l; fin_cases l; rfl
    · intro ha; have := congrFun ha 1; simp at this

/-! ## 2. `Kmaps`: identity, linear shear, and nonlinear weighted shear automorphism -/

theorem id_and_linear_shear_mem_Kmaps :
    (id : Cn 2 → Cn 2) ∈ weight12.kmaps ∧
      psiMap (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ (⊥ : Weight 2).kmaps := by
  refine ⟨id_mem_Kmaps weight12.recip, psiMap_mem_Kmaps ?_ ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp
  · intro k j hne
    exfalso
    exact hne (by simp)

/-- Nonlinear weighted triangular shear `Φ(z_1, z_2) = (z_1 + z_2², z_2)` on `ℂ²` for `Λ = (1, 2)`. -/
noncomputable def shearPhi (z : Cn 2) : Cn 2 :=
  Cn.mk ![z 0 + (z 1) ^ 2, z 1]

/-- Inverse weighted triangular shear `Φ⁻¹(w_1, w_2) = (w_1 − w_2², w_2)` on `ℂ²`. -/
noncomputable def shearPhiInv (w : Cn 2) : Cn 2 :=
  Cn.mk ![w 0 - (w 1) ^ 2, w 1]

theorem shearPhi_left_right_inv :
    (∀ z : Cn 2, shearPhiInv (shearPhi z) = z) ∧
      (∀ w : Cn 2, shearPhi (shearPhiInv w) = w) ∧
      shearPhi (Cn.mk ![0, 1]) = Cn.mk ![1, 1] := by
  refine ⟨fun z => ?_, fun w => ?_, ?_⟩
  · apply Cn.ext; intro k; fin_cases k <;> simp [shearPhi, shearPhiInv]
  · apply Cn.ext; intro k; fin_cases k <;> simp [shearPhi, shearPhiInv]
  · apply Cn.ext; intro k; fin_cases k <;> simp [shearPhi]

private theorem poly_z1_sq_homog_hol :
    ((Poly.z (1 : Fin 2) : Poly (Fin 2)) ^ 2) ∈ Hclass weight12.recip 1 ∧
      ((Poly.z (1 : Fin 2) : Poly (Fin 2)) ^ 2).IsHolomorphic := by
  have hmono : ((Poly.z (1 : Fin 2) : Poly (Fin 2)) ^ 2) = Poly.zmono ![0, 2] ![0, 0] := by
    apply Poly.toFn_injective
    funext z
    simp [Poly.toFn, Poly.zeval_mono, Fin.prod_univ_two, sq]
  rw [hmono]
  refine ⟨?_, ?_⟩
  · have hm := Poly.isHomog_zmono weight12.recip (![0, 2] : Fin 2 → ℕ) ![0, 0]
    have hwt : wt weight12.recip (![0, 2] : Fin 2 → ℕ) ![0, 0] = 1 := by
      simp [wt, Fin.sum_univ_two]
    rw [← hwt]
    exact hm
  · intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 2] : Fin 2 → ℕ) = α ∧ (![0, 0] : Fin 2 → ℕ) = β
    · obtain ⟨_, rfl⟩ := h
      funext i; fin_cases i <;> rfl
    · simp [h] at hc

private theorem holJacMatrix_shear_aux (c : ℂ) :
    holJacMatrix (fun z : Cn 2 => Cn.mk ![z 0 + c * (z 1) ^ 2, z 1]) 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let p0 : Poly (Fin 2) := Poly.z 0 + c • (Poly.z 1) ^ 2
  have hp0 : (fun z : Cn 2 => z 0 + c * (z 1) ^ 2) = Poly.toFn p0 := by
    funext z
    simp [p0, Poly.toFn, Poly.zeval, Poly.z]
  have hp1 : (fun z : Cn 2 => (Cn.mk ![z 0 + c * (z 1) ^ 2, z 1] : Cn 2) 1) = fun z => z 1 := by
    funext z; simp
  have hp0_coord :
      (fun z : Cn 2 => (Cn.mk ![z 0 + c * (z 1) ^ 2, z 1] : Cn 2) 0) = Poly.toFn p0 := by
    rw [← hp0]; funext z; simp
  ext k j
  have hk01 : k = 0 ∨ k = 1 := by
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hj01 : j = 0 ∨ j = 1 := by
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
  · rw [holJacMatrix_apply, hp0_coord, Poly.dz_toFn]
    simp [p0, Poly.z, Poly.toFn, Poly.zeval]
  · rw [holJacMatrix_apply, hp0_coord, Poly.dz_toFn]
    simp [p0, Poly.z, Poly.toFn, Poly.zeval]
  · rw [holJacMatrix_apply, hp1]
    simp
  · rw [holJacMatrix_apply, hp1]
    simp

theorem shearPhi_and_inv_mem_Kmaps :
    shearPhi ∈ weight12.kmaps ∧ shearPhiInv ∈ weight12.kmaps := by
  have hz0_hom : (Poly.z (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (weight12.recip 0) := by
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 0))
  have hz1_hom : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (weight12.recip 1) := by
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 1))
  have hz0_hol : (Poly.z (0 : Fin 2) : Poly (Fin 2)).IsHolomorphic := by
    have hm : (Poly.z (0 : Fin 2) : Poly (Fin 2)) = Poly.zmono ![1, 0] ![0, 0] := by
      apply Poly.toFn_injective; funext z; simp [Poly.toFn, Poly.zeval_mono, Fin.prod_univ_two]
    rw [hm]; intro α β hc; rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![1, 0] : Fin 2 → ℕ) = α ∧ (![0, 0] : Fin 2 → ℕ) = β
    · obtain ⟨_, rfl⟩ := h; funext i; fin_cases i <;> rfl
    · simp [h] at hc
  have hz1_hol : (Poly.z (1 : Fin 2) : Poly (Fin 2)).IsHolomorphic := by
    have hm : (Poly.z (1 : Fin 2) : Poly (Fin 2)) = Poly.zmono ![0, 1] ![0, 0] := by
      apply Poly.toFn_injective; funext z; simp [Poly.toFn, Poly.zeval_mono, Fin.prod_univ_two]
    rw [hm]; intro α β hc; rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 1] : Fin 2 → ℕ) = α ∧ (![0, 0] : Fin 2 → ℕ) = β
    · obtain ⟨_, rfl⟩ := h; funext i; fin_cases i <;> rfl
    · simp [h] at hc
  obtain ⟨hsq_hom, hsq_hol⟩ := poly_z1_sq_homog_hol
  rw [← weight12_recip_zero] at hsq_hom
  have hhol_add : ∀ {p q : Poly (Fin 2)}, p.IsHolomorphic → q.IsHolomorphic →
      (p + q).IsHolomorphic := by
    intro p q hp hq α β hc
    have hadd : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
      simp [Poly.zcoeff]
    by_cases h1 : Poly.zcoeff p α β = 0
    · exact hq α β fun h2 => hc (by rw [hadd, h1, h2, add_zero])
    · exact hp α β h1
  refine ⟨⟨fun k => ?_, ?_⟩, ⟨fun k => ?_, ?_⟩⟩
  · fin_cases k
    · exact ⟨Poly.z 0 + (Poly.z 1) ^ 2, Hclass.add hz0_hom hsq_hom,
        hhol_add hz0_hol hsq_hol, by funext z; simp [shearPhi, Poly.toFn, Poly.zeval, Poly.z]⟩
    · exact ⟨Poly.z 1, hz1_hom, hz1_hol,
        by funext z; simp [shearPhi, Poly.toFn, Poly.zeval, Poly.z]⟩
  · have heq : shearPhi = fun z : Cn 2 => Cn.mk ![z 0 + (1 : ℂ) * (z 1) ^ 2, z 1] := by
      funext z; apply Cn.ext; intro i; fin_cases i <;> simp [shearPhi]
    rw [heq, holJacMatrix_shear_aux 1]
    exact isUnit_one
  · fin_cases k
    · refine ⟨Poly.z 0 + (-1 : ℂ) • (Poly.z 1) ^ 2,
        Hclass.add hz0_hom (Hclass.smul (-1 : ℂ) hsq_hom),
        hhol_add hz0_hol ?_, ?_⟩
      · intro α β hc
        apply hsq_hol α β
        intro h0
        apply hc
        rw [Poly.zcoeff] at h0
        rw [Poly.zcoeff, MvPolynomial.coeff_smul, h0, smul_zero]
      · funext w
        simp [shearPhiInv, Poly.toFn, Poly.zeval, Poly.z, sub_eq_add_neg]
    · exact ⟨Poly.z 1, hz1_hom, hz1_hol,
        by funext w; simp [shearPhiInv, Poly.toFn, Poly.zeval, Poly.z]⟩
  · have heq : shearPhiInv = fun w : Cn 2 => Cn.mk ![w 0 + (-1 : ℂ) * (w 1) ^ 2, w 1] := by
      funext w; apply Cn.ext; intro i; fin_cases i <;> simp [shearPhiInv, sub_eq_add_neg]
    rw [heq, holJacMatrix_shear_aux (-1)]
    exact isUnit_one

/-! ## 3. `Normalized`: Siegel system, sheared non-normalized system, and `ℂ³` quartic tail -/

theorem weight12_isStandard : IsStandardWeight 1 weight12 :=
  ⟨weight12_isFinite,
   ⟨fun _ => rfl, fun j hj1 hjp => by
      have hj : j = 1 := Fin.ext (by omega)
      subst hj; rfl⟩,
   fun j hj => by omega⟩

theorem siegelBS_mem_NormalizedSystem : siegelBS ∈ NormalizedSystem 1 2 weight12 := by
  refine ⟨weight12_isStandard, siegelBS_mem_HomogeneousSystem, isPshOn_siegelR1, ⟨?_⟩⟩
  refine
    { hpv := le_rfl
      hvn := le_rfl
      f := fun _ => 0
      noPure := fun _ _ => W2.withoutPureTerms_zero
      dep_base := fun _ _ => W2.dependsOnZ_zero _
      dep_rk := fun k hk1 hkv => by omega
      eq_rk := fun k hk1 hkv => by omega
      eq_r1 := fun z => ?_ }
  change cplx siegelR1 z = _
  simp [cplx, siegelR1, Poly.toFn, Poly.zeval]

/-- Pulling `siegelBS` back by `shearPhi` introduces the pure harmonic term `2 Re(z_2²)`, so it is
NOT normalized, whereas pulling back again by `shearPhiInv` restores `Normalized 1 2`. -/
theorem sheared_siegel_not_normalized_and_restored :
    let sheared := siegelBS.toBoundaryData.pullback shearPhi
    ¬ Normalized 1 2 sheared ∧ Normalized 1 2 (sheared.pullback shearPhiInv) := by
  intro sheared
  refine ⟨?_, ?_⟩
  · rintro ⟨W⟩
    have hproj0 : ∀ z : Cn 2, W2.projCoords {i : Fin 2 | 2 ≤ i.val} z = 0 := by
      intro z; apply Cn.ext; intro i; have := i.isLt
      have hni : ¬ (2 ≤ i.val) := by omega
      simp [W2.projCoords, hni]
    have hf_const : ∀ (i : Fin 2) (z : Cn 2), Poly.toFn (W.f i) z = Poly.toFn (W.f i) 0 := by
      intro i z
      rw [← (W.dep_base i (by omega)).toFn_projCoords z, hproj0 z]
    have heq0 := (W.r1_eq_real 0).1
    have heq_pos := (W.r1_eq_real (Cn.mk ![0, 1])).1
    have heq_neg := (W.r1_eq_real (Cn.mk ![0, -1])).1
    have hr0 : sheared.r ⟨0, W.hn⟩ 0 = 0 := by
      change siegelR1 (shearPhi 0) = 0
      simp [siegelR1, shearPhi]
    have hr_pos : sheared.r ⟨0, W.hn⟩ (Cn.mk ![0, 1]) = 3 := by
      change siegelR1 (shearPhi (Cn.mk ![0, 1])) = 3
      simp [siegelR1, shearPhi]
      norm_num
    have hr_neg : sheared.r ⟨0, W.hn⟩ (Cn.mk ![0, -1]) = 3 := by
      change siegelR1 (shearPhi (Cn.mk ![0, -1])) = 3
      simp [siegelR1, shearPhi]
      norm_num
    rw [hr0] at heq0
    rw [hr_pos] at heq_pos
    rw [hr_neg] at heq_neg
    simp at heq0
    simp only [Fin.sum_univ_one, Fin.zero_eta, Fin.val_zero, zero_add, Fin.mk_one] at heq_pos heq_neg
    rw [hf_const 0 (Cn.mk ![0, 1]), hf_const 1 (Cn.mk ![0, 1])] at heq_pos
    rw [hf_const 0 (Cn.mk ![0, -1]), hf_const 1 (Cn.mk ![0, -1])] at heq_neg
    simp at heq_pos heq_neg
    linarith
  · obtain ⟨W0⟩ := siegelBS_mem_NormalizedSystem.2.2.2
    refine ⟨{
      hpv := le_rfl
      hvn := le_rfl
      f := W0.f
      noPure := W0.noPure
      dep_base := W0.dep_base
      dep_rk := W0.dep_rk
      eq_rk := fun k hk1 hkv => by omega
      eq_r1 := fun z => ?_ }⟩
    have hr : cplx ((sheared.pullback shearPhiInv).r ⟨0, by omega⟩) z =
        cplx (siegelBS.r 0) z := by
      change (siegelBS.r 0 (shearPhi (shearPhiInv z)) : ℂ) = (siegelBS.r 0 z : ℂ)
      rw [shearPhi_left_right_inv.2.1 z]
    rw [hr]
    exact W0.eq_r1 z

/-- Non-vacuous `ℂ³` normal-form example (`p = 1, v = 2`) with nonzero quartic tail
`f_1(z_3) = |z_3|⁴` depending only on `z'' = (z_3)`. -/
theorem cn3_quartic_tail_normalized :
    let D : BoundaryData 3 :=
      { r := fun k z => if k.val = 0 then 2 * (z 0).re + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 4 else 0
        L := fun _ => 0
        c := fun _ => 1
        w := fun _ => []
        useIm := fun _ => false }
    Normalized 1 2 D := by
  intro D
  let qTail : Poly (Fin 3) := Poly.zmono ![0, 0, 2] ![0, 0, 2]
  have hq_zm : W2.IsZMixed qTail := by
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 0, 2] : Fin 3 → ℕ) = α ∧ (![0, 0, 2] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun ha => by have := congrFun ha 2; simp at this,
        fun hb => by have := congrFun hb 2; simp at this⟩
    · simp [h] at hc
  have hq_dep : W2.DependsOnZFrom 2 qTail := by
    intro α β hc i hi
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 0, 2] : Fin 3 → ℕ) = α ∧ (![0, 0, 2] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      have hi_lt : i.val < 2 := by simpa using hi
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · rw [show i = 0 from Fin.ext h0]; simp
      · rw [show i = 1 from Fin.ext h1]; simp
    · simp [h] at hc
  refine ⟨{
    hpv := le_rfl
    hvn := by decide
    f := fun i => if i.val = 0 then qTail else 0
    noPure := fun i _ => by
      by_cases hi0 : i.val = 0
      · simp [hi0, hq_zm.withoutPureTerms]
      · simp [hi0]
    dep_base := fun i _ => by
      by_cases hi0 : i.val = 0
      · simp [hi0, hq_dep]
      · simp [hi0]
    dep_rk := fun k hk1 hkv => by omega
    eq_rk := fun k hk1 hkv => by omega
    eq_r1 := fun z => ?_ }⟩
  have hq_eval : Poly.toFn qTail z = ((‖z 2‖ ^ 4 : ℝ) : ℂ) := by
    have h1 : Poly.toFn qTail z = (z 2) ^ 2 * (starRingEnd ℂ (z 2)) ^ 2 := by
      simp [qTail, Poly.toFn, Poly.zeval_mono, Fin.prod_univ_three]
    rw [h1]
    have hnorm : ((‖z 2‖ ^ 4 : ℝ) : ℂ) = (((‖z 2‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
      push_cast; ring
    rw [hnorm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hz0 : Poly.toFn (0 : Poly (Fin 3)) z = 0 := by simp [Poly.toFn, Poly.zeval]
  simp [D, cplx, hq_eval, hz0]

/-! ## 4. `ParamFamily`: `1`-parameter Siegel family and `(z, θ)`-dependent `KmapsParam` -/

/-- Constant `1`-parameter Siegel family on `ℂ² × ℂ¹`. -/
noncomputable def siegelConstFamily : ParamFamily 2 1 1 2 :=
  ParamFamily.constOfBoundarySystem 1 siegelBS

theorem siegelConstFamily_props :
    siegelConstFamily ∈ siegelParamWt.homogFamily 1 1 2 ∧
      siegelConstFamily.IsNormalized ∧
      IsPshParam (siegelConstFamily.r 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, fun k hk1 hkv => by omega, fun k hk1 hkv j => ?_⟩
    · refine ⟨Poly.zParam 0 + Poly.zbarParam 0 + Poly.zParam 1 * Poly.zbarParam 1, ?_, ?_⟩
      · have hz0 : (Poly.zParam 0 : Poly (Fin 2 ⊕ Fin 1)) ∈ siegelParamWt.hclass 1 1 := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inl (Sum.inl (0 : Fin 2))))
        have hzb0 : (Poly.zbarParam 0 : Poly (Fin 2 ⊕ Fin 1)) ∈ siegelParamWt.hclass 1 1 := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inr (Sum.inl (0 : Fin 2))))
        have hz1 : (Poly.zParam 1 : Poly (Fin 2 ⊕ Fin 1)) ∈ siegelParamWt.hclass 1 (2 : ℝ)⁻¹ := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inl (Sum.inl (1 : Fin 2))))
        have hzb1 : (Poly.zbarParam 1 : Poly (Fin 2 ⊕ Fin 1)) ∈
            siegelParamWt.hclass 1 (2 : ℝ)⁻¹ := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inr (Sum.inl (1 : Fin 2))))
        have hprod : Poly.zParam (N := 1) (1 : Fin 2) * Poly.zbarParam 1 ∈
            siegelParamWt.hclass 1 1 := by
          have := HclassParam.mul hz1 hzb1
          norm_num at this
          exact this
        simpa [siegelParamWt, weight12_recip_zero] using
          HclassParam.add (HclassParam.add hz0 hzb0) hprod
      · funext ⟨z, _⟩
        change cplx siegelR1 z = _
        rw [cplx_siegelR1]
        simp
    · have hk : k = 1 := Fin.ext (by omega)
      subst hk
      have hj01 : j = 0 ∨ j = 1 := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hj01 with rfl | rfl
      · refine ⟨(-1 : ℂ) • Poly.zbarParam 1, ?_, ?_⟩
        · have hdiff : siegelParamWt.recip 0 - siegelParamWt.recip 1 = (2 : ℝ)⁻¹ := by
            simp [siegelParamWt]; norm_num
          rw [hdiff]
          refine HclassParam.smul (-1 : ℂ) ?_
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zbarParam, Poly.zbar,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inr (Sum.inl (1 : Fin 2))))
        · funext ⟨z, _⟩
          simp [siegelConstFamily, ParamFamily.constOfBoundarySystem,
            ParamData.constOfBoundaryData, siegelBS, siegelL2, Poly.toFnParam, Poly.zeval,
            Poly.zbarParam, Poly.zbar]
      · refine ⟨Poly.zmonoParam 0 0 0 0, ?_, ?_⟩
        · rw [sub_self]
          simpa [W2.ParamWeight.hclass, HclassParam] using
            Poly.isHomog_zmonoParam siegelParamWt.recip siegelParamWt.eps
              (0 : Fin 2 → ℕ) 0 (0 : Fin 1 → ℕ) 0
        · funext ⟨z, _⟩
          simp [siegelConstFamily, ParamFamily.constOfBoundarySystem,
            ParamData.constOfBoundaryData, siegelBS, siegelL2, Poly.toFnParam_zmonoParam]
  · refine ⟨{
      hpv := le_rfl
      hvn := le_rfl
      f := fun _ => 0
      noPure := fun _ _ => W2.withoutPureTerms_zero
      dep_base := fun _ _ => W2.dependsOnZParam_zero _
      eq_rk := fun k hk1 hkv => by omega
      eq_r1 := fun z θ => ?_ }⟩
    change cplx siegelR1 z = _
    simp [cplx, siegelR1]
  · let projFst : Cn (2 + 1) → Cn 2 := fun y => (paramEquiv.symm y).1
    have hproj_hol : Differentiable ℂ projFst := by
      let L : Cn (2 + 1) →L[ℂ] Cn 2 :=
        (ContinuousLinearMap.fst ℂ (Cn 2) (Cn 1)).comp paramEquiv.symm.toContinuousLinearMap
      exact L.differentiable
    have hproj_c2 : ContDiff ℝ 2 projFst := by
      rw [← contDiffOn_univ]
      exact ((hproj_hol.differentiableOn).contDiffOn_complex isOpen_univ (by decide)).restrict_scalars ℝ
    have hfn : siegelConstFamily.r 0 ∘ paramEquiv.symm = siegelR1 ∘ projFst := rfl
    refine ⟨?_, fun y _ ξ => ?_⟩
    · rw [hfn, contDiffOn_univ]
      exact (contDiff_siegelR1.of_le (by decide)).comp hproj_c2
    · have hrc2 : ContDiffAt ℝ 2 (cplx siegelR1) (projFst y) :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn isPshOn_siegelR1.1).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))
      have hlev : LeviForm (siegelConstFamily.r 0 ∘ paramEquiv.symm) y ξ ξ =
          leviAt (cplx siegelR1) (projFst y) (fderiv ℂ projFst y ξ) (fderiv ℂ projFst y ξ) := by
        unfold LeviForm
        exact leviAt_comp_holomorphic isOpen_univ hproj_hol.differentiableOn (Set.mem_univ y)
          hrc2 ξ ξ
      rw [hlev]
      exact isPshOn_siegelR1.2 (projFst y) (Set.mem_univ _) (fderiv ℂ projFst y ξ)

/-- Genuinely `(z, θ)`-dependent map `Ψ(z_1, z_2, θ) = (z_1 + z_2² + θ² z_2, z_2)` in
`𝒦(1, 2; 4)`. -/
noncomputable def paramShearPhi (x : Cn 2 × Cn 1) : Cn 2 :=
  Cn.mk ![x.1 0 + (x.1 1) ^ 2 + (x.2 0) ^ 2 * x.1 1, x.1 1]

theorem paramShearPhi_mem_KmapsParam :
    paramShearPhi ∈ siegelParamWt.kmaps 1 ∧
      paramShearPhi (Cn.mk ![0, 1], Cn.mk ![1]) ≠ paramShearPhi (Cn.mk ![0, 1], 0) := by
  refine ⟨⟨fun k => ?_, fun θ => ?_, fun θ => ?_⟩, ?_⟩
  · fin_cases k
    · let p0 : Poly (Fin 2 ⊕ Fin 1) :=
        Poly.zParam 0 + (Poly.zParam 1) ^ 2 + (Poly.theta 0) ^ 2 * Poly.zParam 1
      refine ⟨p0, ?_, ?_, ?_⟩
      · have hz0 : (Poly.zParam 0 : Poly (Fin 2 ⊕ Fin 1)) ∈ siegelParamWt.hclass 1 1 := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inl (Sum.inl (0 : Fin 2))))
        have hz1 : (Poly.zParam 1 : Poly (Fin 2 ⊕ Fin 1)) ∈
            siegelParamWt.hclass 1 (2 : ℝ)⁻¹ := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
            siegelParamWt, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inl (Sum.inl (1 : Fin 2))))
        have hth : (Poly.theta 0 : Poly (Fin 2 ⊕ Fin 1)) ∈
            siegelParamWt.hclass 1 (4 : ℝ)⁻¹ := by
          simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.theta, Poly.z,
            siegelParamWt, paramWt, one_div] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ
              (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
              (Sum.inl (Sum.inr (0 : Fin 1))))
        have hz1_sq : (Poly.zParam (N := 1) (1 : Fin 2)) ^ 2 ∈ siegelParamWt.hclass 1 1 := by
          rw [sq]
          have := HclassParam.mul hz1 hz1
          norm_num at this
          exact this
        have hth_z1 : (Poly.theta (n := 2) (0 : Fin 1)) ^ 2 * Poly.zParam 1 ∈
            siegelParamWt.hclass 1 1 := by
          rw [sq]
          have := HclassParam.mul (HclassParam.mul hth hth) hz1
          norm_num at this
          exact this
        simpa [p0, siegelParamWt, weight12_recip_zero] using
          HclassParam.add (HclassParam.add hz0 hz1_sq) hth_z1
      · have hz1_sq_hol : ((Poly.zParam (N := 1) (1 : Fin 2)) ^ 2).IsHolomorphicInZ := by
          rw [sq]
          exact (Poly.isHolomorphicInZ_zParam 1).mul (Poly.isHolomorphicInZ_zParam 1)
        have hth_sq_hol : ((Poly.theta (n := 2) (0 : Fin 1)) ^ 2).IsHolomorphicInZ := by
          rw [sq]
          exact (Poly.isHolomorphicInZ_theta 0).mul (Poly.isHolomorphicInZ_theta 0)
        exact ((Poly.isHolomorphicInZ_zParam 0).add hz1_sq_hol).add
          (hth_sq_hol.mul (Poly.isHolomorphicInZ_zParam 1))
      · funext ⟨z, θ⟩
        simp [paramShearPhi, p0, sq]
    · refine ⟨Poly.zParam 1, ?_, Poly.isHolomorphicInZ_zParam 1, ?_⟩
      · simpa [W2.ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
          siegelParamWt, paramWt] using
          (MvPolynomial.isWeightedHomogeneous_X ℂ
            (Sum.elim (paramWt weight12.recip 4) (paramWt weight12.recip 4))
            (Sum.inl (Sum.inl (1 : Fin 2))))
      · funext ⟨z, θ⟩
        simp [paramShearPhi]
  · apply Cn.ext; intro i; fin_cases i <;> simp [paramShearPhi]
  · let q0 : Poly (Fin 2) := Poly.z 0 + (Poly.z 1) ^ 2 + ((θ 0) ^ 2) • Poly.z 1
    have hq0 : (fun z : Cn 2 => paramSlice paramShearPhi θ z 0) = Poly.toFn q0 := by
      funext z
      simp [paramShearPhi, q0, Poly.toFn, Poly.zeval, Poly.z, sq]
    have hq1 : (fun z : Cn 2 => paramSlice paramShearPhi θ z 1) = fun z => z 1 := by
      funext z
      simp [paramShearPhi]
    have hjac : holJacMatrix (paramSlice paramShearPhi θ) 0 =
        !![1, (θ 0) ^ 2; 0, (1 : ℂ)] := by
      ext k j
      have hk01 : k = 0 ∨ k = 1 := by
        rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      have hj01 : j = 0 ∨ j = 1 := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
      · rw [holJacMatrix_apply, hq0, Poly.dz_toFn]
        simp [q0, Poly.z, Poly.toFn, Poly.zeval]
      · rw [holJacMatrix_apply, hq0, Poly.dz_toFn]
        simp [q0, Poly.z, Poly.toFn, Poly.zeval]
      · rw [holJacMatrix_apply, hq1]
        simp
      · rw [holJacMatrix_apply, hq1]
        simp
    rw [hjac, Matrix.det_fin_two]
    simp
  · intro heq
    have h0 := congrArg (fun v : Cn 2 => v 0) heq
    simp [paramShearPhi] at h0

end Catlin.Sanity.W2a
