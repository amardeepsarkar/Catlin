import Mathlib
import Catlin.C84.W3c.SliceSystem
import Catlin.C84.W3c.SliceFamily
import Catlin.C84.W3c.HolNormalization
import Catlin.C84.W3c.Slices
import Catlin.C84.W3c.CnuUpper
import Catlin.C84.W3c.ZetaCoords
import Catlin.C84.W3c.BarLambdaProps
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W2b.TruncFamily
import Catlin.C84.W2a.NormalizeHolomorphicParam
import Catlin.C84.W2a.HomListTransfer
import Catlin.C84.W2a.Lem52
import Catlin.C84.W1c.Prop44
import Catlin.C84.W1b.Thm37
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W4a.LevelPredicate
import Catlin.Cited.PolyCoeff

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem prefixTuple_mono_of_le {m v : ℕ} (hvm : v ≤ m)
    {Λ₁ Λ₂ : Weight m} (hle : Λ₁ ≤ Λ₂) :
    Λ₁.prefixTuple v ≤ Λ₂.prefixTuple v := by
  rw [WeightTuple.le_iff]
  rw [Weight.le_def, WeightTuple.le_iff] at hle
  rcases hle with hlt | heq
  · rw [WeightTuple.lt_iff] at hlt
    rcases hlt with ⟨k, hk_eq, hk_lt⟩
    by_cases hkv : k.val < v
    · left
      rw [WeightTuple.lt_iff]
      refine ⟨⟨k.val, hkv⟩, fun j hj => ?_, ?_⟩
      · have hj_m : j.val < m := lt_of_lt_of_le j.isLt hvm
        rw [Weight.prefixTuple_get_of_lt Λ₁ j hj_m, Weight.prefixTuple_get_of_lt Λ₂ j hj_m]
        exact hk_eq ⟨j.val, hj_m⟩ (Fin.mk_lt_mk.mpr hj)
      · have hk_m : k.val < m := k.isLt
        rw [Weight.prefixTuple_get_of_lt Λ₁ ⟨k.val, hkv⟩ hk_m,
          Weight.prefixTuple_get_of_lt Λ₂ ⟨k.val, hkv⟩ hk_m]
        exact hk_lt
    · right
      ext j
      have hj_m : j.val < m := lt_of_lt_of_le j.isLt hvm
      rw [Weight.prefixTuple_get_of_lt Λ₁ j hj_m, Weight.prefixTuple_get_of_lt Λ₂ j hj_m]
      exact hk_eq ⟨j.val, hj_m⟩ (Fin.mk_lt_mk.mpr (by omega))
  · right
    have heqW : Λ₁ = Λ₂ := Weight.toTuple_injective heq
    rw [heqW]

private theorem commutatorMultitypeV_eq_of_commutatorMultitype_eq {m p v : ℕ} (hv : v < m)
    {B₁ B₂ : BoundarySystem m Set.univ 0 p v}
    (h : commutatorMultitype B₁ = commutatorMultitype B₂) :
    commutatorMultitypeV B₁ = commutatorMultitypeV B₂ := by
  ext i
  have hi : i.val < m := lt_trans i.isLt hv
  have hget := congrArg (fun T : WeightTuple m => T.get ⟨i.val, hi⟩) h
  simpa [commutatorMultitypeV_get, commutatorMultitype_get] using hget

private theorem hclassFn_one_of_tailFree_extend {m v : ℕ}
    {π : Weight v} {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ ∈ W4.adm π) (hlam₂ : lam₂ ∈ W4.adm π)
    {g : Cn m → ℝ}
    (hg_hom : cplx g ∈ HclassFn (W4.extendWeight m π hlam₁).recip 1)
    (hg_tf : W4.IsTailFree v g) :
    cplx g ∈ HclassFn (W4.extendWeight m π hlam₂).recip 1 := by
  let Λ₁ : Weight m := W4.extendWeight m π hlam₁
  let Λ₂ : Weight m := W4.extendWeight m π hlam₂
  obtain ⟨Q, hQ, hQfn⟩ := hg_hom
  have hQ_tf : W4.IsTailFree v (Poly.toFn Q) := by
    rw [← hQfn]
    exact W4.isTailFree_cplx_iff.mpr hg_tf
  have hQ_indep : ∀ z w : Cn m, (∀ j : Fin m, j ∉ {s : Fin m | v ≤ s.val} → z j = w j) →
      Poly.toFn Q z = Poly.toFn Q w := by
    intro z w hzw
    have hhead : W4.headProj v z = W4.headProj v w := by
      apply Cn.ext
      intro j
      by_cases hj : j.val < v
      · simp only [W4.headProj_apply_of_lt v _ j hj]
        exact hzw j (by simp [hj])
      · simp only [W4.headProj_apply_of_ge v _ j (not_lt.mp hj)]
    rw [hQ_tf z, hhead, ← hQ_tf w]
  have hcoeff_zero : ∀ α β : Fin m → ℕ, Poly.zcoeff Q α β ≠ 0 →
      ∀ s : Fin m, v ≤ s.val → α s = 0 ∧ β s = 0 := by
    intro α β hc s hs
    by_contra hne
    have hpos : 0 < α s + β s := by
      have : ¬ (α s = 0 ∧ β s = 0) := hne
      omega
    have hw0 : wirt α β (Poly.toFn Q) 0 = 0 := by
      have hw := Catlin.Cited.polyCoeff_wirt_eq_zero_of_indep_coord hQ_indep ⟨s, hs, hpos⟩
      exact congrFun hw 0
    exact hc ((Catlin.Cited.polyCoeff_zcoeff_eq_zero_iff Q α β).mpr hw0)
  refine ⟨Q, ?_, hQfn⟩
  rw [mem_Hclass_iff]
  intro α β hc
  have hwt1 : wt Λ₁.recip α β = 1 := (mem_Hclass_iff.mp hQ) α β hc
  rw [← hwt1]
  unfold wt
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < v
  · rw [show Λ₁.recip i = π.recip ⟨i.val, hi⟩ from W4.extendWeight_recip_of_lt π hlam₁ i hi,
      show Λ₂.recip i = π.recip ⟨i.val, hi⟩ from W4.extendWeight_recip_of_lt π hlam₂ i hi]
  · obtain ⟨hα, hβ⟩ := hcoeff_zero α β hc i (not_lt.mp hi)
    simp [hα, hβ]

end Helpers

/-- [c84:aux:W3-R1] Existence of a real polynomial `R_1(u, θ)` on `ℂ^{μ-1} × ℂ` that is jointly plurisubharmonic, has `R_1(·, θ) ∈ ℋ(1; Λ̄)` for all `θ ∈ ℂ`, is independent of `u_{ν+1}, …, u_{μ-1}` for all `θ ∈ ℝ`, yet is not globally independent of `u_{ν+1}, …, u_{μ-1}`. -/
theorem R1 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (hP : W4.levelPredicate p (n - 2))
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let ν := defNu p μ Λ.recip L' ρ₁ R
    let barLam := barLambda p μ ν Λ.recip L' ρ₁ R
    ∃ R₁ : Cn (μ - 1) × Cn 1 → ℝ,
      (∃ P : Poly (Fin (μ - 1) ⊕ Fin 1), cplx R₁ = Poly.toFnParam P) ∧
      IsPshParam R₁ ∧
      (∀ θ : Cn 1, cplx (paramSlice R₁ θ) ∈ HclassFn (barLambdaRecip μ ν Λ.recip barLam) 1) ∧
      (∀ θ : Cn 1, (θ 0).im = 0 → W4.IsTailFree ν (paramSlice R₁ θ)) ∧
      (¬ ∀ θ : Cn 1, W4.IsTailFree ν (paramSlice R₁ θ)) := by
  intro j₁ L' ρ₁ R μ ν barLam
  let D' : BoundaryData n := bPrimeData B.toBoundaryData Λ.recip L_n
  -- Step 0: Dimensions, weight properties, and choice of linear transformation `A` (`Ψ`).
  obtain ⟨hμ3, hμn, hν_lo, hν_hi, _, _⟩ := existsNu B Λ hT L_n hLn hm
  change p + 3 ≤ μ at hμ3
  change μ ≤ n at hμn
  change p + 1 ≤ ν at hν_lo
  change ν ≤ μ - 2 at hν_hi
  obtain ⟨hν_pos, hν_lt_n, hbarProps, _, hbar, hΛbar_fin, hΛbar_std, hΛbar_gamma, _⟩ :=
    barLambdaProps B Λ hT L_n hLn hm
  obtain ⟨_, _, _, hbar_ge_ν, hbar_lt_ν1, hbar_ge_3, _, _⟩ := hbarProps
  have hν_lt_mu : ν < μ - 1 := by omega
  have hμ_sub_n : μ - 1 < n := by omega
  have hν_le_n2 : ν ≤ n - 2 := by omega
  obtain ⟨⟨A, hA⟩, _⟩ := zetaCoords B Λ hT L_n hLn hm
  let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
  -- Step 1: The 1-parameter family `F` (`sliceFamily`) and slice invariants (`slices`).
  obtain ⟨hμ1, hμn', hΛ_sub_fin, hΛ_sub_std, hFam⟩ := sliceFamily B Λ hT hP L_n hLn hm
  let Λ_sub : Weight (μ - 1) := W4.prefixWeight (μ - 1) Λ
  let μIdx : Fin n :=
    ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hμ1) Nat.zero_lt_one) hμn'⟩
  obtain ⟨F, hF_data, hF_hom, hF_psh, _⟩ := hFam A hA
  have hSlices := slices B Λ hT hP L_n hLn hm
  obtain ⟨hν_lt_n', hν_lt_mu', hbar', hSlices_all⟩ := hSlices
  have hbar_eq : hbar' = hbar := Subsingleton.elim _ _
  let Λbar : Weight (μ - 1) := barLambdaWeight μ ν hbar
  have hΛ_sub_pref : Λ_sub.prefixTuple ν = Λ.prefixTuple ν := by
    ext i
    have hi_mu : i.val < μ - 1 := lt_trans i.isLt hν_lt_mu
    have hi_n : i.val < n := lt_trans hi_mu hμ_sub_n
    rw [Weight.prefixTuple_get_of_lt Λ_sub i hi_mu, Weight.prefixTuple_get_of_lt Λ i hi_n]
    exact W4.prefixWeight_apply_of_lt Λ ⟨i.val, hi_mu⟩ hi_n
  have hΛbar_pref : Λbar.prefixTuple ν = Λ_sub.prefixTuple ν := by
    ext i
    have hi_mu : i.val < μ - 1 := lt_trans i.isLt hν_lt_mu
    have hi_n : i.val < n := lt_trans hi_mu hμ_sub_n
    rw [Weight.prefixTuple_get_of_lt Λbar i hi_mu, Weight.prefixTuple_get_of_lt Λ_sub i hi_mu]
    change W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) hbar ⟨i.val, hi_mu⟩ =
      W4.prefixWeight (μ - 1) Λ ⟨i.val, hi_mu⟩
    rw [W4.extendWeight_apply_of_lt _ hbar ⟨i.val, hi_mu⟩ i.isLt,
      W4.prefixWeight_apply_of_lt Λ i hi_n,
      W4.prefixWeight_apply_of_lt Λ ⟨i.val, hi_mu⟩ hi_n]
  have hF_slice_data : ∀ θ : Cn 1,
      (F.slice θ).toBoundaryData = sliceSystem μ Ψ D' (θ 0) := by
    intro θ
    rw [ParamFamily.slice_toBoundaryData, hF_data, sliceData_sliceParamData]
  have hF_slice_inv : ∀ θ : Cn 1,
      commutatorMultitypeV (F.slice θ) = Λ_sub.prefixTuple ν ∧
      ((barLam : ℝ) : WithTop ℝ) ≤ (F.slice θ).toBoundaryData.cStar Set.univ p ν 0 ∧
      ((θ 0).im = 0 →
        Λ ⟨ν, hν_lt_n⟩ ≤ (F.slice θ).toBoundaryData.cStar Set.univ p ν 0 ∧
        ((barLam : ℝ) : WithTop ℝ) < Λ ⟨ν, hν_lt_n⟩) := by
    intro θ
    have hSθ := hSlices_all A hA (θ 0)
    obtain ⟨Bθ, hBθ_data, hBθ_C, hBθ_cstar⟩ := hSθ.2.2.1
    have hEqSys : F.slice θ = Bθ := BoundarySystem.ext ((hF_slice_data θ).trans hBθ_data.symm)
    refine ⟨?_, ?_, fun him => ?_⟩
    · rw [hEqSys, hBθ_C, hΛ_sub_pref]
    · rw [hF_slice_data θ]
      exact hBθ_cstar
    · rw [hF_slice_data θ]
      exact hSθ.2.2.2 him
  -- Step 2: First normalization (`holNormalization`).
  let ε : ℝ := Λ.toRealTuple μIdx
  have hε : 0 < ε := by
    have h1le : 1 ≤ ε := Λ.one_le_toRealTuple (hT.isStandard.isFinite μIdx)
    linarith
  let Ls : W2.ParamWeight (μ - 1) := W2.ParamWeight.ofWeight hΛ_sub_fin hε
  have hLs_1 : ∀ hn : 0 < μ - 1, Ls.lam ⟨0, hn⟩ = 1 := by
    intro hn
    have hcoe : ((Ls.lam ⟨0, hn⟩ : ℝ) : WithTop ℝ) = Λ_sub ⟨0, hn⟩ :=
      Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin ⟨0, hn⟩)
    rw [hΛ_sub_std.hasBaseWeights.1 hn] at hcoe
    exact WithTop.coe_inj.mp hcoe
  have hLs_p : ∀ j : Fin (μ - 1), 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2 := by
    intro j hj1 hjp
    have hcoe : ((Ls.lam j : ℝ) : WithTop ℝ) = Λ_sub j :=
      Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin j)
    rw [hΛ_sub_std.hasBaseWeights.2 j hj1 hjp] at hcoe
    exact WithTop.coe_inj.mp hcoe
  have hLs_3 : ∀ j : Fin (μ - 1), p + 1 ≤ j.val → 3 ≤ Ls.lam j := by
    intro j hj
    have hcoe : ((Ls.lam j : ℝ) : WithTop ℝ) = Λ_sub j :=
      Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin j)
    have hle := hΛ_sub_std.three_le hj
    rw [← hcoe, WithTop.coe_le_coe] at hle
    exact hle
  have hF_Ls : F ∈ Ls.homogFamily 1 p ν := by
    simpa [Ls, W2.ParamWeight.homogFamily, W2.ParamWeight.recip_ofWeight,
      W2.ParamWeight.eps_ofWeight] using hF_hom
  obtain ⟨Ups1, _, _, ⟨F1, hF1_data, hF1_hom, hF1_norm, hF1_slices⟩, hF1_psh_raw, _⟩ :=
    holNormalization Ls hLs_1 hLs_p hLs_3 F hF_Ls hF_psh
  have hF1_hom' : F1 ∈ HomogParamFamily (μ - 1) 1 p ν Λ_sub.recip ε := by
    simpa [Ls, W2.ParamWeight.homogFamily, W2.ParamWeight.recip_ofWeight,
      W2.ParamWeight.eps_ofWeight] using hF1_hom
  have hF1_psh : IsPshParam (F1.r ⟨0, F1.hn⟩) := by
    have hr_eq : F1.r ⟨0, F1.hn⟩ = fun x : Cn (μ - 1) × Cn 1 => F.r ⟨0, F.hn⟩ (Ups1 x, x.2) := by
      funext x
      have h := congrFun (congrArg ParamData.r hF1_data) ⟨0, F1.hn⟩
      exact congrFun h x
    rwa [hr_eq]
  have hF1_slice_inv : ∀ θ : Cn 1,
      commutatorMultitypeV (F1.slice θ) = Λ_sub.prefixTuple ν ∧
      ((barLam : ℝ) : WithTop ℝ) ≤ (F1.slice θ).toBoundaryData.cStar Set.univ p ν 0 ∧
      ((θ 0).im = 0 →
        ((barLam : ℝ) : WithTop ℝ) < (F1.slice θ).toBoundaryData.cStar Set.univ p ν 0) := by
    intro θ
    obtain ⟨_, _, hC_eq, hcstar_eq⟩ := hF1_slices θ
    obtain ⟨hC_F, hcstar_F, him_F⟩ := hF_slice_inv θ
    refine ⟨hC_eq.trans hC_F, ?_, fun him => ?_⟩
    · rw [hcstar_eq hν_lt_mu]
      exact hcstar_F
    · rw [hcstar_eq hν_lt_mu]
      obtain ⟨hle, hlt⟩ := him_F him
      exact lt_of_lt_of_le hlt hle
  -- Step 3: Theorem 6.4 at level `ν` (`hP.thm64`).
  have h64_ν : W4.Level64 p ν := hP.thm64 hν_lo hν_le_n2
  have hΛbar_tail : W2.IsTailReplacedWeight ν Λ_sub barLam Λbar := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi_n : i.val < n := lt_trans i.isLt hμ_sub_n
      change W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) hbar i =
        W4.prefixWeight (μ - 1) Λ i
      rw [W4.extendWeight_apply_of_lt _ hbar i hi,
        W4.prefixWeight_apply_of_lt Λ ⟨i.val, hi⟩ hi_n,
        W4.prefixWeight_apply_of_lt Λ i hi_n]
    · change W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) hbar i = (barLam : WithTop ℝ)
      exact W4.extendWeight_apply_of_ge _ hbar i hi
  have hlam_ge_sub : Λ_sub.toRealTuple ⟨ν - 1, by omega⟩ ≤ barLam := by
    have hν1_mu : ν - 1 < μ - 1 := by omega
    have hν1_n : ν - 1 < n := by omega
    have h1 : ((Λ_sub.toRealTuple ⟨ν - 1, hν1_mu⟩ : ℝ) : WithTop ℝ) = Λ_sub ⟨ν - 1, hν1_mu⟩ :=
      Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin ⟨ν - 1, hν1_mu⟩)
    have h2 : ((Λ.toRealTuple ⟨ν - 1, hν1_n⟩ : ℝ) : WithTop ℝ) = Λ ⟨ν - 1, hν1_n⟩ :=
      Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν - 1, hν1_n⟩)
    have h3 : Λ_sub ⟨ν - 1, hν1_mu⟩ = Λ ⟨ν - 1, hν1_n⟩ :=
      W4.prefixWeight_apply_of_lt Λ ⟨ν - 1, hν1_mu⟩ hν1_n
    have heq : Λ_sub.toRealTuple ⟨ν - 1, hν1_mu⟩ = Λ.toRealTuple ⟨ν - 1, hν1_n⟩ :=
      WithTop.coe_inj.mp (h1.trans (h3.trans h2.symm))
    rw [heq]
    exact hbar_ge_ν
  have h64hyp : W4.Thm64Hyp p ν Λ_sub ε F1 barLam Λbar :=
    { hv := hν_lt_mu
      isStandard := hΛ_sub_std
      eps_pos := hε
      isHomog := hF1_hom'
      lam_ge := hlam_ge_sub
      Λ_eq := fun i => by
        by_cases hi : i.val < ν
        · simp only [hi, ↓reduceIte]
          exact hΛbar_tail.eq_of_lt hi
        · simp only [hi, ↓reduceIte]
          exact hΛbar_tail.eq_of_ge (not_lt.mp hi)
      slice_commutator := fun θ => (hF1_slice_inv θ).1
      slice_cStar := fun θ => (hF1_slice_inv θ).2.1
      isNormalized := hF1_norm
      isPsh := hF1_psh }
  have hF1_aclass : ∀ θ : Cn 1, F1.slice θ ∈ AclassSystem Set.univ p ν Λbar :=
    h64_ν Λ_sub ε F1 barLam Λbar h64hyp
  -- Step 4: Truncation (`W2.truncFamily`).
  have hmax_bar : max (Λ_sub.toRealTuple ⟨ν - 1, by omega⟩) 3 ≤ barLam :=
    max_le hlam_ge_sub hbar_ge_3
  obtain ⟨Ftilde, hFtilde_trunc, _, ⟨hFtilde_hom, hFtilde_slices⟩, hFtilde_vanish,
      hFtilde_psh_imp, _, _⟩ :=
    W2.truncFamily hν_lt_mu hΛ_sub_std hε F1 hF1_hom' Λbar hΛbar_tail hmax_bar hF1_aclass
      (fun θ => (hF1_slice_inv θ).1)
  have hFtilde_psh : IsPshParam (Ftilde.r ⟨0, Ftilde.hn⟩) := hFtilde_psh_imp hF1_psh
  have hFtilde_Ls : Ftilde ∈ Ls.homogFamily 1 p ν := by
    simpa [Ls, W2.ParamWeight.homogFamily, W2.ParamWeight.recip_ofWeight,
      W2.ParamWeight.eps_ofWeight] using hFtilde_hom
  -- Step 5: Second normalization (`W2.normalizeHolomorphicParam`).
  let Λnat : W2.CnWeight (μ - 1) := W2.CnWeight.ofWeight hΛbar_fin
  have hnat1 : ∀ j : Fin (μ - 1), j.val < ν → Λnat j = Ls.lam j := by
    intro j hj
    have h1 : ((Λnat j : ℝ) : WithTop ℝ) = Λbar j := by
      change ((Λbar.toRealTuple j : ℝ) : WithTop ℝ) = Λbar j
      exact Λbar.coe_toRealTuple_of_ne_top (hΛbar_fin j)
    have h2 : ((Ls.lam j : ℝ) : WithTop ℝ) = Λ_sub j :=
      Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin j)
    exact WithTop.coe_inj.mp (h1.trans ((hΛbar_tail.eq_of_lt hj).trans h2.symm))
  have hnat2 : ∀ θ : Cn 1,
      cplx ((Ftilde.slice θ).r ⟨0, Ftilde.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
      ∀ k : Fin (μ - 1), p + 1 ≤ k.val → k.val < ν →
        cplx ((Ftilde.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k) := by
    intro θ
    have hhomθ := (isHomogRelativeTo_univ_iff Λbar (Ftilde.slice θ)).mp (hFtilde_slices θ).1.2
    have hrec_nat : Λnat.recip = Λbar.recip := W2.CnWeight.recip_ofWeight hΛbar_fin
    have hrec_0 : Λbar.recip ⟨0, Ftilde.hn⟩ = 1 := by
      rw [Weight.recip_apply, hΛbar_std.hasBaseWeights.1 Ftilde.hn, wtRecip_one]
    refine ⟨?_, fun k hk1 hkv => ?_⟩
    · rw [hrec_nat, ← hrec_0]
      exact hhomθ.1
    · have hk_eq : Λbar.recip k = Ls.recip k := by
        rw [W2.ParamWeight.recip_ofWeight, Weight.recip_apply, Weight.recip_apply,
          hΛbar_tail.eq_of_lt hkv]
      rw [hrec_nat, ← hk_eq]
      exact hhomθ.2.1 k hk1 hkv
  have hnat3 :
      ν = μ - 1 ∨
      (∃ hv : ν < μ - 1,
        Ls.lam ⟨ν - 1, by omega⟩ < Ls.lam ⟨ν, hv⟩ ∧
        ∀ j k : Fin (μ - 1), ν ≤ j.val → ν ≤ k.val → Ls.lam j = Ls.lam k → Λnat j = Λnat k) ∨
      (Ftilde.slice 0).IsNormalized := by
    right; left
    refine ⟨hν_lt_mu, ?_, fun j k hj hk _ => ?_⟩
    · have h1 : Ls.lam ⟨ν - 1, by omega⟩ ≤ barLam := hlam_ge_sub
      have hν_n : ν < n := hν_lt_n
      have h2 : ((Ls.lam ⟨ν, hν_lt_mu⟩ : ℝ) : WithTop ℝ) = Λ_sub ⟨ν, hν_lt_mu⟩ :=
        Λ_sub.coe_toRealTuple_of_ne_top (hΛ_sub_fin ⟨ν, hν_lt_mu⟩)
      have h3 : ((Λ.toRealTuple ⟨ν, hν_n⟩ : ℝ) : WithTop ℝ) = Λ ⟨ν, hν_n⟩ :=
        Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν, hν_n⟩)
      have h4 : Λ_sub ⟨ν, hν_lt_mu⟩ = Λ ⟨ν, hν_n⟩ :=
        W4.prefixWeight_apply_of_lt Λ ⟨ν, hν_lt_mu⟩ hν_n
      have heq : Ls.lam ⟨ν, hν_lt_mu⟩ = Λ.toRealTuple ⟨ν, hν_n⟩ :=
        WithTop.coe_inj.mp (h2.trans (h4.trans h3.symm))
      rw [heq]
      exact lt_of_le_of_lt h1 hbar_lt_ν1
    · have hj1 : ((Λnat j : ℝ) : WithTop ℝ) = Λbar j :=
        Λbar.coe_toRealTuple_of_ne_top (hΛbar_fin j)
      have hk1 : ((Λnat k : ℝ) : WithTop ℝ) = Λbar k :=
        Λbar.coe_toRealTuple_of_ne_top (hΛbar_fin k)
      rw [hΛbar_tail.eq_of_ge hj] at hj1
      rw [hΛbar_tail.eq_of_ge hk] at hk1
      exact WithTop.coe_inj.mp (hj1.trans hk1.symm)
  obtain ⟨Ups2, _, ⟨hUps2_nat, _⟩, ⟨_, _, hUps2_real_norm⟩, ⟨_, _, _, hUps2_psh, hUps2_F''⟩, _⟩ :=
    W2.normalizeHolomorphicParam (le_refl 1) Ls hLs_1 hLs_p hLs_3 Ftilde hFtilde_Ls
      (hFtilde_psh.slice 0) Λnat hnat1 hnat2 hnat3
  let R₁ : Cn (μ - 1) × Cn 1 → ℝ := fun x => Ftilde.r ⟨0, Ftilde.hn⟩ (Ups2 x, x.2)
  refine ⟨R₁, ?_, ?_, ?_, ?_, ?_⟩
  · -- Polynomial representation of `R₁`.
    obtain ⟨F'', hF''_hom, hF''_data⟩ := hUps2_F''
    have hR1_eq : R₁ = F''.r ⟨0, F''.hn⟩ := by
      funext x
      have h := congrFun (congrArg ParamData.r hF''_data) ⟨0, F''.hn⟩
      exact (congrFun h x).symm
    obtain ⟨P, _, hPfn⟩ := hF''_hom.1
    exact ⟨P, by rw [hR1_eq]; exact hPfn⟩
  · -- (i) Joint plurisubharmonicity of `R₁`.
    exact hUps2_psh hFtilde_psh
  · -- (ii) `R₁(·, θ) ∈ ℋ(1; Λ̄)` for all `θ ∈ ℂ`.
    intro θ
    have hUpsθ : paramSlice Ups2 θ ∈ Λbar.kmaps := by
      have h := hUps2_nat θ
      change paramSlice Ups2 θ ∈ Kmaps Λnat.recip at h
      rwa [W2.CnWeight.recip_ofWeight hΛbar_fin] at h
    obtain ⟨Bθ, hBθ_data, hBθ_hom, _⟩ :=
      (lem52 hΛbar_fin hΛbar_std.hasBaseWeights).1 (Ftilde.slice θ) (hFtilde_slices θ).1
        (paramSlice Ups2 θ) hUpsθ
    have hrec_eq : Λbar.recip = barLambdaRecip μ ν Λ.recip barLam :=
      barLambdaWeight_recip_eq μ (le_of_lt hν_lt_n) hbar
    have hrec_0 : Λbar.recip ⟨0, Bθ.hn⟩ = 1 := by
      rw [Weight.recip_apply, hΛbar_std.hasBaseWeights.1 Bθ.hn, wtRecip_one]
    have hr1_eq : paramSlice R₁ θ = Bθ.r ⟨0, Bθ.hn⟩ := by
      funext u
      have h := congrFun (congrArg BoundaryData.r hBθ_data) ⟨0, Bθ.hn⟩
      exact (congrFun h u).symm
    rw [hr1_eq, ← hrec_eq, ← hrec_0]
    exact ((isHomogRelativeTo_univ_iff Λbar Bθ).mp hBθ_hom.2).1
  · -- (iii) For `θ ∈ ℝ`, `R₁(·, θ)` is independent of `u_{ν+1}, …, u_{μ-1}`.
    intro θ hθ_im
    have hθ_all : ∀ l : Fin 1, (θ l).im = 0 := fun l => by
      rw [Subsingleton.elim l 0]
      exact hθ_im
    have hUpsθ : paramSlice Ups2 θ ∈ Λbar.kmaps := by
      have h := hUps2_nat θ
      change paramSlice Ups2 θ ∈ Kmaps Λnat.recip at h
      rwa [W2.CnWeight.recip_ofWeight hΛbar_fin] at h
    obtain ⟨Bθ, hBθ_data, _, hBθ_C_full, _, _⟩ :=
      (lem52 hΛbar_fin hΛbar_std.hasBaseWeights).1 (Ftilde.slice θ) (hFtilde_slices θ).1
        (paramSlice Ups2 θ) hUpsθ
    obtain ⟨Bnorm, hBnorm_mem, hBnorm_data⟩ :=
      hUps2_real_norm Λbar hΛbar_fin hΛbar_std rfl
        (fun θ' => (hFtilde_slices θ').1) (fun θ' _ => hFtilde_psh.slice θ') θ hθ_all
    have hB_eq : Bθ = Bnorm := BoundarySystem.ext (hBθ_data.trans hBnorm_data.symm)
    have hC_Bθ : commutatorMultitypeV Bθ = Λbar.prefixTuple ν := by
      have h1 := commutatorMultitypeV_eq_of_commutatorMultitype_eq hν_lt_mu hBθ_C_full
      rw [h1, (hFtilde_slices θ).2, hΛbar_pref]
    have hlt_cstar : ((barLam : ℝ) : WithTop ℝ) < commutatorNextEntry (F1.slice θ) := by
      change ((barLam : ℝ) : WithTop ℝ) <
        if ν < μ - 1 then (F1.slice θ).toBoundaryData.cStar Set.univ p ν 0 else ⊤
      simp only [hν_lt_mu, ↓reduceIte]
      exact (hF1_slice_inv θ).2.2 hθ_im
    have hvan_tilde : W2.HomogListsVanishAtZero hν_lt_mu Λbar (Ftilde.slice θ) :=
      hFtilde_vanish θ hlt_cstar
    have hvan_tilde_c :=
      (W2.homogListsVanishAtZero_iff_c hν_lt_mu hΛbar_fin
        ((hFtilde_slices θ).2.trans hΛbar_pref.symm)).mp hvan_tilde
    have hvan_pull :=
      W2.homListTransfer hν_lt_mu hΛbar_fin hΛbar_gamma (hFtilde_slices θ).1 hUpsθ hvan_tilde_c
    have hvan_Bθ : W4.AllHomogAdmissibleListsVanish p ν Λbar Bθ.toBoundaryData := by
      intro hv w X hord hadm hX hTsat
      have hadm_c : w.IsAdmissible p ⟨ν, hν_lt_mu⟩ Bθ.c :=
        (W4.isAdmissible_c_iff_toRealTuple hν_lt_mu hΛbar_fin hC_Bθ w).mpr hadm
      rw [← hBθ_data] at hvan_pull
      exact hvan_pull w X hord hadm_c hX hTsat
    have h61_ν : W4.Level61 p ν := hP.thm61 hν_lo hν_le_n2
    have h61hyp : W4.Thm61Hyp p ν Λbar Bθ :=
      { hv := hν_lt_mu
        inGammaNV := hΛbar_gamma
        isStandard := hBnorm_mem.1
        isHomog := hB_eq ▸ hBnorm_mem.2.1
        isNormalized := hB_eq ▸ hBnorm_mem.2.2.2
        isPsh := hB_eq ▸ hBnorm_mem.2.2.1
        commutator_eq := hC_Bθ
        lists_vanish := hvan_Bθ }
    have htf_r1 : W4.IsTailFree ν (Bθ.r ⟨0, Bθ.hn⟩) :=
      (h61_ν Λbar Bθ h61hyp).r1 Bθ.hn
    have hr1_eq : paramSlice R₁ θ = Bθ.r ⟨0, Bθ.hn⟩ := by
      funext u
      have h := congrFun (congrArg BoundaryData.r hBθ_data) ⟨0, Bθ.hn⟩
      exact (congrFun h u).symm
    rwa [hr1_eq]
  · -- (iv) `R₁` is not globally independent of `u_{ν+1}, …, u_{μ-1}`.
    intro htf_all
    obtain ⟨θ₀c, hθ₀_cstar⟩ := cnuUpper B Λ hT hP L_n hLn hm A hA
    let θ₀ : Cn 1 := Cn.mk fun _ => θ₀c
    have hθ₀_0 : θ₀ 0 = θ₀c := rfl
    have hF1_cstar : (F1.slice θ₀).toBoundaryData.cStar Set.univ p ν 0 =
        ((barLam : ℝ) : WithTop ℝ) := by
      obtain ⟨_, _, _, hcstar_eq⟩ := hF1_slices θ₀
      rw [hcstar_eq hν_lt_mu, hF_slice_data θ₀, hθ₀_0]
      exact hθ₀_cstar
    have hΛbar_1 : Λbar ⟨0, F1.hn⟩ = 1 := hΛbar_std.hasBaseWeights.1 F1.hn
    have hΛbar_2 : ∀ j : Fin (μ - 1), 1 ≤ j.val → j.val ≤ p → Λbar j = 2 :=
      hΛbar_std.hasBaseWeights.2
    have hΛbar_3 : ∀ i : Fin (μ - 1), p + 1 ≤ i.val → (3 : WithTop ℝ) ≤ Λbar i :=
      fun _ hi => hΛbar_std.three_le hi
    obtain ⟨Btrunc, hBtrunc_data, _, _, hBtrunc_cstar, _, _⟩ :=
      prop44 (F1.slice θ₀) Λbar hΛbar_fin (fun _ => hΛbar_gamma) hΛbar_1 hΛbar_2 hΛbar_3
        (hF1_aclass θ₀) ((hF1_slice_inv θ₀).1.trans hΛbar_pref.symm)
    have hFtilde_cstar : (Ftilde.slice θ₀).toBoundaryData.cStar Set.univ p ν 0 =
        ((barLam : ℝ) : WithTop ℝ) := by
      have hdata_eq : Btrunc.toBoundaryData = (Ftilde.slice θ₀).toBoundaryData :=
        hBtrunc_data.trans (hFtilde_trunc θ₀).symm
      have hΛ_nu : Λbar ⟨ν, hν_lt_mu⟩ = ((barLam : ℝ) : WithTop ℝ) :=
        hΛbar_tail.eq_of_ge le_rfl
      rw [← hdata_eq, ← hΛ_nu]
      exact hBtrunc_cstar hν_lt_mu (hF1_cstar.trans hΛ_nu.symm)
    have hUpsθ₀ : paramSlice Ups2 θ₀ ∈ Λbar.kmaps := by
      have h := hUps2_nat θ₀
      change paramSlice Ups2 θ₀ ∈ Kmaps Λnat.recip at h
      rwa [W2.CnWeight.recip_ofWeight hΛbar_fin] at h
    obtain ⟨B₂, hB2_data, hB2_hom, hB2_C_full, hB2_cstar, _⟩ :=
      (lem52 hΛbar_fin hΛbar_std.hasBaseWeights).1 (Ftilde.slice θ₀) (hFtilde_slices θ₀).1
        (paramSlice Ups2 θ₀) hUpsθ₀
    have hB2_cstar_val : B₂.toBoundaryData.cStar Set.univ p ν 0 = ((barLam : ℝ) : WithTop ℝ) := by
      rw [hB2_cstar hν_lt_mu, hFtilde_cstar]
    have hr1_eq : B₂.r1 = paramSlice R₁ θ₀ := by
      funext u
      have h := congrFun (congrArg BoundaryData.r hB2_data) ⟨0, B₂.hn⟩
      exact congrFun h u
    have hB2_tf : W4.IsTailFree ν B₂.r1 := by
      rw [hr1_eq]
      exact htf_all θ₀
    have hB2_hom_r1 : cplx B₂.r1 ∈ HclassFn Λbar.recip 1 := by
      have hrec_0 : Λbar.recip ⟨0, B₂.hn⟩ = 1 := by
        rw [Weight.recip_apply, hΛbar_std.hasBaseWeights.1 B₂.hn, wtRecip_one]
      rw [← hrec_0]
      exact ((isHomogRelativeTo_univ_iff Λbar B₂).mp hB2_hom.2).1
    -- Construct `Λ^t` with `t = ⌊barLam⌋ + 1`.
    let t : ℕ := Nat.floor barLam + 1
    have ht1 : 1 ≤ t := by omega
    have hbar_lt_t : barLam < (t : ℝ) := by simpa [t] using Nat.lt_floor_add_one barLam
    have hpref_fin : (W4.prefixWeight ν Λ).IsFinite :=
      W4.prefixWeight_isFinite_of_ne_top hν_pos hν_lt_n.le
        (hT.isStandard.isFinite ⟨ν - 1, by omega⟩)
    have ht_adm : (t : ℝ) ∈ W4.adm (W4.prefixWeight ν Λ) := by
      refine W4.natCast_mem_adm hpref_fin ht1 fun i => ?_
      have hi_n : i.val < n := lt_of_lt_of_le i.isLt hν_lt_n.le
      have hle_last : (W4.prefixWeight ν Λ).toRealTuple i ≤ Λ.toRealTuple ⟨ν - 1, by omega⟩ := by
        have hm : W4.prefixWeight ν Λ i ≤ Λ ⟨ν - 1, by omega⟩ := by
          rw [W4.prefixWeight_apply_of_lt Λ i hi_n]
          exact Λ.mono (Fin.mk_le_mk.mpr (by omega))
        have hc1 := (W4.prefixWeight ν Λ).coe_toRealTuple_of_ne_top (hpref_fin i)
        have hc2 := Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν - 1, by omega⟩)
        rw [← hc1, ← hc2, WithTop.coe_le_coe] at hm
        exact hm
      exact le_trans (le_trans hle_last hbar_ge_ν) (le_of_lt hbar_lt_t)
    let Λt : Weight (μ - 1) := W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) ht_adm
    have hB2_aclass_t : cplx B₂.r1 ∈ Aclass Λt.recip 1 := by
      have hhom_t : cplx B₂.r1 ∈ HclassFn Λt.recip 1 :=
        hclassFn_one_of_tailFree_extend hbar ht_adm hB2_hom_r1 hB2_tf
      exact (Aclass.basic Λt).2.2.2.2.1.2.1 1 hhom_t
    have hΛt_dist : Λt ∈ Distinguished B₂.r1 0 :=
      ⟨Set.univ, Set.univ, id, id, IsBiholomorphismOn.refl isOpen_univ,
        Set.mem_univ 0, rfl, hB2_aclass_t⟩
    have hB2_smooth : SmoothNear B₂.r1 0 :=
      ⟨Set.univ, B₂.r1_def.isOpen, B₂.hz₀, B₂.r1_def.smooth⟩
    have hD_ne : (Distinguished B₂.r1 0).Nonempty :=
      ⟨⊥, bot_mem_Distinguished hB2_smooth B₂.r1_zero⟩
    obtain ⟨M₀, hM₀_lub, _⟩ := multitypeExists hD_ne
    have hΛt_le_M : Λt ≤ multitype B₂.r1 0 := le_multitype ⟨M₀, hM₀_lub⟩ hΛt_dist
    have hpref_le_M : Λt.prefixTuple (ν + 1) ≤ multitypePrefix (ν + 1) B₂.r1 0 :=
      prefixTuple_mono_of_le (Nat.succ_le_of_lt hν_lt_mu) hΛt_le_M
    have hM_le_C : multitypePrefix (ν + 1) B₂.r1 0 ≤ commutatorMultitypeSucc B₂ :=
      thm37 B₂ hν_lt_mu
    have hC_lt_Λt : commutatorMultitypeSucc B₂ < Λt.prefixTuple (ν + 1) := by
      rw [WeightTuple.lt_iff]
      refine ⟨⟨ν, Nat.lt_succ_self ν⟩, fun j hj => ?_, ?_⟩
      · have hj_lt : j.val < ν := hj
        have hj_mu : j.val < μ - 1 := lt_trans hj_lt hν_lt_mu
        have hj_n : j.val < n := lt_trans hj_mu hμ_sub_n
        rw [commutatorMultitypeSucc_get_of_lt B₂ j hj_lt,
          Weight.prefixTuple_get_of_lt Λt j hj_mu]
        have hget : (commutatorMultitype B₂).get ⟨j.val, hj_mu⟩ =
            (commutatorMultitype (Ftilde.slice θ₀)).get ⟨j.val, hj_mu⟩ :=
          congrArg (fun T : WeightTuple (μ - 1) => T.get ⟨j.val, hj_mu⟩) hB2_C_full
        change commutatorEntry B₂ j.val = commutatorEntry (Ftilde.slice θ₀) j.val at hget
        rw [hget]
        have hgetV : (commutatorMultitypeV (Ftilde.slice θ₀)).get ⟨j.val, hj_lt⟩ =
            (Λ_sub.prefixTuple ν).get ⟨j.val, hj_lt⟩ :=
          congrArg (fun T : WeightTuple ν => T.get ⟨j.val, hj_lt⟩) (hFtilde_slices θ₀).2
        simp only [commutatorMultitypeV_get,
          Weight.prefixTuple_get_of_lt Λ_sub ⟨j.val, hj_lt⟩ hj_mu] at hgetV
        rw [hgetV, W4.prefixWeight_apply_of_lt Λ ⟨j.val, hj_mu⟩ hj_n]
        change _ = W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) ht_adm ⟨j.val, hj_mu⟩
        rw [W4.extendWeight_apply_of_lt _ ht_adm ⟨j.val, hj_mu⟩ hj_lt,
          W4.prefixWeight_apply_of_lt Λ ⟨j.val, hj_lt⟩ hj_n]
      · rw [commutatorMultitypeSucc_last, Weight.prefixTuple_get_of_lt Λt ⟨ν, Nat.lt_succ_self ν⟩ hν_lt_mu]
        change (if ν < μ - 1 then B₂.toBoundaryData.cStar Set.univ p ν 0 else ⊤) <
          W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) ht_adm ⟨ν, hν_lt_mu⟩
        simp only [hν_lt_mu, ↓reduceIte]
        rw [hB2_cstar_val,
          W4.extendWeight_apply_of_ge _ ht_adm ⟨ν, hν_lt_mu⟩ le_rfl]
        exact WithTop.coe_lt_coe.mpr hbar_lt_t
    exact not_lt_of_ge (le_trans hpref_le_M hM_le_C) hC_lt_Λt

end Catlin.C84.W3
