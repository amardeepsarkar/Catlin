import Mathlib
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1b.Prop36
import Catlin.C84.W2b.BaseLinear
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.Thm64

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:cor:6.4-equal-weights] Under the hypotheses of Theorem 6.4 in the equal-weight case
`λ = λ_v` (`Λ_v = (λ_1, …, λ_{v-1}, λ_v, …, λ_v) ∈ Γ_{n,v+1}`), `ℬ_v(θ) ∈ 𝒜_{p,n-v}(Λ_v)` holds for
every `θ ∈ ℂᴺ` (using only Theorem 6.4 at level `v - 1` when `v ≥ p + 2`, and `baseLinear` when
`v = p + 1`). -/
theorem cor64EqualWeights {n N p v : ℕ} (hv : v < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p v)
    (hF : F ∈ HomogParamFamily n N p v Λ₀.recip ε)
    (Λv : Weight n)
    (htail : W2.IsTailReplacedWeight v Λ₀ (Λ₀.toRealTuple ⟨v - 1, by have := F.hpv; omega⟩) Λv)
    (ha : ∀ θ : Cn N,
      commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple v ∧
      ((Λ₀.toRealTuple ⟨v - 1, by have := F.hpv; omega⟩ : ℝ) : WithTop ℝ) ≤
        commutatorNextEntry (F.slice θ))
    (hb : F.IsNormalized)
    (hc : IsPshParam (F.r ⟨0, F.hn⟩)) :
    (∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λv) ∧
    ((p + 2 ≤ v → W2.Thm64AtRankLevel p (v - 1)) →
      ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λv) := by
  -- Step 1 (`v ≥ p + 2`): Theorem 6.4 at level `v - 1` applied to the truncated family `Fprev`
  -- with `λ = λ_v` yields `r_1(·, θ) ∈ 𝒜(1; Λ_v)`, and Proposition 3.6 yields
  -- `r_k(·, θ) ∈ 𝒜(1/λ_k; Λ_v)` for `p + 1 ≤ k < v`.
  have step1 : p + 2 ≤ v → W2.Thm64AtRankLevel p (v - 1) →
      ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λv := by
    intro hge h64prev
    let idxPrev : Fin n := ⟨v - 1, by have := F.hpv; omega⟩
    let lam : ℝ := Λ₀.toRealTuple idxPrev
    have htail_prev : W2.IsTailReplacedWeight (v - 1) Λ₀ lam Λv := by
      refine ⟨fun i hi => htail.eq_of_lt (by omega), fun i hi => ?_⟩
      by_cases hiv : i.val < v
      · have hieq : i = idxPrev := Fin.ext (by dsimp [idxPrev]; omega)
        rw [htail.eq_of_lt hiv, hieq]
        exact (Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite idxPrev)).symm
      · exact htail.eq_of_ge (not_lt.mp hiv)
    let Fprev : ParamFamily n N p (v - 1) := {
      toParamData := F.toParamData
      hn := F.hn
      hpv := by omega
      hvn := by omega
      r1_smooth := F.r1_smooth
      rk_smooth := fun k hk1 hklt => F.rk_smooth k hk1 (by omega)
      Lj_smooth := fun j hj1 hjlt => F.Lj_smooth j hj1 (by omega)
      slice_isSystem := fun θ => (BoundarySystem.trunc (F.slice θ) (by omega) (by omega)).1
    }
    have hFprev_hom : Fprev ∈ HomogParamFamily n N p (v - 1) Λ₀.recip ε :=
      ⟨hF.1,
        fun k hk1 hklt => hF.2.1 k hk1 (by omega),
        fun k hk1 hklt j => hF.2.2 k hk1 (by omega) j⟩
    have hlam_ge_prev :
        Λ₀.toRealTuple ⟨(v - 1) - 1, by omega⟩ ≤ lam := by
      dsimp [lam]
      have hle : Λ₀ ⟨(v - 1) - 1, by omega⟩ ≤ Λ₀ idxPrev :=
        Λ₀.mono (Fin.mk_le_mk.mpr (by omega))
      rw [← Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite _),
        ← Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite idxPrev)] at hle
      exact WithTop.coe_le_coe.mp hle
    have hslice_prev : ∀ θ : Cn N,
        commutatorMultitypeV (Fprev.slice θ) = Λ₀.prefixTuple (v - 1) ∧
        ((lam : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (Fprev.slice θ) := by
      intro θ
      have hcm_eq : commutatorMultitypeV (Fprev.slice θ) = Λ₀.prefixTuple (v - 1) := by
        ext i
        rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt _ i (by omega)]
        have hget := congrArg (fun T : WeightTuple v => T.get ⟨i.val, by omega⟩) (ha θ).1
        rw [commutatorMultitypeV_get,
          Weight.prefixTuple_get_of_lt _ ⟨i.val, by omega⟩ (by omega)] at hget
        rw [← hget]
        by_cases hi0 : i.val = 0
        · simp [commutatorEntry, hi0]
        · by_cases hip : i.val ≤ p
          · simp [commutatorEntry, hi0, hip]
          · have hip1 : p + 1 ≤ i.val := by omega
            have hi_lt : i.val < v - 1 := i.isLt
            let j : Fin n := ⟨i.val, by omega⟩
            rw [commutatorEntry_of_between (Fprev.slice θ) j hip1 hi_lt,
              commutatorEntry_of_between (F.slice θ) j hip1 (by dsimp [j]; omega)]
            rfl
      have hnext_eq : ((lam : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (Fprev.slice θ) := by
        have hlt_n : v - 1 < n := by omega
        have hnext : commutatorNextEntry (Fprev.slice θ) =
            (F.slice θ).toBoundaryData.cStar Set.univ p (v - 1) 0 := by
          simp [commutatorNextEntry, hlt_n]
          rfl
        have hbs2c : ((F.slice θ).c idxPrev : WithTop ℝ) =
            (F.slice θ).toBoundaryData.cStar Set.univ p (v - 1) 0 :=
          (F.slice θ).bs2_c idxPrev (by dsimp [idxPrev]; omega) (by dsimp [idxPrev]; omega)
        have hget := congrArg (fun T : WeightTuple v => T.get ⟨v - 1, by omega⟩) (ha θ).1
        rw [commutatorMultitypeV_get,
          commutatorEntry_of_between (F.slice θ) idxPrev
            (by dsimp [idxPrev]; omega) (by dsimp [idxPrev]; omega),
          Weight.prefixTuple_get_of_lt _ ⟨v - 1, by omega⟩ (by omega)] at hget
        rw [hnext, ← hbs2c, hget]
        dsimp [lam]
        rw [Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite idxPrev)]
      exact ⟨hcm_eq, hnext_eq⟩
    have hnorm_prev : Fprev.IsNormalized := by
      obtain ⟨W⟩ := hb
      exact ⟨{
        hpv := by omega
        hvn := by omega
        f := W.f
        noPure := fun i hi => W.noPure i (by omega)
        dep_base := W.dep_base
        eq_rk := fun k hk1 hklt => W.eq_rk k hk1 (by omega)
        eq_r1 := W.eq_r1
      }⟩
    have hHyp_prev : W2.Thm64Hyp Λ₀ ε lam Λv Fprev := {
      hvn_lt := by omega
      std := hstd
      eps_pos := hε
      homog := hFprev_hom
      lam_ge := hlam_ge_prev
      tail_eq := htail_prev
      slice_ctype := hslice_prev
      norm := hnorm_prev
      psh := hc
    }
    have hconcl_prev := h64prev Λ₀ ε lam Λv Fprev hHyp_prev
    have h3_lam : 3 ≤ lam := by
      have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ₀ idxPrev :=
        hstd.three_le (by dsimp [idxPrev]; omega)
      rw [← Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite idxPrev)] at h3
      exact WithTop.coe_le_coe.mp h3
    have hstd_Λv : IsStandardWeight p Λv := htail.isStandardWeight F.hpv hstd h3_lam
    have hW_Λv : HypW p Λv :=
      HypW.of_hasBaseWeights (F.hpv.trans (le_of_lt hv)) hstd_Λv.hasBaseWeights
        (fun _ => hstd_Λv.three_le)
    intro θ
    have hrec0_Λv : Λv.recip ⟨0, (F.slice θ).hn⟩ = 1 := by
      rw [Weight.recip_apply, hstd_Λv.hasBaseWeights.1 (F.slice θ).hn, wtRecip_one]
    have hr1_mem : cplx ((F.slice θ).r ⟨0, (F.slice θ).hn⟩) ∈ Aclass Λv.recip 1 := by
      have hr1_prev := (hconcl_prev θ).2.1
      have hrec0_prev : Λv.recip ⟨0, (Fprev.slice θ).hn⟩ = 1 := by
        rw [Weight.recip_apply, (hconcl_prev θ).1.1 _, wtRecip_one]
      rw [hrec0_prev] at hr1_prev
      exact hr1_prev
    have hC_Λv : commutatorMultitypeV (F.slice θ) = Λv.prefixTuple v := by
      rw [(ha θ).1, htail.prefixTuple_eq]
    refine ⟨hstd_Λv.hasBaseWeights, ?_, ?_⟩
    · rw [hrec0_Λv]
      exact hr1_mem
    · intro k hk1 hkv
      exact (prop36 Λv (F.slice θ) hW_Λv hr1_mem hC_Λv).1 k hk1 hkv
  -- Step 2 (`v = p + 1`): `baseLinear` gives `r_1(·, θ) ∈ 𝒜(1; Λ_{(2)}) ⊆ 𝒜(1; Λ_v)`,
  -- and there are no `r_k` with `p + 2 ≤ k ≤ v`.
  have step2 : ¬ p + 2 ≤ v →
      ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λv := by
    intro hnotge
    have hv_eq : v = p + 1 := by have := F.hpv; omega
    obtain ⟨_, _, hr1_onetwo⟩ := W2.baseLinear hstd hε F hF hb hc
    have hbase : HasBaseWeights p Λv := htail.hasBaseWeights F.hpv hstd.hasBaseWeights
    have hle_onetwo : ∀ i : Fin n, Λv i ≤ W2.oneTwoWeight n i := by
      intro i
      by_cases hiv : i.val < v
      · rw [htail.eq_of_lt hiv]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, F.hn⟩ := Fin.ext hi0
          rw [hi_eq, hstd.hasBaseWeights.1 F.hn]
          simp [W2.oneTwoWeight]
        · have hi1 : 1 ≤ i.val := by omega
          have hip : i.val ≤ p := by omega
          rw [hstd.hasBaseWeights.2 i hi1 hip]
          simp [W2.oneTwoWeight, hi0]
      · rw [htail.eq_of_ge (not_lt.mp hiv),
          Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite ⟨v - 1, by omega⟩)]
        by_cases hp0 : p = 0
        · have hidx0 : (⟨v - 1, by omega⟩ : Fin n) = ⟨0, F.hn⟩ := Fin.ext (show v - 1 = 0 by omega)
          rw [hidx0, hstd.hasBaseWeights.1 F.hn]
          exact (W2.oneTwoWeight n).one_le i
        · have hv1 : 1 ≤ v - 1 := by omega
          have hvp : v - 1 ≤ p := by omega
          rw [hstd.hasBaseWeights.2 ⟨v - 1, by omega⟩ hv1 hvp]
          have hi0 : i.val ≠ 0 := by omega
          simp [W2.oneTwoWeight, hi0]
    have hrec_le : ∀ i : Fin n, (W2.oneTwoWeight n).recip i ≤ Λv.recip i := fun i =>
      (wtRecip_le_wtRecip_iff (Λv.one_le i) ((W2.oneTwoWeight n).one_le i)).mpr (hle_onetwo i)
    have hwt_le : ∀ α β : Fin n → ℕ, wt (W2.oneTwoWeight n).recip α β ≤ wt Λv.recip α β := by
      intro α β
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (hrec_le i) (by positivity)
    intro θ
    have hrec0_Λv : Λv.recip ⟨0, (F.slice θ).hn⟩ = 1 := by
      rw [Weight.recip_apply, hbase.1 (F.slice θ).hn, wtRecip_one]
    refine ⟨hbase, ?_, ?_⟩
    · rw [hrec0_Λv]
      obtain ⟨hsm, hvan⟩ := hr1_onetwo θ
      exact ⟨hsm, fun α β hlt => hvan α β (lt_of_le_of_lt (hwt_le α β) hlt)⟩
    · intro k hk1 hkv
      exact False.elim (by omega)
  have hcond : (p + 2 ≤ v → W2.Thm64AtRankLevel p (v - 1)) →
      ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λv := by
    intro hIH
    by_cases hge : p + 2 ≤ v
    · exact step1 hge (hIH hge)
    · exact step2 hge
  refine ⟨?_, hcond⟩
  exact hcond (fun _ n' N' Λ₀' ε' lam' Λ' F' hHyp' =>
    thm64 hHyp'.hvn_lt hHyp'.std hHyp'.eps_pos F' hHyp'.homog lam' hHyp'.lam_ge Λ'
      hHyp'.tail_eq hHyp'.slice_ctype hHyp'.norm hHyp'.psh)

end Catlin.C84
