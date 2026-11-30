import Mathlib
import Catlin.C84.W3c.SliceSystem
import Catlin.C84.W3c.Slices
import Catlin.C84.W3c.ZetaCoords
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W2a.Lem52
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W4a.LevelPredicate
import Catlin.Cited.PshHolomorphicPullback

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W3

/-- [c84:aux:W3-family] For `Λ* = (λ_1, …, λ_{μ-1}; λ_μ)`, the prefix `(λ_1, …, λ_{μ-1}) ∈ Γ_{μ-1}` is finite and standard, the `1`-parameter slice family `ℬ_ν` lies in `ℋ_{p, μ-1-ν}(Λ*)`, `s_1` is jointly plurisubharmonic on `ℂ^{μ-1} × ℂ`, and `s_k(0, θ) = 0` for all `θ` and active `k`. -/
theorem sliceFamily {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (hP : W4.levelPredicate p (n - 2))
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let D' := bPrimeData B.toBoundaryData Λ.recip L_n
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let ν := defNu p μ Λ.recip L' ρ₁ R
    let ValidMatrix : Matrix (Fin n) (Fin n) ℂ → Prop := fun A =>
      IsUnit A ∧
      (∀ k : Fin n, k.val ≤ p → ∀ j : Fin n, A j k = (Cn.e k : Cn n) j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ → ∀ j : Fin n, A j k = L' k 0 j) ∧
      (∀ k : Fin n, k.val + 1 = μ → ∀ j : Fin n, A j k = (Complex.I • (Cn.e j₁ : Cn n)) j) ∧
      LambdaBlockDiag Λ A
    ∃ (hμ1 : 1 < μ) (hμn : μ ≤ n),
      let Λ_sub : Weight (μ - 1) := W4.prefixWeight (μ - 1) Λ
      let μIdx : Fin n :=
        ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hμ1) Nat.zero_lt_one) hμn⟩
      Λ_sub.IsFinite ∧
      IsStandardWeight p Λ_sub ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ValidMatrix A →
        let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
        ∃ F : ParamFamily (μ - 1) 1 p ν,
          F.toParamData = sliceParamData μ Ψ D' ∧
          F ∈ HomogParamFamily (μ - 1) 1 p ν Λ_sub.recip (Λ.toRealTuple μIdx) ∧
          IsPshParam (F.r ⟨0, F.hn⟩) ∧
          (∀ (θ : Cn 1) (k : Fin (μ - 1)),
            (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < ν)) → F.r k (0, θ) = 0) := by
  intro D' j₁ L' ρ₁ R μ ν ValidMatrix
  -- Step 1: Index bounds and finiteness/standardness of `Λ_sub = (λ_1, …, λ_{μ-1})`.
  have step1 :
      ∃ (hμ1 : 1 < μ) (hμn : μ ≤ n),
        p + 3 ≤ μ ∧
        p + 1 ≤ ν ∧
        ν ≤ μ - 2 ∧
        (W4.prefixWeight (μ - 1) Λ).IsFinite ∧
        IsStandardWeight p (W4.prefixWeight (μ - 1) Λ) := by
    obtain ⟨hμ3, hμn, hν_lo, hν_hi, _, _⟩ := existsNu B Λ hT L_n hLn hm
    change p + 3 ≤ μ at hμ3
    change μ ≤ n at hμn
    change p + 1 ≤ ν at hν_lo
    change ν ≤ μ - 2 at hν_hi
    have hμ1 : 1 < μ := by omega
    have hμ_sub_n : μ - 1 < n := by omega
    let Λ_sub : Weight (μ - 1) := W4.prefixWeight (μ - 1) Λ
    have hfin : Λ_sub.IsFinite := by
      intro i
      rw [W4.prefixWeight_apply_of_lt Λ i (lt_trans i.isLt hμ_sub_n)]
      exact hT.isStandard.isFinite _
    have hstd : IsStandardWeight p Λ_sub := by
      refine ⟨hfin, ⟨fun hn => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
      · rw [W4.prefixWeight_apply_of_lt Λ ⟨0, hn⟩ (lt_trans hn hμ_sub_n)]
        exact hT.isStandard.hasBaseWeights.1 B.hn
      · rw [W4.prefixWeight_apply_of_lt Λ j (lt_trans j.isLt hμ_sub_n)]
        exact hT.isStandard.hasBaseWeights.2 ⟨j.val, lt_trans j.isLt hμ_sub_n⟩ hj1 hjp
      · rw [W4.prefixWeight_apply_of_lt Λ j (lt_trans j.isLt hμ_sub_n)]
        exact hT.isStandard.three_le hj
    exact ⟨hμ1, hμn, hμ3, hν_lo, hν_hi, hfin, hstd⟩
  rcases step1 with ⟨hμ1, hμn, hμ3, hν_lo, hν_hi, hΛ_fin, hΛ_std⟩
  let Λ_sub : Weight (μ - 1) := W4.prefixWeight (μ - 1) Λ
  let μIdx : Fin n :=
    ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hμ1) Nat.zero_lt_one) hμn⟩
  refine ⟨hμ1, hμn, hΛ_fin, hΛ_std, fun A hA => ?_⟩
  let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
  have hμ_pos : 0 < μ - 1 := by omega
  have hμ_sub_n : μ - 1 < n := by omega
  have hν_le_mu : ν ≤ μ - 1 := by omega
  have hν_le_n1 : ν ≤ n - 1 := by omega
  obtain ⟨⟨⟨B', hB'_data, hB'_homog, hB'_psh, _, _⟩, _⟩, _⟩ := Bprime B Λ hT L_n hLn hm
  have hΨ : Ψ ∈ Λ.kmaps := ((zetaCoords B Λ hT L_n hLn hm).2 A hA).1
  obtain ⟨B'', hB''_data, hB''_homog, _, _, hB''_psh_imp⟩ :=
    (lem52 hT.isStandard.isFinite hT.isStandard.hasBaseWeights).1 B' hB'_homog Ψ hΨ
  have hB''_psh : IsPshOn Set.univ B''.r1 := hB''_psh_imp hB'_psh
  have hD_pull : B''.toBoundaryData = D'.pullback Ψ := by
    rw [hB''_data, hB'_data]
  have hB''_r : ∀ (k : Fin n) (z : Cn n), B''.r k z = D'.r k (Ψ z) := by
    intro k z
    change B''.toBoundaryData.r k z = (D'.pullback Ψ).r k z
    rw [hD_pull]
  have hB''_L : ∀ (k : Fin n) (z : Cn n) (j : Fin n),
      B''.L k z j = VField.pullback Ψ (D'.L k) z j := by
    intro k z j
    change B''.toBoundaryData.L k z j = (D'.pullback Ψ).L k z j
    rw [hD_pull]
  -- Step 2: Construct `F : ParamFamily (μ - 1) 1 p ν` with `F.toParamData = sliceParamData μ Ψ D'`
  -- and prove `F ∈ HomogParamFamily (μ - 1) 1 p ν Λ_sub.recip (Λ.toRealTuple μIdx)`.
  have step2 :
      ∃ F : ParamFamily (μ - 1) 1 p ν,
        F.toParamData = sliceParamData μ Ψ D' ∧
        F ∈ HomogParamFamily (μ - 1) 1 p ν Λ_sub.recip (Λ.toRealTuple μIdx) := by
    have hB''_hom := (isHomogRelativeTo_univ_iff Λ B'').mp hB''_homog.2
    have hrecip_at : ∀ i : Fin (μ - 1),
        Λ_sub.recip i = Λ.recip ⟨i.val, lt_trans i.isLt hμ_sub_n⟩ := by
      intro i
      simp [Λ_sub, Weight.recip_apply, W4.prefixWeight_apply_of_lt Λ i (lt_trans i.isLt hμ_sub_n)]
    have hrecip_eq : (fun i : Fin (μ - 1) => Λ.recip ⟨i.val, lt_trans i.isLt hμ_sub_n⟩) =
        Λ_sub.recip :=
      funext fun i => (hrecip_at i).symm
    have hslice_hom : ∀ {τ : ℝ} {f : Cn n → ℂ},
        f ∈ HclassFn Λ.recip τ →
        (fun x : Cn (μ - 1) × Cn 1 => f (sliceEmbed μ x.1 (x.2 0))) ∈
          HclassParamFn (N := 1) Λ_sub.recip (Λ.toRealTuple μIdx) τ := by
      intro τ f ⟨P, hP, hPfn⟩
      have hP_param := slicePolyParam_mem_HclassParam (by omega) hμn hP
      change slicePolyParam μ P ∈
          HclassParam (N := 1) (fun i : Fin (μ - 1) => Λ.recip ⟨i.val, lt_trans i.isLt hμ_sub_n⟩)
            (Λ.toRealTuple μIdx) τ at hP_param
      rw [hrecip_eq] at hP_param
      refine ⟨slicePolyParam μ P, hP_param, ?_⟩
      funext x
      rw [toFnParam_slicePolyParam, ← hPfn]
    let Dp : ParamData (μ - 1) 1 := sliceParamData μ Ψ D'
    have hr1_hom : cplx (Dp.r ⟨0, hμ_pos⟩) ∈
        HclassParamFn (N := 1) Λ_sub.recip (Λ.toRealTuple μIdx) (Λ_sub.recip ⟨0, hμ_pos⟩) := by
      have heq_r : cplx (Dp.r ⟨0, hμ_pos⟩) =
          fun x : Cn (μ - 1) × Cn 1 => cplx (B''.r ⟨0, B''.hn⟩) (sliceEmbed μ x.1 (x.2 0)) := by
        funext x
        change ((Dp.r ⟨0, hμ_pos⟩ x : ℝ) : ℂ) = ((B''.r ⟨0, B''.hn⟩ (sliceEmbed μ x.1 (x.2 0)) : ℝ) : ℂ)
        congr 1
        dsimp [Dp, sliceParamData]
        rw [sliceSystem_r_of_lt Ψ D' (x.2 0) B.hn x.1, hB''_r]
      rw [heq_r, hrecip_at ⟨0, hμ_pos⟩]
      exact hslice_hom hB''_hom.1
    have hrk_hom : ∀ k : Fin (μ - 1), p + 1 ≤ k.val → k.val < ν →
        cplx (Dp.r k) ∈
          HclassParamFn (N := 1) Λ_sub.recip (Λ.toRealTuple μIdx) (Λ_sub.recip k) := by
      intro k hk1 hkv
      have hk_n : k.val < n := lt_trans k.isLt hμ_sub_n
      have hk_n1 : k.val < n - 1 := by omega
      have heq_r : cplx (Dp.r k) =
          fun x : Cn (μ - 1) × Cn 1 => cplx (B''.r ⟨k.val, hk_n⟩) (sliceEmbed μ x.1 (x.2 0)) := by
        funext x
        change ((Dp.r k x : ℝ) : ℂ) = ((B''.r ⟨k.val, hk_n⟩ (sliceEmbed μ x.1 (x.2 0)) : ℝ) : ℂ)
        congr 1
        dsimp [Dp, sliceParamData]
        rw [sliceSystem_r_of_lt Ψ D' (x.2 0) hk_n x.1, hB''_r]
      rw [heq_r, hrecip_at k]
      exact hslice_hom (hB''_hom.2.1 ⟨k.val, hk_n⟩ hk1 hk_n1)
    have hLk_hom : ∀ k : Fin (μ - 1), 1 ≤ k.val → k.val < ν → ∀ j : Fin (μ - 1),
        (fun x => Dp.L k x j) ∈
          HclassParamFn (N := 1) Λ_sub.recip (Λ.toRealTuple μIdx) (Λ_sub.recip j - Λ_sub.recip k) := by
      intro k hk1 hkv j
      have hk_n : k.val < n := lt_trans k.isLt hμ_sub_n
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      have hk_n1 : k.val < n - 1 := by omega
      have heq_L : (fun x => Dp.L k x j) =
          fun x : Cn (μ - 1) × Cn 1 =>
            (B''.L ⟨k.val, hk_n⟩).coeff ⟨j.val, hj_n⟩ (sliceEmbed μ x.1 (x.2 0)) := by
        funext x
        dsimp [Dp, sliceParamData]
        rw [sliceSystem_L_of_lt Ψ D' (x.2 0) hk_n,
          sliceVField_apply_of_lt _ (x.2 0) x.1 hj_n]
        exact (hB''_L ⟨k.val, hk_n⟩ (sliceEmbed μ x.1 (x.2 0)) ⟨j.val, hj_n⟩).symm
      rw [heq_L, hrecip_at j, hrecip_at k]
      exact hslice_hom (hB''_hom.2.2 ⟨k.val, hk_n⟩ hk1 hk_n1 ⟨j.val, hj_n⟩)
    have hcont_cplx : ∀ {τ : ℝ} {g : Cn (μ - 1) × Cn 1 → ℝ},
        cplx g ∈ HclassParamFn (N := 1) Λ_sub.recip (Λ.toRealTuple μIdx) τ →
        ContDiff ℝ ∞ g := by
      intro τ g ⟨P, _, hPfn⟩
      have heq : g = fun x => Complex.reCLM (Poly.toFnParam P x) := by
        funext x
        have hx := congrArg (fun f : Cn (μ - 1) × Cn 1 → ℂ => (f x).re) hPfn
        exact hx
      rw [heq]
      exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFnParam P)
    have hr1_smooth : ContDiff ℝ ∞ (Dp.r ⟨0, hμ_pos⟩) := hcont_cplx hr1_hom
    have hrk_smooth : ∀ k : Fin (μ - 1), p + 1 ≤ k.val → k.val < ν → ContDiff ℝ ∞ (Dp.r k) :=
      fun k hk1 hkv => hcont_cplx (hrk_hom k hk1 hkv)
    have hLj_smooth : ∀ j : Fin (μ - 1), 1 ≤ j.val → j.val < ν → ContDiff ℝ ∞ (Dp.L j) := by
      intro j hj1 hjv
      have heq : Dp.L j = fun x => ∑ i : Fin (μ - 1), (Dp.L j x i) • (Cn.e i : Cn (μ - 1)) :=
        funext fun x => Cn.eq_sum_smul_e (Dp.L j x)
      rw [heq]
      refine ContDiff.sum fun i _ => ?_
      obtain ⟨Q, _, hQfn⟩ := hLk_hom j hj1 hjv i
      have hcoord : ContDiff ℝ ∞ (fun x => Dp.L j x i) := by
        rw [hQfn]
        exact Poly.contDiff_toFnParam Q
      exact hcoord.smul contDiff_const
    have hSlices := slices B Λ hT hP L_n hLn hm
    have hslice_sys : ∀ θVec : Cn 1, (Dp.sliceData θVec).IsSystemAt Set.univ 0 p ν := by
      intro θVec
      obtain ⟨Bθ, hBθ_data, _⟩ := (hSlices.2.2.2 A hA (θVec 0)).2.2.1
      exact ⟨Bθ, hBθ_data⟩
    let F : ParamFamily (μ - 1) 1 p ν :=
      { toParamData := Dp
        hn := hμ_pos
        hpv := hν_lo
        hvn := hν_le_mu
        r1_smooth := hr1_smooth
        rk_smooth := hrk_smooth
        Lj_smooth := hLj_smooth
        slice_isSystem := hslice_sys }
    exact ⟨F, rfl, hr1_hom, hrk_hom, hLk_hom⟩
  rcases step2 with ⟨F, hF_data, hF_hom⟩
  -- Step 3: Joint plurisubharmonicity of `s_1` and vanishing `s_k(0, θ) = 0`.
  have step3 :
      IsPshParam (F.r ⟨0, F.hn⟩) ∧
      (∀ (θ : Cn 1) (k : Fin (μ - 1)),
        (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < ν)) → F.r k (0, θ) = 0) := by
    refine ⟨?_, ?_⟩
    · have hG_diff : Differentiable ℂ
          (fun x : Cn (μ - 1) × Cn 1 => sliceEmbed (n := n) μ x.1 (x.2 0)) := by
        have hcoord : ∀ j : Fin n,
            Differentiable ℂ (fun x : Cn (μ - 1) × Cn 1 => sliceEmbed (n := n) μ x.1 (x.2 0) j) := by
          intro j
          by_cases hj : j.val < μ - 1
          · simp only [sliceEmbed, hj, ↓reduceDIte]
            exact (EuclideanSpace.proj ⟨j.val, hj⟩ : Cn (μ - 1) →L[ℂ] ℂ).differentiable.comp
              differentiable_fst
          · by_cases hjm : j.val + 1 = μ
            · simp only [sliceEmbed, hj, hjm, ↓reduceDIte, ↓reduceIte]
              exact (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).differentiable.comp
                differentiable_snd
            · simp only [sliceEmbed, hj, hjm, ↓reduceDIte, ↓reduceIte]
              exact differentiable_const 0
        have hsum : (fun x : Cn (μ - 1) × Cn 1 => sliceEmbed (n := n) μ x.1 (x.2 0)) =
            fun x => ∑ j : Fin n, (sliceEmbed (n := n) μ x.1 (x.2 0) j) • (Cn.e j : Cn n) :=
          funext fun x => Cn.eq_sum_smul_e _
        rw [hsum]
        exact Differentiable.fun_sum fun j _ => (hcoord j).smul_const (Cn.e j)
      have hF_r0_eq : F.r ⟨0, F.hn⟩ =
          B''.r1 ∘ fun x : Cn (μ - 1) × Cn 1 => sliceEmbed (n := n) μ x.1 (x.2 0) := by
        funext x
        have h0 : F.r ⟨0, F.hn⟩ x = (sliceParamData μ Ψ D').r ⟨0, hμ_pos⟩ x := by
          rw [hF_data]
        rw [h0]
        dsimp [sliceParamData]
        rw [sliceSystem_r_of_lt Ψ D' (x.2 0) B.hn x.1]
        exact (hB''_r ⟨0, B.hn⟩ _).symm
      rw [hF_r0_eq]
      exact Catlin.Cited.pshHolomorphicPullback_param_of_cn hG_diff hB''_psh
    · intro θ k hk
      change (F.slice θ).r k 0 = 0
      exact (rkVanish (F.slice θ)).2 k hk
  exact ⟨F, hF_data, hF_hom, step3.1, step3.2⟩

end Catlin.C84.W3
