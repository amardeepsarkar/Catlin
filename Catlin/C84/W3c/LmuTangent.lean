import Mathlib
import Catlin.C84.W3c.DefMu
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.PointwiseT
import Catlin.C84.W3c.VinBoundary
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.IndexJ
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W3a.NormalForm

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem dAt_add {n : ℕ} (f : Cn n → ℂ) (z u v : Cn n) :
    dAt f z (u + v) = dAt f z u + dAt f z v := by
  rw [dAt_eq_dzDir, dzDir_add_dir, ← dAt_eq_dzDir, ← dAt_eq_dzDir]

private theorem dAt_smul {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (u : Cn n) :
    dAt f z (c • u) = c * dAt f z u := by
  rw [dAt_eq_dzDir, dzDir_smul_dir, ← dAt_eq_dzDir]

private theorem dAt_finset_sum {n : ℕ} {ι : Type*} (f : Cn n → ℂ) (z : Cn n)
    (s : Finset ι) (g : ι → Cn n) :
    dAt f z (∑ i ∈ s, g i) = ∑ i ∈ s, dAt f z (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dAt_def]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dAt_add, ih]

private theorem dAt_eq_zero_of_zero_on_line {n : ℕ} {f : Cn n → ℂ} {w v : Cn n}
    (hf : DifferentiableAt ℝ f w) (hzero : ∀ θ : ℂ, f (w + θ • v) = 0) :
    dAt f w v = 0 := by
  have hfderiv_zero : ∀ u : Cn n, (∀ r : ℝ, f (w + (r : ℂ) • u) = 0) →
      fderiv ℝ f w u = 0 := by
    intro u hu
    let γ : ℝ → Cn n := fun r => w + (r : ℂ) • u
    have hγ : HasDerivAt γ u 0 := by
      have hid : HasDerivAt (fun r : ℝ => r) 1 0 := hasDerivAt_id 0
      have hsm : HasDerivAt (fun r : ℝ => r • u) ((1 : ℝ) • u) 0 := hid.smul_const u
      simpa [γ, Complex.real_smul] using hsm.const_add w
    have hγ0 : γ 0 = w := by simp [γ]
    have hf' : HasFDerivAt f (fderiv ℝ f w) (γ 0) := hγ0 ▸ hf.hasFDerivAt
    have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f w u) 0 := hf'.comp_hasDerivAt 0 hγ
    have hconst : (f ∘ γ) = (0 : ℝ → ℂ) := funext hu
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hv0 : fderiv ℝ f w v = 0 := hfderiv_zero v fun r => hzero (r : ℂ)
  have hiv0 : fderiv ℝ f w (Complex.I • v) = 0 :=
    hfderiv_zero (Complex.I • v) fun r => by
      simpa [smul_smul] using hzero ((r : ℂ) * Complex.I)
  rw [dAt_eq_dzDir, dzDir, hv0, hiv0]
  ring

private theorem differentiableAt_of_mem_HclassFn {n : ℕ} {μ : Fin n → ℝ} {t : ℝ}
    {f : Cn n → ℂ} (hf : f ∈ HclassFn μ t) (w : Cn n) :
    DifferentiableAt ℝ f w := by
  rcases hf with ⟨q, _, rfl⟩
  exact (Poly.differentiable_toFn q) w

private theorem upper_tri_span {n : ℕ} {v : Fin n → Cn n} {m₀ : ℕ}
    (hdiag : ∀ k : Fin n, m₀ ≤ k.val → (∀ j : Fin n, j.val < k.val → v k j = 0) ∧ v k k ≠ 0) :
    ∀ d : ℕ, ∀ m : ℕ, m₀ ≤ m → n - m = d →
      ∀ u : Cn n, (∀ j : Fin n, j.val < m → u j = 0) →
        u ∈ Submodule.span ℂ ((fun k : Fin n => v k) '' {k : Fin n | m ≤ k.val}) := by
  intro d
  induction d with
  | zero =>
      intro m _ hnm u hu
      have hmn : n ≤ m := by omega
      have hu0 : u = 0 := by
        apply Cn.ext
        intro j
        exact hu j (lt_of_lt_of_le j.isLt hmn)
      rw [hu0]
      exact Submodule.zero_mem _
  | succ d ih =>
      intro m hm hnm u hu
      have hmn : m < n := by omega
      let k : Fin n := ⟨m, hmn⟩
      have hk_diag := hdiag k hm
      let c : ℂ := u k / v k k
      let u' : Cn n := u - c • v k
      have hu'_zero : ∀ j : Fin n, j.val < m + 1 → u' j = 0 := by
        intro j hj
        by_cases hjm : j.val < m
        · have hvkj : v k j = 0 := hk_diag.1 j hjm
          simp [u', hu j hjm, hvkj]
        · have hjk : j = k := Fin.ext (by dsimp [k]; omega)
          subst hjk
          simp [u', c, div_mul_cancel₀ _ hk_diag.2]
      have hmem_succ := ih (m + 1) (by omega) (by omega) u' hu'_zero
      have hsub : Submodule.span ℂ ((fun i : Fin n => v i) '' {i : Fin n | m + 1 ≤ i.val}) ≤
          Submodule.span ℂ ((fun i : Fin n => v i) '' {i : Fin n | m ≤ i.val}) := by
        refine Submodule.span_mono (Set.image_mono fun i hi => ?_)
        exact Nat.le_of_succ_le hi
      have hvk_mem : v k ∈ Submodule.span ℂ ((fun i : Fin n => v i) '' {i : Fin n | m ≤ i.val}) :=
        Submodule.subset_span ⟨k, show m ≤ k.val from le_rfl, rfl⟩
      have hu_eq : u = u' + c • v k := by
        simp [u']
      rw [hu_eq]
      exact Submodule.add_mem _ (hsub hmem_succ) (Submodule.smul_mem _ c hvk_mem)

private theorem e_j1_mem_fieldZeroSpan {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    (Cn.e (orbitFirstIdx B.hn Λ.recip L_n) : Cn n) ∈
      fieldZeroSpan p n (fieldLPrime B.toBoundaryData Λ.recip L_n) := by
  let j₁ := orbitFirstIdx B.hn Λ.recip L_n
  let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
  let Φ := mapPhi B.toBoundaryData Λ.recip L_n
  let Φinv := mapPhiInv B.toBoundaryData Λ.recip L_n
  let J := orbitIdxJ Λ.recip L_n
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  have hBiΦ : IsBiholomorphOn Φ Set.univ Set.univ :=
    isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
  have hBiΦinv : IsBiholomorphOn Φinv Set.univ Set.univ :=
    isBiholomorphOn_mapPhiInv B.toBoundaryData Λ.recip L_n
  have hΦ0_diff : DifferentiableAt ℂ Φ 0 :=
    hBiΦ.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hΦinv0_diff : DifferentiableAt ℂ Φinv 0 :=
    hBiΦinv.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hΦ0 : Φ 0 = 0 := mapPhi_zero B.toBoundaryData hrecip_pos L_n
  have hΦinv0 : Φinv 0 = 0 := mapPhiInv_zero B.toBoundaryData hrecip_pos L_n
  let T₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φ 0
  let S₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φinv 0
  have hST : S₀.comp T₀ = ContinuousLinearMap.id ℂ (Cn n) := by
    have hev : Φinv ∘ Φ = id := funext fun y => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y
    have hS : HasFDerivAt Φinv S₀ (Φ 0) := by simpa [hΦ0] using hΦinv0_diff.hasFDerivAt
    have h1 := hS.comp 0 hΦ0_diff.hasFDerivAt
    rw [hev] at h1
    exact h1.unique (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt
  have hTS : T₀.comp S₀ = ContinuousLinearMap.id ℂ (Cn n) := by
    have hev : Φ ∘ Φinv = id := funext fun z => mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z
    have hT' : HasFDerivAt Φ T₀ (Φinv 0) := by simpa [hΦinv0] using hΦ0_diff.hasFDerivAt
    have h1 := hT'.comp 0 hΦinv0_diff.hasFDerivAt
    rw [hev] at h1
    exact h1.unique (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt
  have hST_apply : ∀ v : Cn n, S₀ (T₀ v) = v := fun v => by
    simpa using DFunLike.congr_fun hST v
  have hTS_apply : ∀ v : Cn n, T₀ (S₀ v) = v := fun v => by
    simpa using DFunLike.congr_fun hTS v
  obtain ⟨_, _, _, _, hJ_eq, ⟨jEmb, _, hj_rng, hJ'_eq, _⟩, _⟩ :=
    indexJ B Λ hT L_n hLn hm
  have hJ_ge : ∀ m ∈ J, p + 1 ≤ m.val := by
    intro m hmJ
    change m ∈ orbitIdxJ Λ.recip L_n at hmJ
    rw [hJ_eq, Finset.mem_insert] at hmJ
    rcases hmJ with rfl | hmJ'
    · exact B.hpv
    · rw [hJ'_eq, Finset.mem_image] at hmJ'
      rcases hmJ' with ⟨r, _, rfl⟩
      exact (hj_rng r).1
  have hj₁_ge : p + 1 ≤ j₁.val := hJ_ge j₁ (orbitFirstIdx_mem B.hn Λ.recip L_n)
  have hT_e_lt : ∀ i : Fin n, i.val < p + 1 → T₀ (Cn.e j₁) i = 0 := by
    intro i hi
    have hi_notJ : i ∉ J := fun hiJ => by
      have := hJ_ge i hiJ
      omega
    have hcoord := fderiv_complex_apply_eq_sum_dz hΦ0_diff (Cn.e j₁) i
    change (T₀ (Cn.e j₁)) i = _ at hcoord
    rw [hcoord]
    have hsingle : (∑ m : Fin n, dz m (fun y => Φ y i) 0 * (Cn.e j₁ : Cn n) m) =
        dz j₁ (fun y => Φ y i) 0 := by
      refine (Finset.sum_eq_single j₁ (fun m _ hm_ne => ?_)
        (fun h => absurd (Finset.mem_univ j₁) h)).trans (by simp)
      simp [hm_ne]
    rw [hsingle]
    let ft := mapPhiPoly B.toBoundaryData Λ.recip L_n i
    have hdep := mapPhiPoly_dependsOnZ B.toBoundaryData Λ.recip L_n hi_notJ
    have hft_hom : ft ∈ Hclass Λ.recip (Λ.recip i) :=
      mapPhiPoly_mem_Hclass B.toBoundaryData Λ.recip L_n hi_notJ
    have hPhi_eq : (fun y : Cn n => Φ y i) = Poly.toFn (Poly.z i + ft) := by
      funext y
      have h1 := mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hi_notJ y
      have hproj : Poly.toFn ft (projSubspace J y) = Poly.toFn ft y := by
        rw [projSubspace_eq_projCoords]
        exact hdep.toFn_projCoords y
      change Φ y i = y i + Poly.toFn ft (projSubspace J y) at h1
      rw [h1, hproj]
      simp [Poly.toFn]
    rw [hPhi_eq, Poly.dz_toFn, map_add]
    have hne_ij : i ≠ j₁ := fun heq => by subst heq; omega
    have hz_zero : MvPolynomial.pderiv (Sum.inl j₁) (Poly.z i : Poly (Fin n)) = 0 := by
      change MvPolynomial.pderiv (Sum.inl j₁) (MvPolynomial.X (Sum.inl i) : Poly (Fin n)) = 0
      rw [MvPolynomial.pderiv_X]
      simp [hne_ij]
    rw [hz_zero, zero_add]
    have hp_hom : MvPolynomial.pderiv (Sum.inl j₁) ft ∈
        Hclass (fun k => 1 / lam k) (Λ.recip i - Λ.recip j₁) := by
      rw [hinv_lam]
      exact Poly.IsHomog.pderivZ hft_hom j₁
    have hi_le_p : i.val ≤ p := by omega
    have hrec_i_ge : (1 / 2 : ℝ) ≤ Λ.recip i := by
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, B.hn⟩ := Fin.ext hi0
        rw [hi_eq, Weight.recip_apply, hT.isStandard.hasBaseWeights.1 B.hn]
        norm_num
      · have hi1 : 1 ≤ i.val := by omega
        rw [Weight.recip_apply, hT.isStandard.hasBaseWeights.2 i hi1 hi_le_p]
        change (1 / 2 : ℝ) ≤ (2 : ℝ)⁻¹
        norm_num
    have hrec_j1_le : Λ.recip j₁ ≤ (3 : ℝ)⁻¹ :=
      hT.isStandard.recip_le_third hj₁_ge
    have hwt_pos : 0 < Λ.recip i - Λ.recip j₁ := by linarith
    exact (weightVars hlam_pos hp_hom).2.2.2.2 hwt_pos
  let v : Fin n → Cn n := fun k => T₀ (L' k 0)
  obtain ⟨_, _, _, _, _, _, _, hNF_L⟩ :=
    normalForm hT.hv B Λ hT.inGammaNV hT.isStandard hT.isHomog hT.isNormalized
      hT.commutator_eq hT.isPsh
  have hv_diag : ∀ k : Fin n, p + 1 ≤ k.val →
      (∀ j : Fin n, j.val < k.val → v k j = 0) ∧ v k k ≠ 0 := by
    intro k hk1
    by_cases hkn : k.val < n - 1
    · have hLk_eq : L' k = VField.pullback Φ (B.L k) := by
        dsimp [L']
        rw [fieldLPrime_of_lt _ _ _ (by omega)]
      have hLk0 : L' k 0 = S₀ (B.L k 0) := by
        rw [hLk_eq]
        have hp := VField.pullback_eq_of_inv isOpen_univ isOpen_univ hBiΦ.differentiableOn
          hBiΦinv.differentiableOn (Set.mapsTo_univ _ _)
          (fun y _ => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y)
          (fun z _ => mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z)
          (B.L k) (Set.mem_univ 0)
        simpa [hΦ0, S₀] using hp
      have hvk : v k = B.L k 0 := by
        dsimp [v]
        rw [hLk0, hTS_apply]
      rw [hvk]
      exact ⟨(hNF_L k hk1 hkn).1, (hNF_L k hk1 hkn).2.1⟩
    · have hkn_eq : k.val + 1 = n := by
        have := k.isLt
        omega
      have hk_last : k = ⟨n - 1, hT.hv⟩ := Fin.ext (by dsimp; omega)
      have hLk_eq : L' k = VField.pullback Φ L_n := by
        dsimp [L']
        rw [hk_last, fieldLPrime_last B.hn]
        rfl
      have hLk0 : L' k 0 = S₀ (L_n 0) := by
        rw [hLk_eq]
        have hp := VField.pullback_eq_of_inv isOpen_univ isOpen_univ hBiΦ.differentiableOn
          hBiΦinv.differentiableOn (Set.mapsTo_univ _ _)
          (fun y _ => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y)
          (fun z _ => mapPhi_mapPhiInv B.toBoundaryData Λ.recip L_n z)
          L_n (Set.mem_univ 0)
        simpa [hΦ0, S₀] using hp
      have hvk : v k = Cn.e ⟨n - 1, hT.hv⟩ := by
        dsimp [v]
        rw [hLk0, hTS_apply, hLn.L_zero]
      rw [hvk, ← hk_last]
      refine ⟨fun j hjk => ?_, by simp⟩
      have hne : j ≠ k := fun heq => by subst heq; omega
      simp [hne]
  have hu_span : T₀ (Cn.e j₁) ∈
      Submodule.span ℂ ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val}) :=
    upper_tri_span hv_diag (n - (p + 1)) (p + 1) le_rfl rfl (T₀ (Cn.e j₁)) hT_e_lt
  have hmap : S₀.toLinearMap (T₀ (Cn.e j₁)) ∈
      (Submodule.span ℂ ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val})).map S₀.toLinearMap :=
    Submodule.mem_map_of_mem hu_span
  rw [Submodule.map_span] at hmap
  have he_eq : S₀.toLinearMap (T₀ (Cn.e j₁)) = Cn.e j₁ := hST_apply (Cn.e j₁)
  rw [he_eq] at hmap
  have himg : ⇑S₀.toLinearMap '' ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val}) =
      (fun k : Fin n => L' k 0) '' (↑(fieldZeroFinset n p n) : Set (Fin n)) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_fieldZeroFinset_iff]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, ⟨hk, k.isLt⟩, ?_⟩
      exact (hST_apply (L' k 0)).symm
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      refine ⟨v k, ⟨k, hk, rfl⟩, ?_⟩
      exact hST_apply (L' k 0)
  rw [himg] at hmap
  exact hmap

end Helpers

/-- [c84:aux:W3-Lmu-tangent] If `ρ_k|_R ≡ 0` for `p + 2 ≤ k ≤ μ - 1`, then `d_i = 0` for `i < μ`, `λ_μ = λ_{j_1}`, and `d_μ L'_μ(w) = e_{j_1}` for every `w ∈ R`. -/
theorem LmuTangent {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ := rhoFn B.toBoundaryData Λ.recip L_n
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let d := defMuCoeff p L' j₁
    (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ → ∀ w ∈ R, ρ k w = 0) →
    ∃ hμ : 0 < μ ∧ μ ≤ n,
      let μIdx : Fin n := ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hμ.1 Nat.zero_lt_one) hμ.2⟩
      (∀ i : Fin n, i.val + 1 < μ → d i = 0) ∧
      Λ μIdx = Λ j₁ ∧
      (∀ w ∈ R, d μIdx • L' μIdx w = Cn.e j₁) := by
  intro j₁ L' ρ R μ d hvan
  have hmem_span : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L' :=
    e_j1_mem_fieldZeroSpan B Λ hT L_n hLn hm
  have hp2_le_μ : p + 2 ≤ μ := two_add_p_le_defMu hmem_span
  have hμ_le_n : μ ≤ n := defMu_le_n p L' j₁
  have hμ : 0 < μ ∧ μ ≤ n := ⟨by omega, hμ_le_n⟩
  let μIdx : Fin n := ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hμ.1 Nat.zero_lt_one) hμ.2⟩
  have hBp := Bprime B Λ hT L_n hLn hm
  obtain ⟨B', hB'_data, _, _, _, _⟩ := hBp.1.1
  have hρ_homog := hBp.1.2.1
  have hL'_homog := hBp.1.2.2.1
  have hSatT_last := hBp.1.2.2.2.1
  have hρ_eq_B' : ∀ k : Fin n, ρ k = B'.r k := fun k => by
    change (bPrimeData B.toBoundaryData Λ.recip L_n).r k = B'.r k
    rw [← hB'_data]
  have hL'_eq_B' : ∀ k : Fin n, k.val < n - 1 → L' k = B'.L k := fun k hk => by
    dsimp [L']
    rw [fieldLPrime_of_lt _ _ _ (by omega)]
    exact congrFun (congrArg BoundaryData.L hB'_data).symm k
  have hL'_sat : ∀ k : Fin n, p + 1 ≤ k.val →
      (bPrimeData B.toBoundaryData Λ.recip L_n).SatisfiesTOn p k.val B.hn Set.univ (L' k) := by
    intro k hk1
    by_cases hkn : k.val < n - 1
    · rw [hL'_eq_B' k hkn, ← hB'_data]
      exact B'.bs2_a k hk1 hkn
    · have hk_last : k = ⟨n - 1, hT.hv⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
      have hLk_eq : L' k = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
        dsimp [L']
        rw [hk_last, fieldLPrime_last B.hn]
      rw [hLk_eq, hk_last]
      exact hSatT_last
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  have hR_eq : R = coordAxis j₁ := by
    simp [R, axisR, B.hn, j₁]
  -- Step 1: If `i₀ := min {i : d_i ≠ 0} < μ`, `ρ_{i₀}|_R ≡ 0` gives `∂_{w_{j_1}} ρ_{i₀}(0) = 0`,
  -- contradicting `d_{i₀} L'_{i₀} ρ_{i₀}(0) ≠ 0`; hence `e_{j_1} = d_μ L'_μ(0)` and `λ_μ = λ_{j_1}`.
  have step1 :
      (∀ i : Fin n, i.val + 1 < μ → d i = 0) ∧
        d μIdx • L' μIdx 0 = Cn.e j₁ ∧
        Λ μIdx = Λ j₁ := by
    have hd_lt_μ : ∀ i : Fin n, i.val + 1 < μ → d i = 0 := by
      by_contra hcon
      push Not at hcon
      have hex : ∃ m : ℕ, m + 1 < μ ∧ ∃ hm : m < n, d ⟨m, hm⟩ ≠ 0 := by
        rcases hcon with ⟨i, hi_lt, hi_ne⟩
        exact ⟨i.val, hi_lt, i.isLt, hi_ne⟩
      classical
      let m₀ : ℕ := Nat.find hex
      have hm₀_spec := Nat.find_spec hex
      let i₀ : Fin n := ⟨m₀, hm₀_spec.2.1⟩
      have hi₀_lt : i₀.val + 1 < μ := hm₀_spec.1
      have hi₀_ne : d i₀ ≠ 0 := hm₀_spec.2.2
      have hi₀_ge : p + 1 ≤ i₀.val := by
        by_contra hlt
        exact hi₀_ne (defMuCoeff_eq_zero_of_lt p L' j₁ (by omega))
      have hi₀_lt_last : i₀.val < n - 1 := by omega
      have hd_prev : ∀ i : Fin n, i.val < i₀.val → d i = 0 := by
        intro i hi_lt
        by_contra hi_ne
        exact Nat.find_min hex hi_lt ⟨by omega, i.isLt, hi_ne⟩
      have hdAt_zero : dAt (cplx (ρ i₀)) 0 (Cn.e j₁) = 0 := by
        have hdiff : DifferentiableAt ℝ (cplx (ρ i₀)) 0 :=
          differentiableAt_of_mem_HclassFn (hρ_homog i₀ (Or.inr ⟨hi₀_ge, hi₀_lt_last⟩)) 0
        refine dAt_eq_zero_of_zero_on_line hdiff fun θ => ?_
        have hmemR : θ • (Cn.e j₁ : Cn n) ∈ R := by
          rw [hR_eq]
          exact smul_e_mem_coordAxis j₁ θ
        have h0 := hvan i₀ hi₀_ge hi₀_lt (θ • (Cn.e j₁ : Cn n)) hmemR
        rw [zero_add]
        exact Complex.ofReal_eq_zero.mpr h0
      have hsum_d : Cn.e j₁ = ∑ i : Fin n, d i • L' i 0 := eq_sum_defMuCoeff hmem_span
      have hdAt_sum : dAt (cplx (ρ i₀)) 0 (Cn.e j₁) =
          ∑ i : Fin n, d i * dAt (cplx (ρ i₀)) 0 (L' i 0) := by
        conv_lhs => rw [hsum_d]
        rw [dAt_finset_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact dAt_smul (cplx (ρ i₀)) 0 (d i) (L' i 0)
      have hdAt_single : (∑ i : Fin n, d i * dAt (cplx (ρ i₀)) 0 (L' i 0)) =
          d i₀ * dAt (cplx (ρ i₀)) 0 (L' i₀ 0) := by
        refine Finset.sum_eq_single i₀ (fun i _ hine => ?_)
          (fun hi₀_not => absurd (Finset.mem_univ i₀) hi₀_not)
        have hine_val : i.val ≠ i₀.val := fun hval => hine (Fin.ext hval)
        rcases lt_or_gt_of_ne hine_val with hlt | hgt
        · rw [hd_prev i hlt, zero_mul]
        · by_cases hi_ge : μ ≤ i.val
          · have hdi0 : d i = 0 := defMuCoeff_eq_zero_of_ge p L' j₁ hi_ge
            rw [hdi0, zero_mul]
          · have hi_ge1 : p + 1 ≤ i.val := by omega
            have hT_i := hL'_sat i hi_ge1
            have happ := hT_i.2.2 i₀ hi₀_ge hgt 0 (Set.mem_univ 0)
            change (L' i).apply (cplx (ρ i₀)) 0 = 0 at happ
            rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir] at happ
            rw [happ, mul_zero]
      have hpiv : dAt (cplx (ρ i₀)) 0 (L' i₀ 0) ≠ 0 := by
        have hne := B'.bs2_e i₀ hi₀_ge hi₀_lt_last
        rw [← hρ_eq_B' i₀, ← hL'_eq_B' i₀ hi₀_lt_last,
          VField.apply_eq_dzDir, ← dAt_eq_dzDir] at hne
        exact hne
      have hprod0 : d i₀ * dAt (cplx (ρ i₀)) 0 (L' i₀ 0) = 0 := by
        rw [← hdAt_single, ← hdAt_sum, hdAt_zero]
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · exact hi₀_ne h1
      · exact hpiv h2
    have hL'_at0 : d μIdx • L' μIdx 0 = Cn.e j₁ := by
      have hsum : (Cn.e j₁ : Cn n) = ∑ i : Fin n, d i • L' i 0 := eq_sum_defMuCoeff hmem_span
      have hsingle : (∑ i : Fin n, d i • L' i 0) = d μIdx • L' μIdx 0 := by
        refine Finset.sum_eq_single μIdx (fun i _ hine => ?_)
          (fun hnot => absurd (Finset.mem_univ μIdx) hnot)
        have hine_val : i.val ≠ μIdx.val := fun hval => hine (Fin.ext hval)
        have hlt_or_ge : i.val + 1 < μ ∨ μ ≤ i.val := by
          dsimp [μIdx] at hine_val
          omega
        rcases hlt_or_ge with hlt | hge
        · rw [hd_lt_μ i hlt, zero_smul]
        · have hdi0 : d i = 0 := defMuCoeff_eq_zero_of_ge p L' j₁ hge
          rw [hdi0, zero_smul]
      exact hsingle.symm.trans hsum.symm
    have hΛ_eq : Λ μIdx = Λ j₁ := by
      have hμIdx_ge1 : 1 ≤ μIdx.val := by dsimp [μIdx]; omega
      rcases hL'_homog μIdx hμIdx_ge1 j₁ with ⟨q, hq_hom, hq_fn⟩
      have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j₁ - Λ.recip μIdx) := by
        rw [hinv_lam]
        exact hq_hom
      have hq_nz : Poly.toFn q 0 ≠ 0 := by
        have h1 : (d μIdx • L' μIdx 0) j₁ = (Cn.e j₁ : Cn n) j₁ :=
          congrArg (fun v : Cn n => v j₁) hL'_at0
        simp only [PiLp.smul_apply, smul_eq_mul, Cn.e] at h1
        have h1' : d μIdx * L' μIdx 0 j₁ = 1 := by simpa using h1
        have hL_nz : L' μIdx 0 j₁ ≠ 0 := right_ne_zero_of_mul (by rw [h1']; exact one_ne_zero)
        have h0 := congrFun hq_fn 0
        change L' μIdx 0 j₁ = Poly.toFn q 0 at h0
        rwa [← h0]
      have hw0 : Λ.recip j₁ - Λ.recip μIdx = 0 := by
        rcases lt_trichotomy (Λ.recip j₁ - Λ.recip μIdx) 0 with hlt | heq | hgt
        · have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hlt
          rw [hq0, Poly.toFn_zero_pt] at hq_nz
          simp at hq_nz
        · exact heq
        · exact absurd ((weightVars hlam_pos hq_hom').2.2.2.2 hgt) hq_nz
      exact (wtRecip_inj (Λ.one_le μIdx) (Λ.one_le j₁) (sub_eq_zero.mp hw0).symm)
    exact ⟨hd_lt_μ, hL'_at0, hΛ_eq⟩
  -- Step 2: For `w ∈ R`, both `d_μ L'_μ(w)` and `e_{j_1}` lie in `T'_μ(w)`.
  have step2 :
      ∀ w ∈ R,
        d μIdx • L' μIdx w ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w ∧
          Cn.e j₁ ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w := by
    intro w hw
    have hμIdx_ge : p + 1 ≤ μIdx.val := by dsimp [μIdx]; omega
    have hL_mem : L' μIdx w ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w :=
      BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hL'_sat μIdx hμIdx_ge) (Set.mem_univ w)
    have hdL_mem :
        d μIdx • L' μIdx w ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w :=
      Submodule.smul_mem _ (d μIdx) hL_mem
    have hVb := VinBoundary B Λ hT L_n hLn hm
    have he_null : Cn.e j₁ ∈ DF78.nullSpace (ρ ⟨0, B.hn⟩) w := hVb.2.2 w hw
    have he_mem :
        Cn.e j₁ ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w := by
      refine ⟨fun _ => ?_, fun _ j _ _ => ?_, fun k hk1 hkμ => ?_⟩
      · exact DF78.dAt_eq_zero_of_mem_nullSpace he_null
      · exact DF78.leviAt_eq_zero_right_of_mem_nullSpace he_null _
      · have hk_lt_μ : k.val + 1 < μ := by dsimp [μIdx] at hkμ; omega
        have hk_lt_last : k.val < n - 1 := by omega
        have hdiff : DifferentiableAt ℝ (cplx (ρ k)) w :=
          differentiableAt_of_mem_HclassFn (hρ_homog k (Or.inr ⟨hk1, hk_lt_last⟩)) w
        refine dAt_eq_zero_of_zero_on_line hdiff fun θ => ?_
        have hw_axis : w ∈ coordAxis j₁ := hR_eq ▸ hw
        obtain ⟨θ₀, hθ₀⟩ := (coordAxis_eq_range j₁ ▸ hw_axis : w ∈ Set.range fun c : ℂ => c • (Cn.e j₁ : Cn n))
        have hmemR : w + θ • (Cn.e j₁ : Cn n) ∈ R := by
          rw [← hθ₀, ← add_smul, hR_eq]
          exact smul_e_mem_coordAxis j₁ (θ₀ + θ)
        have h0 : ρ k (w + θ • (Cn.e j₁ : Cn n)) = 0 := hvan k hk1 hk_lt_μ _ hmemR
        exact Complex.ofReal_eq_zero.mpr h0
    exact ⟨hdL_mem, he_mem⟩
  -- Step 3: `D := d_μ L'_μ(w) - e_{j_1}` vanishes in coordinates `λ_j ≥ λ_μ`, so `D' := dΦ(w) D`
  -- lies in `T_μ(Φ(w))` with `D'_j = 0` for `j ≥ μ`; `pointwiseT` gives `D' = 0` and hence `D = 0`.
  have step3 : ∀ w ∈ R, d μIdx • L' μIdx w = Cn.e j₁ := by
    intro w hw
    let D : Cn n := d μIdx • L' μIdx w - Cn.e j₁
    have hD_van : ∀ i : Fin n, Λ μIdx ≤ Λ i → D i = 0 := by
      intro i hΛ_le
      have hμIdx_ge1 : 1 ≤ μIdx.val := by dsimp [μIdx]; omega
      rcases hL'_homog μIdx hμIdx_ge1 i with ⟨q, hq_hom, hq_fn⟩
      have hq_hom' : q ∈ Hclass (fun k => 1 / lam k) (Λ.recip i - Λ.recip μIdx) := by
        rw [hinv_lam]
        exact hq_hom
      have hL_eq : L' μIdx w i = Poly.toFn q w := congrFun hq_fn w
      have hL_eq0 : L' μIdx 0 i = Poly.toFn q 0 := congrFun hq_fn 0
      rcases lt_or_eq_of_le hΛ_le with hΛ_lt | hΛ_eq
      · have hrec_lt : Λ.recip i < Λ.recip μIdx :=
          (wtRecip_lt_wtRecip_iff (Λ.one_le μIdx) (Λ.one_le i)).mpr hΛ_lt
        have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 (by linarith)
        have hLw0 : L' μIdx w i = 0 := by rw [hL_eq, hq0]; simp [Poly.toFn, Poly.zeval]
        have hne_ij : i ≠ j₁ := fun heq => by
          rw [heq, step1.2.2] at hΛ_lt
          exact lt_irrefl _ hΛ_lt
        simp [D, hLw0, hne_ij]
      · have hrec_eq : Λ.recip i = Λ.recip μIdx := by
          rw [Weight.recip_apply, Weight.recip_apply, hΛ_eq]
        obtain ⟨c, hc⟩ := (weightVars hlam_pos hq_hom').1.2 (by linarith)
        have hLw_eq0 : L' μIdx w i = L' μIdx 0 i := by
          rw [hL_eq, hL_eq0, hc]
          simp [Poly.toFn, Poly.zeval]
        have h0_eq : (d μIdx • L' μIdx 0) i = (Cn.e j₁ : Cn n) i :=
          congrArg (fun v : Cn n => v i) step1.2.1
        change d μIdx * L' μIdx w i - (Cn.e j₁ : Cn n) i = 0
        rw [hLw_eq0]
        simpa [PiLp.smul_apply, smul_eq_mul, sub_eq_zero] using h0_eq
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Φinv := mapPhiInv B.toBoundaryData Λ.recip L_n
    let J := orbitIdxJ Λ.recip L_n
    have hBiΦ : IsBiholomorphOn Φ Set.univ Set.univ :=
      isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    have hBiΦinv : IsBiholomorphOn Φinv Set.univ Set.univ :=
      isBiholomorphOn_mapPhiInv B.toBoundaryData Λ.recip L_n
    have hΦw_diff : DifferentiableAt ℂ Φ w :=
      hBiΦ.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ w))
    have hΦinv_diff : DifferentiableAt ℂ Φinv (Φ w) :=
      hBiΦinv.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))
    have hPT := pointwiseT B Λ hT L_n hLn hm
    have hμIdx_ge : p + 1 ≤ μIdx.val := by dsimp [μIdx]; omega
    have hD_mem : D ∈ (bPrimeData B.toBoundaryData Λ.recip L_n).pointwiseT p μIdx.val w :=
      Submodule.sub_mem _ (step2 w hw).1 (step2 w hw).2
    let D' : Cn n := fderiv ℂ Φ w D
    have hD'_mem : D' ∈ B.toBoundaryData.pointwiseT p μIdx.val (Φ w) :=
      ((hPT.2 w μIdx hμIdx_ge).2 D).mp hD_mem
    have hD'_tail : ∀ j : Fin n, μIdx.val ≤ j.val → D' j = (0 : Cn n) j := by
      intro j hj
      have hj_le : Λ μIdx ≤ Λ j := Λ.mono (Fin.le_iff_val_le_val.mpr hj)
      have hDj0 : D j = 0 := hD_van j hj_le
      have hcoord := fderiv_complex_apply_eq_sum_dz hΦw_diff D j
      change D' j = ∑ i : Fin n, dz i (fun y => Φ y j) w * D i at hcoord
      rw [hcoord]
      change (∑ i : Fin n, dz i (fun y => Φ y j) w * D i) = 0
      by_cases hjJ : j ∈ J
      · have hPhi_eq : (fun y : Cn n => Φ y j) = Poly.toFn (Poly.z j) := by
          funext y
          simpa [Poly.toFn] using mapPhi_of_mem B.toBoundaryData Λ.recip L_n hjJ y
        rw [hPhi_eq]
        have hterm : ∀ i : Fin n, dz i (Poly.toFn (Poly.z j)) w * D i =
            if i = j then D j else 0 := by
          intro i
          rw [Poly.dz_toFn]
          change Poly.toFn (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j))) w * D i = _
          rw [MvPolynomial.pderiv_X]
          by_cases hij : i = j
          · subst hij; simp [Poly.toFn, Poly.zeval]
          · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h => hij (Sum.inl.inj h).symm
            simp [hne, hij, Poly.toFn, Poly.zeval]
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq']
        simp [hDj0]
      · let ft := mapPhiPoly B.toBoundaryData Λ.recip L_n j
        have hdep := mapPhiPoly_dependsOnZ B.toBoundaryData Λ.recip L_n hjJ
        have hft_hom : ft ∈ Hclass Λ.recip (Λ.recip j) :=
          mapPhiPoly_mem_Hclass B.toBoundaryData Λ.recip L_n hjJ
        have hPhi_eq : (fun y : Cn n => Φ y j) = Poly.toFn (Poly.z j + ft) := by
          funext y
          have h1 := mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hjJ y
          have hproj : Poly.toFn ft (projSubspace J y) = Poly.toFn ft y := by
            rw [projSubspace_eq_projCoords]
            exact hdep.toFn_projCoords y
          change Φ y j = y j + Poly.toFn ft (projSubspace J y) at h1
          rw [h1, hproj]
          simp [Poly.toFn]
        rw [hPhi_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Poly.dz_toFn, map_add]
        have hterm_z : Poly.toFn (MvPolynomial.pderiv (Sum.inl i) (Poly.z j)) w * D i = 0 := by
          change Poly.toFn (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j))) w * D i = 0
          rw [MvPolynomial.pderiv_X]
          by_cases hij : i = j
          · subst hij; simp [hDj0]
          · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h => hij (Sum.inl.inj h).symm
            simp [hne, Poly.toFn, Poly.zeval]
        have hterm_ft :
            Poly.toFn (MvPolynomial.pderiv (Sum.inl i) ft) w * D i = 0 := by
          by_cases hΛ_ij : Λ j ≤ Λ i
          · rw [hD_van i (le_trans hj_le hΛ_ij), mul_zero]
          · have hΛ_lt : Λ i < Λ j := lt_of_not_ge hΛ_ij
            have hrec_lt : Λ.recip j < Λ.recip i :=
              (wtRecip_lt_wtRecip_iff (Λ.one_le i) (Λ.one_le j)).mpr hΛ_lt
            have hp_hom : MvPolynomial.pderiv (Sum.inl i) ft ∈
                Hclass (fun k => 1 / lam k) (Λ.recip j - Λ.recip i) := by
              rw [hinv_lam]
              exact Poly.IsHomog.pderivZ hft_hom i
            have hp0 : MvPolynomial.pderiv (Sum.inl i) ft = 0 :=
              (weightVars hlam_pos hp_hom).1.1 (by linarith)
            simp [hp0, Poly.toFn, Poly.zeval]
        rw [Poly.toFn_add, add_mul, hterm_z, hterm_ft, zero_add]
    have hD'0 : D' = 0 :=
      hPT.1 (Φ w) μIdx hμIdx_ge D' hD'_mem 0 (Submodule.zero_mem _) hD'_tail
    have hL_comp :
        (fderiv ℂ Φinv (Φ w)).comp (fderiv ℂ Φ w) = ContinuousLinearMap.id ℂ (Cn n) := by
      have hev : Φinv ∘ Φ = id := funext fun y => mapPhiInv_mapPhi B.toBoundaryData Λ.recip L_n y
      have h1 := hΦinv_diff.hasFDerivAt.comp w hΦw_diff.hasFDerivAt
      rw [hev] at h1
      exact h1.unique (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt
    have hD0 : D = 0 := by
      have h := DFunLike.congr_fun hL_comp D
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      change fderiv ℂ Φinv (Φ w) D' = D at h
      rw [hD'0, map_zero] at h
      exact h.symm
    exact sub_eq_zero.mp hD0
  exact ⟨hμ, step1.1, step1.2.2, step3⟩

end Catlin.C84.W3
