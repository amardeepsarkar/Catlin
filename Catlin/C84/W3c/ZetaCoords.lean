import Mathlib
import Catlin.C84.W3c.SliceSystem
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W3c.LmuTangent
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.IndexJ
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W1b.LambdaTriangularProps
import Catlin.Cited.BasisExtension

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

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

private theorem fieldLPrime_zero_eq_zero_of_ne_weight {n : ℕ}
    {Λ : Weight n} (hfin : Λ.IsFinite) {L : VField n} {k j : Fin n}
    (hL : L ∈ HclassVF10 Λ.recip (Λ.recip k)) (hne : Λ j ≠ Λ k) :
    L 0 j = 0 := by
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i := Λ.isFinite_iff_recip_pos.mp hfin
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  rcases hL j with ⟨q, hq_hom, hq_fn⟩
  have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
    rw [hinv_lam]
    exact hq_hom
  have hne_recip : Λ.recip j ≠ Λ.recip k :=
    fun heq => hne (wtRecip_inj (Λ.one_le j) (Λ.one_le k) heq)
  have hq0 : Poly.toFn q 0 = 0 := by
    rcases lt_or_gt_of_ne hne_recip with hlt | hgt
    · have hq_zero : q = 0 := (weightVars hlam_pos hq_hom').1.1 (sub_neg.mpr hlt)
      simp [hq_zero, Poly.toFn, Poly.zeval]
    · exact (weightVars hlam_pos hq_hom').2.2.2.2 (sub_pos.mpr hgt)
  have h0 := congrFun hq_fn 0
  change L 0 j = Poly.toFn q 0 at h0
  rw [h0, hq0]

private theorem coeff_eq_zero_of_recip_lt {n : ℕ}
    {Λ : Weight n} (hfin : Λ.IsFinite) {L : VField n} {k j : Fin n}
    (hL : L ∈ HclassVF10 Λ.recip (Λ.recip k)) (hlt : Λ.recip j < Λ.recip k) (ζ : Cn n) :
    L ζ j = 0 := by
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i := Λ.isFinite_iff_recip_pos.mp hfin
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  rcases hL j with ⟨q, hq_hom, hq_fn⟩
  have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
    rw [hinv_lam]
    exact hq_hom
  have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 (sub_neg.mpr hlt)
  have hζ := congrFun hq_fn ζ
  change L ζ j = Poly.toFn q ζ at hζ
  rw [hζ, hq0]
  simp [Poly.toFn, Poly.zeval]

private theorem coeff_eq_zero_eval_of_weight_eq {n : ℕ}
    {Λ : Weight n} (hfin : Λ.IsFinite) {L : VField n} {k j : Fin n}
    (hL : L ∈ HclassVF10 Λ.recip (Λ.recip k)) (heq : Λ j = Λ k) (ζ : Cn n) :
    L ζ j = L 0 j := by
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i := Λ.isFinite_iff_recip_pos.mp hfin
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  rcases hL j with ⟨q, hq_hom, hq_fn⟩
  have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
    rw [hinv_lam]
    exact hq_hom
  have hsub0 : Λ.recip j - Λ.recip k = 0 := by simp [Weight.recip_apply, heq]
  rcases (weightVars hlam_pos hq_hom').1.2 hsub0 with ⟨c, rfl⟩
  have hζ := congrFun hq_fn ζ
  have h0 := congrFun hq_fn 0
  change L ζ j = Poly.toFn (MvPolynomial.C c) ζ at hζ
  change L 0 j = Poly.toFn (MvPolynomial.C c) 0 at h0
  rw [hζ, h0, Poly.toFn_C, Poly.toFn_C]

private theorem cast_block_apply {n : ℕ} {Λ : Fin n → WithTop ℝ}
    (D : ∀ c : WithTop ℝ, Matrix {j : Fin n // Λ j = c} {j : Fin n // Λ j = c} ℂ)
    {c₁ c₂ : WithTop ℝ} (hc : c₁ = c₂) (a b : Fin n)
    (ha1 : Λ a = c₁) (hb1 : Λ b = c₁) :
    D c₁ ⟨a, ha1⟩ ⟨b, hb1⟩ = D c₂ ⟨a, ha1.trans hc⟩ ⟨b, hb1.trans hc⟩ := by
  subst hc
  rfl

private theorem vector_mem_realTangent_sliceAffineSubspace {n : ℕ} (μ : ℕ) (θ : ℂ)
    {ζ v : Cn n} (hζ : ζ ∈ sliceAffineSubspace μ θ)
    (hv : ∀ j : Fin n, μ - 1 ≤ j.val → v j = 0) :
    v ∈ realTangent (sliceAffineSubspace μ θ) ζ := by
  rintro φ ⟨W, hW_open, hζW, hφW, hφ_van⟩
  let γ : ℝ → Cn n := fun t => ζ + (t : ℂ) • v
  have hγ : HasDerivAt γ v 0 := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 := hid.smul_const v
    simpa [γ, Complex.real_smul] using hsm.const_add ζ
  have hγ_cont : ContinuousAt γ 0 := hγ.continuousAt
  have hγ0 : γ 0 = ζ := by simp [γ]
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ W := hγ_cont.preimage_mem_nhds (by simpa [hγ0] using hW_open.mem_nhds hζW)
  have hmem_slice : ∀ t : ℝ, γ t ∈ sliceAffineSubspace μ θ := by
    intro t
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hvj : v j = 0 := hv j (by omega)
      have hζj : ζ j = θ := hζ.1 j hj
      change (ζ + (t : ℂ) • v) j = θ
      simp [hvj, hζj]
    · have hvj : v j = 0 := hv j (by omega)
      have hζj : ζ j = 0 := hζ.2 j hj
      change (ζ + (t : ℂ) • v) j = 0
      simp [hvj, hζj]
  have hφ_diff : DifferentiableAt ℝ φ ζ :=
    (hφW.contDiffAt (hW_open.mem_nhds hζW)).differentiableAt (by simp)
  have hcomp : HasDerivAt (φ ∘ γ) (fderiv ℝ φ ζ v) 0 := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ ζ) (γ 0) := hγ0.symm ▸ hφ_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have hconst : HasDerivAt (φ ∘ γ) 0 0 := by
    have hev : (φ ∘ γ) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hnhds] with t ht
      exact hφ_van (γ t) ⟨hmem_slice t, ht⟩
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact hcomp.unique hconst

private theorem mapPhi_fderiv_facts {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Φinv := mapPhiInv B.toBoundaryData Λ.recip L_n
    let T₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φ 0
    let S₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φinv 0
    (∀ v : Cn n, S₀ (T₀ v) = v) ∧
    (∀ v : Cn n, T₀ (S₀ v) = v) ∧
    (∀ k : Fin n, k.val ≤ p → T₀ (Cn.e k) = Cn.e k) ∧
    (∀ i : Fin n, i.val < p + 1 → T₀ (Cn.e j₁) i = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val →
      (∀ j : Fin n, j.val < k.val → T₀ (L' k 0) j = 0) ∧ T₀ (L' k 0) k ≠ 0) := by
  intro j₁ L' Φ Φinv T₀ S₀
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
  let J := orbitIdxJ Λ.recip L_n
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
  have hT_e_le : ∀ k : Fin n, k.val ≤ p → T₀ (Cn.e k) = Cn.e k := by
    intro k hk
    have hline : ∀ t : ℂ, Φ (t • (Cn.e k : Cn n)) = t • (Cn.e k : Cn n) := by
      intro t
      apply Cn.ext
      intro m
      by_cases hmJ : m ∈ J
      · exact mapPhi_of_mem B.toBoundaryData Λ.recip L_n hmJ (t • Cn.e k)
      · rw [mapPhi_of_notMem B.toBoundaryData Λ.recip L_n hmJ (t • Cn.e k)]
        have hproj0 : projSubspace J (t • (Cn.e k : Cn n)) = 0 := by
          apply Cn.ext
          intro r
          by_cases hrJ : r ∈ J
          · have hrk : r ≠ k := fun heq => by
              have := hJ_ge r hrJ
              subst heq
              omega
            simp [projSubspace, hrJ, hrk]
          · simp [projSubspace, hrJ]
        have hft_hom : mapPhiPoly B.toBoundaryData Λ.recip L_n m ∈
            Hclass (fun i => 1 / lam i) (Λ.recip m) := by
          rw [hinv_lam]
          exact mapPhiPoly_mem_Hclass B.toBoundaryData Λ.recip L_n hmJ
        have hft0 : Poly.toFn (mapPhiPoly B.toBoundaryData Λ.recip L_n m) 0 = 0 :=
          (weightVars hlam_pos hft_hom).2.2.2.2 (hrecip_pos m)
        rw [hproj0, hft0, add_zero]
    let γ : ℂ → Cn n := fun t => t • (Cn.e k : Cn n)
    have hγ : HasDerivAt γ (Cn.e k : Cn n) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Cn.e k : Cn n)
    have hΦ_at : HasFDerivAt Φ T₀ (γ 0) := by
      simpa [γ] using hΦ0_diff.hasFDerivAt
    have hcomp : HasDerivAt (Φ ∘ γ) (T₀ (Cn.e k)) 0 := hΦ_at.comp_hasDerivAt 0 hγ
    have hcomp_eq : Φ ∘ γ = γ := funext hline
    rw [hcomp_eq] at hcomp
    exact hcomp.unique hγ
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
  obtain ⟨_, _, _, _, _, _, _, hNF_L⟩ :=
    normalForm hT.hv B Λ hT.inGammaNV hT.isStandard hT.isHomog hT.isNormalized
      hT.commutator_eq hT.isPsh
  have hv_diag : ∀ k : Fin n, p + 1 ≤ k.val →
      (∀ j : Fin n, j.val < k.val → T₀ (L' k 0) j = 0) ∧ T₀ (L' k 0) k ≠ 0 := by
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
      have hvk : T₀ (L' k 0) = B.L k 0 := by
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
      have hvk : T₀ (L' k 0) = Cn.e ⟨n - 1, hT.hv⟩ := by
        rw [hLk0, hTS_apply, hLn.L_zero]
      rw [hvk, ← hk_last]
      refine ⟨fun j hjk => ?_, by simp⟩
      have hne : j ≠ k := fun heq => by subst heq; omega
      simp [hne]
  exact ⟨hST_apply, hTS_apply, hT_e_le, hT_e_lt, hv_diag⟩

end Helpers

/-- [c84:aux:W3-zeta] Weight-block-diagonal linear change of coordinates `Ψ(ζ) = A ζ ∈ 𝒦(Λ)` (`A ∈ GL_n(ℂ)`) triangularizing `L''_k = (dΨ⁻¹) L'_k` (`2 ≤ k ≤ μ - 1`) tangent to each slice `ℂ^{μ-1}_θ` and mapping `(0, …, 0, θ, 0, …, 0)` to `i θ e_{j_1} ∈ R` (in `T` iff `θ ∈ ℝ`). -/
theorem zetaCoords {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let μ := defMu p L' j₁
    let ValidMatrix : Matrix (Fin n) (Fin n) ℂ → Prop := fun A =>
      IsUnit A ∧
      (∀ k : Fin n, k.val ≤ p → ∀ j : Fin n, A j k = (Cn.e k : Cn n) j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ → ∀ j : Fin n, A j k = L' k 0 j) ∧
      (∀ k : Fin n, k.val + 1 = μ → ∀ j : Fin n, A j k = (Complex.I • (Cn.e j₁ : Cn n)) j) ∧
      LambdaBlockDiag Λ A
    (∃ A : Matrix (Fin n) (Fin n) ℂ, ValidMatrix A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, ValidMatrix A →
      let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
      let L'' : Fin n → VField n := fun k => VField.pullback Ψ (L' k)
      Ψ ∈ Λ.kmaps ∧
      ((∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ →
          ∃ dCoeff : Fin n → Cn n → ℂ,
            ∀ ζ : Cn n,
              L'' k ζ =
                Cn.e k +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ k),
                    dCoeff j ζ • Cn.e j) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
          ∃ dCoeff : Fin n → Cn n → ℂ,
            ∀ ζ : Cn n,
              L'' k ζ =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ p),
                  dCoeff j ζ • Cn.e j)) ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val + 1 < μ →
        IsSliceTangent μ (L'' k) ∧
        ∀ (θ : ℂ), ∀ ζ ∈ sliceAffineSubspace μ θ,
          L'' k ζ ∈ crTangent (sliceAffineSubspace μ θ) ζ) ∧
      (∀ θ : ℂ,
        Ψ (sliceOrigin μ θ) = (Complex.I * θ) • Cn.e j₁ ∧
        Ψ (sliceOrigin μ θ) ∈ axisR Λ.recip L_n ∧
        (Ψ (sliceOrigin μ θ) ∈ curveT B.toBoundaryData Λ.recip L_n ↔ θ.im = 0))) := by
  intro j₁ L' μ ValidMatrix
  let col : Fin n → Cn n := fun k =>
    if k.val ≤ p then (Cn.e k : Cn n)
    else if k.val + 1 < μ then L' k 0
    else Complex.I • (Cn.e j₁ : Cn n)
  have hBp := Bprime B Λ hT L_n hLn hm
  have hL'_homog : ∀ k : Fin n, 1 ≤ k.val → L' k ∈ HclassVF10 Λ.recip (Λ.recip k) := hBp.1.2.2.1
  -- Step 1: Independence of the first `μ` columns (`e_1, …, e_{p+1}`, `L'_{p+2}(0), …, L'_{μ-1}(0)`, `i e_{j_1}`).
  have step1 :
      p + 3 ≤ μ ∧
      μ ≤ n ∧
      (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L' ∧
      LinearIndependent ℂ (fun k : {k : Fin n // k.val < μ} => col k.1) := by
    have hNu := existsNu B Λ hT L_n hLn hm
    have hp3 : p + 3 ≤ μ := hNu.1
    have hμn : μ ≤ n := hNu.2.1
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    let Φinv := mapPhiInv B.toBoundaryData Λ.recip L_n
    let T₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φ 0
    let S₀ : Cn n →L[ℂ] Cn n := fderiv ℂ Φinv 0
    obtain ⟨hST_apply, _, hT_e_le, hT_e_lt, hv_diag⟩ :=
      mapPhi_fderiv_facts B Λ hT L_n hLn hm
    let v : Fin n → Cn n := fun k => T₀ (L' k 0)
    have hu_span : T₀ (Cn.e j₁) ∈
        Submodule.span ℂ ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val}) :=
      upper_tri_span hv_diag (n - (p + 1)) (p + 1) le_rfl rfl (T₀ (Cn.e j₁)) hT_e_lt
    have hmem_span : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L' := by
      have hmap : S₀.toLinearMap (T₀ (Cn.e j₁)) ∈
          (Submodule.span ℂ ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val})).map S₀.toLinearMap :=
        Submodule.mem_map_of_mem hu_span
      rw [Submodule.map_span, show S₀.toLinearMap (T₀ (Cn.e j₁)) = Cn.e j₁ from hST_apply (Cn.e j₁)] at hmap
      have himg : ⇑S₀.toLinearMap '' ((fun k : Fin n => v k) '' {k : Fin n | p + 1 ≤ k.val}) =
          (fun k : Fin n => L' k 0) '' (↑(fieldZeroFinset n p n) : Set (Fin n)) := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_fieldZeroFinset_iff]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨k, ⟨hk, k.isLt⟩, (hST_apply (L' k 0)).symm⟩
        · rintro ⟨k, ⟨hk, _⟩, rfl⟩
          exact ⟨v k, ⟨k, hk, rfl⟩, hST_apply (L' k 0)⟩
      rwa [himg] at hmap
    have hlin : LinearIndependent ℂ (fun k : {k : Fin n // k.val < μ} => col k.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let μIdx : {k : Fin n // k.val < μ} := ⟨⟨μ - 1, by omega⟩, by dsimp; omega⟩
      have hcol_le : ∀ k : {k : Fin n // k.val < μ}, k.1.val ≤ p → col k.1 = Cn.e k.1 := by
        intro k hk
        simp [col, hk]
      have hcol_mid : ∀ k : {k : Fin n // k.val < μ}, p + 1 ≤ k.1.val → k.1.val + 1 < μ →
          col k.1 = L' k.1 0 := by
        intro k hk1 hk2
        have hnot : ¬ k.1.val ≤ p := by omega
        simp [col, hnot, hk2]
      have hcol_top : col μIdx.1 = Complex.I • (Cn.e j₁ : Cn n) := by
        have hnot1 : ¬ μIdx.1.val ≤ p := by dsimp [μIdx]; omega
        have hnot2 : ¬ μIdx.1.val + 1 < μ := by dsimp [μIdx]; omega
        simp [col, hnot1, hnot2]
      have hc_top : c μIdx = 0 := by
        by_contra hne
        have ha : -(c μIdx * Complex.I) ≠ 0 := by
          simp [hne, Complex.I_ne_zero]
        have hsum_split := Finset.add_sum_erase Finset.univ
          (fun k : {k : Fin n // k.val < μ} => c k • col k.1) (Finset.mem_univ μIdx)
        rw [hc, hcol_top, smul_smul] at hsum_split
        have he_eq : (Cn.e j₁ : Cn n) =
            ∑ k ∈ Finset.univ.erase μIdx, ((-(c μIdx * Complex.I))⁻¹ * c k) • col k.1 := by
          have h1 : (-(c μIdx * Complex.I)) • (Cn.e j₁ : Cn n) =
              ∑ k ∈ Finset.univ.erase μIdx, c k • col k.1 := by
            rw [neg_smul]
            exact (eq_neg_of_add_eq_zero_right hsum_split).symm
          calc (Cn.e j₁ : Cn n)
              = (-(c μIdx * Complex.I))⁻¹ • ((-(c μIdx * Complex.I)) • (Cn.e j₁ : Cn n)) := by
                  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
            _ = (-(c μIdx * Complex.I))⁻¹ • ∑ k ∈ Finset.univ.erase μIdx, c k • col k.1 := by
                  rw [h1]
            _ = ∑ k ∈ Finset.univ.erase μIdx, ((-(c μIdx * Complex.I))⁻¹ * c k) • col k.1 := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [smul_smul]
        have hTe_eq : T₀ (Cn.e j₁) =
            ∑ k ∈ Finset.univ.erase μIdx, ((-(c μIdx * Complex.I))⁻¹ * c k) • T₀ (col k.1) := by
          rw [he_eq, map_sum]
          refine Finset.sum_congr rfl fun k _ => map_smul T₀ _ _
        have hc_le_zero : ∀ k : {k : Fin n // k.val < μ}, k.1.val ≤ p → c k = 0 := by
          intro k hk
          have hk_ne : k ≠ μIdx := fun heq => by
            have := congrArg (fun x : {x : Fin n // x.val < μ} => x.1.val) heq
            dsimp [μIdx] at this
            omega
          have h0 : T₀ (Cn.e j₁) k.1 = 0 := hT_e_lt k.1 (by omega)
          rw [hTe_eq] at h0
          change (∑ m ∈ Finset.univ.erase μIdx,
            ((-(c μIdx * Complex.I))⁻¹ * c m) • T₀ (col m.1)) k.1 = 0 at h0
          rw [cn_sum_apply] at h0
          have hterm : ∀ m ∈ Finset.univ.erase μIdx,
              (((-(c μIdx * Complex.I))⁻¹ * c m) • T₀ (col m.1)) k.1 =
                if m = k then (-(c μIdx * Complex.I))⁻¹ * c k else 0 := by
            intro m hm
            by_cases hm_le : m.1.val ≤ p
            · rw [hcol_le m hm_le, hT_e_le m.1 hm_le]
              by_cases hmk : m = k
              · subst hmk; simp
              · have hne_idx : m.1 ≠ k.1 := fun h => hmk (Subtype.ext h)
                simp [hmk, hne_idx.symm]
            · have hm1 : p + 1 ≤ m.1.val := by omega
              have hm_ne : m ≠ μIdx := (Finset.mem_erase.mp hm).1
              have hm2 : m.1.val + 1 < μ := by
                have := m.2
                have hm_val_ne : m.1.val ≠ μ - 1 := fun hv => hm_ne (Subtype.ext (Fin.ext hv))
                omega
              rw [hcol_mid m hm1 hm2]
              have hv0 : (T₀ (L' m.1 0)).ofLp k.1 = 0 := (hv_diag m.1 hm1).1 k.1 (by omega)
              have hmk : m ≠ k := fun h => by subst h; omega
              simp only [hmk, ↓reduceIte]
              change (-(c μIdx * Complex.I))⁻¹ * c m * (T₀ (L' m.1 0)).ofLp k.1 = 0
              rw [hv0, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
          have hk_mem : k ∈ Finset.univ.erase μIdx := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
          simp only [hk_mem, ↓reduceIte, mul_eq_zero, inv_eq_zero] at h0
          rcases h0 with ha0 | hck0
          · exact absurd ha0 ha
          · exact hck0
        have hmem_prev : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p (μ - 1) L' := by
          refine mem_fieldZeroSpan_iff.mpr ⟨fun i =>
            if hi : p + 1 ≤ i.val ∧ i.val + 1 < μ then
              (-(c μIdx * Complex.I))⁻¹ * c ⟨i, by omega⟩
            else 0, fun i hi => ?_, ?_⟩
          · rw [mem_fieldZeroFinset_sub_one_iff] at hi
            simp only [hi, ↓reduceDIte]
          · rw [he_eq]
            have hsplit_col : ∑ k ∈ Finset.univ.erase μIdx,
                ((-(c μIdx * Complex.I))⁻¹ * c k) • col k.1 =
                ∑ k ∈ Finset.univ.filter (fun k : {k : Fin n // k.val < μ} =>
                  p + 1 ≤ k.1.val ∧ k.1.val + 1 < μ),
                  ((-(c μIdx * Complex.I))⁻¹ * c k) • L' k.1 0 := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase μIdx)
                (fun k : {k : Fin n // k.val < μ} => p + 1 ≤ k.1.val ∧ k.1.val + 1 < μ)]
              have hzero_le : ∑ k ∈ (Finset.univ.erase μIdx).filter
                  (fun k : {k : Fin n // k.val < μ} => ¬ (p + 1 ≤ k.1.val ∧ k.1.val + 1 < μ)),
                  ((-(c μIdx * Complex.I))⁻¹ * c k) • col k.1 = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                rw [Finset.mem_filter, Finset.mem_erase] at hk
                have hk_ne : k ≠ μIdx := hk.1.1
                have hk_val_ne : k.1.val ≠ μ - 1 := fun hv => hk_ne (Subtype.ext (Fin.ext hv))
                have hk_lt : k.1.val + 1 < μ := by have := k.2; omega
                have hk_le : k.1.val ≤ p := by omega
                simp [hc_le_zero k hk_le]
              rw [hzero_le, add_zero]
              have hf_eq : (Finset.univ.erase μIdx).filter
                  (fun k : {k : Fin n // k.val < μ} => p + 1 ≤ k.1.val ∧ k.1.val + 1 < μ) =
                  Finset.univ.filter
                  (fun k : {k : Fin n // k.val < μ} => p + 1 ≤ k.1.val ∧ k.1.val + 1 < μ) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
                constructor
                · intro h; exact h.2
                · intro h
                  refine ⟨fun heq => ?_, h⟩
                  have := congrArg (fun x : {x : Fin n // x.val < μ} => x.1.val) heq
                  dsimp [μIdx] at this
                  omega
              rw [hf_eq]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_filter] at hk
              rw [hcol_mid k hk.2.1 hk.2.2]
            rw [hsplit_col]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : Fin n => p + 1 ≤ i.val ∧ i.val + 1 < μ)]
            have hnot_zero : ∑ i ∈ Finset.univ.filter
                (fun i : Fin n => ¬ (p + 1 ≤ i.val ∧ i.val + 1 < μ)),
                (if hi : p + 1 ≤ i.val ∧ i.val + 1 < μ then
                  (-(c μIdx * Complex.I))⁻¹ * c ⟨i, by omega⟩
                else 0) • L' i 0 = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_filter] at hi
              simp only [hi.2, ↓reduceDIte, zero_smul]
            rw [hnot_zero, add_zero]
            refine Finset.sum_bij (fun i hi => ⟨i, by
                rw [Finset.mem_filter] at hi; omega⟩)
              (fun i hi => by
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _, hi.2⟩)
              (fun i₁ _ i₂ _ h => by
                simpa using congrArg Subtype.val h)
              (fun k hk => by
                rw [Finset.mem_filter] at hk
                exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, Subtype.ext rfl⟩)
              (fun i hi => by
                rw [Finset.mem_filter] at hi
                dsimp only
                split_ifs with h
                · rfl
                · exact absurd hi.2 h)
        exact notMem_fieldZeroSpan_of_lt_defMu (by omega : μ - 1 < μ) hmem_prev
      have hc_erase : ∑ k ∈ Finset.univ.erase μIdx, c k • col k.1 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k : {k : Fin n // k.val < μ} => c k • col k.1) (Finset.mem_univ μIdx)
        rw [hc, hc_top, zero_smul, zero_add] at hsplit
        exact hsplit
      have hT_erase : ∑ k ∈ Finset.univ.erase μIdx, c k • T₀ (col k.1) = 0 := by
        have h1 := congrArg T₀ hc_erase
        rw [map_sum, map_zero] at h1
        simpa [map_smul] using h1
      have hc_le : ∀ k : {k : Fin n // k.val < μ}, k.1.val ≤ p → c k = 0 := by
        intro k hk
        have hk_ne : k ≠ μIdx := fun heq => by
          have := congrArg (fun x : {x : Fin n // x.val < μ} => x.1.val) heq
          dsimp [μIdx] at this
          omega
        have h0 := congrArg (fun w : Cn n => w k.1) hT_erase
        rw [cn_sum_apply] at h0
        change (∑ x ∈ Finset.univ.erase μIdx, (c x • T₀ (col x.1)) k.1) = 0 at h0
        have hterm : ∀ m ∈ Finset.univ.erase μIdx,
            (c m • T₀ (col m.1)) k.1 = if m = k then c k else 0 := by
          intro m hm
          by_cases hm_le : m.1.val ≤ p
          · rw [hcol_le m hm_le, hT_e_le m.1 hm_le]
            by_cases hmk : m = k
            · subst hmk; simp
            · have hne_idx : m.1 ≠ k.1 := fun h => hmk (Subtype.ext h)
              simp [hmk, hne_idx.symm]
          · have hm1 : p + 1 ≤ m.1.val := by omega
            have hm_ne : m ≠ μIdx := (Finset.mem_erase.mp hm).1
            have hm2 : m.1.val + 1 < μ := by
              have := m.2
              have hv : m.1.val ≠ μ - 1 := fun hv => hm_ne (Subtype.ext (Fin.ext hv))
              omega
            rw [hcol_mid m hm1 hm2]
            have hv0 : (T₀ (L' m.1 0)).ofLp k.1 = 0 := (hv_diag m.1 hm1).1 k.1 (by omega)
            have hmk : m ≠ k := fun h => by subst h; omega
            simp only [hmk, ↓reduceIte]
            change c m * (T₀ (L' m.1 0)).ofLp k.1 = 0
            rw [hv0, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
        have hk_mem : k ∈ Finset.univ.erase μIdx := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
        simpa [hk_mem] using h0
      have hc_strong : ∀ m : ℕ, ∀ k : {k : Fin n // k.val < μ}, k.1.val = m → c k = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro k hkm
          by_cases hkp : k.1.val ≤ p
          · exact hc_le k hkp
          · by_cases hk_top : k = μIdx
            · rw [hk_top]; exact hc_top
            · have hk1 : p + 1 ≤ k.1.val := by omega
              have h0 := congrArg (fun w : Cn n => w k.1) hT_erase
              rw [cn_sum_apply] at h0
              change (∑ x ∈ Finset.univ.erase μIdx, (c x • T₀ (col x.1)) k.1) = 0 at h0
              have hterm : ∀ r ∈ Finset.univ.erase μIdx,
                  (c r • T₀ (col r.1)) k.1 = if r = k then c k * v k.1 k.1 else 0 := by
                intro r hr
                by_cases hr_le : r.1.val ≤ p
                · have hrk : r ≠ k := fun h => by subst h; omega
                  simp [hrk, hc_le r hr_le]
                · have hr1 : p + 1 ≤ r.1.val := by omega
                  have hr_ne : r ≠ μIdx := (Finset.mem_erase.mp hr).1
                  have hr2 : r.1.val + 1 < μ := by
                    have := r.2
                    have hv : r.1.val ≠ μ - 1 := fun hv => hr_ne (Subtype.ext (Fin.ext hv))
                    omega
                  rcases lt_trichotomy r.1.val k.1.val with hlt | heq | hgt
                  · have hrk : r ≠ k := fun h => by subst h; omega
                    simp [hrk, ih r.1.val (by omega) r rfl]
                  · have hrk : r = k := Subtype.ext (Fin.ext heq)
                    subst hrk
                    rw [hcol_mid r hr1 hr2]
                    simp [v]
                  · have hrk : r ≠ k := fun h => by subst h; omega
                    rw [hcol_mid r hr1 hr2]
                    have hv0 : (T₀ (L' r.1 0)).ofLp k.1 = 0 := (hv_diag r.1 hr1).1 k.1 hgt
                    simp only [hrk, ↓reduceIte]
                    change c r * (T₀ (L' r.1 0)).ofLp k.1 = 0
                    rw [hv0, mul_zero]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
              have hk_mem : k ∈ Finset.univ.erase μIdx :=
                Finset.mem_erase.mpr ⟨hk_top, Finset.mem_univ k⟩
              simp only [hk_mem, ↓reduceIte, mul_eq_zero] at h0
              exact h0.resolve_right (hv_diag k.1 hk1).2
      intro k
      exact hc_strong k.1.val k rfl
    exact ⟨hp3, hμn, hmem_span, hlin⟩
  -- Step 2: Weight condition for `k ≤ μ` (in particular `λ_μ = λ_{j_1}`).
  have step2 :
      (∀ k : Fin n, k.val + 1 = μ → Λ k = Λ j₁) ∧
      (∀ k : {k : Fin n // k.val < μ}, ∀ j : Fin n, Λ j ≠ Λ k.1 → col k.1 j = 0) := by
    have hL'_weight : ∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, Λ j ≠ Λ k → L' k 0 j = 0 := by
      intro k hk1 j hne
      exact fieldLPrime_zero_eq_zero_of_ne_weight hT.isStandard.isFinite
        (hL'_homog k (by omega)) hne
    have hΛ_mu : ∀ k : Fin n, k.val + 1 = μ → Λ k = Λ j₁ := by
      intro k hk_eq
      by_contra hne
      let d := defMuCoeff p L' j₁
      have hsum : (Cn.e j₁ : Cn n) =
          ∑ i ∈ fieldZeroFinset n p μ, d i • L' i 0 :=
        eq_sum_finset_defMuCoeff step1.2.2.1
      let d' : Fin n → ℂ := fun i =>
        if i ∈ fieldZeroFinset n p μ ∧ Λ i = Λ j₁ then d i else 0
      have he_eq : (Cn.e j₁ : Cn n) = ∑ i : Fin n, d' i • L' i 0 := by
        apply Cn.ext
        intro j
        rw [cn_sum_apply]
        by_cases hj : Λ j = Λ j₁
        · have hsum_j := congrArg (fun w : Cn n => w j) hsum
          rw [cn_sum_apply] at hsum_j
          rw [hsum_j]
          rw [← Finset.sum_subset (Finset.subset_univ (fieldZeroFinset n p μ))
            (fun i _ hi => by
              simp only [d', hi, false_and, ↓reduceIte, zero_smul]
              rfl)]
          refine Finset.sum_congr rfl fun i hi => ?_
          by_cases hiΛ : Λ i = Λ j₁
          · simp only [d', hi, hiΛ, and_self, ↓reduceIte]
          · have hij : Λ j ≠ Λ i := fun h => hiΛ (h.symm.trans hj)
            have hi1 : p + 1 ≤ i.val := (mem_fieldZeroFinset_iff.mp hi).1
            simp only [d', hiΛ, and_false, ↓reduceIte, zero_smul]
            change d i * (L' i 0).ofLp j = (0 : Cn n).ofLp j
            rw [hL'_weight i hi1 j hij, mul_zero]
            rfl
        · have he0 : (Cn.e j₁ : Cn n) j = 0 := by
            have hne_idx : j ≠ j₁ := fun h => hj (h ▸ rfl)
            simp [hne_idx]
          rw [he0]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ fieldZeroFinset n p μ ∧ Λ i = Λ j₁
          · have hij : Λ j ≠ Λ i := fun h => hj (h.trans hi.2)
            have hi1 : p + 1 ≤ i.val := (mem_fieldZeroFinset_iff.mp hi.1).1
            dsimp [d']
            split_ifs
            change d i * (L' i 0).ofLp j = 0
            rw [hL'_weight i hi1 j hij, mul_zero]
          · simp only [d', hi, ↓reduceIte, zero_smul, PiLp.zero_apply]
      have hmem_prev : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p (μ - 1) L' := by
        refine mem_fieldZeroSpan_iff.mpr ⟨d', fun i hi => ?_, he_eq⟩
        rw [mem_fieldZeroFinset_sub_one_iff] at hi
        by_cases hmem : i ∈ fieldZeroFinset n p μ ∧ Λ i = Λ j₁
        · have hi_lt_mu : i.val < μ := (mem_fieldZeroFinset_iff.mp hmem.1).2
          have hi_ge1 : p + 1 ≤ i.val := (mem_fieldZeroFinset_iff.mp hmem.1).1
          have hi_val_eq : i.val + 1 = μ := by omega
          have hi_eq_k : i = k := Fin.ext (by omega)
          exfalso
          exact hne (hi_eq_k ▸ hmem.2)
        · simp only [d', hmem, ↓reduceIte]
      exact notMem_fieldZeroSpan_of_lt_defMu (by omega : μ - 1 < μ) hmem_prev
    refine ⟨hΛ_mu, fun k j hne => ?_⟩
    by_cases hkp : k.1.val ≤ p
    · have hjk : j ≠ k.1 := fun h => hne (h ▸ rfl)
      simp [col, hkp, hjk]
    · by_cases hk_lt : k.1.val + 1 < μ
      · simp only [col, hkp, ↓reduceIte, hk_lt]
        exact hL'_weight k.1 (by omega) j hne
      · have hk_eq : k.1.val + 1 = μ := by
          have := k.2
          omega
        have hj_ne : j ≠ j₁ := fun h => hne (by rw [h, hΛ_mu k.1 hk_eq])
        simp [col, hkp, hk_lt, hj_ne]
  -- Step 3: Completion by weight block to `A ∈ GL_n(ℂ)` satisfying `ValidMatrix A`.
  have step3 : ∃ A : Matrix (Fin n) (Fin n) ℂ, ValidMatrix A := by
    classical
    have hd_lin : ∀ c : WithTop ℝ,
        LinearIndependent ℂ
          (fun k : {k : {j : Fin n // Λ j = c} // k.1.val < μ} =>
            fun j : {j : Fin n // Λ j = c} => col k.1.1 j.1) := by
      intro c
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let a' : {k : Fin n // k.val < μ} → ℂ := fun k =>
        if hk : Λ k.1 = c then a ⟨⟨k.1, hk⟩, k.2⟩ else 0
      have hsum_col : ∑ k : {k : Fin n // k.val < μ}, a' k • col k.1 = 0 := by
        apply Cn.ext
        intro j
        rw [cn_sum_apply]
        change (∑ k : {k : Fin n // k.val < μ}, (a' k • col k.1) j) = 0
        by_cases hj : Λ j = c
        · have haj := congrFun ha ⟨j, hj⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at haj
          rw [← haj, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : {k : Fin n // k.val < μ} => Λ k.1 = c)]
          have hnot : ∑ k ∈ Finset.univ.filter (fun k : {k : Fin n // k.val < μ} => Λ k.1 ≠ c),
              (a' k • col k.1) j = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_filter] at hk
            simp only [a', hk.2, ↓reduceDIte, zero_smul, PiLp.zero_apply]
          rw [hnot, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, k.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ h => Subtype.ext (congrArg (fun x => x.1.1) h))
            (fun k _ => ⟨⟨k.1.1, k.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.1.2⟩, Subtype.ext (Subtype.ext rfl)⟩)
            (fun k hk => ?_)
          have hkc : Λ k.1 = c := (Finset.mem_filter.mp hk).2
          simp only [a', hkc, ↓reduceDIte]
          rfl
        · refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : Λ k.1 = c
          · have hne : Λ j ≠ Λ k.1 := fun h => hj (h.trans hk)
            simp [step2.2 k j hne]
          · simp only [a', hk, ↓reduceDIte, zero_smul, PiLp.zero_apply]
      have ha' := (Fintype.linearIndependent_iff.mp step1.2.2.2) a' hsum_col
      intro k
      have hk' := ha' ⟨k.1.1, k.2⟩
      simpa [a', k.1.2] using hk'
    let D : ∀ c : WithTop ℝ,
        Matrix {j : Fin n // Λ j = c} {j : Fin n // Λ j = c} ℂ := fun c =>
      Classical.choose (Classical.choose_spec
        (Catlin.Cited.basisExtension_block
          (fun k : {j : Fin n // Λ j = c} => k.1.val < μ) (hd_lin c)))
    have hD_spec : ∀ c : WithTop ℝ,
        IsUnit (D c) ∧
        (∀ (k : {j : Fin n // Λ j = c}) (hk : k.1.val < μ),
          D c k = fun j => col k.1 j.1) := by
      intro c
      have hsp := Classical.choose_spec (Classical.choose_spec
        (Catlin.Cited.basisExtension_block
          (fun k : {j : Fin n // Λ j = c} => k.1.val < μ) (hd_lin c)))
      exact ⟨hsp.2.2.1, hsp.2.2.2.1⟩
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
      if h : Λ j = Λ k then D (Λ k) ⟨k, rfl⟩ ⟨j, h⟩ else 0
    let Bmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
      if h : Λ j = Λ k then (D (Λ k))⁻¹ ⟨k, rfl⟩ ⟨j, h⟩ else 0
    have hD_mul_inv : ∀ c : WithTop ℝ, D c * (D c)⁻¹ = 1 := fun c =>
      Matrix.mul_nonsing_inv (D c) ((Matrix.isUnit_iff_isUnit_det _).mp (hD_spec c).1)
    have hD_inv_mul : ∀ c : WithTop ℝ, (D c)⁻¹ * D c = 1 := fun c =>
      Matrix.nonsing_inv_mul (D c) ((Matrix.isUnit_iff_isUnit_det _).mp (hD_spec c).1)
    have hAB : A * Bmat = 1 := by
      ext i l
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hil : Λ i = Λ l
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => Λ k = Λ l)]
        have hnot : ∑ k ∈ Finset.univ.filter (fun k : Fin n => Λ k ≠ Λ l), A i k * Bmat k l = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_filter] at hk
          simp [Bmat, hk.2]
        rw [hnot, add_zero]
        have hsum_sub :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => Λ k = Λ l), A i k * Bmat k l =
              ∑ k : {k : Fin n // Λ k = Λ l},
                (D (Λ l))⁻¹ ⟨l, rfl⟩ k * D (Λ l) k ⟨i, hil⟩ := by
          refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩)
            (fun k hk => ?_)
          have hkl : Λ k = Λ l := (Finset.mem_filter.mp hk).2
          have hik : Λ i = Λ k := hil.trans hkl.symm
          simp only [A, Bmat, Matrix.of_apply, hik, hkl, ↓reduceDIte]
          rw [cast_block_apply D hkl k i rfl hik, mul_comm]
        rw [hsum_sub]
        have hmul := congrArg (fun M : Matrix _ _ ℂ => M ⟨l, rfl⟩ ⟨i, hil⟩) (hD_inv_mul (Λ l))
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        rw [hmul]
        by_cases h_eq : l = i
        · subst h_eq; simp
        · have hne_sub : (⟨l, rfl⟩ : {j : Fin n // Λ j = Λ l}) ≠ ⟨i, hil⟩ :=
            fun h => h_eq (congrArg Subtype.val h)
          simp [hne_sub, Ne.symm h_eq]
      · have hne : i ≠ l := fun h => hil (h ▸ rfl)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : Λ i = Λ k
        · have hkl : Λ k ≠ Λ l := fun h => hil (hik.trans h)
          simp [Bmat, hkl]
        · simp [A, hik]
    have hBA : Bmat * A = 1 := by
      ext i l
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hil : Λ i = Λ l
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => Λ k = Λ l)]
        have hnot : ∑ k ∈ Finset.univ.filter (fun k : Fin n => Λ k ≠ Λ l), Bmat i k * A k l = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_filter] at hk
          simp [A, hk.2]
        rw [hnot, add_zero]
        have hsum_sub :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => Λ k = Λ l), Bmat i k * A k l =
              ∑ k : {k : Fin n // Λ k = Λ l},
                D (Λ l) ⟨l, rfl⟩ k * (D (Λ l))⁻¹ k ⟨i, hil⟩ := by
          refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩)
            (fun k hk => ?_)
          have hkl : Λ k = Λ l := (Finset.mem_filter.mp hk).2
          have hik : Λ i = Λ k := hil.trans hkl.symm
          simp only [A, Bmat, Matrix.of_apply, hik, hkl, ↓reduceDIte]
          rw [cast_block_apply (fun c => (D c)⁻¹) hkl k i rfl hik, mul_comm]
        rw [hsum_sub]
        have hmul := congrArg (fun M : Matrix _ _ ℂ => M ⟨l, rfl⟩ ⟨i, hil⟩) (hD_mul_inv (Λ l))
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        rw [hmul]
        by_cases h_eq : l = i
        · subst h_eq; simp
        · have hne_sub : (⟨l, rfl⟩ : {j : Fin n // Λ j = Λ l}) ≠ ⟨i, hil⟩ :=
            fun h => h_eq (congrArg Subtype.val h)
          simp [hne_sub, Ne.symm h_eq]
      · have hne : i ≠ l := fun h => hil (h ▸ rfl)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : Λ i = Λ k
        · have hkl : Λ k ≠ Λ l := fun h => hil (hik.trans h)
          simp [A, hkl]
        · simp [Bmat, hik]
    have hA_col : ∀ k : Fin n, k.val < μ → ∀ j : Fin n, A j k = col k j := by
      intro k hk j
      by_cases hjk : Λ j = Λ k
      · simp only [A, Matrix.of_apply, hjk, ↓reduceDIte]
        have hrow := congrFun ((hD_spec (Λ k)).2 ⟨k, rfl⟩ hk) ⟨j, hjk⟩
        simpa using hrow
      · simp only [A, Matrix.of_apply, hjk, ↓reduceDIte]
        exact (step2.2 ⟨k, hk⟩ j hjk).symm
    refine ⟨A, ⟨⟨A, Bmat, hAB, hBA⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro k hk j
      rw [hA_col k (by omega) j]
      simp [col, hk]
    · intro k hk1 hk2 j
      rw [hA_col k (by omega) j]
      have hnot : ¬ k.val ≤ p := by omega
      simp [col, hnot, hk2]
    · intro k hk j
      rw [hA_col k (by omega) j]
      have hnot1 : ¬ k.val ≤ p := by omega
      have hnot2 : ¬ k.val + 1 < μ := by omega
      simp [col, hnot1, hnot2]
    · intro j k hjk
      simp only [A, Matrix.of_apply, hjk.symm, ↓reduceDIte]
  -- Step 4: `Ψ ∈ 𝒦(Λ)` and part (a) (triangular form of `L''_k` for `2 ≤ k ≤ μ - 1`).
  have step4 :
      ∀ A : Matrix (Fin n) (Fin n) ℂ, ValidMatrix A →
        let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
        let L'' : Fin n → VField n := fun k => VField.pullback Ψ (L' k)
        Ψ ∈ Λ.kmaps ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ →
          ∃ dCoeff : Fin n → Cn n → ℂ,
            ∀ ζ : Cn n,
              L'' k ζ =
                Cn.e k +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ k),
                    dCoeff j ζ • Cn.e j) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
          ∃ dCoeff : Fin n → Cn n → ℂ,
            ∀ ζ : Cn n,
              L'' k ζ =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ p),
                  dCoeff j ζ • Cn.e j) := by
    intro A ⟨hA_unit, _, hA_mid, _, hA_bd⟩ Ψ L''
    have hKmaps : Ψ ∈ Λ.kmaps :=
      psiMap_mem_Kmaps hA_unit ((lambdaBlockDiag_iff_recip Λ A).mp hA_bd)
    have hProps := LambdaTriangular.props Λ
    have hAinv_bd : LambdaBlockDiag Λ A⁻¹ := (hProps.1.2.2 A hA_unit).2 hA_bd
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hAinv_unit : IsUnit A⁻¹ := ⟨⟨A⁻¹, A, hAinvA, hAAinv⟩, rfl⟩
    have hAinv_det : IsUnit A⁻¹.det := (Matrix.isUnit_iff_isUnit_det A⁻¹).mp hAinv_unit
    have hAinv_inv : (A⁻¹)⁻¹ = A := by
      calc (A⁻¹)⁻¹ = (A * A⁻¹) * (A⁻¹)⁻¹ := by rw [hAAinv, one_mul]
        _ = A * (A⁻¹ * (A⁻¹)⁻¹) := Matrix.mul_assoc A A⁻¹ (A⁻¹)⁻¹
        _ = A := by rw [Matrix.mul_nonsing_inv A⁻¹ hAinv_det, mul_one]
    have hL''_homog : ∀ k : Fin n, 1 ≤ k.val → L'' k ∈ HclassVF10 Λ.recip (Λ.recip k) := by
      intro k hk1
      have h1 : VField.pullback (psiMap (A⁻¹)⁻¹) (L' k) ∈ HclassVF10 Λ.recip (Λ.recip k) :=
        (hProps.2.2 A⁻¹ hAinv_unit).2.2 hAinv_bd (Λ.recip k) (L' k) (hL'_homog k hk1)
      rw [hAinv_inv] at h1
      exact h1
    have hLeft : ∀ w : Cn n, psiMap A (psiMap A⁻¹ w) = w := fun w => by
      rw [← psiMap_mul, hAAinv, psiMap_one]
    have hRight : ∀ z : Cn n, psiMap A⁻¹ (psiMap A z) = z := fun z => by
      rw [← psiMap_mul, hAinvA, psiMap_one]
    have hL''_at_zero : ∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ → L'' k 0 = Cn.e k := by
      intro k hk1 hk2
      have hpb := VField.pullback_eq_of_inv isOpen_univ isOpen_univ
        (differentiable_psiMap A).differentiableOn
        (differentiable_psiMap A⁻¹).differentiableOn
        (Set.mapsTo_univ _ _)
        (fun y _ => hRight y)
        (fun z _ => hLeft z)
        (L' k) (Set.mem_univ 0)
      change L'' k 0 = fderiv ℂ (psiMap A⁻¹) (psiMap A 0) (L' k (psiMap A 0)) at hpb
      have hA0 : psiMap A 0 = 0 := by
        apply Cn.ext; intro j; simp [psiMap]
      let L_inv : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap
        { toFun := psiMap A⁻¹
          map_add' := psiMap_add_vec A⁻¹
          map_smul' := psiMap_smul_vec A⁻¹ }
      have hfd : fderiv ℂ (psiMap A⁻¹) 0 = L_inv := (L_inv.hasFDerivAt (x := 0)).fderiv
      rw [hA0, hfd] at hpb
      have hAe : psiMap A (Cn.e k) = L' k 0 := by
        apply Cn.ext
        intro j
        change ∑ m : Fin n, A j m * (Cn.e k : Cn n) m = L' k 0 j
        have hsing : (∑ m : Fin n, A j m * (Cn.e k : Cn n) m) = A j k := by
          refine (Finset.sum_eq_single k (fun m _ hm => ?_)
            (fun h => absurd (Finset.mem_univ k) h)).trans (by simp)
          simp [hm]
        rw [hsing, hA_mid k hk1 hk2 j]
      rw [hpb]
      change psiMap A⁻¹ (L' k 0) = Cn.e k
      rw [← hAe, hRight (Cn.e k)]
    refine ⟨hKmaps, ?_, ?_⟩
    · intro k hk1 hk2
      refine ⟨fun j ζ => L'' k ζ j, fun ζ => ?_⟩
      have hL''k := hL''_homog k (by omega)
      have hzero : ∀ j : Fin n, Λ k < Λ j → L'' k ζ j = 0 := by
        intro j hlt
        have hrec_lt : Λ.recip j < Λ.recip k :=
          (wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le j)).mpr hlt
        exact coeff_eq_zero_of_recip_lt hT.isStandard.isFinite hL''k hrec_lt ζ
      have hconst : ∀ j : Fin n, Λ j = Λ k → L'' k ζ j = (Cn.e k : Cn n) j := by
        intro j heq
        rw [coeff_eq_zero_eval_of_weight_eq hT.isStandard.isFinite hL''k heq ζ,
          hL''_at_zero k hk1 hk2]
      have hnot_lt : ∀ j : Fin n, ¬ Λ j < Λ k → L'' k ζ j = (Cn.e k : Cn n) j := by
        intro j hj
        rcases eq_or_lt_of_le (not_lt.mp hj) with heq | hgt
        · exact hconst j heq.symm
        · have hne : j ≠ k := fun h => (ne_of_lt hgt) (congrArg Λ h).symm
          rw [hzero j hgt]
          simp [hne.symm]
      have hsum_all : L'' k ζ = ∑ j : Fin n, L'' k ζ j • (Cn.e j : Cn n) :=
        Cn.eq_sum_smul_e (L'' k ζ)
      rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => Λ j < Λ k)]
      have htop_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ Λ j < Λ k),
          L'' k ζ j • (Cn.e j : Cn n) = Cn.e k := by
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ Λ j < Λ k),
            L'' k ζ j • (Cn.e j : Cn n) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ Λ j < Λ k),
              (Cn.e k : Cn n) j • (Cn.e j : Cn n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [hnot_lt j hj.2]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ k),
            (Cn.e k : Cn n) j • (Cn.e j : Cn n) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hne : j ≠ k := fun h => (ne_of_lt hj.2) (congrArg Λ h)
          simp [hne.symm]
        rw [h1, ← zero_add (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ Λ j < Λ k),
          (Cn.e k : Cn n) j • (Cn.e j : Cn n)), ← h2,
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => Λ j < Λ k)]
        exact (Cn.eq_sum_smul_e (Cn.e k : Cn n)).symm
      rw [htop_sum, add_comm]
    · intro k hk1 hkp
      refine ⟨fun j ζ => L'' k ζ j, fun ζ => ?_⟩
      have hL''k := hL''_homog k hk1
      have hrec_k : Λ.recip k = (2 : ℝ)⁻¹ := by
        rw [Weight.recip_apply, hT.isStandard.hasBaseWeights.2 k hk1 hkp]
        simp [wtRecip]
      have hzero : ∀ j : Fin n, ¬ j.val ≤ p → L'' k ζ j = 0 := by
        intro j hj
        have hj1 : p + 1 ≤ j.val := by omega
        have hrec_j : Λ.recip j ≤ (3 : ℝ)⁻¹ := hT.isStandard.recip_le_third hj1
        have hlt : Λ.recip j < Λ.recip k := by linarith
        exact coeff_eq_zero_of_recip_lt hT.isStandard.isFinite hL''k hlt ζ
      have hsum_all : L'' k ζ = ∑ j : Fin n, L'' k ζ j • (Cn.e j : Cn n) :=
        Cn.eq_sum_smul_e (L'' k ζ)
      rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val ≤ p)]
      have hnot : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val ≤ p),
          L'' k ζ j • (Cn.e j : Cn n) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        simp [hzero j hj.2]
      rw [hnot, add_zero]
  -- Step 5: Parts (b) and (c) (slice tangency of `L''_k` and image of slice origin on `R` and `T`).
  have step5 :
      ∀ A : Matrix (Fin n) (Fin n) ℂ, ValidMatrix A →
        let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
        let L'' : Fin n → VField n := fun k => VField.pullback Ψ (L' k)
        (∀ k : Fin n, 1 ≤ k.val → k.val + 1 < μ →
          IsSliceTangent μ (L'' k) ∧
          ∀ (θ : ℂ), ∀ ζ ∈ sliceAffineSubspace μ θ,
            L'' k ζ ∈ crTangent (sliceAffineSubspace μ θ) ζ) ∧
        (∀ θ : ℂ,
          Ψ (sliceOrigin μ θ) = (Complex.I * θ) • Cn.e j₁ ∧
          Ψ (sliceOrigin μ θ) ∈ axisR Λ.recip L_n ∧
          (Ψ (sliceOrigin μ θ) ∈ curveT B.toBoundaryData Λ.recip L_n ↔ θ.im = 0)) := by
    intro A hA Ψ L''
    have h4 := step4 A hA
    have hp3 : p + 3 ≤ μ := step1.1
    have hμn : μ ≤ n := step1.2.1
    refine ⟨?_, ?_⟩
    · intro k hk1 hk_mu
      have htan : IsSliceTangent μ (L'' k) := by
        intro ζ j hj
        by_cases hkp : k.val ≤ p
        · rcases h4.2.2 k hk1 hkp with ⟨dCoeff, hd⟩
          have hdζ : L'' k ζ =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ p), dCoeff i ζ • (Cn.e i : Cn n) :=
            hd ζ
          change (L'' k ζ).ofLp j = 0
          rw [hdζ, cn_sum_apply]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_filter] at hi
          have hij : j ≠ i := by
            intro heq; subst heq; have := hi.2; omega
          simp [hij]
        · have hk_ge : p + 1 ≤ k.val := by omega
          rcases h4.2.1 k hk_ge hk_mu with ⟨dCoeff, hd⟩
          have hdζ : L'' k ζ =
              Cn.e k + ∑ i ∈ Finset.univ.filter (fun i : Fin n => Λ i < Λ k), dCoeff i ζ • (Cn.e i : Cn n) :=
            hd ζ
          change (L'' k ζ).ofLp j = 0
          rw [hdζ]
          have hjk : j ≠ k := by intro heq; subst heq; omega
          have hek0 : (Cn.e k : Cn n) j = 0 := by simp [hjk]
          have hsum0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => Λ i < Λ k),
              dCoeff i ζ • (Cn.e i : Cn n)) j = 0 := by
            rw [cn_sum_apply]
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_filter] at hi
            have hkj_le : k ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
            have hΛ_kj : Λ k ≤ Λ j := Λ.mono hkj_le
            have hΛ_ij : Λ i < Λ j := lt_of_lt_of_le hi.2 hΛ_kj
            have hij : j ≠ i := fun h => (ne_of_lt hΛ_ij) (congrArg Λ h).symm
            simp [hij]
          change (Cn.e k : Cn n) j +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => Λ i < Λ k),
              dCoeff i ζ • (Cn.e i : Cn n)) j = 0
          rw [hek0, hsum0, add_zero]
      refine ⟨htan, fun θ ζ hζ => ?_⟩
      refine ⟨vector_mem_realTangent_sliceAffineSubspace μ θ hζ (htan ζ),
        vector_mem_realTangent_sliceAffineSubspace μ θ hζ (fun j hj => ?_)⟩
      change Complex.I * L'' k ζ j = 0
      rw [htan ζ j hj, mul_zero]
    · intro θ
      let μIdx : Fin n := ⟨μ - 1, by omega⟩
      have hμIdx_eq : μIdx.val + 1 = μ := by dsimp [μIdx]; omega
      have hA_mu := hA.2.2.2.1 μIdx hμIdx_eq
      have hOrigin : sliceOrigin μ θ = θ • (Cn.e μIdx : Cn n) := by
        apply Cn.ext
        intro k
        by_cases hk_lt : k.val < μ - 1
        · have hne : k ≠ μIdx := fun h => by subst h; simp [μIdx] at hk_lt
          change sliceEmbed μ (0 : Cn (μ - 1)) θ k = _
          rw [sliceEmbed_of_lt 0 θ hk_lt]
          simp [hne]
        · by_cases hk_eq : k.val + 1 = μ
          · have heq : k = μIdx := Fin.ext (by dsimp [μIdx]; omega)
            subst heq
            change sliceEmbed μ (0 : Cn (μ - 1)) θ μIdx = _
            rw [sliceEmbed_at_mu 0 θ hk_eq]
            simp
          · have hge : μ ≤ k.val := by omega
            have hne : k ≠ μIdx := fun h => by subst h; simp [μIdx] at hge; omega
            change sliceEmbed μ (0 : Cn (μ - 1)) θ k = _
            rw [sliceEmbed_of_ge 0 θ hge]
            simp [hne]
      have hΨ_pt : Ψ (sliceOrigin μ θ) = (Complex.I * θ) • (Cn.e j₁ : Cn n) := by
        rw [hOrigin]
        apply Cn.ext
        intro j
        change ∑ k : Fin n, A j k * (θ • (Cn.e μIdx : Cn n)) k = ((Complex.I * θ) • (Cn.e j₁ : Cn n)) j
        have hsing : (∑ k : Fin n, A j k * (θ • (Cn.e μIdx : Cn n)) k) = A j μIdx * θ := by
          refine (Finset.sum_eq_single μIdx (fun k _ hk => ?_)
            (fun h => absurd (Finset.mem_univ μIdx) h)).trans ?_
          · simp [hk]
          · simp
        rw [hsing, hA_mu j]
        change (Complex.I * (Cn.e j₁ : Cn n) j) * θ = (Complex.I * θ) * (Cn.e j₁ : Cn n) j
        ring
      have hR_mem : Ψ (sliceOrigin μ θ) ∈ axisR Λ.recip L_n := by
        rw [hΨ_pt]
        simp only [axisR, B.hn, ↓reduceDIte]
        exact smul_e_mem_coordAxis j₁ (Complex.I * θ)
      have hT_iff : Ψ (sliceOrigin μ θ) ∈ curveT B.toBoundaryData Λ.recip L_n ↔ θ.im = 0 := by
        rw [hΨ_pt, hBp.2.2.1]
        change (∃ t : ℝ, (Complex.I * θ) • (Cn.e j₁ : Cn n) =
          ((Complex.I * (t : ℂ)) : ℂ) • Cn.e j₁) ↔ θ.im = 0
        constructor
        · rintro ⟨t, ht⟩
          have hj₁ := congrArg (fun w : Cn n => w j₁) ht
          simp only [PiLp.smul_apply, smul_eq_mul, Cn.e] at hj₁
          have hj₁' : Complex.I * θ = Complex.I * (t : ℂ) := by simpa using hj₁
          have hθ : θ = (t : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hj₁'
          rw [hθ]
          simp
        · intro him
          refine ⟨θ.re, ?_⟩
          have hθ : θ = (θ.re : ℂ) := Complex.ext rfl (by simp [him])
          rw [← hθ]
      exact ⟨hΨ_pt, hR_mem, hT_iff⟩
  refine ⟨step3, fun A hA => ?_⟩
  rcases step4 A hA with ⟨hK, ha1, ha2⟩
  rcases step5 A hA with ⟨hb, hc⟩
  exact ⟨hK, ⟨ha1, ha2⟩, hb, hc⟩

end Catlin.C84.W3
