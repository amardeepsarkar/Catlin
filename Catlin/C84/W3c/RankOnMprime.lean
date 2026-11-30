import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.DF78.W3b.NullSpace
import Catlin.C84.W3c.Lem76
import Catlin.C84.W3a.Cartan
import Catlin.C84.W3c.Bprime
import Catlin.DF78.W3b.MemNullSpaceIff
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W1b.VclassCalculus
import Catlin.Cited.Hermitian

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

section RankOnMprimeHelpers

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofHol L ∈ HclassVF μ s := by
  intro k
  refine ⟨hL k, ?_⟩
  exact ⟨0, zero_mem_Hclass μ (μ k - s), by
    funext z
    simp [CVField.coeffBar, Poly.toFn, Poly.zeval]⟩

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofBar L ∈ HclassVF μ s := by
  intro k
  refine ⟨?_, ?_⟩
  · exact ⟨0, zero_mem_Hclass μ (μ k - s), by
      funext z
      simp [CVField.coeff, VField.coeff, Poly.toFn, Poly.zeval]⟩
  · exact W4.HclassFn.conj (hL k)

private theorem contDiffOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : ContDiffOn ℝ ∞ L Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro j
  rcases hL j with ⟨p, _, hp⟩
  rw [hp, contDiffOn_univ]
  exact IsCodimOneField.contDiff_polyToFn p

private theorem hclassFn_zero_eq_const {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip 0) (w : Cn n) :
    f w = f 0 := by
  rcases hf with ⟨P, hP, rfl⟩
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hfin i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i
    simp [Weight.toRealTuple]
  have hP' : P ∈ Hclass (fun i => 1 / Λ.toRealTuple i) 0 := hrec.symm ▸ hP
  obtain ⟨c, rfl⟩ := (weightVars hlam hP').1.2 rfl
  simp [Poly.toFn]

private theorem leviForm_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (r₁ : Cn n → ℝ) (z : Cn n) (f : ι → Cn n) (η : Cn n) :
    LeviForm r₁ z (∑ i ∈ s, f i) η = ∑ i ∈ s, LeviForm r₁ z (f i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, LeviForm_add_left, ih]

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
    holTangent r z →ₗ[ℂ] holTangent r z →ₗ⋆[ℂ] ℂ :=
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

private theorem fieldLnPrime_last_coeff_eq_one {n : ℕ} (hn : 0 < n)
    (D : BoundaryData n) {μ : Fin n → ℝ} {L_n : VField n} (hLn : IsCodimOneField μ L_n)
    (w : Cn n) :
    fieldLnPrime D μ L_n w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  let Φ := mapPhi D μ L_n
  let Ψ := mapPhiInv D μ L_n
  have hBi := isBiholomorphOn_mapPhi D μ L_n
  have hBiInv := isBiholomorphOn_mapPhiInv D μ L_n
  have hpull : fieldLnPrime D μ L_n w = fderiv ℂ Ψ (Φ w) (L_n (Φ w)) :=
    VField.pullback_eq_of_inv isOpen_univ isOpen_univ hBi.differentiableOn
      hBiInv.differentiableOn (Set.mapsTo_univ _ _)
      (fun y _ => mapPhiInv_mapPhi D μ L_n y)
      (fun z _ => mapPhi_mapPhiInv D μ L_n z)
      L_n (Set.mem_univ w)
  let π : Cn n →L[ℂ] ℂ := EuclideanSpace.proj ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hπ_comp : π ∘ Ψ = π := by
    funext z
    exact shearPhiInv_of_mem _ (mem_orbitIdxJ_last hn μ L_n) z
  have hΨ_diff : DifferentiableAt ℂ Ψ (Φ w) :=
    hBiInv.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))
  have hderiv1 : HasFDerivAt (π ∘ Ψ) (π.comp (fderiv ℂ Ψ (Φ w))) (Φ w) :=
    π.hasFDerivAt.comp (Φ w) hΨ_diff.hasFDerivAt
  have hderiv2 : HasFDerivAt (π ∘ Ψ) π (Φ w) := by
    rw [hπ_comp]
    exact π.hasFDerivAt
  have hcomp_eq : π.comp (fderiv ℂ Ψ (Φ w)) = π := hderiv1.unique hderiv2
  rw [hpull]
  change π (fderiv ℂ Ψ (Φ w) (L_n (Φ w))) = 1
  rw [← ContinuousLinearMap.comp_apply, hcomp_eq]
  exact hLn.coeff_last_eq_one (Φ w)

end RankOnMprimeHelpers

/-- [c84:aux:W3-rank-Mprime] Along `M'`, every `L'_k(w)` (`p + 2 ≤ k ≤ n`) lies in `𝒩_w(ρ_1)`, and `{ρ_1 = 0}` has Levi rank `p` at every `w ∈ M'`. -/
theorem rankOnMprime {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    (∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
      ∀ k : Fin n, p + 1 ≤ k.val → L' k w ∈ DF78.nullSpace ρ₁ w) ∧
    (∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n, leviRank ρ₁ w = p) := by
  intro ρ₁ L'
  have hBp := Bprime B Λ hT L_n hLn hm
  dsimp only at hBp
  obtain ⟨B', hB'_data, _, hB'_psh, _, _⟩ := hBp.1.1
  have hB'_r : B'.r = rhoFn B.toBoundaryData Λ.recip L_n := congrArg BoundaryData.r hB'_data
  have hB'_L : B'.L = (bPrimeData B.toBoundaryData Λ.recip L_n).L := congrArg BoundaryData.L hB'_data
  have hρ1_eq : B'.r1 = ρ₁ := by
    change B'.r ⟨0, B'.hn⟩ = rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    rw [hB'_r]
  have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ1_eq ▸ B'.r1_def.smooth
  have hρ₁_psh : IsPshOn Set.univ ρ₁ := hρ1_eq ▸ hB'_psh
  have hL'_eq_B' : ∀ k : Fin n, k.val < n - 1 → L' k = B'.L k := by
    intro k hk
    have hne : k.val + 1 ≠ n := by omega
    simp only [L', fieldLPrime, hne, ↓reduceIte, hB'_L]
  have hL'_tang_r1 : ∀ k : Fin n, 1 ≤ k.val → ∀ z : Cn n,
      (L' k).apply (cplx ρ₁) z = 0 := by
    intro k hk z
    by_cases hkp : k.val ≤ p
    · have hklt : k.val < n - 1 := by have := B.hpv; omega
      rw [hL'_eq_B' k hklt, ← hρ1_eq]
      exact B'.bs1_tang k hk hkp z (Set.mem_univ z)
    · have hk1 : p + 1 ≤ k.val := by omega
      by_cases hklt : k.val < n - 1
      · exact (hBp.2.2.2.2.2.1 k hk1 hklt z).1
      · have hkn : k.val + 1 = n := by have := k.isLt; omega
        have hLk : L' k = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
          simp [L', fieldLPrime, hkn]
        rw [hLk]
        exact hBp.1.2.2.2.1.1 z (Set.mem_univ z)
  -- Step 1: For p + 2 ≤ k ≤ n, {L'_k, L̄'_k} has weight 2/λ_k ≤ 2/3 < 1, so by lem76 and cartan
  -- ∂∂̄ρ₁(L'_k, L̄'_k)(w) = 0; since L'_k ρ₁ ≡ 0, DF78.memNullSpaceIff gives L'_k(w) ∈ 𝒩_w(ρ₁).
  have step1 : ∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n,
      ∀ k : Fin n, p + 1 ≤ k.val → L' k w ∈ DF78.nullSpace ρ₁ w := by
    intro w hw k hk
    let w_word : Word n := [(k, false), (k, true)]
    have hlen : 2 ≤ w_word.length := by simp [w_word]
    have hrng : ∀ x ∈ w_word, p + 1 ≤ x.1.val := by
      intro x hx
      simp only [w_word, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact hk
    have hord : w_word.IsOrdered := by
      simp [w_word, Word.IsOrdered]
    have hwt : w_word.weightVal Λ.recip < 1 := by
      have hcnt : ∀ j : Fin n, w_word.countIdx j = if j = k then 2 else 0 := by
        intro j
        by_cases hjk : j = k <;> simp [w_word, Word.countIdx, hjk, eq_comm]
      have hval : w_word.weightVal Λ.recip = 2 * Λ.recip k := by
        unfold Word.weightVal
        simp only [hcnt]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk]
        · intro hkmem
          exact False.elim (hkmem (Finset.mem_univ k))
      have hle3 : Λ.recip k ≤ (3 : ℝ)⁻¹ := hT.isStandard.recip_le_third hk
      linarith
    have hlem := lem76 B Λ hT L_n hLn hm w_word hlen hrng hord hwt w hw
    have hreal : Word.realize L' w_word = [CVField.ofHol (L' k), CVField.ofBar (L' k)] := by
      simp [w_word, Word.realize]
    rw [hreal] at hlem
    change CVField.d (cplx ρ₁) ((CVField.ofHol (L' k)).bracket (CVField.ofBar (L' k))) w = 0 at hlem
    have hLk_c1 : ContDiffOn ℝ 1 (L' k) Set.univ :=
      (contDiffOn_of_HclassVF10 (hBp.1.2.2.1 k (by omega))).of_le (by simp)
    have hcartan := cartan isOpen_univ (hρ₁_smooth.of_le (by simp)) hLk_c1 hLk_c1
      (fun z _ => hL'_tang_r1 k (by omega) z)
      (fun z _ => hL'_tang_r1 k (by omega) z) w (Set.mem_univ w)
    have hddbar0 : leviAt (cplx ρ₁) w (L' k w) (L' k w) = 0 := by
      rw [← CVField.ddbar_ofHol_ofBar, ← hcartan.1]
      exact hlem
    have hd0 : dAt (cplx ρ₁) w (L' k w) = 0 := by
      rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact hL'_tang_r1 k (by omega) w
    exact (DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ w)
      (L' k w)).1.mpr ⟨hd0, hddbar0⟩
  -- Step 2: L'_2(w), ..., L'_n(w) form a basis of T^{1,0}_w(ρ₁) in which the p × p block
  -- (2 ≤ i, j ≤ p + 1) is constant nonsingular by weightVars (a) and all other entries vanish
  -- by Step 1 and DF78.memNullSpaceIff; hence leviRank ρ₁ w = p.
  have step2 : ∀ w ∈ orbitMPrime B.toBoundaryData Λ.recip L_n, leviRank ρ₁ w = p := by
    intro w hw
    have hr₁_c2 : ContDiffAt ℝ 2 (cplx ρ₁) w :=
      (hρ₁_smooth.cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ w))).of_le (by simp)
    have hfin_W : Module.finrank ℂ (holTangent ρ₁ w) = n - 1 := by
      have hker : LinearMap.ker (dAtLin (cplx ρ₁) w) = holTangent ρ₁ w := rfl
      have hsurj : Function.Surjective (dAtLin (cplx ρ₁) w) := by
        intro c
        refine ⟨c • Cn.e ⟨0, B.hn⟩, ?_⟩
        have hqe : dAtLin (cplx ρ₁) w (Cn.e ⟨0, B.hn⟩) = 1 := by
          simpa [dAtLin, dAt_def] using hBp.1.2.2.2.2.1 w
        rw [map_smul, hqe, smul_eq_mul, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker (dAtLin (cplx ρ₁) w)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        finrank_Cn, hker] at hrn
      omega
    have hpn : p + 1 ≤ n := le_trans B.hpv B.hvn
    let idx : Fin p ⊕ Fin (n - 1 - p) → Fin n :=
      Sum.elim
        (fun i : Fin p => ⟨i.val + 1, by omega⟩)
        (fun j : Fin (n - 1 - p) => ⟨p + 1 + j.val, by omega⟩)
    have hidx_pos : ∀ a, 1 ≤ (idx a).val := by
      rintro (i | j) <;> dsimp [idx] <;> omega
    have hmem : ∀ a : Fin p ⊕ Fin (n - 1 - p), L' (idx a) w ∈ holTangent ρ₁ w := by
      intro a
      rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact hL'_tang_r1 (idx a) (hidx_pos a) w
    let vec : Fin p ⊕ Fin (n - 1 - p) → holTangent ρ₁ w :=
      fun a => ⟨L' (idx a) w, hmem a⟩
    let G : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx B'.r1)
          (CVField.ofHol (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩))
          (CVField.ofBar (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩)) 0
    have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr B'.bs1_inv
    have hG_eq : ∀ i j : Fin p,
        LeviForm ρ₁ w (L' (idx (Sum.inl i)) w) (L' (idx (Sum.inl j)) w) = G i j := by
      intro i j
      let i' : Fin n := idx (Sum.inl i)
      let j' : Fin n := idx (Sum.inl j)
      have hi1 : 1 ≤ i'.val := by dsimp [i', idx]; omega
      have hip : i'.val ≤ p := by dsimp [i', idx]; omega
      have hj1 : 1 ≤ j'.val := by dsimp [j', idx]; omega
      have hjp : j'.val ≤ p := by dsimp [j', idx]; omega
      have hi_lt : i'.val < n - 1 := by have := B.hpv; omega
      have hj_lt : j'.val < n - 1 := by have := B.hpv; omega
      have hcalc := (Vclass.calculus Λ).2
      have hρ1_H : cplx ρ₁ ∈ HclassFn Λ.recip 1 := by
        have h := hBp.1.2.1 ⟨0, B.hn⟩ (Or.inl rfl)
        have h0 : Λ ⟨0, B.hn⟩ = 1 := hT.isStandard.hasBaseWeights.1 B.hn
        rwa [Weight.recip_apply, h0, wtRecip_one] at h
      have hLi_H : CVField.ofHol (L' i') ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
        have h := ofHol_mem_HclassVF (hBp.1.2.2.1 i' hi1)
        have hi2 : Λ i' = ((2 : ℝ) : WithTop ℝ) := hT.isStandard.hasBaseWeights.2 i' hi1 hip
        rwa [Weight.recip_apply, hi2, wtRecip_coe] at h
      have hLj_H : CVField.ofBar (L' j') ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
        have h := ofBar_mem_HclassVF (hBp.1.2.2.1 j' hj1)
        have hj2 : Λ j' = ((2 : ℝ) : WithTop ℝ) := hT.isStandard.hasBaseWeights.2 j' hj1 hjp
        rwa [Weight.recip_apply, hj2, wtRecip_coe] at h
      have hdd_H : CVField.ddbar (cplx ρ₁) (CVField.ofHol (L' i')) (CVField.ofBar (L' j')) ∈
          HclassFn Λ.recip 0 := by
        have h := hcalc.2.2.2.1 1 (2⁻¹ : ℝ) (2⁻¹ : ℝ) (cplx ρ₁) hρ1_H _ hLi_H _ hLj_H
        have hsub : (1 : ℝ) - 2⁻¹ - 2⁻¹ = 0 := by norm_num
        rwa [hsub] at h
      rw [LeviForm, ← CVField.ddbar_ofHol_ofBar,
        hclassFn_zero_eq_const hT.isStandard.isFinite hdd_H w]
      have hi'_eq : i' = ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩ := rfl
      have hj'_eq : j' = ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩ := rfl
      rw [← hρ1_eq, hL'_eq_B' i' hi_lt, hL'_eq_B' j' hj_lt, hi'_eq, hj'_eq]
      rfl
    have hli_vec : LinearIndependent ℂ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : (∑ a : Fin p ⊕ Fin (n - 1 - p), c a • L' (idx a) w) = 0 := by
        have := congrArg (holTangent ρ₁ w).subtype hc
        simpa [vec] using this
      have hsplit : (∑ i : Fin p, c (Sum.inl i) • L' (idx (Sum.inl i)) w) +
          (∑ r : Fin (n - 1 - p), c (Sum.inr r) • L' (idx (Sum.inr r)) w) = 0 := by
        simpa [Fintype.sum_sum_type] using hsum0
      have hc_inl : ∀ i : Fin p, c (Sum.inl i) = 0 := by
        have hmulT : G.transpose.mulVec (fun i : Fin p => c (Sum.inl i)) = 0 := by
          funext j
          have hlevi0 : LeviForm ρ₁ w
              ((∑ i : Fin p, c (Sum.inl i) • L' (idx (Sum.inl i)) w) +
                (∑ r : Fin (n - 1 - p), c (Sum.inr r) • L' (idx (Sum.inr r)) w))
              (L' (idx (Sum.inl j)) w) = 0 := by
            rw [hsplit, LeviForm_zero_left]
          rw [LeviForm_add_left] at hlevi0
          have htail0 : LeviForm ρ₁ w
              (∑ r : Fin (n - 1 - p), c (Sum.inr r) • L' (idx (Sum.inr r)) w)
              (L' (idx (Sum.inl j)) w) = 0 := by
            have hmem_null : (∑ r : Fin (n - 1 - p), c (Sum.inr r) • L' (idx (Sum.inr r)) w) ∈
                DF78.nullSpace ρ₁ w := by
              refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
              exact step1 w hw (idx (Sum.inr r)) (by dsimp [idx]; omega)
            exact DF78.leviAt_eq_zero_right_of_mem_nullSpace hmem_null _
          rw [htail0, add_zero, leviForm_sum_left] at hlevi0
          have hsum_eq : (∑ i : Fin p, LeviForm ρ₁ w (c (Sum.inl i) • L' (idx (Sum.inl i)) w)
              (L' (idx (Sum.inl j)) w)) =
              G.transpose.mulVec (fun i : Fin p => c (Sum.inl i)) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [LeviForm_smul_left, hG_eq i j]
            ring
          rw [hsum_eq] at hlevi0
          exact hlevi0
        have hGt : IsUnit G.transpose := by
          rw [Matrix.isUnit_iff_isUnit_det] at hG_unit ⊢
          simpa only [Matrix.det_transpose] using hG_unit
        have hc0 : (fun i : Fin p => c (Sum.inl i)) = 0 := by
          apply Matrix.mulVec_injective_of_isUnit hGt
          simpa using hmulT
        exact fun i => congrFun hc0 i
      have htail_sum0 : (∑ r : Fin (n - 1 - p), c (Sum.inr r) • L' (idx (Sum.inr r)) w) = 0 := by
        have h0 : (∑ i : Fin p, c (Sum.inl i) • L' (idx (Sum.inl i)) w) = 0 := by
          simp [hc_inl]
        rwa [h0, zero_add] at hsplit
      have hc_inr_lt : ∀ m : ℕ, ∀ r : Fin (n - 1 - p),
          r.val = m → p + 1 + r.val < n - 1 → c (Sum.inr r) = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro r hrm hrlt
          let k : Fin n := idx (Sum.inr r)
          have hk1 : p + 1 ≤ k.val := by dsimp [k, idx]; omega
          have hklt : k.val < n - 1 := by dsimp [k, idx]; omega
          have hd_sum : dAt (cplx (B'.r k)) w
              (∑ r' : Fin (n - 1 - p), c (Sum.inr r') • L' (idx (Sum.inr r')) w) = 0 := by
            rw [htail_sum0]
            simp [dAt_def]
          change dAtLin (cplx (B'.r k)) w
              (∑ r' : Fin (n - 1 - p), c (Sum.inr r') • L' (idx (Sum.inr r')) w) = 0 at hd_sum
          rw [map_sum] at hd_sum
          have hterm : ∀ r' : Fin (n - 1 - p),
              dAtLin (cplx (B'.r k)) w (c (Sum.inr r') • L' (idx (Sum.inr r')) w) =
                if r' = r then c (Sum.inr r) * (B'.L k).apply (cplx (B'.r k)) w else 0 := by
            intro r'
            rw [map_smul, smul_eq_mul]
            by_cases hlt' : r'.val < r.val
            · have hr'ne : r' ≠ r := Fin.ne_of_val_ne (by omega)
              have hc'0 : c (Sum.inr r') = 0 :=
                ih r'.val (hrm ▸ hlt') r' rfl (by omega)
              simp [hr'ne, hc'0]
            · by_cases heq' : r' = r
              · rw [heq']
                simp only [↓reduceIte, dAtLin, LinearMap.coe_mk, AddHom.coe_mk,
                  dAt_eq_dzDir, ← VField.apply_eq_dzDir]
                change c (Sum.inr r) * (L' k).apply (cplx (B'.r k)) w = _
                rw [hL'_eq_B' k hklt]
              · have hgt' : r.val < r'.val := by
                  have hne_val : r'.val ≠ r.val := fun h => heq' (Fin.ext h)
                  omega
                simp only [heq', ↓reduceIte]
                let k' : Fin n := idx (Sum.inr r')
                have hk'k : k.val < k'.val := by dsimp [k, k', idx]; omega
                have hk'0 : dAt (cplx (B'.r k)) w (L' k' w) = 0 := by
                  rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
                  by_cases hk'lt : k'.val < n - 1
                  · rw [hL'_eq_B' k' hk'lt]
                    exact (B'.bs2_a k' (by omega) hk'lt).2.2 k hk1 hk'k w (Set.mem_univ w)
                  · have hk'n : k'.val + 1 = n := by have := k'.isLt; omega
                    have hLk' : L' k' = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
                      simp [L', fieldLPrime, hk'n]
                    rw [hLk', hB'_r]
                    exact hBp.1.2.2.2.1.2.2 k hk1 hklt w (Set.mem_univ w)
                change c (Sum.inr r') * dAt (cplx (B'.r k)) w (L' k' w) = 0
                rw [hk'0, mul_zero]
          rw [Finset.sum_congr rfl fun r' _ => hterm r', Finset.sum_ite_eq'] at hd_sum
          simp only [Finset.mem_univ, ↓reduceIte] at hd_sum
          have hdiag_mem : (B'.L k).apply (cplx (B'.r k)) ∈ HclassFn Λ.recip 0 := by
            have hcalc := (Vclass.calculus Λ).2
            have hρk_H : cplx (B'.r k) ∈ HclassFn Λ.recip (Λ.recip k) := by
              rw [hB'_r]
              exact hBp.1.2.1 k (Or.inr ⟨hk1, hklt⟩)
            have hLk_H : CVField.ofHol (B'.L k) ∈ HclassVF Λ.recip (Λ.recip k) := by
              rw [← hL'_eq_B' k hklt]
              exact ofHol_mem_HclassVF (hBp.1.2.2.1 k (by omega))
            have h := hcalc.1 (Λ.recip k) (Λ.recip k) (cplx (B'.r k)) hρk_H _ hLk_H
            rwa [CVField.apply_ofHol, sub_self] at h
          have hdiag_ne : (B'.L k).apply (cplx (B'.r k)) w ≠ 0 := by
            rw [hclassFn_zero_eq_const hT.isStandard.isFinite hdiag_mem w]
            exact B'.bs2_e k hk1 hklt
          exact (mul_eq_zero.mp hd_sum).resolve_right hdiag_ne
      have hc_inr : ∀ r : Fin (n - 1 - p), c (Sum.inr r) = 0 := by
        intro r
        by_cases hrlt : p + 1 + r.val < n - 1
        · exact hc_inr_lt r.val r rfl hrlt
        · have hr_eq : p + 1 + r.val = n - 1 := by have := r.isLt; omega
          have hlast_term : c (Sum.inr r) • L' (idx (Sum.inr r)) w = 0 := by
            have hsingle : (∑ r' : Fin (n - 1 - p), c (Sum.inr r') • L' (idx (Sum.inr r')) w) =
                c (Sum.inr r) • L' (idx (Sum.inr r)) w := by
              rw [Finset.sum_eq_single r]
              · intro r' _ hr'ne
                have hr'lt : p + 1 + r'.val < n - 1 := by
                  have := r'.isLt
                  have hval_ne : r'.val ≠ r.val := fun h => hr'ne (Fin.ext h)
                  omega
                simp [hc_inr_lt r'.val r' rfl hr'lt]
              · intro hr_mem
                exact False.elim (hr_mem (Finset.mem_univ r))
            rwa [hsingle] at htail_sum0
          have hk_last : idx (Sum.inr r) = ⟨n - 1, Nat.sub_lt B.hn Nat.zero_lt_one⟩ :=
            Fin.ext hr_eq
          have hL'_last : L' (idx (Sum.inr r)) = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
            rw [hk_last]
            exact fieldLPrime_last B.hn B.toBoundaryData Λ.recip L_n
          rw [hL'_last] at hlast_term
          have hcoord := congrArg (fun v : Cn n => v ⟨n - 1, Nat.sub_lt B.hn Nat.zero_lt_one⟩) hlast_term
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            fieldLnPrime_last_coeff_eq_one B.hn B.toBoundaryData hLn.toIsCodimOneField w,
            mul_one] at hcoord
          exact hcoord
      rintro (i | r)
      · exact hc_inl i
      · exact hc_inr r
    have hspan_vec : ⊤ ≤ Submodule.span ℂ (Set.range vec) := by
      have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range vec)) =
          Module.finrank ℂ (holTangent ρ₁ w) := by
        rw [finrank_span_eq_card hli_vec, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          hfin_W]
        omega
      exact (Submodule.eq_top_of_finrank_eq hfin_span).ge
    let b : Module.Basis (Fin p ⊕ Fin (n - 1 - p)) ℂ (holTangent ρ₁ w) :=
      Module.Basis.mk hli_vec hspan_vec
    have hb_mat : Matrix.of (fun x y => leviHermitianForm ρ₁ w hr₁_c2 (b x) (b y)) =
        Matrix.fromBlocks G 0 0 0 := by
      ext x y
      have hxy : leviHermitianForm ρ₁ w hr₁_c2 (b x) (b y) =
          LeviForm ρ₁ w (L' (idx x) w) (L' (idx y) w) := by
        simp [b, vec, leviHermitianForm]
      rw [Matrix.of_apply, hxy]
      rcases x with i | r <;> rcases y with j | s
      · exact hG_eq i j
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hs_null := step1 w hw (idx (Sum.inr s)) (by dsimp [idx]; omega)
        exact ((DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ w) _).2 hs_null
          (L' (idx (Sum.inl i)) w)).2
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hr_null := step1 w hw (idx (Sum.inr r)) (by dsimp [idx]; omega)
        exact DF78.leviAt_eq_zero_right_of_mem_nullSpace hr_null _
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have hr_null := step1 w hw (idx (Sum.inr r)) (by dsimp [idx]; omega)
        exact DF78.leviAt_eq_zero_right_of_mem_nullSpace hr_null _
    have hhc := Catlin.Cited.hermitian_c (leviHermitianForm ρ₁ w hr₁_c2) b G hb_mat
    rw [leviRank_eq_hermitian_rank hr₁_c2, hhc, rank_of_isUnit_sq hG_unit]
  exact ⟨step1, step2⟩

end Catlin.C84.W3
