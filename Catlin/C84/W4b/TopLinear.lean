import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.KFields
import Catlin.C84.W4b.NormalizedFacts
import Catlin.C84.W4b.NormalizedLinear
import Catlin.C84.W4d.Model10
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofHol L ∈ HclassVF μ w := by
  intro k
  refine ⟨hL k, ?_⟩
  refine ⟨0, zero_mem_Hclass μ (μ k - w), ?_⟩
  funext z
  simp [CVField.coeffBar, Poly.toFn, Poly.zeval]

private theorem coeff_eq_zero_of_lt_mu {n v : ℕ} (hv : v < n) (Λ : Weight n)
    (hfin : Λ.IsFinite) (hgamma : Λ.InGammaNV (v + 1)) {μ : Fin n}
    (hμ_eq : Λ μ = Λ ⟨v, hv⟩) (hμ_min : ∀ i : Fin n, Λ i = Λ ⟨v, hv⟩ → μ ≤ i)
    {k : Fin n} (hkμ : k < μ) {X : VField n} (hX : X ∈ HclassVF10 Λ.recip (Λ.recip k))
    {l : Fin n} (hl : v ≤ l.val) (w : Cn n) :
    X w l = 0 := by
  have hΛl : Λ l = Λ ⟨v, hv⟩ :=
    (Weight.inGammaNV_iff (by omega) (by omega) Λ).mp hgamma l (by simpa using hl)
  have hΛk_le : Λ k ≤ Λ μ := Λ.mono (le_of_lt hkμ)
  have hΛk_ne : Λ k ≠ Λ ⟨v, hv⟩ := fun heq => not_le_of_gt hkμ (hμ_min k heq)
  have hΛk_lt : Λ k < Λ l := by
    rw [hΛl]
    exact lt_of_le_of_ne (hΛk_le.trans_eq hμ_eq) hΛk_ne
  have hrec_lt : Λ.recip l < Λ.recip k :=
    (wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le l)).mpr hΛk_lt
  have hcoeff := hX l
  rw [((Hcalculus Λ hfin).1.2.1 _ (sub_neg.mpr hrec_lt)).2, Set.mem_singleton_iff] at hcoeff
  exact congrFun hcoeff w

private theorem span_cn_e_coeff_eq_zero {n : ℕ} {S : Set (Fin n)} {x : Cn n}
    (hx : x ∈ Submodule.span ℂ ((fun i : Fin n => (Cn.e i : Cn n)) '' S))
    {i : Fin n} (hi : i ∉ S) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun heq => hi (heq ▸ hj)
    rw [Cn.e_apply]
    simp [hij]
  | zero => simp
  | add u v _ _ hu hv =>
    change u i + v i = 0
    rw [hu, hv, add_zero]
  | smul c u _ hu =>
    change c * u i = 0
    rw [hu, mul_zero]

private theorem tailSubspace_image_and_isTailFree_of_head_eq {n v : ℕ}
    (Ψ : Cn n ≃L[ℂ] Cn n)
    (hhead : ∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j) :
    ⇑Ψ '' tailSubspace n v = tailSubspace n v ∧
    ∀ {α : Type} (g : Cn n → α), IsTailFree v g ↔ IsTailFree v (g ∘ ⇑Ψ) := by
  have hsymm_head : ∀ j : Fin n, j.val < v → ∀ z : Cn n, Ψ.symm z j = z j := by
    intro j hj z
    have h := hhead j hj (Ψ.symm z)
    rw [Ψ.apply_symm_apply] at h
    exact h.symm
  have himg : ⇑Ψ '' tailSubspace n v = tailSubspace n v := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩ j hj
      rw [hhead j hj w]
      exact hw j hj
    · intro hz
      refine ⟨Ψ.symm z, fun j hj => ?_, Ψ.apply_symm_apply z⟩
      rw [hsymm_head j hj z]
      exact hz j hj
  have htf_fwd : ∀ {α : Type} (Φ : Cn n → Cn n)
      (hΦ : ∀ j : Fin n, j.val < v → ∀ w : Cn n, Φ w j = w j)
      {g : Cn n → α}, IsTailFree v g → IsTailFree v (g ∘ Φ) := by
    intro α Φ hΦ g hg w
    change g (Φ w) = g (Φ (headProj v w))
    refine isTailFree_iff_congr.mp hg (Φ w) (Φ (headProj v w)) fun j hj => ?_
    rw [hΦ j hj w, hΦ j hj (headProj v w), headProj_apply_of_lt v w j hj]
  refine ⟨himg, fun {α} g => ⟨fun hg => htf_fwd ⇑Ψ hhead hg, fun hgΨ => ?_⟩⟩
  have hback := htf_fwd ⇑Ψ.symm hsymm_head hgΨ
  have hcomp : (g ∘ ⇑Ψ) ∘ ⇑Ψ.symm = g := by
    funext z
    simp
  rwa [hcomp] at hback

private theorem vfield_pullback_cle_apply {n : ℕ} (Ψ : Cn n ≃L[ℂ] Cn n)
    (L : VField n) (w : Cn n) :
    VField.pullback ⇑Ψ L w = Ψ.symm (L (Ψ w)) := by
  have hΨ_diff : DifferentiableOn ℂ (⇑Ψ) Set.univ :=
    Ψ.toContinuousLinearMap.differentiable.differentiableOn
  have hΨs_diff : DifferentiableOn ℂ (⇑Ψ.symm) Set.univ :=
    Ψ.symm.toContinuousLinearMap.differentiable.differentiableOn
  rw [VField.pullback_eq_of_inv isOpen_univ isOpen_univ hΨ_diff hΨs_diff
    (Set.mapsTo_univ _ _) (fun y _ => Ψ.symm_apply_apply y)
    (fun z _ => Ψ.apply_symm_apply z) L (Set.mem_univ w)]
  have hfderiv : fderiv ℂ (⇑Ψ.symm) (Ψ w) = Ψ.symm.toContinuousLinearMap :=
    (Ψ.symm.toContinuousLinearMap.hasFDerivAt (x := Ψ w)).fderiv
  rw [hfderiv]
  rfl

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

/-- [c84:aux:W4-top-linear] Existence of a top-weight linear automorphism `Ψ ∈ 𝒦(Λ)` preserving
normalization and `A_{v+1}`, making the pulled-back special fields `Ψ^* L_k` (`2 ≤ k ≤ v`) tangent
to the tail slices `J = {v + 1, …, n}`, and preserving tail-freeness under `g ↦ g ∘ Ψ`. -/
theorem topLinear {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ)
    (hnorm : Normalized p v B.toBoundaryData) :
    ∃ (Ψ : Cn n ≃L[ℂ] Cn n) (μ : Fin n),
      Λ μ = Λ ⟨v, hv⟩ ∧
      (∀ i : Fin n, Λ i = Λ ⟨v, hv⟩ → μ ≤ i) ∧
      (∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j) ∧
      (∀ l : Fin n, v ≤ l.val →
        ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
          ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i) ∧
      (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip ∧
      (∃ B' : BoundarySystem n Set.univ 0 p v,
        B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
        B' ∈ HomogeneousSystem p v Λ ∧
        Normalized p v B'.toBoundaryData ∧
        commutatorMultitypeV B' = commutatorMultitypeV B ∧
        B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0 ∧
        (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < v →
        IsTailTangent v (VField.pullback ⇑Ψ (B.L k))) ∧
      ⇑Ψ '' tailSubspace n v = tailSubspace n v ∧
      ∀ {α : Type} (g : Cn n → α), IsTailFree v g ↔ IsTailFree v (g ∘ ⇑Ψ) := by
  let S_idx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => Λ i = Λ ⟨v, hv⟩)
  have hS_ne : S_idx.Nonempty := ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let μ : Fin n := S_idx.min' hS_ne
  have hμ_eq : Λ μ = Λ ⟨v, hv⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
  have hμ_min : ∀ i : Fin n, Λ i = Λ ⟨v, hv⟩ → μ ≤ i := fun i hi =>
    Finset.min'_le S_idx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hμ_le_v : μ.val ≤ v := hμ_min ⟨v, hv⟩ rfl
  have hp1_le_μ : p + 1 ≤ μ.val := by
    by_contra hlt
    have hle_p : μ.val ≤ p := by omega
    have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ ⟨v, hv⟩ := hstd.2.2 ⟨v, hv⟩ B.hpv
    by_cases h0 : μ.val = 0
    · have hμ0 : μ = ⟨0, B.hn⟩ := Fin.ext h0
      have h1 : Λ ⟨0, B.hn⟩ = 1 := hstd.hasBaseWeights.1 B.hn
      rw [← hμ0, hμ_eq] at h1
      rw [h1] at h3
      exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)
    · have h2 : Λ μ = 2 := hstd.hasBaseWeights.2 μ (by omega) hle_p
      rw [hμ_eq] at h2
      rw [h2] at h3
      exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)
  have hL_hom : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
      B.L k ∈ HclassVF10 Λ.recip (Λ.recip k) :=
    ((isHomogRelativeTo_univ_iff Λ B).mp hhom.2).2.2
  have hnormLin := (normalizedLinear hv Λ hstd hgamma B hhom hnorm).1 hμ_eq hμ_min
  -- Step 1: Case μ = v + 1 (0-based μ.val = v), take Ψ = id
  have step1 : μ.val = v →
      ∃ Ψ : Cn n ≃L[ℂ] Cn n,
        (∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j) ∧
        (∀ l : Fin n, v ≤ l.val →
          ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
            ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i) ∧
        (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip ∧
        (∃ B' : BoundarySystem n Set.univ 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
          B' ∈ HomogeneousSystem p v Λ ∧
          Normalized p v B'.toBoundaryData ∧
          commutatorMultitypeV B' = commutatorMultitypeV B ∧
          B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0 ∧
          (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < v →
          IsTailTangent v (VField.pullback ⇑Ψ (B.L k))) ∧
        ⇑Ψ '' tailSubspace n v = tailSubspace n v ∧
        ∀ {α : Type} (g : Cn n → α), IsTailFree v g ↔ IsTailFree v (g ∘ ⇑Ψ) := by
    intro hμv
    let Ψ : Cn n ≃L[ℂ] Cn n := ContinuousLinearEquiv.refl ℂ (Cn n)
    have hhead : ∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j := fun _ _ _ => rfl
    have hlin : ∀ l : Fin n, v ≤ l.val →
        ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
          ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i := by
      intro l hl
      refine ⟨fun i => if i = l then 1 else 0, fun i hi => ?_, fun w => ?_⟩
      · have hne : i ≠ l := Fin.ne_of_lt (by change i.val < l.val; omega)
        simp [hne]
      · simp [Ψ]
    obtain ⟨hΨ_kmaps, hB'⟩ := hnormLin Ψ.toLinearMap Ψ.bijective hhead hlin
    have htan : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
        IsTailTangent v (VField.pullback ⇑Ψ (B.L k)) := by
      intro k hk1 hkv l hl w
      rw [vfield_pullback_cle_apply]
      change B.L k w l = 0
      have hkμ : k < μ := by change k.val < μ.val; omega
      exact coeff_eq_zero_of_lt_mu hv Λ hstd.isFinite hgamma hμ_eq hμ_min hkμ
        (hL_hom k hk1 hkv) hl w
    have htail := tailSubspace_image_and_isTailFree_of_head_eq Ψ hhead
    exact ⟨Ψ, hhead, hlin, hΨ_kmaps, hB', htan, htail.1, htail.2⟩
  by_cases hμv : μ.val = v
  · obtain ⟨Ψ, hΨ⟩ := step1 hμv
    exact ⟨Ψ, μ, hμ_eq, hμ_min, hΨ⟩
  have hμ_lt_v : μ.val < v := lt_of_le_of_ne hμ_le_v hμv
  let d : ℕ := v - μ.val
  let idx : Fin d → Fin n := fun a => ⟨μ.val + a.val, by omega⟩
  let T : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b : Fin d => B.L (idx a) 0 (idx b)
  -- Step 2: L_k(0) ∈ span{∂_{z_μ}, ..., ∂_{z_n}} and T is upper triangular with nonzero diagonal
  have step2 :
      (∀ k : Fin n, μ.val ≤ k.val → k.val < v → ∀ i : Fin n, i < μ → B.L k 0 i = 0) ∧
      (∀ a b : Fin d, T a b = (B.L (idx a)).apply (cplx (B.r (idx b))) 0) ∧
      T.IsUpperTriangular ∧
      (∀ a : Fin d, T a a ≠ 0) ∧
      IsUnit T := by
    have hNF := normalizedFacts Λ hstd hgamma B hhom
    have hspan_zero :
        ∀ k : Fin n, μ.val ≤ k.val → k.val < v → ∀ i : Fin n, i < μ → B.L k 0 i = 0 := by
      intro k hkμ hkv i hiμ
      have hk1 : p + 1 ≤ k.val := le_trans hp1_le_μ hkμ
      have hmem := hNF.2.1 k hk1 hkv
      have hΛk : Λ k = Λ ⟨v, hv⟩ := le_antisymm
        (Λ.mono (show k ≤ ⟨v, hv⟩ from le_of_lt hkv))
        (hμ_eq ▸ Λ.mono hkμ)
      have hi_not : i ∉ {j : Fin n | Λ j = Λ k} := by
        intro hj
        rw [Set.mem_ofPred_eq, hΛk] at hj
        exact not_le_of_gt hiμ (hμ_min i hj)
      exact span_cn_e_coeff_eq_zero hmem hi_not
    have hdz0 := (hNF.2.2 hnorm).2.1
    have hT_eq : ∀ a b : Fin d, T a b = (B.L (idx a)).apply (cplx (B.r (idx b))) 0 := by
      intro a b
      have hact : IsActiveSystemIdx p v (idx b) := Or.inr ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
      rw [VField.apply_def]
      simp_rw [hdz0 (idx b) hact]
      rw [Finset.sum_eq_single (idx b)]
      · simp [T]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (idx b)))
    have hT_tri : T.IsUpperTriangular := by
      intro a b hba
      rw [hT_eq a b]
      have hT := B.bs2_a (idx a) (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      have hb_lt : (idx b).val < (idx a).val := by
        dsimp [idx]
        have : b.val < a.val := hba
        omega
      exact hT.2.2 (idx b) (by dsimp [idx]; omega) hb_lt 0 (Set.mem_univ 0)
    have hT_diag : ∀ a : Fin d, T a a ≠ 0 := by
      intro a
      rw [hT_eq a a]
      exact B.bs2_e (idx a) (by dsimp [idx]; omega) (by dsimp [idx]; omega)
    have hT_unit : IsUnit T := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hT_tri]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => hT_diag a
    exact ⟨hspan_zero, hT_eq, hT_tri, hT_diag, hT_unit⟩
  -- Step 3: S := T⁻¹ and Y_m := ∑_k S_{mk} L_k(0)
  let S_mat : Matrix (Fin d) (Fin d) ℂ := T⁻¹
  let Y : Fin d → Cn n := fun m => ∑ k : Fin d, S_mat m k • B.L (idx k) 0
  have step3 :
      S_mat * T = 1 ∧ T * S_mat = 1 ∧
      (∀ m : Fin d, ∀ i : Fin n, i < μ → Y m i = 0) ∧
      (∀ m m' : Fin d, Y m (idx m') = if m = m' then 1 else 0) ∧
      (∀ k : Fin d, ∀ l : Fin n, v ≤ l.val →
        B.L (idx k) 0 l - ∑ m : Fin d, Y m l * T k m = 0) := by
    have hdet_unit : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp step2.2.2.2.2
    have hST : S_mat * T = 1 := Matrix.nonsing_inv_mul T hdet_unit
    have hTS : T * S_mat = 1 := Matrix.mul_nonsing_inv T hdet_unit
    have hY_lt : ∀ m : Fin d, ∀ i : Fin n, i < μ → Y m i = 0 := by
      intro m i hi
      dsimp [Y]
      rw [cn_sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      change S_mat m k * B.L (idx k) 0 i = 0
      rw [step2.1 (idx k) (by dsimp [idx]; omega) (by dsimp [idx]; omega) i hi, mul_zero]
    have hY_idx : ∀ m m' : Fin d, Y m (idx m') = if m = m' then 1 else 0 := by
      intro m m'
      dsimp [Y]
      rw [cn_sum_apply]
      have hmul : (∑ k : Fin d, (S_mat m k • B.L (idx k) 0) (idx m')) = (S_mat * T) m m' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl
      rw [hmul, hST, Matrix.one_apply]
    have hY_tail : ∀ k : Fin d, ∀ l : Fin n, v ≤ l.val →
        B.L (idx k) 0 l - ∑ m : Fin d, Y m l * T k m = 0 := by
      intro k l _
      have hsum : ∑ m : Fin d, Y m l * T k m = B.L (idx k) 0 l := by
        calc
          ∑ m : Fin d, Y m l * T k m
              = ∑ m : Fin d, (∑ k' : Fin d, S_mat m k' * B.L (idx k') 0 l) * T k m := by
                refine Finset.sum_congr rfl fun m _ => ?_
                dsimp [Y]
                rw [cn_sum_apply]
                rfl
          _ = ∑ m : Fin d, ∑ k' : Fin d, (T k m * S_mat m k') * B.L (idx k') 0 l := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k' _ => by ring
          _ = ∑ k' : Fin d, (∑ m : Fin d, T k m * S_mat m k') * B.L (idx k') 0 l := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [Finset.sum_mul]
          _ = ∑ k' : Fin d, (T * S_mat) k k' * B.L (idx k') 0 l := by
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [Matrix.mul_apply]
          _ = ∑ k' : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) k k' * B.L (idx k') 0 l := by
                rw [hTS]
          _ = B.L (idx k) 0 l := by
                rw [Finset.sum_eq_single k]
                · simp
                · intro k' _ hk'
                  simp [Ne.symm hk']
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ k))
      rw [hsum, sub_self]
    exact ⟨hST, hTS, hY_lt, hY_idx, hY_tail⟩
  -- Step 4: Define Ψ and verify Lemma c84:aux:W4-normalized-linear(a)
  have step4 :
      ∃ Ψ : Cn n ≃L[ℂ] Cn n,
        (∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j) ∧
        (∀ l : Fin n, v ≤ l.val → ∀ w : Cn n,
          Ψ w l = w l + ∑ m : Fin d, Y m l * w (idx m)) ∧
        (∀ l : Fin n, v ≤ l.val → ∀ z : Cn n,
          Ψ.symm z l = z l - ∑ m : Fin d, Y m l * z (idx m)) ∧
        (∀ l : Fin n, v ≤ l.val →
          ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
            ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i) ∧
        (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip ∧
        (∃ B' : BoundarySystem n Set.univ 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
          B' ∈ HomogeneousSystem p v Λ ∧
          Normalized p v B'.toBoundaryData ∧
          commutatorMultitypeV B' = commutatorMultitypeV B ∧
          B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0 ∧
          (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) := by
    let fwd : Cn n → Cn n := fun w =>
      Cn.mk fun j => if j.val < v then w j else w j + ∑ m : Fin d, Y m j * w (idx m)
    let bwd : Cn n → Cn n := fun z =>
      Cn.mk fun j => if j.val < v then z j else z j - ∑ m : Fin d, Y m j * z (idx m)
    have hidx_lt : ∀ m : Fin d, (idx m).val < v := fun m => by dsimp [idx]; omega
    have hfwd_idx : ∀ (w : Cn n) (m : Fin d), fwd w (idx m) = w (idx m) := fun w m => by
      dsimp [fwd]
      simp [hidx_lt m]
    have hbwd_idx : ∀ (z : Cn n) (m : Fin d), bwd z (idx m) = z (idx m) := fun z m => by
      dsimp [bwd]
      simp [hidx_lt m]
    let Ψ_lin : Cn n ≃ₗ[ℂ] Cn n :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun w => by
          apply Cn.ext
          intro j
          by_cases hj : j.val < v
          · simp [fwd, bwd, hj]
          · simp only [bwd, hj, ↓reduceIte]
            simp_rw [hfwd_idx w]
            simp only [fwd, hj, ↓reduceIte]
            ring
        right_inv := fun z => by
          apply Cn.ext
          intro j
          by_cases hj : j.val < v
          · simp [fwd, bwd, hj]
          · simp only [fwd, hj, ↓reduceIte]
            simp_rw [hbwd_idx z]
            simp only [bwd, hj, ↓reduceIte]
            ring
        map_add' := fun w₁ w₂ => by
          apply Cn.ext
          intro j
          by_cases hj : j.val < v
          · simp [fwd, hj]
          · simp only [fwd, PiLp.add_apply, hj, ↓reduceIte, mul_add, Finset.sum_add_distrib]
            ring
        map_smul' := fun c w => by
          apply Cn.ext
          intro j
          by_cases hj : j.val < v
          · simp [fwd, hj]
          · simp only [fwd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hj, ↓reduceIte,
              mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            ring }
    let Ψ : Cn n ≃L[ℂ] Cn n := Ψ_lin.toContinuousLinearEquiv
    have hhead : ∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j := by
      intro j hj w
      change fwd w j = w j
      simp [fwd, hj]
    have htail : ∀ l : Fin n, v ≤ l.val → ∀ w : Cn n,
        Ψ w l = w l + ∑ m : Fin d, Y m l * w (idx m) := by
      intro l hl w
      change fwd w l = _
      have hnot : ¬ l.val < v := not_lt.mpr hl
      simp [fwd, hnot]
    have hsymm_tail : ∀ l : Fin n, v ≤ l.val → ∀ z : Cn n,
        Ψ.symm z l = z l - ∑ m : Fin d, Y m l * z (idx m) := by
      intro l hl z
      change bwd z l = _
      have hnot : ¬ l.val < v := not_lt.mpr hl
      simp [bwd, hnot]
    have hlin : ∀ l : Fin n, v ≤ l.val →
        ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
          ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i := by
      intro l hl
      let c : Fin n → ℂ := fun i =>
        if i = l then 1
        else ∑ m : Fin d, if idx m = i then Y m l else 0
      refine ⟨c, fun i hi => ?_, fun w => ?_⟩
      · have hne : i ≠ l := Fin.ne_of_lt (by change i.val < l.val; omega)
        have hsum0 : ∑ m : Fin d, (if idx m = i then Y m l else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hm : idx m ≠ i := fun heq => by
            have := congrArg Fin.val heq
            dsimp [idx] at this
            have : i.val < μ.val := hi
            omega
          simp [hm]
        simp [c, hne, hsum0]
      · rw [htail l hl w]
        have hsplit : ∀ i : Fin n, c i * w i =
            (if i = l then w l else 0) +
            ∑ m : Fin d, (if idx m = i then Y m l * w (idx m) else 0) := by
          intro i
          by_cases hil : i = l
          · rw [hil]
            have hsum0' : ∑ m : Fin d, (if idx m = l then Y m l * w (idx m) else 0) = 0 := by
              refine Finset.sum_eq_zero fun m _ => ?_
              have hm : idx m ≠ l := fun heq => by have := congrArg Fin.val heq; have := hidx_lt m; omega
              simp [hm]
            simp [c, hsum0']
          · simp only [c, hil, ↓reduceIte, zero_add, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs with hm
            · rw [hm]
            · ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp
    obtain ⟨hΨ_kmaps, hB'⟩ := hnormLin Ψ.toLinearMap Ψ.bijective hhead hlin
    exact ⟨Ψ, hhead, htail, hsymm_tail, hlin, hΨ_kmaps, hB'⟩
  obtain ⟨Ψ, hΨ_head, _, hΨ_symm_tail, hΨ_lin, hΨ_kmaps, hB'⟩ := step4
  -- Step 5: Tail-slice tangency of Ψ^* L_k for 2 ≤ k ≤ v
  have step5 :
      ∀ k : Fin n, 1 ≤ k.val → k.val < v →
        IsTailTangent v (VField.pullback ⇑Ψ (B.L k)) := by
    intro k hk1 hkv l hl w
    have hKF := KFields Λ hstd.isFinite hΨ_kmaps
      (ofHol_mem_HclassVF (hL_hom k hk1 hkv)) (CVField.isPure_ofHol (B.L k))
    have hL'_hom : VField.pullback ⇑Ψ (B.L k) ∈ HclassVF10 Λ.recip (Λ.recip k) := by
      intro i
      have hi := (hKF.1 i).1
      rwa [CVField.pullback_ofHol, CVField.coeff, CVField.ofHol_hol] at hi
    by_cases hkμ : k < μ
    · exact coeff_eq_zero_of_lt_mu hv Λ hstd.isFinite hgamma hμ_eq hμ_min hkμ hL'_hom hl w
    · have hμ_le_k : μ ≤ k := not_lt.mp hkμ
      have hΛk : Λ k = Λ ⟨v, hv⟩ := le_antisymm
        (Λ.mono (show k ≤ ⟨v, hv⟩ from le_of_lt hkv))
        (hμ_eq ▸ Λ.mono hμ_le_k)
      have hΛl : Λ l = Λ ⟨v, hv⟩ :=
        (Weight.inGammaNV_iff (by omega) (by omega) Λ).mp hgamma l (by simpa using hl)
      have hwt0 : Λ.recip l - Λ.recip k = 0 := by
        rw [Weight.recip_apply, Weight.recip_apply, hΛl, hΛk, sub_self]
      have hcoeff0 := hL'_hom l
      rw [hwt0, (Hcalculus Λ hstd.isFinite).1.2.2.2] at hcoeff0
      obtain ⟨c₀, hc₀⟩ := hcoeff0
      have hw_eq : VField.pullback ⇑Ψ (B.L k) w l = VField.pullback ⇑Ψ (B.L k) 0 l := by
        change (VField.pullback ⇑Ψ (B.L k)).coeff l w = (VField.pullback ⇑Ψ (B.L k)).coeff l 0
        rw [← hc₀]
      rw [hw_eq, vfield_pullback_cle_apply, map_zero, hΨ_symm_tail l hl (B.L k 0)]
      let k₀ : Fin d := ⟨k.val - μ.val, by omega⟩
      have hk₀ : idx k₀ = k := Fin.ext (by dsimp [idx, k₀]; omega)
      rw [← hk₀]
      exact step3.2.2.2.2 k₀ l hl
  -- Step 6: Ψ(A_{v+1}) = A_{v+1} and preservation of IsTailFree
  have step6 :
      ⇑Ψ '' tailSubspace n v = tailSubspace n v ∧
      ∀ {α : Type} (g : Cn n → α), IsTailFree v g ↔ IsTailFree v (g ∘ ⇑Ψ) :=
    tailSubspace_image_and_isTailFree_of_head_eq Ψ hΨ_head
  exact ⟨Ψ, μ, hμ_eq, hμ_min, hΨ_head, hΨ_lin, hΨ_kmaps, hB', step5, step6.1, step6.2⟩

end Catlin.C84.W4
