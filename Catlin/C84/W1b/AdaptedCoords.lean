import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1a.LambdaTriangular
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.C84.W1b.LeviBlock
import Catlin.C84.W1b.LambdaTriangularProps
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.Cited.BasisExtension

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem foldr_zero_exp {m : ℕ} (l : _root_.List (Fin m))
    (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(0 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

private theorem foldr_single_notMem {m : ℕ} (l : _root_.List (Fin m)) {j : Fin m}
    (hj : j ∉ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ j := fun h => hj (by simp [h])
    have hjt : j ∉ t := fun h => hj (by simp [h])
    simp [Pi.single_eq_of_ne hne, ih hjt]

private theorem foldr_single_of_mem {m : ℕ} {l : _root_.List (Fin m)} (hl : l.Nodup) {j : Fin m}
    (hj : j ∈ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = D j f := by
  induction l with
  | nil => nomatch hj
  | cons a t ih =>
    rw [_root_.List.nodup_cons] at hl
    rcases _root_.List.mem_cons.mp hj with rfl | hjt
    · simp [foldr_single_notMem t hl.1 D f]
    · have hne : a ≠ j := fun h => hl.1 (h ▸ hjt)
      simp [Pi.single_eq_of_ne hne, ih hl.2 hjt]

private theorem wirt_single_zero {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt (Pi.single j 1) 0 f = dz j f := by
  unfold wirt wirtDir
  rw [foldr_zero_exp (_root_.List.finRange n) (fun k => dzbarDir (Cn.e k)) f,
    foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzDir (Cn.e k)) f]
  rfl

private theorem wt_single_zero {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ (Pi.single j 1) 0 = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem cn_e_apply_eq_single {n : ℕ} (j m : Fin n) :
    Cn.e j m = (Pi.single j (1 : ℂ) : Fin n → ℂ) m := by
  by_cases h : m = j
  · subst h; simp
  · simp [h]

private theorem psiMap_apply_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    psiMap M 0 = 0 := by
  apply Cn.ext
  intro k
  simp [psiMap]

private theorem leviBlock_of_system {n : ℕ} {V : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (S : BoundarySystem n V 0 p v) (hSWv : HypWv Λ S) :
    (∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ ξ : Cn n, dAt (cplx S.r1) 0 ξ = c₀ * ξ ⟨0, S.hn⟩) ∧
    (∀ X : VField n, X.apply (cplx S.r1) =ᶠ[nhds 0] 0 →
      (∀ j : Fin p,
        CVField.ddbar (cplx S.r1) (CVField.ofHol X)
          (CVField.ofBar (S.L ⟨j.val + 1, by have := S.hpv; have := S.hvn; omega⟩)) 0 = 0) →
      X 0 ∈ Submodule.span ℂ {u : Cn n | ∃ m : Fin n, p + 1 ≤ m.val ∧ u = Cn.e m}) := by
  let Lp : Fin p → VField n := fun j =>
    S.L ⟨j.val + 1, by have := S.hpv; have := S.hvn; omega⟩
  have hV_nhds : V ∈ nhds (0 : Cn n) := S.isOpen_ambient.mem_nhds S.hz₀
  have hLsmooth : ∀ j : Fin p, SmoothNear (Lp j) 0 := fun j =>
    ⟨V, S.isOpen_ambient, S.hz₀,
      S.Lj_smooth ⟨j.val + 1, by have := S.hpv; have := S.hvn; omega⟩
        (by dsimp; omega) (by dsimp; have := S.hpv; omega)⟩
  have hLtang : ∀ j : Fin p, (Lp j).apply (cplx S.r1) =ᶠ[nhds 0] 0 := fun j =>
    Filter.eventually_of_mem hV_nhds fun z hz =>
      S.bs1_tang ⟨j.val + 1, by have := S.hpv; have := S.hvn; omega⟩
        (by dsimp; omega) (by dsimp; omega) z hz
  have hG : IsUnit (Matrix.of fun i j : Fin p =>
      CVField.ddbar (cplx S.r1) (CVField.ofHol (Lp i)) (CVField.ofBar (Lp j)) 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr S.bs1_inv
  have hLB := leviBlock Λ hSWv.hypW S.r1 hSWv.r1_mem_one S.r1_zero
    (S.r1_def.dr_ne 0 S.hz₀) Lp hLsmooth hLtang hG
  exact ⟨hLB.1, hLB.2.2.2.2.1⟩

private theorem exists_blockDiag_extension {n v : ℕ} (hv : v < n) (Λ : Weight n)
    (rowV : Fin v → (Fin n → ℂ)) (hindep : LinearIndependent ℂ rowV)
    (hsupp : ∀ (k : Fin v) (m : Fin n),
      Λ m ≠ Λ ⟨k.val, Nat.lt_trans k.isLt hv⟩ → rowV k m = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      IsUnit A ∧
      LambdaBlockDiag Λ A ∧
      (∀ (k : Fin v) (m : Fin n), A ⟨k.val, Nat.lt_trans k.isLt hv⟩ m = rowV k m) := by
  classical
  let P : ∀ (μ : WithTop ℝ), {i : Fin n // Λ i = μ} → Prop :=
    fun _ x => x.1.val < v
  let d : ∀ (μ : WithTop ℝ), {x : {i : Fin n // Λ i = μ} // P μ x} →
      ({i : Fin n // Λ i = μ} → ℂ) :=
    fun _ x y => rowV ⟨x.1.1.val, x.2⟩ y.1
  have hd_indep : ∀ (μ : WithTop ℝ), LinearIndependent ℂ (d μ) := by
    intro μ
    let emb : {x : {i : Fin n // Λ i = μ} // P μ x} → Fin v :=
      fun x => ⟨x.1.1.val, x.2⟩
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have hval : a.1.1.val = b.1.1.val := congrArg (Fin.val (n := v)) hab
      exact Subtype.ext (Subtype.ext (Fin.ext hval))
    have hindep_emb : LinearIndependent ℂ (rowV ∘ emb) := hindep.comp emb hemb_inj
    rw [Fintype.linearIndependent_iff] at hindep_emb ⊢
    intro g hg
    refine hindep_emb g ?_
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
    by_cases hm : Λ m = μ
    · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d, emb] using congrFun hg ⟨m, hm⟩
    · refine Finset.sum_eq_zero fun x _ => ?_
      have hne : Λ m ≠ Λ ⟨(emb x).val, Nat.lt_trans (emb x).isLt hv⟩ := by
        have hx : Λ ⟨(emb x).val, Nat.lt_trans (emb x).isLt hv⟩ = μ := x.1.2
        rw [hx]
        exact hm
      rw [hsupp (emb x) m hne, mul_zero]
  let hex := fun (μ : WithTop ℝ) => Catlin.Cited.basisExtension_block (P μ) (hd_indep μ)
  let D : ∀ (μ : WithTop ℝ), Matrix {i : Fin n // Λ i = μ} {i : Fin n // Λ i = μ} ℂ :=
    fun μ => Classical.choose (Classical.choose_spec (hex μ))
  have hD_spec : ∀ (μ : WithTop ℝ),
      IsUnit (D μ) ∧ ∀ (x : {i : Fin n // Λ i = μ}) (hx : P μ x), D μ x = d μ ⟨x, hx⟩ := by
    intro μ
    have hs := Classical.choose_spec (Classical.choose_spec (hex μ))
    exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  let rowFor : ∀ (μ : WithTop ℝ), {i : Fin n // Λ i = μ} → Fin n → ℂ :=
    fun μ x m => if hm : Λ m = μ then D μ x ⟨m, hm⟩ else 0
  let invRowFor : ∀ (μ : WithTop ℝ), {i : Fin n // Λ i = μ} → Fin n → ℂ :=
    fun μ x m => if hm : Λ m = μ then (D μ)⁻¹ x ⟨m, hm⟩ else 0
  have hinvRowFor_self : ∀ {μ : WithTop ℝ} (x : {i : Fin n // Λ i = μ}),
      invRowFor (Λ x.1) ⟨x.1, rfl⟩ = invRowFor μ x := by
    intro μ ⟨k, hk⟩
    subst hk
    rfl
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k m => rowFor (Λ k) ⟨k, rfl⟩ m
  let Ainv : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k m => invRowFor (Λ k) ⟨k, rfl⟩ m
  have hmul : A * Ainv = 1 := by
    ext k m
    rw [Matrix.mul_apply]
    by_cases hm : Λ m = Λ k
    · have hsum_eq : (∑ r : Fin n, A k r * Ainv r m) =
          ∑ r : {i : Fin n // Λ i = Λ k}, D (Λ k) ⟨k, rfl⟩ r * (D (Λ k))⁻¹ r ⟨m, hm⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : Fin n => Λ r = Λ k))]
        · refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Subtype.ext rfl⟩)
            (fun r hr => ?_)
          have hrk : Λ r = Λ k := (Finset.mem_filter.mp hr).2
          have h1 : A k r = D (Λ k) ⟨k, rfl⟩ ⟨r, hrk⟩ := by simp [A, rowFor, hrk]
          have h2 : Ainv r m = (D (Λ k))⁻¹ ⟨r, hrk⟩ ⟨m, hm⟩ := by
            change invRowFor (Λ r) ⟨r, rfl⟩ m = _
            rw [congrFun (hinvRowFor_self ⟨r, hrk⟩) m]
            simp [invRowFor, hm]
          rw [h1, h2]
        · intro r _ hr
          have hrk : ¬ Λ r = Λ k := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [A, rowFor, hrk]
      rw [hsum_eq, ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv (D (Λ k)) ((Matrix.isUnit_iff_isUnit_det _).mp (hD_spec (Λ k)).1)]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hsub : (⟨k, rfl⟩ : {i : Fin n // Λ i = Λ k}) ≠ ⟨m, hm⟩ :=
          fun h => hkm (congrArg Subtype.val h)
        simp [hkm, hsub]
    · have hkm : k ≠ m := fun h => hm (h ▸ rfl)
      rw [Matrix.one_apply_ne hkm]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrk : Λ r = Λ k
      · have h2 : Ainv r m = 0 := by
          change invRowFor (Λ r) ⟨r, rfl⟩ m = 0
          rw [congrFun (hinvRowFor_self ⟨r, hrk⟩) m]
          simp [invRowFor, hm]
        rw [h2, mul_zero]
      · simp [A, rowFor, hrk]
  have hdet1 : A.det * Ainv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hA_unit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr
      ⟨⟨A.det, Ainv.det, hdet1, mul_comm Ainv.det A.det ▸ hdet1⟩, rfl⟩
  have hA_bd : LambdaBlockDiag Λ A := by
    intro k m hne
    simp [A, rowFor, hne]
  refine ⟨A, hA_unit, hA_bd, fun k m => ?_⟩
  let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hv⟩
  by_cases hm : Λ m = Λ k'
  · have hd_eq := congrFun ((hD_spec (Λ k')).2 ⟨k', rfl⟩ k.isLt) ⟨m, hm⟩
    simpa [A, rowFor, k', hm, d] using hd_eq
  · have h1 : A k' m = 0 := by simp [A, rowFor, k', hm]
    rw [h1, hsupp k m hm]

private theorem isBiholomorphOn_psiMap_preimage {n : ℕ}
    {M Minv : Matrix (Fin n) (Fin n) ℂ}
    (hMMinv : M * Minv = 1) (hMinvM : Minv * M = 1)
    {S : Set (Cn n)} (hS : IsOpen S) :
    IsBiholomorphOn (psiMap M) (psiMap M ⁻¹' S) S := by
  refine ⟨hS.preimage (differentiable_psiMap M).continuous, hS,
    (differentiable_psiMap M).differentiableOn, fun _ hw => hw,
    psiMap Minv, (differentiable_psiMap Minv).differentiableOn,
    fun z hz => ?_, fun w _ => ?_, fun z _ => ?_⟩
  · show psiMap M (psiMap Minv z) ∈ S
    rw [← psiMap_mul, hMMinv, psiMap_one]
    exact hz
  · rw [← psiMap_mul, hMinvM, psiMap_one]
  · rw [← psiMap_mul, hMMinv, psiMap_one]

private theorem satisfiesTOn_pullback_biholo {n : ℕ} {V U S' S : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) (hS'V : S' ⊆ V) (hMapsS : Set.MapsTo Φ S' S)
    {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    {X : VField n} (hX : D.SatisfiesTOn p μ hn S X) :
    (D.pullback Φ).SatisfiesTOn p μ hn S' (VField.pullback Φ X) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hr0).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r ⟨0, hn⟩) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.1 (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_c2 : ContDiffAt ℝ 2 (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hr0).of_le (by simp)).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))
    simp only [BoundaryData.pullback_L, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
    change CVField.ddbar (cplx (D.r ⟨0, hn⟩) ∘ Φ)
      (CVField.pullback Φ (CVField.ofHol X))
      (CVField.pullback Φ (CVField.ofBar (D.L j))) w = 0
    rw [CVField.pullback_ddbar hΦ _ _ hwV hr_c2]
    exact hX.2.1 j hj1 hjp (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r k)) (Φ w) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hrk k hk1 hkμ)).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r k) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.2.2 k hk1 hkμ (Φ w) (hMapsS hw)

/-- [c84:aux:W1-adapted-coords] Existence and pullback properties of adapted `Λ`-triangular and `Λ`-block-diagonal linear coordinates. -/
theorem adaptedCoords {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hv : v < n) (hWv : HypWv Λ B) :
    let HasFirstVRows : Matrix (Fin n) (Fin n) ℂ → Prop := fun A =>
      (∀ k : Fin n, k.val ≤ p → ∀ m : Fin n, A k m = Cn.e k m) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ m : Fin n, A k m = dz m (cplx (B.r k)) 0)
    (∃ A : Matrix (Fin n) (Fin n) ℂ,
      IsUnit A ∧
      LambdaTriangular Λ A ∧
      HasFirstVRows A ∧
      ∃ j : Fin (n - v) → Fin n,
        StrictMono j ∧
        (∀ i : Fin (n - v), p + 1 ≤ (j i).val) ∧
        ∀ (i : Fin (n - v)) (m : Fin n),
          A ⟨v + i.val, by omega⟩ m = Cn.e (j i) m) ∧
    (Λ.IsFinite → IsHomogRelativeTo Λ B →
      ∃ A : Matrix (Fin n) (Fin n) ℂ,
        IsUnit A ∧ LambdaBlockDiag Λ A ∧ HasFirstVRows A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      IsUnit A → LambdaTriangular Λ A → HasFirstVRows A →
      let U' : Set (Cn n) := psiMap A⁻¹ ⁻¹' U
      let D' : BoundaryData n :=
        { r := fun k w => B.r k (psiMap A⁻¹ w)
          L := fun j => VField.pullback (psiMap A⁻¹) (B.L j)
          c := B.c
          w := B.w
          useIm := B.useIm }
      ∃ B' : BoundarySystem n U' 0 p v,
        B'.toBoundaryData = D' ∧
        HypWv Λ B' ∧
        (∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ ξ : Cn n, dAt (cplx B'.r1) 0 ξ = c₀ * ξ ⟨0, B'.hn⟩) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ ξ : Cn n, dAt (cplx (B'.r k)) 0 ξ = ξ k) ∧
        (∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v →
          (∀ g : GermConvention n U 0,
            B.toBoundaryData.IsSectionT U p μ B.hn 0 g →
            ∃ g' : GermConvention n U' 0,
              g'.nhd = psiMap A⁻¹ ⁻¹' g.nhd ∧
              g'.field = VField.pullback (psiMap A⁻¹) g.field ∧
              B'.toBoundaryData.IsSectionT U' p μ B'.hn 0 g') ∧
          (∀ g' : GermConvention n U' 0,
            B'.toBoundaryData.IsSectionT U' p μ B'.hn 0 g' →
            ∃ g : GermConvention n U 0,
              g.nhd = psiMap A ⁻¹' g'.nhd ∧
              g.field = VField.pullback (psiMap A) g'.field ∧
              B.toBoundaryData.IsSectionT U p μ B.hn 0 g ∧
              VField.pullback (psiMap A⁻¹) g.field = g'.field) ∧
          (∀ X : VField n,
            VField.pullback (psiMap A) (VField.pullback (psiMap A⁻¹) X) = X ∧
            VField.pullback (psiMap A⁻¹) (VField.pullback (psiMap A) X) = X)) ∧
        (LambdaBlockDiag Λ A → IsHomogRelativeTo Λ B → IsHomogRelativeTo Λ B')) := by
  intro HasFirstVRows
  let rowV : Fin v → (Fin n → ℂ) := fun k m =>
    if k.val ≤ p then Cn.e ⟨k.val, Nat.lt_trans k.isLt hv⟩ m
    else dz m (cplx (B.r ⟨k.val, Nat.lt_trans k.isLt hv⟩)) 0
  -- Step 1: First v rows are Λ-triangular.
  have step1 : ∀ (k : Fin v) (m : Fin n),
      Λ ⟨k.val, Nat.lt_trans k.isLt hv⟩ < Λ m → rowV k m = 0 := by
    intro k m hlt
    let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hv⟩
    dsimp only [rowV]
    split_ifs with hkp
    · have hmk : m ≠ k' := fun h => ne_of_lt hlt (h ▸ rfl)
      simp [k', hmk]
    · have hk1 : p + 1 ≤ k'.val := by dsimp [k']; omega
      have hkv : k'.val < v := k.isLt
      have hrk := hWv.rk_mem k' hk1 hkv
      have hrec : Λ.recip m < Λ.recip k' := by
        rw [Weight.recip_apply, Weight.recip_apply]
        exact (wtRecip_lt_wtRecip_iff (Λ.one_le k') (Λ.one_le m)).mpr hlt
      have hwt : wt Λ.recip (Pi.single m 1) 0 < Λ.recip k' := by
        rwa [wt_single_zero]
      have hw0 := hrk.2 (Pi.single m 1) 0 hwt
      rwa [wirt_single_zero] at hw0
  -- Step 2: For p + 1 ≤ i.val < v, (B.L i) 0 vanishes in coordinates 0 .. p.
  have step2 : ∀ (i : Fin n), p + 1 ≤ i.val → i.val < v →
      ∀ (m : Fin n), m.val ≤ p → (B.L i) 0 m = 0 := by
    intro i hi1 hiv m hmp
    have hU_nhds : U ∈ nhds (0 : Cn n) := B.isOpen_ambient.mem_nhds B.hz₀
    have hsat := B.bs2_a i hi1 hiv
    have htang : (B.L i).apply (cplx B.r1) =ᶠ[nhds 0] 0 :=
      Filter.eventually_of_mem hU_nhds fun z hz => hsat.1 z hz
    have hddbar : ∀ j : Fin p,
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L i))
          (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) 0 = 0 :=
      fun j => hsat.2.1 ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩
        (by dsimp; omega) (by dsimp; omega) 0 B.hz₀
    have hmem := (leviBlock_of_system Λ B hWv).2 (B.L i) htang hddbar
    let φ : Cn n →ₗ[ℂ] ℂ := (EuclideanSpace.proj m).toLinearMap
    have hle : Submodule.span ℂ {u : Cn n | ∃ m' : Fin n, p + 1 ≤ m'.val ∧ u = Cn.e m'} ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro u ⟨m', hm'1, rfl⟩
      have hne : m ≠ m' := by intro h; subst h; omega
      simp [LinearMap.mem_ker, φ, hne]
    exact hle hmem
  -- Step 3: The first v rows rowV are linearly independent over ℂ.
  have step3 : LinearIndependent ℂ rowV := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_m : ∀ m : Fin n, ∑ q : Fin v, g q * rowV q m = 0 := fun m => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg m
    have hg_high : ∀ (d : ℕ) (k : Fin v), p + 1 ≤ k.val → v - 1 - k.val ≤ d → g k = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk1 hkd
        let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hv⟩
        have hpair : ∑ q : Fin v, g q * (∑ m : Fin n, (B.L k' 0) m * rowV q m) = 0 := by
          calc ∑ q : Fin v, g q * (∑ m : Fin n, (B.L k' 0) m * rowV q m)
              = ∑ m : Fin n, (B.L k' 0) m * (∑ q : Fin v, g q * rowV q m) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ m : Fin n, (B.L k' 0) m * 0 :=
                  Finset.sum_congr rfl fun m _ => by rw [hg_m m]
            _ = 0 := by simp
        rw [Finset.sum_eq_single k] at hpair
        · have hnotp : ¬ k.val ≤ p := by omega
          have hdiag : (∑ m : Fin n, (B.L k' 0) m * rowV k m) = (B.L k').apply (cplx (B.r k')) 0 := by
            simp only [rowV, hnotp, ↓reduceIte, VField.apply_def]
            rfl
          rw [hdiag] at hpair
          exact (mul_eq_zero.mp hpair).resolve_right (B.bs2_e k' hk1 k.isLt)
        · intro q _ hqk
          have hq_val_ne : q.val ≠ k.val := fun h => hqk (Fin.ext h)
          have hqk_lt : q.val < k.val := by have := q.isLt; omega
          by_cases hqp : q.val ≤ p
          · have h0 : ∑ m : Fin n, (B.L k' 0) m * rowV q m = 0 := by
              simp only [rowV, hqp, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨q.val, Nat.lt_trans q.isLt hv⟩]
              · simp [step2 k' hk1 k.isLt ⟨q.val, Nat.lt_trans q.isLt hv⟩ hqp]
              · intro m _ hmq
                simp [hmq]
              · intro h
                exact False.elim (h (Finset.mem_univ _))
            rw [h0, mul_zero]
          · let q' : Fin n := ⟨q.val, Nat.lt_trans q.isLt hv⟩
            have h0 : ∑ m : Fin n, (B.L k' 0) m * rowV q m = 0 := by
              simp only [rowV, hqp, ↓reduceIte]
              change (B.L k').apply (cplx (B.r q')) 0 = 0
              exact (B.bs2_a k' hk1 k.isLt).2.2 q' (by dsimp [q']; omega) hqk_lt 0 B.hz₀
            rw [h0, mul_zero]
        · intro h
          exact False.elim (h (Finset.mem_univ k))
      | succ d ih =>
        intro k hk1 hkd
        let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hv⟩
        have hpair : ∑ q : Fin v, g q * (∑ m : Fin n, (B.L k' 0) m * rowV q m) = 0 := by
          calc ∑ q : Fin v, g q * (∑ m : Fin n, (B.L k' 0) m * rowV q m)
              = ∑ m : Fin n, (B.L k' 0) m * (∑ q : Fin v, g q * rowV q m) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ m : Fin n, (B.L k' 0) m * 0 :=
                  Finset.sum_congr rfl fun m _ => by rw [hg_m m]
            _ = 0 := by simp
        rw [Finset.sum_eq_single k] at hpair
        · have hnotp : ¬ k.val ≤ p := by omega
          have hdiag : (∑ m : Fin n, (B.L k' 0) m * rowV k m) = (B.L k').apply (cplx (B.r k')) 0 := by
            simp only [rowV, hnotp, ↓reduceIte, VField.apply_def]
            rfl
          rw [hdiag] at hpair
          exact (mul_eq_zero.mp hpair).resolve_right (B.bs2_e k' hk1 k.isLt)
        · intro q _ hqk
          have hq_val_ne : q.val ≠ k.val := fun h => hqk (Fin.ext h)
          by_cases hqk_lt : q.val < k.val
          · by_cases hqp : q.val ≤ p
            · have h0 : ∑ m : Fin n, (B.L k' 0) m * rowV q m = 0 := by
                simp only [rowV, hqp, ↓reduceIte]
                rw [Finset.sum_eq_single ⟨q.val, Nat.lt_trans q.isLt hv⟩]
                · simp [step2 k' hk1 k.isLt ⟨q.val, Nat.lt_trans q.isLt hv⟩ hqp]
                · intro m _ hmq
                  simp [hmq]
                · intro h
                  exact False.elim (h (Finset.mem_univ _))
              rw [h0, mul_zero]
            · let q' : Fin n := ⟨q.val, Nat.lt_trans q.isLt hv⟩
              have h0 : ∑ m : Fin n, (B.L k' 0) m * rowV q m = 0 := by
                simp only [rowV, hqp, ↓reduceIte]
                change (B.L k').apply (cplx (B.r q')) 0 = 0
                exact (B.bs2_a k' hk1 k.isLt).2.2 q' (by dsimp [q']; omega) hqk_lt 0 B.hz₀
              rw [h0, mul_zero]
          · have hkq_lt : k.val < q.val := by omega
            have hgq : g q = 0 := ih q (by omega) (by have := q.isLt; omega)
            rw [hgq, zero_mul]
        · intro h
          exact False.elim (h (Finset.mem_univ k))
    intro k
    by_cases hkp : k.val ≤ p
    · have hk0 := hg_m ⟨k.val, Nat.lt_trans k.isLt hv⟩
      rw [Finset.sum_eq_single k] at hk0
      · simpa [rowV, hkp] using hk0
      · intro q _ hqk
        by_cases hqp : q.val ≤ p
        · have hne : (⟨k.val, Nat.lt_trans k.isLt hv⟩ : Fin n) ≠
              ⟨q.val, Nat.lt_trans q.isLt hv⟩ := fun h => hqk (Fin.ext (Fin.ext_iff.mp h).symm)
          simp [rowV, hqp, hne]
        · rw [hg_high (v - 1 - q.val) q (by omega) le_rfl, zero_mul]
      · intro h
        exact False.elim (h (Finset.mem_univ k))
    · exact hg_high (v - 1 - k.val) k (by omega) le_rfl
  -- Step 4: Extend rowV by standard basis rows to an invertible Λ-triangular matrix A.
  have step4 : ∃ A : Matrix (Fin n) (Fin n) ℂ,
      IsUnit A ∧
      LambdaTriangular Λ A ∧
      HasFirstVRows A ∧
      ∃ j : Fin (n - v) → Fin n,
        StrictMono j ∧
        (∀ i : Fin (n - v), p + 1 ≤ (j i).val) ∧
        ∀ (i : Fin (n - v)) (m : Fin n),
          A ⟨v + i.val, by omega⟩ m = Cn.e (j i) m := by
    obtain ⟨_, j, A, hj_mono, hj_bound, hj_not_span, hA_unit, hA_first, hA_rest⟩ :=
      Catlin.Cited.basisExtension_matrix step3
    have hFirstA : HasFirstVRows A := by
      refine ⟨fun k hkp m => ?_, fun k hk1 hkv m => ?_⟩
      · have hkv : k.val < v := by have := B.hpv; omega
        have hrow := congrFun (hA_first ⟨k.val, hkv⟩) m
        simpa [rowV, hkp] using hrow
      · have hnotp : ¬ k.val ≤ p := by omega
        have hrow := congrFun (hA_first ⟨k.val, hkv⟩) m
        simpa [rowV, hnotp] using hrow
    have hj_ge : ∀ i : Fin (n - v), p + 1 ≤ (j i).val := by
      intro i
      by_contra hlt
      have hle : (j i).val ≤ p := by omega
      have hjv : (j i).val < v := by have := B.hpv; omega
      have hrow_eq : (Pi.single (j i) (1 : ℂ) : Fin n → ℂ) = rowV ⟨(j i).val, hjv⟩ := by
        funext m
        rw [← cn_e_apply_eq_single]
        simp [rowV, hle]
      exact hj_not_span i (Submodule.subset_span ⟨⟨(j i).val, hjv⟩, hrow_eq.symm⟩)
    have hAtri : LambdaTriangular Λ A := by
      intro r c hlt
      by_cases hrv : r.val < v
      · have hrow := congrFun (hA_first ⟨r.val, hrv⟩) c
        exact hrow.trans (step1 ⟨r.val, hrv⟩ c hlt)
      · let i : Fin (n - v) := ⟨r.val - v, by omega⟩
        have hr_eq : r = ⟨v + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hjr : j i ≤ r := by
          change (j i).val ≤ r.val
          have hb : (j i).val ≤ v + i.val := hj_bound i
          have hiv : i.val = r.val - v := rfl
          omega
        rw [hr_eq, congrFun (hA_rest i) c]
        have hji_lt : Λ (j i) < Λ c := lt_of_le_of_lt (Λ.mono hjr) (hr_eq ▸ hlt)
        have hne : c ≠ j i := fun h => ne_of_lt hji_lt (h ▸ rfl)
        simp [Pi.single_eq_of_ne hne]
    refine ⟨A, hA_unit, hAtri, hFirstA, j, hj_mono, hj_ge, fun i m => ?_⟩
    rw [congrFun (hA_rest i) m, ← cn_e_apply_eq_single]
  -- Step 5: In the homogeneous case, extend rowV blockwise to an invertible Λ-block-diagonal A.
  have step5 : Λ.IsFinite → IsHomogRelativeTo Λ B →
      ∃ A : Matrix (Fin n) (Fin n) ℂ,
        IsUnit A ∧ LambdaBlockDiag Λ A ∧ HasFirstVRows A := by
    intro _ hHom
    have hrowV_supp : ∀ (k : Fin v) (m : Fin n),
        Λ m ≠ Λ ⟨k.val, Nat.lt_trans k.isLt hv⟩ → rowV k m = 0 := by
      intro k m hne
      let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hv⟩
      dsimp only [rowV]
      split_ifs with hkp
      · have hmk : m ≠ k' := fun h => hne (h ▸ rfl)
        simp [k', hmk]
      · have hk1 : p + 1 ≤ k'.val := by dsimp [k']; omega
        obtain ⟨P, hP, hEqOn⟩ := hHom.2.1 k' hk1 k.isLt
        have hev : cplx (B.r k') =ᶠ[nhds 0] Poly.toFn P :=
          Filter.eventually_of_mem (B.isOpen_ambient.mem_nhds B.hz₀) fun z hz => hEqOn hz
        rw [← wirt_single_zero m (cplx (B.r k')),
          wirt_congr_of_eventuallyEq (Pi.single m 1) 0 hev,
          (Aclass.basic Λ).2.2.2.2.1.1 P (Pi.single m 1) 0]
        have hzc : Poly.zcoeff P (Pi.single m 1) 0 = 0 := by
          by_contra hzne
          have hwt := mem_Hclass_iff.mp hP (Pi.single m 1) 0 hzne
          rw [wt_single_zero] at hwt
          exact hne (wtRecip_inj (Λ.one_le m) (Λ.one_le k') hwt)
        rw [hzc, mul_zero]
    obtain ⟨A, hA_unit, hA_bd, hA_first⟩ := exists_blockDiag_extension hv Λ rowV step3 hrowV_supp
    refine ⟨A, hA_unit, hA_bd, fun k hkp m => ?_, fun k hk1 hkv m => ?_⟩
    · have hkv : k.val < v := by have := B.hpv; omega
      simpa [rowV, hkp] using hA_first ⟨k.val, hkv⟩ m
    · have hnotp : ¬ k.val ≤ p := by omega
      simpa [rowV, hnotp] using hA_first ⟨k.val, hkv⟩ m
  -- Step 6: Weight-class and homogeneity pullback invariance under ψ_{A⁻¹}.
  have step6 : ∀ (A : Matrix (Fin n) (Fin n) ℂ),
      IsUnit A → LambdaTriangular Λ A →
      ∀ (B' : BoundarySystem n (psiMap A⁻¹ ⁻¹' U) 0 p v),
        B'.toBoundaryData = B.toBoundaryData.pullback (psiMap A⁻¹) →
        HypWv Λ B' ∧
        (LambdaBlockDiag Λ A → IsHomogRelativeTo Λ B → IsHomogRelativeTo Λ B') := by
    intro A hAu hAtri B' hB'D
    have hProps := LambdaTriangular.props Λ
    have hAinv_tri : LambdaTriangular Λ A⁻¹ := (hProps.1.2.2 A hAu).1 hAtri
    have hr_eq : ∀ k : Fin n, cplx (B'.r k) = cplx (B.r k) ∘ psiMap A⁻¹ := by
      intro k
      have hk := congrFun (congrArg BoundaryData.r hB'D) k
      funext w
      simp [cplx, hk]
    have hL_eq : ∀ i : Fin n, B'.L i = VField.pullback (psiMap A⁻¹) (B.L i) := by
      intro i
      exact congrFun (congrArg BoundaryData.L hB'D) i
    have h0_eq : (⟨0, B'.hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
    have hWv' : HypWv Λ B' :=
      { hypW := hWv.hypW
        r1_mem := by
          rw [h0_eq, hr_eq ⟨0, B.hn⟩]
          exact hProps.2.1.1 A⁻¹ _ _ hAinv_tri hWv.r1_mem
        rk_mem := fun k hk1 hkv => by
          rw [hr_eq k]
          exact hProps.2.1.1 A⁻¹ _ _ hAinv_tri (hWv.rk_mem k hk1 hkv) }
    refine ⟨hWv', fun hAbd hHom => ?_⟩
    have hAinv_bd : LambdaBlockDiag Λ A⁻¹ := (hProps.1.2.2 A hAu).2 hAbd
    have hFnOn_pull : ∀ (t : ℝ) (f : Cn n → ℂ),
        f ∈ HclassFnOn U Λ.recip t →
          f ∘ psiMap A⁻¹ ∈ HclassFnOn (psiMap A⁻¹ ⁻¹' U) Λ.recip t := by
      intro t f ⟨P, hP, hEqOn⟩
      obtain ⟨Q, hQ, hQeq⟩ := hProps.2.1.2 A⁻¹ t (Poly.toFn P) hAinv_bd ⟨P, hP, rfl⟩
      refine ⟨Q, hQ, fun w hw => ?_⟩
      change f (psiMap A⁻¹ w) = Poly.toFn Q w
      rw [hEqOn hw, ← congrFun hQeq w]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [h0_eq, hr_eq ⟨0, B.hn⟩]
      exact hFnOn_pull _ _ hHom.1
    · intro k hk1 hkv
      rw [hr_eq k]
      exact hFnOn_pull _ _ (hHom.2.1 k hk1 hkv)
    · intro i hi1 hiv k
      choose P hP hEqOn using fun j : Fin n => hHom.2.2 i hi1 hiv j
      let Y : VField n := VField.ofCoeff fun j => Poly.toFn (P j)
      have hY : Y ∈ HclassVF10 Λ.recip (Λ.recip i) := by
        intro j
        rw [VField.coeff_ofCoeff]
        exact ⟨P j, hP j, rfl⟩
      obtain ⟨Q, hQ, hQeq⟩ := (hProps.2.2 A hAu).2.2 hAbd (Λ.recip i) Y hY k
      refine ⟨Q, hQ, fun w hw => ?_⟩
      have hpb1 := congrFun (congrArg (fun Z : VField n => Z.coeff k) ((hProps.2.2 A hAu).1 (B.L i))) w
      have hpb2 := congrFun (congrArg (fun Z : VField n => Z.coeff k) ((hProps.2.2 A hAu).1 Y)) w
      simp only [VField.coeff_ofCoeff] at hpb1 hpb2
      rw [hL_eq i, ← hpb1, ← congrFun hQeq w, ← hpb2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hEqOn j hw]
      dsimp only [Y]
      rw [VField.coeff_ofCoeff]
  -- Step 7: Chain rule for ∂ρ₁(0) and ∂ρ_k(0) (p + 2 ≤ k ≤ v).
  have step7 : ∀ (A : Matrix (Fin n) (Fin n) ℂ),
      IsUnit A → HasFirstVRows A →
      ∀ (B' : BoundarySystem n (psiMap A⁻¹ ⁻¹' U) 0 p v),
        B'.toBoundaryData = B.toBoundaryData.pullback (psiMap A⁻¹) →
        HypWv Λ B' →
        (∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ ξ : Cn n, dAt (cplx B'.r1) 0 ξ = c₀ * ξ ⟨0, B'.hn⟩) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ ξ : Cn n, dAt (cplx (B'.r k)) 0 ξ = ξ k) := by
    intro A hAu hFirst B' hB'D hWv'
    refine ⟨(leviBlock_of_system Λ B' hWv').1, fun k hk1 hkv η => ?_⟩
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hLeft : ∀ w : Cn n, psiMap A (psiMap A⁻¹ w) = w := fun w => by
      rw [← psiMap_mul, hAAinv, psiMap_one]
    have hRight : ∀ z : Cn n, psiMap A⁻¹ (psiMap A z) = z := fun z => by
      rw [← psiMap_mul, hAinvA, psiMap_one]
    let LA : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap
      { toFun := psiMap A
        map_add' := psiMap_add_vec A
        map_smul' := psiMap_smul_vec A }
    have hLA_eq : (LA : Cn n → Cn n) = psiMap A := rfl
    have hfderivA : fderiv ℂ (psiMap A) 0 = LA := by
      rw [← hLA_eq]
      exact LA.fderiv
    have hrk_eq : B'.r k = fun w => B.r k (psiMap A⁻¹ w) :=
      congrFun (congrArg BoundaryData.r hB'D) k
    have hcplx_comp : cplx (B'.r k) ∘ psiMap A = cplx (B.r k) := by
      funext z
      simp only [Function.comp_apply, cplx, hrk_eq, hRight z]
    have hcplx_smooth : ContDiffOn ℝ ∞ (cplx (B'.r k)) (psiMap A⁻¹ ⁻¹' U) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (B'.rk_smooth k hk1 hkv)
    have hdiff_B' : DifferentiableAt ℝ (cplx (B'.r k)) (psiMap A 0) := by
      rw [psiMap_apply_zero]
      exact (hcplx_smooth.contDiffAt (B'.isOpen_ambient.mem_nhds B'.hz₀)).differentiableAt (by simp)
    have hchain := dAt_comp_holomorphic hdiff_B' (differentiable_psiMap A 0) (psiMap A⁻¹ η)
    rw [hcplx_comp, psiMap_apply_zero, hfderivA] at hchain
    change dAt (cplx (B.r k)) 0 (psiMap A⁻¹ η) =
      dAt (cplx (B'.r k)) 0 (psiMap A (psiMap A⁻¹ η)) at hchain
    rw [hLeft η] at hchain
    rw [← hchain, dAt_def]
    calc ∑ m : Fin n, dz m (cplx (B.r k)) 0 * (psiMap A⁻¹ η) m
        = ∑ m : Fin n, A k m * (psiMap A⁻¹ η) m :=
            Finset.sum_congr rfl fun m _ => by rw [hFirst.2 k hk1 hkv m]
      _ = psiMap A (psiMap A⁻¹ η) k := (psiMap_apply A (psiMap A⁻¹ η) k).symm
      _ = η k := by rw [hLeft η]
  -- Step 8: Biholomorphic pullback gives B' and the bijection of section germs of 𝒯_{μ+1}.
  have step8 : ∀ (A : Matrix (Fin n) (Fin n) ℂ),
      IsUnit A →
      let U' : Set (Cn n) := psiMap A⁻¹ ⁻¹' U
      let D' : BoundaryData n := B.toBoundaryData.pullback (psiMap A⁻¹)
      ∃ B' : BoundarySystem n U' 0 p v,
        B'.toBoundaryData = D' ∧
        (∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v →
          (∀ g : GermConvention n U 0,
            B.toBoundaryData.IsSectionT U p μ B.hn 0 g →
            ∃ g' : GermConvention n U' 0,
              g'.nhd = psiMap A⁻¹ ⁻¹' g.nhd ∧
              g'.field = VField.pullback (psiMap A⁻¹) g.field ∧
              B'.toBoundaryData.IsSectionT U' p μ B'.hn 0 g') ∧
          (∀ g' : GermConvention n U' 0,
            B'.toBoundaryData.IsSectionT U' p μ B'.hn 0 g' →
            ∃ g : GermConvention n U 0,
              g.nhd = psiMap A ⁻¹' g'.nhd ∧
              g.field = VField.pullback (psiMap A) g'.field ∧
              B.toBoundaryData.IsSectionT U p μ B.hn 0 g ∧
              VField.pullback (psiMap A⁻¹) g.field = g'.field) ∧
          (∀ X : VField n,
            VField.pullback (psiMap A) (VField.pullback (psiMap A⁻¹) X) = X ∧
            VField.pullback (psiMap A⁻¹) (VField.pullback (psiMap A) X) = X)) := by
    intro A hAu U' D'
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hLeft : ∀ w : Cn n, psiMap A (psiMap A⁻¹ w) = w := fun w => by
      rw [← psiMap_mul, hAAinv, psiMap_one]
    have hRight : ∀ z : Cn n, psiMap A⁻¹ (psiMap A z) = z := fun z => by
      rw [← psiMap_mul, hAinvA, psiMap_one]
    have hBiU' : IsBiholomorphOn (psiMap A⁻¹) U' U :=
      isBiholomorphOn_psiMap_preimage hAinvA hAAinv B.isOpen_ambient
    have h0U' : (0 : Cn n) ∈ U' := by
      show psiMap A⁻¹ 0 ∈ U
      rw [psiMap_apply_zero]
      exact B.hz₀
    obtain ⟨B', hB'D, _, _⟩ :=
      (Catlin.C84.BoundarySystem.pullback B hBiU' h0U' (psiMap_apply_zero A⁻¹)).2.2
    have hpb1 : ∀ X : VField n,
        VField.pullback (psiMap A) (VField.pullback (psiMap A⁻¹) X) = X := fun X =>
      funext fun z => VField.pullback_inv_cancel isOpen_univ isOpen_univ
        (differentiable_psiMap A).differentiableOn
        (differentiable_psiMap A⁻¹).differentiableOn
        (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)
        (fun y _ => hRight y) (fun w _ => hLeft w) X (Set.mem_univ z)
    have hpb2 : ∀ X : VField n,
        VField.pullback (psiMap A⁻¹) (VField.pullback (psiMap A) X) = X := fun X =>
      funext fun w => VField.pullback_inv_cancel isOpen_univ isOpen_univ
        (differentiable_psiMap A⁻¹).differentiableOn
        (differentiable_psiMap A).differentiableOn
        (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)
        (fun y _ => hLeft y) (fun z _ => hRight z) X (Set.mem_univ w)
    refine ⟨B', hB'D, fun μ _ hμv => ⟨?_, ?_, fun X => ⟨hpb1 X, hpb2 X⟩⟩⟩
    · intro g hg
      have hBi_g : IsBiholomorphOn (psiMap A⁻¹) (psiMap A⁻¹ ⁻¹' g.nhd) g.nhd :=
        isBiholomorphOn_psiMap_preimage hAinvA hAAinv g.isOpen_nhd
      let g' : GermConvention n U' 0 :=
        { nhd := psiMap A⁻¹ ⁻¹' g.nhd
          field := VField.pullback (psiMap A⁻¹) g.field
          isOpen_nhd := hBi_g.isOpen_source
          mem_nhd := by
            show psiMap A⁻¹ 0 ∈ g.nhd
            rw [psiMap_apply_zero]
            exact g.mem_nhd
          nhd_subset := Set.preimage_mono g.nhd_subset
          smooth_field := VField.pullback_contDiffOn hBi_g g.smooth_field }
      refine ⟨g', rfl, rfl, ?_⟩
      unfold BoundaryData.IsSectionT
      rw [hB'D]
      exact satisfiesTOn_pullback_biholo hBiU' (Set.preimage_mono g.nhd_subset) (fun _ hw => hw)
        B.hn B.r1_def.smooth (fun k hk1 hkμ => B.rk_smooth k hk1 (Nat.lt_of_lt_of_le hkμ hμv)) hg
    · intro g' hg'
      have hBi_g' : IsBiholomorphOn (psiMap A) (psiMap A ⁻¹' g'.nhd) g'.nhd :=
        isBiholomorphOn_psiMap_preimage hAAinv hAinvA g'.isOpen_nhd
      have hU_pre : psiMap A ⁻¹' U' = U := by
        ext z
        simp only [Set.mem_preimage, U', hRight z]
      have hBiU : IsBiholomorphOn (psiMap A) U U' := by
        rw [← hU_pre]
        exact isBiholomorphOn_psiMap_preimage hAAinv hAinvA B'.isOpen_ambient
      have hsub_U : psiMap A ⁻¹' g'.nhd ⊆ U := by
        rw [← hU_pre]
        exact Set.preimage_mono g'.nhd_subset
      let g : GermConvention n U 0 :=
        { nhd := psiMap A ⁻¹' g'.nhd
          field := VField.pullback (psiMap A) g'.field
          isOpen_nhd := hBi_g'.isOpen_source
          mem_nhd := by
            show psiMap A 0 ∈ g'.nhd
            rw [psiMap_apply_zero]
            exact g'.mem_nhd
          nhd_subset := hsub_U
          smooth_field := VField.pullback_contDiffOn hBi_g' g'.smooth_field }
      refine ⟨g, rfl, rfl, ?_, hpb2 g'.field⟩
      unfold BoundaryData.IsSectionT
      have hsat := satisfiesTOn_pullback_biholo hBiU hsub_U (fun _ hz => hz)
        B'.hn B'.r1_def.smooth
        (fun k hk1 hkμ => B'.rk_smooth k hk1 (Nat.lt_of_lt_of_le hkμ hμv)) hg'
      have hDpull : B'.toBoundaryData.pullback (psiMap A) = B.toBoundaryData := by
        rw [hB'D]
        cases B.toBoundaryData with
        | mk r0 L0 c0 w0 u0 =>
          have hr_pull : (fun k z => r0 k (psiMap A⁻¹ (psiMap A z))) = r0 := by
            funext k z
            exact congrArg (r0 k) (hRight z)
          have hL_pull : (fun j => VField.pullback (psiMap A)
              (VField.pullback (psiMap A⁻¹) (L0 j))) = L0 := by
            funext j
            exact hpb1 (L0 j)
          simp only [BoundaryData.pullback, hr_pull, hL_pull]
      rwa [hDpull] at hsat
  refine ⟨step4, step5, fun A hAu hAtri hFirst => ?_⟩
  obtain ⟨B', hB'D, hSec⟩ := step8 A hAu
  obtain ⟨hWv', hHom'⟩ := step6 A hAu hAtri B' hB'D
  obtain ⟨hDr1, hDrk⟩ := step7 A hAu hFirst B' hB'D hWv'
  exact ⟨B', hB'D, hWv', hDr1, hDrk, hSec, hHom'⟩

end Catlin.C84
