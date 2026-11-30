import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.Cited.Hermitian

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

private theorem wirt_single_single {n : ℕ} (m q : Fin n) (f : Cn n → ℂ) :
    wirt (Pi.single m 1) (Pi.single q 1) f = dz m (dzbar q f) := by
  unfold wirt wirtDir
  rw [foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange q)
      (fun k => dzbarDir (Cn.e k)) f,
    foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange m)
      (fun k => dzDir (Cn.e k)) _]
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

private theorem wt_single_single {n : ℕ} (μ : Fin n → ℝ) (m q : Fin n) :
    wt μ (Pi.single m 1) (Pi.single q 1) = μ m + μ q := by
  have h := wt_add μ (Pi.single m 1) 0 0 (Pi.single q 1)
  rw [add_zero, zero_add, wt_comm μ 0 (Pi.single q 1), wt_single_zero, wt_single_zero] at h
  exact h

private theorem leviAt_zero_eq_block_sum {n p : ℕ} (hp : p + 1 ≤ n) (f : Cn n → ℂ)
    (hvan : ∀ m q : Fin n, 1 ≤ m.val → 1 ≤ q.val → (p + 1 ≤ m.val ∨ p + 1 ≤ q.val) →
      dz m (dzbar q f) 0 = 0)
    (ξ η : Cn n) (hξ : ξ ⟨0, Nat.zero_lt_of_lt hp⟩ = 0)
    (hη : η ⟨0, Nat.zero_lt_of_lt hp⟩ = 0) :
    leviAt f 0 ξ η =
      ∑ m : Fin p, ∑ q : Fin p,
        dz ⟨m.val + 1, by omega⟩ (dzbar ⟨q.val + 1, by omega⟩ f) 0 *
          ξ ⟨m.val + 1, by omega⟩ * conj (η ⟨q.val + 1, by omega⟩) := by
  let embFn : Fin p → Fin n := fun m => ⟨m.val + 1, by omega⟩
  have hemb_inj : Function.Injective embFn := fun a b h => by
    simp only [embFn, Fin.ext_iff] at h ⊢
    omega
  let emb : Fin p ↪ Fin n := ⟨embFn, hemb_inj⟩
  have hemb_apply : ∀ m : Fin p, emb m = embFn m := fun _ => rfl
  let S : Finset (Fin n) := Finset.univ.map emb
  have hmem_S : ∀ k : Fin n, k ∈ S ↔ 1 ≤ k.val ∧ k.val ≤ p := by
    intro k
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, hemb_apply]
    constructor
    · rintro ⟨m, rfl⟩
      dsimp [embFn]
      exact ⟨by omega, by omega⟩
    · rintro ⟨hk1, hkp⟩
      exact ⟨⟨k.val - 1, by omega⟩, Fin.ext (by dsimp [embFn]; omega)⟩
  have hterm_zero_left : ∀ m : Fin n, m ∉ S → ∀ q : Fin n,
      dz m (dzbar q f) 0 * ξ m * conj (η q) = 0 := by
    intro m hm q
    rw [hmem_S] at hm
    by_cases hm0 : m.val = 0
    · have hm_eq : m = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hm0
      rw [hm_eq, hξ, mul_zero, zero_mul]
    · by_cases hq0 : q.val = 0
      · have hq_eq : q = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hq0
        rw [hq_eq, hη, map_zero, mul_zero]
      · have hmp : p + 1 ≤ m.val := by omega
        rw [hvan m q (by omega) (by omega) (Or.inl hmp), zero_mul, zero_mul]
  have hterm_zero_right : ∀ m ∈ S, ∀ q : Fin n, q ∉ S →
      dz m (dzbar q f) 0 * ξ m * conj (η q) = 0 := by
    intro m hm q hq
    rw [hmem_S] at hm hq
    by_cases hq0 : q.val = 0
    · have hq_eq : q = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hq0
      rw [hq_eq, hη, map_zero, mul_zero]
    · have hqp : p + 1 ≤ q.val := by omega
      rw [hvan m q hm.1 (by omega) (Or.inr hqp), zero_mul, zero_mul]
  rw [leviAt_def]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hinner : ∀ m ∈ S,
        (∑ q : Fin n, dz m (dzbar q f) 0 * ξ m * conj (η q)) =
          ∑ q ∈ S, dz m (dzbar q f) 0 * ξ m * conj (η q) := by
      intro m hm
      exact (Finset.sum_subset (Finset.subset_univ S) fun q _ hq =>
        hterm_zero_right m hm q hq).symm
    rw [Finset.sum_congr rfl hinner]
    simp only [S, Finset.sum_map, hemb_apply, embFn]
  · intro m _ hm
    exact Finset.sum_eq_zero fun q _ => hterm_zero_left m hm q

private theorem LeviForm_e_e {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n) (j k : Fin n) :
    LeviForm r₁ z (Cn.e j) (Cn.e k) = dz j (dzbar k (cplx r₁)) z := by
  rw [LeviForm_def, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro q _ hq
      simp [hq]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  · intro m _ hm
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private noncomputable def leviSesq {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n) :
    ↥(holTangent r₁ z) →ₗ[ℂ] ↥(holTangent r₁ z) →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => LeviForm r₁ z x.1 y.1
      map_add' := fun y₁ y₂ => by
        change LeviForm r₁ z x.1 (y₁.1 + y₂.1) =
          LeviForm r₁ z x.1 y₁.1 + LeviForm r₁ z x.1 y₂.1
        simp only [LeviForm_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      map_smul' := fun c y => by
        change LeviForm r₁ z x.1 (c • y.1) = conj c * LeviForm r₁ z x.1 y.1
        simp only [LeviForm_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring }
  map_add' x₁ x₂ := by
    ext y
    exact LeviForm_add_left r₁ z x₁.1 x₂.1 y.1
  map_smul' c x := by
    ext y
    exact LeviForm_smul_left r₁ z c x.1 y.1

@[simp] private theorem leviSesq_apply {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n)
    (x y : ↥(holTangent r₁ z)) : leviSesq r₁ z x y = LeviForm r₁ z x.1 y.1 := rfl

private theorem finrank_ker_leviSesq {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n) :
    Module.finrank ℂ ↥(LinearMap.ker (leviSesq r₁ z)) =
      Module.finrank ℂ ↥(leviNull r₁ z) := by
  let e : ↥(LinearMap.ker (leviSesq r₁ z)) ≃ₗ[ℂ] ↥(leviNull r₁ z) :=
    { toFun := fun x =>
        ⟨x.1.1, x.1.2, fun η hη => LinearMap.ext_iff.mp x.2 ⟨η, hη⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, y.2.1⟩, LinearMap.ext fun η => y.2.2 η.1 η.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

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

/-- [c84:aux:W1-levi-block] Differential, Hessian vanishing, Gram factorization, null-direction, and Levi-block structure at the origin under `(W)`. -/
theorem leviBlock {n p : ℕ} (Λ : Weight n) (hW : HypW p Λ)
    (r₁ : Cn n → ℝ) (hr1 : cplx r₁ ∈ Aclass Λ.recip 1)
    (hr10 : r₁ 0 = 0) (hdr1 : fderiv ℝ r₁ 0 ≠ 0)
    (L : Fin p → VField n) (hLsmooth : ∀ j : Fin p, SmoothNear (L j) 0)
    (hLtang : ∀ j : Fin p, (L j).apply (cplx r₁) =ᶠ[nhds 0] 0)
    (hG : IsUnit (Matrix.of fun i j : Fin p =>
      CVField.ddbar (cplx r₁) (CVField.ofHol (L i)) (CVField.ofBar (L j)) 0)) :
    let G : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun i j =>
        CVField.ddbar (cplx r₁) (CVField.ofHol (L i)) (CVField.ofBar (L j)) 0
    let H : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun m q =>
        dz ⟨m.val + 1, by have := hW.hp; omega⟩
          (dzbar ⟨q.val + 1, by have := hW.hp; omega⟩ (cplx r₁)) 0
    let Bmat : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun m j => (L j).coeff ⟨m.val + 1, by have := hW.hp; omega⟩ 0
    (∃ c : ℂ, c ≠ 0 ∧ ∀ ξ : Cn n, dAt (cplx r₁) 0 ξ = c * ξ ⟨0, hW.hn⟩) ∧
    (∀ m q : Fin n, 1 ≤ m.val → 1 ≤ q.val → (p + 1 ≤ m.val ∨ p + 1 ≤ q.val) →
      dz m (dzbar q (cplx r₁)) 0 = 0) ∧
    (∀ X : VField n, X.apply (cplx r₁) =ᶠ[nhds 0] 0 → X.coeff ⟨0, hW.hn⟩ 0 = 0) ∧
    (G = Bmat.transpose * H * Bmat.map (starRingEnd ℂ) ∧
      IsUnit (H * Bmat.map (starRingEnd ℂ))) ∧
    (∀ X : VField n, X.apply (cplx r₁) =ᶠ[nhds 0] 0 →
      (∀ j : Fin p, CVField.ddbar (cplx r₁) (CVField.ofHol X) (CVField.ofBar (L j)) 0 = 0) →
      X 0 ∈ Submodule.span ℂ {v : Cn n | ∃ m : Fin n, p + 1 ≤ m.val ∧ v = Cn.e m}) ∧
    ((holTangent r₁ 0 : Set (Cn n)) = {ξ : Cn n | ξ ⟨0, hW.hn⟩ = 0} ∧
      (let basisVec : Fin p ⊕ Fin (n - 1 - p) → Cn n :=
        Sum.elim
          (fun m : Fin p => Cn.e ⟨m.val + 1, by have := hW.hp; omega⟩)
          (fun r : Fin (n - 1 - p) => Cn.e ⟨p + 1 + r.val, by have := hW.hp; omega⟩)
       Matrix.of (fun a b : Fin p ⊕ Fin (n - 1 - p) =>
         LeviForm r₁ 0 (basisVec a) (basisVec b)) = Matrix.fromBlocks H 0 0 0) ∧
      IsUnit H ∧
      leviRank r₁ 0 = p) := by
  have _ := And.intro hr10 hLsmooth
  intro G H Bmat
  -- Step 1: (1) ∂r₁(0) = c dz₁ with c ≠ 0
  have step1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ ξ : Cn n, dAt (cplx r₁) 0 ξ = c * ξ ⟨0, hW.hn⟩ := by
    have hdz_ge : ∀ j : Fin n, 1 ≤ j.val → dz j (cplx r₁) 0 = 0 := by
      intro j hj
      have hwt : wt Λ.recip (Pi.single j 1) 0 < 1 := by
        rw [wt_single_zero]
        exact hW.recip_lt_one hj
      have hw := hr1.2 (Pi.single j 1) 0 hwt
      rwa [wirt_single_zero] at hw
    let i₀ : Fin n := ⟨0, hW.hn⟩
    refine ⟨dz i₀ (cplx r₁) 0, ?_, ?_⟩
    · obtain ⟨j, hj_ne⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ 0).mp hdr1
      have hj0 : j.val = 0 := by
        by_contra hne
        exact hj_ne (hdz_ge j (by omega))
      have hjeq : j = i₀ := Fin.ext hj0
      rwa [← hjeq]
    · intro ξ
      rw [dAt_def, Finset.sum_eq_single i₀]
      · intro k _ hkne
        have hk1 : 1 ≤ k.val := by
          have hk0 : k.val ≠ 0 := fun h0 => hkne (Fin.ext h0)
          omega
        rw [hdz_ge k hk1, zero_mul]
      · intro hi₀
        exact False.elim (hi₀ (Finset.mem_univ i₀))
  -- Step 2: (2) r_{1,m q̄}(0) = 0 for m, q ≥ 2 with max(m, q) ≥ p + 2
  have step2 : ∀ m q : Fin n, 1 ≤ m.val → 1 ≤ q.val → (p + 1 ≤ m.val ∨ p + 1 ≤ q.val) →
      dz m (dzbar q (cplx r₁)) 0 = 0 := by
    intro m q hm hq hmax
    have hwt : wt Λ.recip (Pi.single m 1) (Pi.single q 1) < 1 := by
      rw [wt_single_single]
      exact hW.recip_add_lt_one hm hq hmax
    have hw := hr1.2 (Pi.single m 1) (Pi.single q 1) hwt
    rwa [wirt_single_single] at hw
  -- Step 3: (3) every (1,0) field X with X r₁ = 0 near 0 satisfies X¹(0) = 0
  have step3 : ∀ X : VField n, X.apply (cplx r₁) =ᶠ[nhds 0] 0 → X.coeff ⟨0, hW.hn⟩ 0 = 0 := by
    obtain ⟨c, hc_ne, hdAt⟩ := step1
    intro X hX
    have h0 : X.apply (cplx r₁) 0 = 0 := hX.eq_of_nhds
    rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir, hdAt (X 0)] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  -- Step 4: (4) G = Bᵀ H B̄ and H B̄ is invertible
  have step4 : G = Bmat.transpose * H * Bmat.map (starRingEnd ℂ) ∧
      IsUnit (H * Bmat.map (starRingEnd ℂ)) := by
    have hG_eq : G = Bmat.transpose * H * Bmat.map (starRingEnd ℂ) := by
      ext i j
      change CVField.ddbar (cplx r₁) (CVField.ofHol (L i)) (CVField.ofBar (L j)) 0 =
        (Bmat.transpose * H * Bmat.map (starRingEnd ℂ)) i j
      rw [CVField.ddbar_ofHol_ofBar,
        leviAt_zero_eq_block_sum hW.hp (cplx r₁) step2 (L i 0) (L j 0)
          (step3 (L i) (hLtang i)) (step3 (L j) (hLtang j))]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Bmat, H,
        Matrix.of_apply, VField.coeff_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    refine ⟨hG_eq, ?_⟩
    have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
    rw [hG_eq, Matrix.mul_assoc, Matrix.det_mul] at hdetG
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdetG)
  -- Step 5: (5) tangential X orthogonal to L_2, ..., L_{p+1} at 0 lies in span{∂_{z_m} : m ≥ p+2}
  have step5 : ∀ X : VField n, X.apply (cplx r₁) =ᶠ[nhds 0] 0 →
      (∀ j : Fin p, CVField.ddbar (cplx r₁) (CVField.ofHol X) (CVField.ofBar (L j)) 0 = 0) →
      X 0 ∈ Submodule.span ℂ {v : Cn n | ∃ m : Fin n, p + 1 ≤ m.val ∧ v = Cn.e m} := by
    intro X hXtang hXorth
    have hX0 : X 0 ⟨0, hW.hn⟩ = 0 := step3 X hXtang
    let M : Matrix (Fin p) (Fin p) ℂ := H * Bmat.map (starRingEnd ℂ)
    let u : Fin p → ℂ := fun m => X 0 ⟨m.val + 1, by have := hW.hp; omega⟩
    have hmul : M.transpose.mulVec u = 0 := by
      funext j
      have hj := hXorth j
      rw [CVField.ddbar_ofHol_ofBar,
        leviAt_zero_eq_block_sum hW.hp (cplx r₁) step2 (X 0) (L j 0)
          hX0 (step3 (L j) (hLtang j))] at hj
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
        Matrix.mul_apply, Matrix.map_apply, Bmat, H, Matrix.of_apply, VField.coeff_apply, u]
      rw [← hj]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hdetMT : IsUnit M.transpose.det := by
      simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det M).mp step4.2
    have hu0 : u = 0 := by
      have hinv := congrArg M.transpose⁻¹.mulVec hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetMT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    rw [Cn.eq_sum_smul_e (X 0)]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : p + 1 ≤ k.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have hk_zero : X 0 k = 0 := by
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, hW.hn⟩ := Fin.ext hk0
          rwa [hkeq]
        · have hm_eq : k = ⟨(⟨k.val - 1, by omega⟩ : Fin p).val + 1, by have := hW.hp; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hm_eq]
          exact congrFun hu0 ⟨k.val - 1, by omega⟩
      rw [hk_zero, zero_smul]
      exact Submodule.zero_mem _
  -- Step 6: (6) T^{1,0}_0 = {ξ₁ = 0}, adapted Levi matrix is fromBlocks H 0 0 0, H is invertible, leviRank = p
  have step6 : (holTangent r₁ 0 : Set (Cn n)) = {ξ : Cn n | ξ ⟨0, hW.hn⟩ = 0} ∧
      (let basisVec : Fin p ⊕ Fin (n - 1 - p) → Cn n :=
        Sum.elim
          (fun m : Fin p => Cn.e ⟨m.val + 1, by have := hW.hp; omega⟩)
          (fun r : Fin (n - 1 - p) => Cn.e ⟨p + 1 + r.val, by have := hW.hp; omega⟩)
       Matrix.of (fun a b : Fin p ⊕ Fin (n - 1 - p) =>
         LeviForm r₁ 0 (basisVec a) (basisVec b)) = Matrix.fromBlocks H 0 0 0) ∧
      IsUnit H ∧
      leviRank r₁ 0 = p := by
    have hT : (holTangent r₁ 0 : Set (Cn n)) = {ξ : Cn n | ξ ⟨0, hW.hn⟩ = 0} := by
      obtain ⟨c, hc_ne, hdAt⟩ := step1
      ext ξ
      simp only [SetLike.mem_coe, mem_holTangent, Set.mem_ofPred_eq, hdAt ξ, mul_eq_zero]
      exact or_iff_right hc_ne
    let basisVec : Fin p ⊕ Fin (n - 1 - p) → Cn n :=
      Sum.elim
        (fun m : Fin p => Cn.e ⟨m.val + 1, by have := hW.hp; omega⟩)
        (fun r : Fin (n - 1 - p) => Cn.e ⟨p + 1 + r.val, by have := hW.hp; omega⟩)
    have hMat : Matrix.of (fun a b : Fin p ⊕ Fin (n - 1 - p) =>
        LeviForm r₁ 0 (basisVec a) (basisVec b)) = Matrix.fromBlocks H 0 0 0 := by
      ext a b
      rcases a with m | r <;> rcases b with q | s
      · simp [basisVec, LeviForm_e_e, H]
      · simp only [Matrix.of_apply, basisVec, Sum.elim_inl, Sum.elim_inr, LeviForm_e_e,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact step2 ⟨m.val + 1, by have := hW.hp; omega⟩
          ⟨p + 1 + s.val, by have := hW.hp; omega⟩
          (by dsimp; omega) (by dsimp; omega) (Or.inr (by dsimp; omega))
      · simp only [Matrix.of_apply, basisVec, Sum.elim_inr, Sum.elim_inl, LeviForm_e_e,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact step2 ⟨p + 1 + r.val, by have := hW.hp; omega⟩
          ⟨q.val + 1, by have := hW.hp; omega⟩
          (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
      · simp only [Matrix.of_apply, basisVec, Sum.elim_inr, LeviForm_e_e,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        exact step2 ⟨p + 1 + r.val, by have := hW.hp; omega⟩
          ⟨p + 1 + s.val, by have := hW.hp; omega⟩
          (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
    have hH_unit : IsUnit H := by
      have hdetHB : IsUnit (H * Bmat.map (starRingEnd ℂ)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp step4.2
      rw [Matrix.det_mul] at hdetHB
      exact (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_of_mul_isUnit_left hdetHB)
    have hRank : leviRank r₁ 0 = p := by
      let idx : Fin p ⊕ Fin (n - 1 - p) → Fin n :=
        Sum.elim
          (fun m : Fin p => ⟨m.val + 1, by have := hW.hp; omega⟩)
          (fun r : Fin (n - 1 - p) => ⟨p + 1 + r.val, by have := hW.hp; omega⟩)
      have hbasis_eq : ∀ a, basisVec a = Cn.e (idx a) := by
        rintro (m | r) <;> rfl
      have hidx_pos : ∀ a, 1 ≤ (idx a).val := by
        rintro (m | r) <;> dsimp [idx] <;> omega
      have hidx_inj : Function.Injective idx := by
        rintro (m₁ | r₁) (m₂ | r₂) h <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      have hmem_T : ∀ ξ : Cn n, ξ ∈ holTangent r₁ 0 ↔ ξ ⟨0, hW.hn⟩ = 0 := by
        intro ξ
        have := Set.ext_iff.mp hT ξ
        simpa only [SetLike.mem_coe, Set.mem_ofPred_eq] using this
      have hb_mem : ∀ a, basisVec a ∈ holTangent r₁ 0 := by
        intro a
        rw [hmem_T, hbasis_eq a, Cn.e_apply]
        have hne : (⟨0, hW.hn⟩ : Fin n) ≠ idx a := by
          intro heq
          have h : 1 ≤ (⟨0, hW.hn⟩ : Fin n).val := heq ▸ hidx_pos a
          simp at h
        simp [hne]
      let bVec : Fin p ⊕ Fin (n - 1 - p) → ↥(holTangent r₁ 0) :=
        fun a => ⟨basisVec a, hb_mem a⟩
      let evalAt : Fin n → Cn n →ₗ[ℂ] ℂ := fun k =>
        { toFun := fun z => z k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsum_apply : ∀ (c : Fin p ⊕ Fin (n - 1 - p) → ℂ) (k : Fin n),
          ((∑ a, c a • bVec a : ↥(holTangent r₁ 0)) : Cn n) k =
            ∑ a, c a * (Cn.e (idx a) k) := by
        intro c k
        have hsub : ((∑ a, c a • bVec a : ↥(holTangent r₁ 0)) : Cn n) =
            ∑ a, c a • Cn.e (idx a) := by
          change (holTangent r₁ 0).subtype (∑ a, c a • bVec a) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul]
          exact congrArg (c a • ·) (hbasis_eq a)
        rw [hsub]
        change evalAt k (∑ a, c a • Cn.e (idx a)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul]
        rfl
      have hli : LinearIndependent ℂ bVec := by
        rw [Fintype.linearIndependent_iff]
        intro c hc a₀
        have hk := hsum_apply c (idx a₀)
        rw [hc] at hk
        change (0 : Cn n) (idx a₀) = _ at hk
        rw [Finset.sum_eq_single a₀] at hk
        · simpa using hk.symm
        · intro a _ hne
          have hidx_ne : idx a₀ ≠ idx a := fun h => hne (hidx_inj h).symm
          simp [hidx_ne]
        · intro ha₀
          exact False.elim (ha₀ (Finset.mem_univ a₀))
      have hspan : ⊤ ≤ Submodule.span ℂ (Set.range bVec) := by
        intro x _
        let c : Fin p ⊕ Fin (n - 1 - p) → ℂ := fun a => x.1 (idx a)
        have hx_eq : ∑ a, c a • bVec a = x := by
          apply Subtype.ext
          apply Cn.ext
          intro k
          rw [hsum_apply c k]
          by_cases hk0 : k.val = 0
          · have hkeq : k = ⟨0, hW.hn⟩ := Fin.ext hk0
            rw [hkeq, (hmem_T x.1).mp x.2]
            refine Finset.sum_eq_zero fun a _ => ?_
            have hne : (⟨0, hW.hn⟩ : Fin n) ≠ idx a := by
              intro heq
              have h : 1 ≤ (⟨0, hW.hn⟩ : Fin n).val := heq ▸ hidx_pos a
              simp at h
            simp [hne]
          · have ha_ex : ∃ a₀, idx a₀ = k := by
              by_cases hkp : k.val ≤ p
              · exact ⟨Sum.inl ⟨k.val - 1, by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩
              · exact ⟨Sum.inr ⟨k.val - 1 - p, by have := k.isLt; omega⟩,
                  Fin.ext (by dsimp [idx]; omega)⟩
            obtain ⟨a₀, ha₀⟩ := ha_ex
            rw [Finset.sum_eq_single a₀]
            · simp [c, ha₀]
            · intro a _ hne
              have hkne : k ≠ idx a := by
                rw [← ha₀]
                exact fun h => hne (hidx_inj h).symm
              simp [hkne]
            · intro ha₀_mem
              exact False.elim (ha₀_mem (Finset.mem_univ a₀))
        rw [← hx_eq]
        exact Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      let b : Module.Basis (Fin p ⊕ Fin (n - 1 - p)) ℂ ↥(holTangent r₁ 0) :=
        Module.Basis.mk hli hspan
      have hb_mat : Matrix.of (fun a₁ a₂ => leviSesq r₁ 0 (b a₁) (b a₂)) =
          Matrix.fromBlocks H 0 0 0 := by
        have hcoe : (fun a₁ a₂ => leviSesq r₁ 0 (b a₁) (b a₂)) =
            fun a₁ a₂ => LeviForm r₁ 0 (basisVec a₁) (basisVec a₂) := by
          funext a₁ a₂
          simp [b, bVec]
        rw [hcoe, hMat]
      have hhc := Catlin.Cited.hermitian_c (leviSesq r₁ 0) b H hb_mat
      rw [finrank_ker_leviSesq r₁ 0, rank_of_isUnit_sq hH_unit] at hhc
      exact hhc
    exact ⟨hT, hMat, hH_unit, hRank⟩
  exact ⟨step1, step2, step3, step4, step5, step6⟩

end Catlin.C84
