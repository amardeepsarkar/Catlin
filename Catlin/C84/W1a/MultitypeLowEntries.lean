import Mathlib
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.MultitypeExists
import Catlin.Cited.Taylor
import Catlin.Cited.ChainHolomorphic
import Catlin.Cited.Hermitian
import Catlin.Cited.InverseFunctionHolomorphic

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.C84

section Helpers

open Catlin.Standard.Calculus Catlin.Standard.Algebra

private theorem wtRecip_two : wtRecip (2 : WithTop ℝ) = (2 : ℝ)⁻¹ := rfl

private theorem wtRecip_three : wtRecip (3 : WithTop ℝ) = (3 : ℝ)⁻¹ := rfl

private def lamSharpFn (n p : ℕ) (i : Fin n) : WithTop ℝ :=
  if i.val = 0 then 1 else if i.val ≤ p then 2 else 3

private theorem isWeightTuple_lamSharpFn (n p : ℕ) : IsWeightTuple (lamSharpFn n p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [lamSharpFn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  · intro i j hij
    have hij' : i.val ≤ j.val := Fin.le_def.mp hij
    dsimp only [lamSharpFn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · omega
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · omega
    · omega
    · exact le_rfl
  · intro k
    right
    by_cases hk0 : k.val = 0
    · refine ⟨Pi.single k 1, by simp, ?_⟩
      rw [Finset.sum_eq_single k]
      · simp [lamSharpFn, hk0]
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
    · by_cases hkp : k.val ≤ p
      · refine ⟨Pi.single k 2, by simp, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Nat.cast_ofNat, lamSharpFn, hk0, hkp, ↓reduceIte,
            wtRecip_two]
          norm_num
        · intro j _ hjk
          simp [Pi.single_eq_of_ne hjk]
        · intro hk
          exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
      · refine ⟨Pi.single k 3, by simp, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Nat.cast_ofNat, lamSharpFn, hk0, hkp, ↓reduceIte,
            wtRecip_three]
          norm_num
        · intro j _ hjk
          simp [Pi.single_eq_of_ne hjk]
        · intro hk
          exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))

private def wBoundFn (n p : ℕ) (i : Fin n) : WithTop ℝ :=
  if i.val = 0 then 1 else if i.val ≤ p then 2 else ⊤

private theorem isWeightTuple_wBoundFn (n p : ℕ) : IsWeightTuple (wBoundFn n p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [wBoundFn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact le_top
  · intro i j hij
    have hij' : i.val ≤ j.val := Fin.le_def.mp hij
    dsimp only [wBoundFn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact le_top
    · omega
    · exact le_rfl
    · exact le_top
    · omega
    · omega
    · exact le_rfl
  · intro k
    by_cases hk0 : k.val = 0
    · right
      refine ⟨Pi.single k 1, by simp, ?_⟩
      rw [Finset.sum_eq_single k]
      · simp [wBoundFn, hk0]
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
    · by_cases hkp : k.val ≤ p
      · right
        refine ⟨Pi.single k 2, by simp, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Nat.cast_ofNat, wBoundFn, hk0, hkp, ↓reduceIte,
            wtRecip_two]
          norm_num
        · intro j _ hjk
          simp [Pi.single_eq_of_ne hjk]
        · intro hk
          exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
      · left
        simp [wBoundFn, hk0, hkp]

private theorem dz_eq_wirt_single {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (j : Fin n) : dz j f x = wirt (Pi.single j 1) 0 f x := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  have h1 : ContDiffOn ℝ (midxAbs (0 : Fin n → ℕ) + midxAbs (0 : Fin n → ℕ) + 1 : ℕ) f W :=
    hfW.of_le (by simp)
  simpa using dz_wirt (α := 0) (β := 0) j h1 hW hxW

private theorem dzbar_eq_wirt_single {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (m : Fin n) : dzbar m f x = wirt 0 (Pi.single m 1) f x := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  have h1 : ContDiffOn ℝ (midxAbs (0 : Fin n → ℕ) + midxAbs (0 : Fin n → ℕ) + 1 : ℕ) f W :=
    hfW.of_le (by simp)
  simpa using dzbar_wirt (α := 0) (β := 0) m h1 hW hxW

private theorem dz_dzbar_eq_wirt_single {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (j m : Fin n) : dz j (dzbar m f) x = wirt (Pi.single j 1) (Pi.single m 1) f x := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  have hev : dzbar m f =ᶠ[nhds x] wirt 0 (Pi.single m 1) f := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact dzbar_eq_wirt_single ⟨W, hW, hy, hfW⟩ m
  rw [dz_congr_of_eventuallyEq hev j]
  have h2 : ContDiffOn ℝ (midxAbs (0 : Fin n → ℕ) + midxAbs (Pi.single m 1) + 1 : ℕ) f W :=
    hfW.of_le (by simp)
  simpa using dz_wirt (α := 0) (β := Pi.single m 1) j h2 hW hxW

private theorem dz_dz_eq_wirt_single {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (j k : Fin n) : dz j (dz k f) x = wirt (Pi.single j 1 + Pi.single k 1) 0 f x := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  have hcomm : dz j (dz k f) x = dz k (dz j f) x :=
    dz_comm ((hfW.contDiffAt (hW.mem_nhds hxW)).of_le (by simp)) j k
  rw [hcomm]
  have hev : dz j f =ᶠ[nhds x] wirt (Pi.single j 1) 0 f := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact dz_eq_wirt_single ⟨W, hW, hy, hfW⟩ j
  rw [dz_congr_of_eventuallyEq hev k]
  have h2 : ContDiffOn ℝ (midxAbs (Pi.single j 1) + midxAbs (0 : Fin n → ℕ) + 1 : ℕ) f W :=
    hfW.of_le (by simp)
  simpa using dz_wirt (α := Pi.single j 1) (β := 0) k h2 hW hxW

private theorem dzbar_dzbar_eq_wirt_single {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (j k : Fin n) : dzbar j (dzbar k f) x = wirt 0 (Pi.single j 1 + Pi.single k 1) f x := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  have hcomm : dzbar j (dzbar k f) x = dzbar k (dzbar j f) x :=
    dzbar_comm ((hfW.contDiffAt (hW.mem_nhds hxW)).of_le (by simp)) j k
  rw [hcomm]
  have hev : dzbar j f =ᶠ[nhds x] wirt 0 (Pi.single j 1) f := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact dzbar_eq_wirt_single ⟨W, hW, hy, hfW⟩ j
  rw [dzbar_congr_of_eventuallyEq hev k]
  have h2 : ContDiffOn ℝ (midxAbs (0 : Fin n → ℕ) + midxAbs (Pi.single j 1) + 1 : ℕ) f W :=
    hfW.of_le (by simp)
  simpa using dzbar_wirt (α := 0) (β := Pi.single j 1) k h2 hW hxW

private theorem wt_single_left {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ (Pi.single j 1) 0 = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem wt_single_right {n : ℕ} (μ : Fin n → ℝ) (m : Fin n) :
    wt μ 0 (Pi.single m 1) = μ m := by
  rw [wt_comm, wt_single_left]

private theorem wt_single_both {n : ℕ} (μ : Fin n → ℝ) (j m : Fin n) :
    wt μ (Pi.single j 1) (Pi.single m 1) = μ j + μ m := by
  have h := wt_add μ (Pi.single j 1) 0 0 (Pi.single m 1)
  simpa [wt_single_left, wt_single_right] using h

private theorem leviForm_symm {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) (x y : Cn n) :
    LeviForm r z y x = conj (LeviForm r z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ j k : Fin n,
      conj (dz j (dzbar k (cplx r)) z) = dz k (dzbar j (cplx r)) z := by
    intro j k
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar k (cplx r) w)) = dz k (cplx r) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, dz_dzbar_comm hr k j]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private noncomputable def leviHermitianForm {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    (holTangent r z) →ₗ[ℂ] (holTangent r z) →ₗ⋆[ℂ] ℂ :=
  mkHermitianForm
    (fun x y : holTangent r z => LeviForm r z x.1 y.1)
    (fun x₁ x₂ y => LeviForm_add_left r z x₁.1 x₂.1 y.1)
    (fun c x y => LeviForm_smul_left r z c x.1 y.1)
    (fun x y => leviForm_symm hr x.1 y.1)

private theorem leviHermitianForm_apply {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) (x y : holTangent r z) :
    leviHermitianForm r z hr x y = LeviForm r z x.1 y.1 := rfl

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
            (mem_ker_hermitianForm_iff (leviHermitianForm r z hr) x.1).mp x.2 ⟨η, hη⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩,
            (mem_ker_hermitianForm_iff (leviHermitianForm r z hr) ⟨y.1, y.2.1⟩).mpr fun η =>
              y.2.2 η.1 η.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [leviRank, heq]

private def submoduleLinearEquiv {n : ℕ} (e : Cn n ≃ₗ[ℂ] Cn n)
    (S₁ S₂ : Submodule ℂ (Cn n)) (hS : ∀ v : Cn n, v ∈ S₁ ↔ e v ∈ S₂) : S₁ ≃ₗ[ℂ] S₂ where
  toFun x := ⟨e x.1, (hS x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (hS (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)

private theorem leviRank_comp_biholo_fderiv {n : ℕ} {V : Set (Cn n)} {Φ : Cn n → Cn n}
    {w₀ z₀ : Cn n} {r : Cn n → ℝ}
    (hV : IsOpen V) (hΦ : DifferentiableOn ℂ Φ V) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀)
    (hBij : Function.Bijective (fderiv ℂ Φ w₀))
    (hr : ContDiffAt ℝ 2 (cplx r) z₀) :
    leviRank (r ∘ Φ) w₀ = leviRank r z₀ := by
  have hΦ_diff : DifferentiableAt ℂ Φ w₀ := hΦ.differentiableAt (hV.mem_nhds hw₀)
  have hr_Φ : ContDiffAt ℝ 2 (cplx r) (Φ w₀) := by rwa [hΦ0]
  have hr_diff : DifferentiableAt ℝ (cplx r) (Φ w₀) := hr_Φ.differentiableAt (by decide)
  let L_map : Cn n →ₗ[ℂ] Cn n :=
    { toFun := fun v => fderiv ℂ Φ w₀ v
      map_add' := fun x y => (fderiv ℂ Φ w₀).map_add x y
      map_smul' := fun c x => (fderiv ℂ Φ w₀).map_smul c x }
  let e : Cn n ≃ₗ[ℂ] Cn n := LinearEquiv.ofBijective L_map hBij
  have he_apply : ∀ v : Cn n, e v = fderiv ℂ Φ w₀ v := fun _ => rfl
  have htan : ∀ v : Cn n, v ∈ holTangent (r ∘ Φ) w₀ ↔ e v ∈ holTangent r z₀ := by
    intro v
    rw [mem_holTangent, mem_holTangent, ← hΦ0, he_apply v]
    change dAt (cplx r ∘ Φ) w₀ v = 0 ↔ _
    rw [dAt_comp_holomorphic hr_diff hΦ_diff v]
  have hlevi : ∀ v u : Cn n, LeviForm (r ∘ Φ) w₀ v u = LeviForm r z₀ (e v) (e u) := by
    intro v u
    unfold LeviForm
    rw [he_apply, he_apply, ← hΦ0]
    exact leviAt_comp_holomorphic hV hΦ hw₀ hr_Φ v u
  have hnull : ∀ v : Cn n, v ∈ leviNull (r ∘ Φ) w₀ ↔ e v ∈ leviNull r z₀ := by
    intro v
    rw [mem_leviNull_iff, mem_leviNull_iff, htan v]
    refine and_congr_right fun _ => ⟨fun hv η hη => ?_, fun hev u hu => ?_⟩
    · have hu : e.symm η ∈ holTangent (r ∘ Φ) w₀ :=
        (htan (e.symm η)).mpr (by rw [e.apply_symm_apply]; exact hη)
      have h0 := hv (e.symm η) hu
      rwa [hlevi v (e.symm η), e.apply_symm_apply] at h0
    · rw [hlevi v u]
      exact hev (e u) ((htan u).mp hu)
  have h1 := (submoduleLinearEquiv e _ _ htan).finrank_eq
  have h2 := (submoduleLinearEquiv e _ _ hnull).finrank_eq
  rw [leviRank, leviRank, h1, h2]

private theorem leviRank_comp_biholo {n : ℕ} {V U : Set (Cn n)} {Φ Ψ : Cn n → Cn n}
    {w₀ z₀ : Cn n} {r : Cn n → ℝ}
    (hbi : IsBiholomorphismOn V U Φ Ψ) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀)
    (hr : ContDiffAt ℝ 2 (cplx r) z₀) :
    leviRank (r ∘ Φ) w₀ = leviRank r z₀ := by
  have hBi : IsBiholomorphOn Φ V U :=
    ⟨hbi.isOpen_source, hbi.isOpen_target, hbi.holo_to, hbi.mapsTo_to,
      Ψ, hbi.holo_inv, hbi.mapsTo_inv, hbi.left_inv, hbi.right_inv⟩
  exact leviRank_comp_biholo_fderiv hbi.isOpen_source hbi.holo_to hw₀ hΦ0
    (hBi.bijective_fderiv hw₀) hr

private theorem leviForm_basis_apply {n : ℕ} (r : Cn n → ℝ) (z : Cn n) (j m : Fin n) :
    LeviForm r z (Cn.e j) (Cn.e m) = dz j (dzbar m (cplx r)) z := by
  rw [LeviForm_def]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single m]
    · simp [Cn.e]
    · intro b _ hbm
      simp [Cn.e, hbm]
    · simp
  · intro a _ haj
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Cn.e, haj]
  · simp

private theorem leviRank_le_of_vanish_ge {n : ℕ} (hn : 0 < n) {ρ : Cn n → ℝ}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) 0)
    (htan : ∀ ξ : Cn n, ξ ∈ holTangent ρ 0 ↔ ξ ⟨0, hn⟩ = 0)
    {k : Fin n} (hk1 : 1 ≤ k.val)
    (hvan : ∀ j m : Fin n, 1 ≤ j.val → 1 ≤ m.val → (k ≤ j ∨ k ≤ m) →
      dz j (dzbar m (cplx ρ)) 0 = 0) :
    leviRank ρ 0 ≤ k.val - 1 := by
  let idx : Fin (k.val - 1) ⊕ Fin (n - k.val) → Fin n
    | Sum.inl a => ⟨a.val + 1, by omega⟩
    | Sum.inr b => ⟨k.val + b.val, by omega⟩
  let e_fun : holTangent ρ 0 ≃ₗ[ℂ] ((Fin (k.val - 1) ⊕ Fin (n - k.val)) → ℂ) :=
    { toFun := fun ξ s => ξ.1 (idx s)
      invFun := fun c =>
        ⟨Cn.mk fun j =>
          if hj0 : j.val = 0 then 0
          else if hjk : j.val < k.val then c (Sum.inl ⟨j.val - 1, by omega⟩)
          else c (Sum.inr ⟨j.val - k.val, by omega⟩),
          (htan _).mpr (by simp)⟩
      left_inv := fun ξ => by
        apply Subtype.ext
        apply Cn.ext
        intro j
        change (if hj0 : j.val = 0 then (0 : ℂ)
          else if hjk : j.val < k.val then ξ.1 (idx (Sum.inl ⟨j.val - 1, by omega⟩))
          else ξ.1 (idx (Sum.inr ⟨j.val - k.val, by omega⟩))) = ξ.1 j
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]
          have hji : j = ⟨0, hn⟩ := Fin.ext hj0
          rw [hji, (htan ξ.1).mp ξ.2]
        · simp only [hj0, ↓reduceDIte]
          by_cases hjk : j.val < k.val
          · simp only [hjk, ↓reduceDIte]
            exact congrArg (fun i : Fin n => ξ.1 i)
              (Fin.ext (show (j.val - 1) + 1 = j.val by omega))
          · simp only [hjk, ↓reduceDIte]
            exact congrArg (fun i : Fin n => ξ.1 i)
              (Fin.ext (show k.val + (j.val - k.val) = j.val by omega))
      right_inv := fun c => by
        funext s
        cases s with
        | inl a =>
          have h1 : (idx (Sum.inl a)).val ≠ 0 := by dsimp [idx]; omega
          have h2 : (idx (Sum.inl a)).val < k.val := by dsimp [idx]; omega
          change (if hj0 : (idx (Sum.inl a)).val = 0 then (0 : ℂ)
            else if hjk : (idx (Sum.inl a)).val < k.val then
              c (Sum.inl ⟨(idx (Sum.inl a)).val - 1, by omega⟩)
            else c (Sum.inr ⟨(idx (Sum.inl a)).val - k.val, by omega⟩)) = c (Sum.inl a)
          simp only [h1, ↓reduceDIte, h2]
          exact congrArg (fun x => c (Sum.inl x))
            (Fin.ext (show (a.val + 1) - 1 = a.val by omega))
        | inr b =>
          have h1 : (idx (Sum.inr b)).val ≠ 0 := by dsimp [idx]; omega
          have h2 : ¬ (idx (Sum.inr b)).val < k.val := by dsimp [idx]; omega
          change (if hj0 : (idx (Sum.inr b)).val = 0 then (0 : ℂ)
            else if hjk : (idx (Sum.inr b)).val < k.val then
              c (Sum.inl ⟨(idx (Sum.inr b)).val - 1, by omega⟩)
            else c (Sum.inr ⟨(idx (Sum.inr b)).val - k.val, by omega⟩)) = c (Sum.inr b)
          simp only [h1, ↓reduceDIte, h2]
          exact congrArg (fun x => c (Sum.inr x))
            (Fin.ext (show (k.val + b.val) - k.val = b.val by omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b_ρ : Module.Basis (Fin (k.val - 1) ⊕ Fin (n - k.val)) ℂ (holTangent ρ 0) :=
    (Pi.basisFun ℂ (Fin (k.val - 1) ⊕ Fin (n - k.val))).map e_fun.symm
  have hb_apply : ∀ s, (b_ρ s).1 = Cn.e (idx s) := by
    intro s
    let c₀ : (Fin (k.val - 1) ⊕ Fin (n - k.val)) → ℂ := Pi.single s 1
    have hbs : b_ρ s = e_fun.symm c₀ := by
      simp [b_ρ, c₀, Pi.basisFun_apply]
    rw [hbs]
    apply Cn.ext
    intro j
    rw [Cn.e_apply]
    change (if hj0 : j.val = 0 then (0 : ℂ)
      else if hjk : j.val < k.val then c₀ (Sum.inl ⟨j.val - 1, by omega⟩)
      else c₀ (Sum.inr ⟨j.val - k.val, by omega⟩)) =
      if j = idx s then 1 else 0
    dsimp only [c₀]
    by_cases hj0 : j.val = 0
    · have hne : j ≠ idx s := by
        intro heq
        have := congrArg Fin.val heq
        cases s <;> dsimp [idx] at this <;> omega
      simp [hj0, hne]
    · simp only [hj0, ↓reduceDIte]
      by_cases hjk : j.val < k.val
      · simp only [hjk, ↓reduceDIte]
        cases s with
        | inl a =>
          dsimp only [idx]
          by_cases hja : j.val - 1 = a.val
          · have h1 : (⟨j.val - 1, by omega⟩ : Fin (k.val - 1)) = a := Fin.ext hja
            have h2 : j = ⟨a.val + 1, by omega⟩ := Fin.ext (show j.val = a.val + 1 by omega)
            rw [h1, Pi.single_eq_same]
            simp [h2]
          · have h1 : (⟨j.val - 1, by omega⟩ : Fin (k.val - 1)) ≠ a :=
              fun hc => hja (congrArg Fin.val hc)
            have h2 : j ≠ ⟨a.val + 1, by omega⟩ := fun hc => by
              have hval : j.val = a.val + 1 := congrArg Fin.val hc
              omega
            rw [Pi.single_eq_of_ne (Sum.inl_injective.ne h1)]
            simp [h2]
        | inr b =>
          dsimp only [idx]
          have h2 : j ≠ ⟨k.val + b.val, by omega⟩ := fun hc => by
            have hval : j.val = k.val + b.val := congrArg Fin.val hc
            omega
          simp [h2]
      · simp only [hjk, ↓reduceDIte]
        cases s with
        | inl a =>
          dsimp only [idx]
          have h2 : j ≠ ⟨a.val + 1, by omega⟩ := fun hc => by
            have hval : j.val = a.val + 1 := congrArg Fin.val hc
            omega
          simp [h2]
        | inr b =>
          dsimp only [idx]
          by_cases hjb : j.val - k.val = b.val
          · have h1 : (⟨j.val - k.val, by omega⟩ : Fin (n - k.val)) = b := Fin.ext hjb
            have h2 : j = ⟨k.val + b.val, by omega⟩ := Fin.ext (show j.val = k.val + b.val by omega)
            rw [h1, Pi.single_eq_same]
            simp [h2]
          · have h1 : (⟨j.val - k.val, by omega⟩ : Fin (n - k.val)) ≠ b :=
              fun hc => hjb (congrArg Fin.val hc)
            have h2 : j ≠ ⟨k.val + b.val, by omega⟩ := fun hc => by
              have hval : j.val = k.val + b.val := congrArg Fin.val hc
              omega
            rw [Pi.single_eq_of_ne (Sum.inr_injective.ne h1)]
            simp [h2]
  let h_ρ := leviHermitianForm ρ 0 hρ
  let H_sub : Matrix (Fin (k.val - 1)) (Fin (k.val - 1)) ℂ :=
    Matrix.of fun a₁ a₂ => h_ρ (b_ρ (Sum.inl a₁)) (b_ρ (Sum.inl a₂))
  have hblocks :
      Matrix.of (fun s t => h_ρ (b_ρ s) (b_ρ t)) = Matrix.fromBlocks H_sub 0 0 0 := by
    ext s t
    cases s with
    | inl a =>
      cases t with
      | inl a' => rfl
      | inr b' =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [leviHermitianForm_apply, hb_apply, hb_apply, leviForm_basis_apply]
        exact hvan _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
          (Or.inr (Fin.le_def.mpr (by dsimp [idx]; omega)))
    | inr b =>
      cases t with
      | inl a' =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [leviHermitianForm_apply, hb_apply, hb_apply, leviForm_basis_apply]
        exact hvan _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
          (Or.inl (Fin.le_def.mpr (by dsimp [idx]; omega)))
      | inr b' =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        rw [leviHermitianForm_apply, hb_apply, hb_apply, leviForm_basis_apply]
        exact hvan _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
          (Or.inl (Fin.le_def.mpr (by dsimp [idx]; omega)))
  rw [leviRank_eq_hermitian_rank hρ, rank_of_fromBlocks_zero h_ρ b_ρ H_sub hblocks]
  calc H_sub.rank
      ≤ Module.finrank ℂ (Fin (k.val - 1) → ℂ) := Submodule.finrank_le _
    _ = k.val - 1 := by simp

private noncomputable def linearStep2 {n : ℕ} (i₀ j₀ : Fin n) (c : Fin n → ℂ)
    (hc₀ : c j₀ ≠ 0) : Cn n ≃L[ℂ] Cn n :=
  let σ : Fin n ≃ Fin n := Equiv.swap i₀ j₀
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Cn.mk fun k => if k = i₀ then ∑ j, c j * z j else z (σ k)
      invFun := fun u => Cn.mk fun j =>
        if j = j₀ then (c j₀)⁻¹ * (u i₀ - ∑ m ∈ Finset.univ.erase j₀, c m * u (σ m))
        else u (σ j)
      left_inv := fun z => by
        apply Cn.ext
        intro j
        change (if j = j₀ then
            (c j₀)⁻¹ * ((if i₀ = i₀ then ∑ m, c m * z m else z (σ i₀)) -
              ∑ m ∈ Finset.univ.erase j₀, c m * (if σ m = i₀ then ∑ l, c l * z l else z (σ (σ m))))
          else (if σ j = i₀ then ∑ l, c l * z l else z (σ (σ j)))) = z j
        by_cases hjj : j = j₀
        · subst hjj
          simp only [↓reduceIte]
          have herase : (∑ m ∈ Finset.univ.erase j, c m *
              (if σ m = i₀ then ∑ l, c l * z l else z (σ (σ m)))) =
              ∑ m ∈ Finset.univ.erase j, c m * z m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmj : m ≠ j := Finset.ne_of_mem_erase hm
            have hσm : σ m ≠ i₀ := fun h => hmj (σ.injective (by simpa [σ] using h))
            simp [hσm, σ]
          rw [herase, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right,
            inv_mul_cancel_left₀ hc₀]
        · have hσj : σ j ≠ i₀ := fun h => hjj (σ.injective (by simpa [σ] using h))
          simp [hjj, hσj, σ]
      right_inv := fun u => by
        apply Cn.ext
        intro k
        change (if k = i₀ then
            ∑ j, c j * (if j = j₀ then
              (c j₀)⁻¹ * (u i₀ - ∑ m ∈ Finset.univ.erase j₀, c m * u (σ m)) else u (σ j))
          else (if σ k = j₀ then
            (c j₀)⁻¹ * (u i₀ - ∑ m ∈ Finset.univ.erase j₀, c m * u (σ m)) else u (σ (σ k)))) = u k
        by_cases hki : k = i₀
        · subst hki
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceIte, mul_inv_cancel_left₀ hc₀]
          have herase : (∑ j ∈ Finset.univ.erase j₀, c j *
              (if j = j₀ then (c j₀)⁻¹ * (u k - ∑ m ∈ Finset.univ.erase j₀, c m * u (σ m))
                else u (σ j))) =
              ∑ j ∈ Finset.univ.erase j₀, c j * u (σ j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [Finset.ne_of_mem_erase hj]
          rw [herase, sub_add_cancel]
        · have hσk : σ k ≠ j₀ := fun h => hki (σ.injective (by simpa [σ] using h))
          simp [hki, hσk, σ]
      map_add' := fun z₁ z₂ => by
        apply Cn.ext
        intro k
        change (if k = i₀ then ∑ j, c j * (z₁ j + z₂ j) else z₁ (σ k) + z₂ (σ k)) =
          (if k = i₀ then ∑ j, c j * z₁ j else z₁ (σ k)) +
            (if k = i₀ then ∑ j, c j * z₂ j else z₂ (σ k))
        split_ifs
        · simp [mul_add, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun a z => by
        apply Cn.ext
        intro k
        change (if k = i₀ then ∑ j, c j * (a * z j) else a * z (σ k)) =
          a * (if k = i₀ then ∑ j, c j * z j else z (σ k))
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rfl }

private theorem linearStep2_apply_i0 {n : ℕ} (i₀ j₀ : Fin n) (c : Fin n → ℂ)
    (hc₀ : c j₀ ≠ 0) (z : Cn n) :
    linearStep2 i₀ j₀ c hc₀ z i₀ = ∑ j, c j * z j := by
  change (if i₀ = i₀ then ∑ j, c j * z j else z (Equiv.swap i₀ j₀ i₀)) = ∑ j, c j * z j
  simp

private theorem exists_step2_coords {n : ℕ} (hn : 0 < n) {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) z₀) {j₀ : Fin n} (hj₀ : dz j₀ (cplx r₁) z₀ ≠ 0)
    {r₀ : Cn n → ℝ} (hr₀_def : r₀ = fun w => r₁ (z₀ + w))
    (hr₀_c2 : ContDiffAt ℝ 2 (cplx r₀) 0) :
    let i₀ : Fin n := ⟨0, hn⟩
    ∃ L₁ : Cn n ≃L[ℂ] Cn n,
      (∀ k : Fin n, dz k (cplx (r₀ ∘ L₁.symm)) 0 = if k = i₀ then 1 else 0) ∧
      (∀ ξ : Cn n, ξ ∈ holTangent (r₀ ∘ L₁.symm) 0 ↔ ξ i₀ = 0) ∧
      leviRank (r₀ ∘ L₁.symm) 0 = leviRank r₁ z₀ := by
  intro i₀
  have hdz_r0 : ∀ j : Fin n, dz j (cplx r₀) 0 = dz j (cplx r₁) z₀ := by
    intro j
    let τ : Cn n → Cn n := fun w => z₀ + w
    have hτ_fderiv : HasFDerivAt τ (ContinuousLinearMap.id ℂ (Cn n)) 0 := by
      simp [τ, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hr_diff : DifferentiableAt ℝ (cplx r₁) (τ 0) := by
      simpa [τ] using hr₁_c2.differentiableAt (by decide)
    rw [hr₀_def]
    change dzDir (Cn.e j) (cplx r₁ ∘ τ) 0 = dz j (cplx r₁) z₀
    rw [dzDir_comp_holomorphic hr_diff hτ_fderiv.differentiableAt (Cn.e j), hτ_fderiv.fderiv]
    simp [τ, dz]
  have hc₀ : dz j₀ (cplx r₀) 0 ≠ 0 := by rwa [hdz_r0]
  let L₁ : Cn n ≃L[ℂ] Cn n := linearStep2 i₀ j₀ (fun j => dz j (cplx r₀) 0) hc₀
  have hdAt_u1 : ∀ ξ : Cn n, dAt (cplx (r₀ ∘ L₁.symm)) 0 ξ = ξ i₀ := by
    intro ξ
    have hL_fderiv : HasFDerivAt L₁.symm L₁.symm.toContinuousLinearMap 0 :=
      L₁.symm.toContinuousLinearMap.hasFDerivAt
    have hr₀_diff : DifferentiableAt ℝ (cplx r₀) (L₁.symm 0) := by
      simpa using hr₀_c2.differentiableAt (by decide)
    change dAt (cplx r₀ ∘ L₁.symm) 0 ξ = ξ i₀
    rw [dAt_comp_holomorphic hr₀_diff hL_fderiv.differentiableAt ξ, hL_fderiv.fderiv]
    simp only [map_zero, ContinuousLinearEquiv.coe_coe, dAt_def]
    have key := linearStep2_apply_i0 i₀ j₀ (fun j => dz j (cplx r₀) 0) hc₀ (L₁.symm ξ)
    change L₁ (L₁.symm ξ) i₀ = ∑ j, dz j (cplx r₀) 0 * (L₁.symm ξ) j at key
    rw [← key, L₁.apply_symm_apply]
  have hdz_u1 : ∀ k : Fin n, dz k (cplx (r₀ ∘ L₁.symm)) 0 = if k = i₀ then 1 else 0 := by
    intro k
    have hk := hdAt_u1 (Cn.e k)
    rw [dAt_def, Finset.sum_eq_single k] at hk
    · simpa [Cn.e_apply, eq_comm] using hk
    · intro m _ hmk
      simp [Cn.e, hmk]
    · simp
  have hrank_r0 : leviRank r₀ 0 = leviRank r₁ z₀ := by
    rw [hr₀_def]
    exact leviRank_comp_biholo (IsBiholomorphismOn.subTranslation z₀).symm (Set.mem_univ 0)
      (add_zero z₀) hr₁_c2
  have hbi_L1 : IsBiholomorphismOn Set.univ Set.univ L₁.symm L₁ :=
    { isOpen_source := isOpen_univ
      isOpen_target := isOpen_univ
      holo_to := L₁.symm.differentiable.differentiableOn
      holo_inv := L₁.differentiable.differentiableOn
      mapsTo_to := Set.mapsTo_univ _ _
      mapsTo_inv := Set.mapsTo_univ _ _
      left_inv := fun u _ => L₁.apply_symm_apply u
      right_inv := fun z _ => L₁.symm_apply_apply z }
  have hrank_u1 : leviRank (r₀ ∘ L₁.symm) 0 = leviRank r₁ z₀ :=
    (leviRank_comp_biholo hbi_L1 (Set.mem_univ 0) (map_zero L₁.symm) hr₀_c2).trans hrank_r0
  exact ⟨L₁, hdz_u1, fun ξ => by rw [mem_holTangent, hdAt_u1], hrank_u1⟩

private theorem exists_step3_coords {n p : ℕ} (hn : 0 < n) {r_u1 : Cn n → ℝ}
    (hr_u1_c2 : ContDiffAt ℝ 2 (cplx r_u1) 0)
    (hdz_u1 : ∀ k : Fin n, dz k (cplx r_u1) 0 = if k = ⟨0, hn⟩ then 1 else 0)
    (htan_u1 : ∀ ξ : Cn n, ξ ∈ holTangent r_u1 0 ↔ ξ ⟨0, hn⟩ = 0)
    (hrank_u1 : leviRank r_u1 0 = p) :
    let i₀ : Fin n := ⟨0, hn⟩
    ∃ L₂_inv : Cn n ≃L[ℂ] Cn n,
      (∀ u : Cn n, L₂_inv u i₀ = u i₀) ∧
      (∀ k : Fin n, dz k (cplx (r_u1 ∘ L₂_inv)) 0 = if k = i₀ then 1 else 0) ∧
      (∀ j k : Fin n, 1 ≤ j.val → 1 ≤ k.val → ¬ (j.val ≤ p ∧ k.val ≤ p) →
        dz j (dzbar k (cplx (r_u1 ∘ L₂_inv))) 0 = 0) := by
  intro i₀
  let W₁ := holTangent r_u1 0
  let e_tail : W₁ ≃ₗ[ℂ] Cn (n - 1) :=
    { toFun := fun ξ => Cn.mk fun m : Fin (n - 1) => ξ.1 ⟨m.val + 1, by omega⟩
      invFun := fun v =>
        ⟨Cn.mk fun k : Fin n => if hk : k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩,
          (htan_u1 _).mpr (by simp)⟩
      left_inv := fun ξ => by
        apply Subtype.ext
        apply Cn.ext
        intro k
        change (if hk : k.val = 0 then (0 : ℂ) else ξ.1 ⟨k.val - 1 + 1, by omega⟩) = ξ.1 k
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]
          have hki : k = i₀ := Fin.ext hk
          rw [hki, (htan_u1 ξ.1).mp ξ.2]
        · simp only [hk, ↓reduceDIte]
          exact congrArg (fun i : Fin n => ξ.1 i)
            (Fin.ext (show (k.val - 1) + 1 = k.val by omega))
      right_inv := fun v => by
        apply Cn.ext
        intro m
        change (if hk : m.val + 1 = 0 then (0 : ℂ) else v ⟨m.val + 1 - 1, by omega⟩) = v m
        have h1 : m.val + 1 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte]
        exact congrArg (fun i : Fin (n - 1) => v i)
          (Fin.ext (show (m.val + 1) - 1 = m.val by omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_W1 : Module.finrank ℂ W₁ = n - 1 := e_tail.finrank_eq.trans finrank_Cn
  let h₁ := leviHermitianForm r_u1 0 hr_u1_c2
  have hker_le : Module.finrank ℂ (LinearMap.ker h₁) ≤ Module.finrank ℂ W₁ :=
    Submodule.finrank_le _
  have hp_eq : Module.finrank ℂ W₁ - Module.finrank ℂ (LinearMap.ker h₁) = p := by
    rw [← leviRank_eq_hermitian_rank hr_u1_c2, hrank_u1]
  let p' := Module.finrank ℂ W₁ - Module.finrank ℂ (LinearMap.ker h₁)
  let q' := Module.finrank ℂ (LinearMap.ker h₁)
  have hpq' : p' + q' = n - 1 := by omega
  obtain ⟨b, H, -, hb_mat, -⟩ :=
    exists_block_basis h₁ fun x y => leviForm_symm hr_u1_c2 x.1 y.1
  let σ_idx : Fin p' ⊕ Fin q' ≃ Fin (n - 1) := finSumFinEquiv.trans (finCongr hpq')
  let b' : Module.Basis (Fin (n - 1)) ℂ W₁ := b.reindex σ_idx
  let e_b : (Fin (n - 1) → ℂ) ≃ₗ[ℂ] W₁ := b'.equivFun.symm
  let split_src : Cn n ≃ₗ[ℂ] (ℂ × (Fin (n - 1) → ℂ)) :=
    { toFun := fun u => (u i₀, fun m : Fin (n - 1) => u ⟨m.val + 1, by omega⟩)
      invFun := fun qv => Cn.mk fun k : Fin n =>
        if hk : k.val = 0 then qv.1 else qv.2 ⟨k.val - 1, by omega⟩
      left_inv := fun u => by
        apply Cn.ext
        intro k
        change (if hk : k.val = 0 then u i₀ else u ⟨k.val - 1 + 1, by omega⟩) = u k
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]
          have hki : k = i₀ := Fin.ext hk
          rw [hki]
        · simp only [hk, ↓reduceDIte]
          exact congrArg (fun i : Fin n => u i)
            (Fin.ext (show (k.val - 1) + 1 = k.val by omega))
      right_inv := fun qv => by
        ext
        · change (if hk : (0 : ℕ) = 0 then qv.1 else qv.2 ⟨0 - 1, by omega⟩) = qv.1
          simp
        · next m =>
          change (if hk : m.val + 1 = 0 then qv.1 else qv.2 ⟨m.val + 1 - 1, by omega⟩) = qv.2 m
          have h1 : m.val + 1 ≠ 0 := by omega
          simp only [h1, ↓reduceDIte]
          exact congrArg qv.2 (Fin.ext (show (m.val + 1) - 1 = m.val by omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let join_tgt : (ℂ × W₁) ≃ₗ[ℂ] Cn n :=
    { toFun := fun cw => cw.1 • Cn.e i₀ + cw.2.1
      invFun := fun x => (x i₀, ⟨x - x i₀ • Cn.e i₀, (htan_u1 _).mpr (by simp [Cn.e, i₀])⟩)
      left_inv := fun cw => by
        have hw0 : cw.2.1 i₀ = 0 := (htan_u1 cw.2.1).mp cw.2.2
        have hfst : (cw.1 • Cn.e i₀ + cw.2.1) i₀ = cw.1 := by
          simp [Cn.e, hw0]
        ext
        · exact hfst
        · change ((cw.1 • Cn.e i₀ + cw.2.1) - (cw.1 • Cn.e i₀ + cw.2.1) i₀ • Cn.e i₀) _ = cw.2.1 _
          rw [hfst, add_sub_cancel_left]
      right_inv := fun x => add_sub_cancel (x i₀ • Cn.e i₀) x
      map_add' := fun x₁ x₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_add,
          smul_smul, RingHom.id_apply, smul_eq_mul] }
  let L₂_lin : Cn n ≃ₗ[ℂ] Cn n :=
    split_src.trans ((LinearEquiv.refl ℂ ℂ).prodCongr e_b |>.trans join_tgt)
  have hL₂_apply : ∀ u : Cn n,
      L₂_lin u = u i₀ • Cn.e i₀ + (e_b (fun m : Fin (n - 1) => u ⟨m.val + 1, by omega⟩)).1 :=
    fun _ => rfl
  let L₂_inv : Cn n ≃L[ℂ] Cn n := L₂_lin.toContinuousLinearEquiv
  have hL₂_coe : ∀ u : Cn n, L₂_inv u = L₂_lin u := fun _ => rfl
  have hL₂_i0 : ∀ u : Cn n, L₂_inv u i₀ = u i₀ := by
    intro u
    rw [hL₂_coe, hL₂_apply]
    let w : W₁ := e_b (fun m : Fin (n - 1) => u ⟨m.val + 1, by omega⟩)
    have hw0 : w.1 i₀ = 0 := (htan_u1 w.1).mp w.2
    change (u i₀ • Cn.e i₀ + w.1) i₀ = u i₀
    simp [Cn.e, hw0]
  have hL₂_basis : ∀ k : Fin n, (hk1 : 1 ≤ k.val) →
      L₂_inv (Cn.e k) = (b' ⟨k.val - 1, by omega⟩).1 := by
    intro k hk1
    rw [hL₂_coe, hL₂_apply]
    have hki : k ≠ i₀ := fun h => by
      have hval : k.val = 0 := congrArg Fin.val h
      omega
    have h0 : (Cn.e k) i₀ = 0 := by
      rw [Cn.e_apply]
      simp [hki.symm]
    have hpi : (fun m : Fin (n - 1) => (Cn.e k) ⟨m.val + 1, by omega⟩) =
        Pi.single (⟨k.val - 1, by omega⟩ : Fin (n - 1)) (1 : ℂ) := by
      funext m
      rw [Cn.e_apply]
      by_cases hmk : m.val + 1 = k.val
      · have h1 : (⟨m.val + 1, by omega⟩ : Fin n) = k := Fin.ext hmk
        have h2 : m = ⟨k.val - 1, by omega⟩ := Fin.ext (show m.val = k.val - 1 by omega)
        rw [h1, h2, Pi.single_eq_same]
        simp
      · have h1 : (⟨m.val + 1, by omega⟩ : Fin n) ≠ k := fun hc => hmk (congrArg Fin.val hc)
        have h2 : m ≠ ⟨k.val - 1, by omega⟩ := fun hc => by
          have hval : m.val = k.val - 1 := congrArg Fin.val hc
          omega
        rw [Pi.single_eq_of_ne h2]
        simp [h1]
    have heb : e_b (Pi.single ⟨k.val - 1, by omega⟩ 1) = b' ⟨k.val - 1, by omega⟩ := by
      simp [e_b]
    rw [h0, zero_smul, zero_add, hpi, heb]
  have hdAt_u : ∀ ξ : Cn n, dAt (cplx (r_u1 ∘ L₂_inv)) 0 ξ = ξ i₀ := by
    intro ξ
    have hL_fderiv : HasFDerivAt L₂_inv L₂_inv.toContinuousLinearMap 0 :=
      L₂_inv.toContinuousLinearMap.hasFDerivAt
    have hr_diff : DifferentiableAt ℝ (cplx r_u1) (L₂_inv 0) := by
      simpa using hr_u1_c2.differentiableAt (by decide)
    change dAt (cplx r_u1 ∘ L₂_inv) 0 ξ = ξ i₀
    rw [dAt_comp_holomorphic hr_diff hL_fderiv.differentiableAt ξ, hL_fderiv.fderiv]
    simp only [map_zero, ContinuousLinearEquiv.coe_coe, dAt_def]
    rw [Finset.sum_eq_single i₀]
    · rw [hdz_u1 i₀, hL₂_i0]
      simp [i₀]
    · intro m _ hmi
      rw [hdz_u1 m]
      simp [hmi, i₀]
    · simp
  have hdz_u : ∀ k : Fin n, dz k (cplx (r_u1 ∘ L₂_inv)) 0 = if k = i₀ then 1 else 0 := by
    intro k
    have hk := hdAt_u (Cn.e k)
    rw [dAt_def, Finset.sum_eq_single k] at hk
    · simpa [Cn.e_apply, eq_comm] using hk
    · intro m _ hmk
      simp [Cn.e, hmk]
    · simp
  refine ⟨L₂_inv, hL₂_i0, hdz_u, ?_⟩
  intro j k hj1 hk1 hnot_both
  rw [← leviForm_basis_apply (r_u1 ∘ L₂_inv) 0 j k]
  have hL_fderiv : HasFDerivAt L₂_inv L₂_inv.toContinuousLinearMap 0 :=
    L₂_inv.toContinuousLinearMap.hasFDerivAt
  have hL_fderiv_eq : fderiv ℂ L₂_inv 0 = L₂_inv.toContinuousLinearMap := hL_fderiv.fderiv
  have hlevi_eq : LeviForm (r_u1 ∘ L₂_inv) 0 (Cn.e j) (Cn.e k) =
      LeviForm r_u1 0 (L₂_inv (Cn.e j)) (L₂_inv (Cn.e k)) := by
    unfold LeviForm
    have hcomp := leviAt_comp_holomorphic isOpen_univ L₂_inv.differentiable.differentiableOn
      (Set.mem_univ 0) (show ContDiffAt ℝ 2 (cplx r_u1) (L₂_inv 0) by simpa using hr_u1_c2)
      (Cn.e j) (Cn.e k)
    rw [hL_fderiv_eq, map_zero] at hcomp
    exact hcomp
  rw [hlevi_eq, hL₂_basis j hj1, hL₂_basis k hk1]
  let mj : Fin (n - 1) := ⟨j.val - 1, by omega⟩
  let mk : Fin (n - 1) := ⟨k.val - 1, by omega⟩
  rw [← leviHermitianForm_apply r_u1 0 hr_u1_c2 (b' mj) (b' mk)]
  change h₁ (b' mj) (b' mk) = 0
  have hb'_apply : ∀ m : Fin (n - 1), b' m = b (σ_idx.symm m) := fun m => by simp [b']
  rw [hb'_apply, hb'_apply]
  have hmat_entry := congrFun (congrFun hb_mat (σ_idx.symm mj)) (σ_idx.symm mk)
  simp only [Matrix.of_apply] at hmat_entry
  rw [hmat_entry]
  by_cases hjp : j.val ≤ p
  · have hkp : ¬ k.val ≤ p := fun h => hnot_both ⟨hjp, h⟩
    have hmk_inr : σ_idx.symm mk = Sum.inr ⟨k.val - 1 - p', by omega⟩ := by
      apply σ_idx.symm_apply_eq.mpr
      exact Fin.ext (by simp [σ_idx, mk]; omega)
    rw [hmk_inr]
    cases σ_idx.symm mj <;> simp
  · have hmj_inr : σ_idx.symm mj = Sum.inr ⟨j.val - 1 - p', by omega⟩ := by
      apply σ_idx.symm_apply_eq.mpr
      exact Fin.ext (by simp [σ_idx, mj]; omega)
    rw [hmj_inr]
    cases σ_idx.symm mk <;> simp

private theorem wirtMonomial_add {n : ℕ} (α α' β β' : Fin n → ℕ) (u : Cn n) :
    wirtMonomial (α + α') (β + β') u = wirtMonomial α β u * wirtMonomial α' β' u := by
  simp only [wirtMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

private theorem wirtMonomial_single_left {n : ℕ} (j : Fin n) (u : Cn n) :
    wirtMonomial (Pi.single j 1) 0 u = u j := by
  simp only [wirtMonomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem wirtMonomial_single_right {n : ℕ} (k : Fin n) (u : Cn n) :
    wirtMonomial 0 (Pi.single k 1) u = conj (u k) := by
  simp only [wirtMonomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · simp

private theorem midxAbs_eq_zero_iff {n : ℕ} (α : Fin n → ℕ) :
    midxAbs α = 0 ↔ α = 0 := by
  simp only [midxAbs, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h => funext h, fun h => by subst h; simp⟩

private theorem midxEq_zero_eq {n : ℕ} :
    midxEq (Fin n) 0 = ({0} : Finset (Fin n → ℕ)) := by
  ext α
  rw [mem_midxEq, Finset.mem_singleton, midxAbs_eq_zero_iff]

private theorem sum_midxEq_one {n : ℕ} (Φ : (Fin n → ℕ) → ℂ) :
    (∑ α ∈ midxEq (Fin n) 1, (1 / (midxFact α : ℂ)) * Φ α) =
      ∑ j : Fin n, Φ (Pi.single j 1) := by
  have h := (multinomial_step (ι := Fin n) 0 Φ).symm
  rw [midxEq_zero_eq] at h
  simpa using h

private theorem sum_midxEq_two {n : ℕ} (Φ : (Fin n → ℕ) → ℂ) :
    (∑ β ∈ midxEq (Fin n) 2, (1 / (midxFact β : ℂ)) * Φ β) =
      (1 / 2 : ℂ) * ∑ j : Fin n, ∑ k : Fin n, Φ (Pi.single j 1 + Pi.single k 1) := by
  have h := (multinomial_step (ι := Fin n) 1 Φ).symm
  have h2 : (∑ β ∈ midxEq (Fin n) 2, ((2 : ℂ) / (midxFact β : ℂ)) * Φ β) =
      (2 : ℂ) * ∑ β ∈ midxEq (Fin n) 2, (1 / (midxFact β : ℂ)) * Φ β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have h1 : (∑ α ∈ midxEq (Fin n) 1,
      ∑ k : Fin n, ((Nat.factorial 1 : ℂ) / (midxFact α : ℂ)) * Φ (α + Pi.single k 1)) =
      ∑ j : Fin n, ∑ k : Fin n, Φ (Pi.single j 1 + Pi.single k 1) := by
    have hpull : (∑ α ∈ midxEq (Fin n) 1,
        ∑ k : Fin n, ((Nat.factorial 1 : ℂ) / (midxFact α : ℂ)) * Φ (α + Pi.single k 1)) =
        ∑ α ∈ midxEq (Fin n) 1,
          (1 / (midxFact α : ℂ)) * ∑ k : Fin n, Φ (α + Pi.single k 1) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [Finset.mul_sum]
    rw [hpull, sum_midxEq_one]
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  rw [h2, h1] at h
  linear_combination (1 / 2 : ℂ) * h

private theorem toFn_wirtTaylorPoly_two {n : ℕ} (i₀ : Fin n) {r : Cn n → ℝ}
    (hr_near : SmoothNear (cplx r) 0) (hr0 : r 0 = 0)
    (hdz : ∀ k : Fin n, dz k (cplx r) 0 = if k = i₀ then 1 else 0) (u : Cn n) :
    let q : Cn n → ℂ := fun w =>
      ∑ j : Fin n, ∑ k : Fin n, ((1 / 2 : ℂ) * dz j (dz k (cplx r)) 0) * w j * w k
    Poly.toFn (wirtTaylorPoly 2 (cplx r) 0) u =
      u i₀ + conj (u i₀) + q u + conj (q u) +
        ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r)) 0 * u j * conj (u k) := by
  intro q
  let f : Cn n → ℂ := cplx r
  let term : (Fin n → ℕ) → (Fin n → ℕ) → ℂ := fun α β =>
    (wirt α β f 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))) * wirtMonomial α β u
  rw [toFn_wirtTaylorPoly, sum_biMidxLe_eq_sum_range (N := 2) term]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hbi0 : biMidxEq n 0 = {(0, 0)} := by
    ext ⟨α, β⟩
    simp only [mem_biMidxEq, Finset.mem_singleton, Prod.mk.injEq, ← midxAbs_eq_zero_iff]
    omega
  have hs0 : (∑ p ∈ biMidxEq n 0, term p.1 p.2) = 0 := by
    rw [hbi0, Finset.sum_singleton]
    simp [term, f, hr0]
  have hbi1 : biMidxEq n 1 =
      (midxEq (Fin n) 1 ×ˢ ({0} : Finset (Fin n → ℕ))) ∪
        (({0} : Finset (Fin n → ℕ)) ×ˢ midxEq (Fin n) 1) := by
    ext ⟨α, β⟩
    simp only [mem_biMidxEq, Finset.mem_union, Finset.mem_product, mem_midxEq,
      Finset.mem_singleton, ← midxAbs_eq_zero_iff]
    omega
  have hdisj1 : Disjoint (midxEq (Fin n) 1 ×ˢ ({0} : Finset (Fin n → ℕ)))
      (({0} : Finset (Fin n → ℕ)) ×ˢ midxEq (Fin n) 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨α, β⟩ h1 h2
    simp only [Finset.mem_product, mem_midxEq, Finset.mem_singleton] at h1 h2
    rw [h2.1, midxAbs_zero] at h1
    omega
  have hs1 : (∑ p ∈ biMidxEq n 1, term p.1 p.2) = u i₀ + conj (u i₀) := by
    rw [hbi1, Finset.sum_union hdisj1, Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_singleton]
    have h10 : (∑ α ∈ midxEq (Fin n) 1, term α 0) = u i₀ := by
      have heq : (∑ α ∈ midxEq (Fin n) 1, term α 0) =
          ∑ α ∈ midxEq (Fin n) 1, (1 / (midxFact α : ℂ)) * (wirt α 0 f 0 * wirtMonomial α 0 u) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp [term]
        rw [midxFact_zero, Nat.cast_one, mul_one]
        ring
      rw [heq, sum_midxEq_one]
      rw [Finset.sum_eq_single i₀]
      · rw [← dz_eq_wirt_single hr_near i₀, hdz i₀, wirtMonomial_single_left]
        simp
      · intro j _ hji
        rw [← dz_eq_wirt_single hr_near j, hdz j]
        simp [hji]
      · simp
    have h01 : (∑ β ∈ midxEq (Fin n) 1, term 0 β) = conj (u i₀) := by
      have heq : (∑ β ∈ midxEq (Fin n) 1, term 0 β) =
          ∑ β ∈ midxEq (Fin n) 1, (1 / (midxFact β : ℂ)) * (wirt 0 β f 0 * wirtMonomial 0 β u) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp [term]
        rw [midxFact_zero, Nat.cast_one, one_mul]
        ring
      rw [heq, sum_midxEq_one]
      rw [Finset.sum_eq_single i₀]
      · rw [← dzbar_eq_wirt_single hr_near i₀, dzbar_cplx, hdz i₀, wirtMonomial_single_right]
        simp
      · intro j _ hji
        rw [← dzbar_eq_wirt_single hr_near j, dzbar_cplx, hdz j]
        simp [hji]
      · simp
    rw [h10, h01]
  have hbi2 : biMidxEq n 2 =
      ((midxEq (Fin n) 2 ×ˢ ({0} : Finset (Fin n → ℕ))) ∪
        (midxEq (Fin n) 1 ×ˢ midxEq (Fin n) 1)) ∪
        (({0} : Finset (Fin n → ℕ)) ×ˢ midxEq (Fin n) 2) := by
    ext ⟨α, β⟩
    simp only [mem_biMidxEq, Finset.mem_union, Finset.mem_product, mem_midxEq,
      Finset.mem_singleton, ← midxAbs_eq_zero_iff]
    omega
  have hdisj2a : Disjoint (midxEq (Fin n) 2 ×ˢ ({0} : Finset (Fin n → ℕ)))
      (midxEq (Fin n) 1 ×ˢ midxEq (Fin n) 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨α, β⟩ h1 h2
    simp only [Finset.mem_product, mem_midxEq] at h1 h2
    omega
  have hdisj2b : Disjoint
      ((midxEq (Fin n) 2 ×ˢ ({0} : Finset (Fin n → ℕ))) ∪
        (midxEq (Fin n) 1 ×ˢ midxEq (Fin n) 1))
      (({0} : Finset (Fin n → ℕ)) ×ˢ midxEq (Fin n) 2) := by
    rw [Finset.disjoint_left]
    rintro ⟨α, β⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, mem_midxEq, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h2.1, midxAbs_zero] at h1; omega)
  have hs2 : (∑ p ∈ biMidxEq n 2, term p.1 p.2) =
      q u + conj (q u) +
        ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r)) 0 * u j * conj (u k) := by
    rw [hbi2, Finset.sum_union hdisj2b, Finset.sum_union hdisj2a,
      Finset.sum_product, Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_singleton]
    have h20 : (∑ α ∈ midxEq (Fin n) 2, term α 0) = q u := by
      have heq : (∑ α ∈ midxEq (Fin n) 2, term α 0) =
          ∑ α ∈ midxEq (Fin n) 2, (1 / (midxFact α : ℂ)) * (wirt α 0 f 0 * wirtMonomial α 0 u) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp [term]
        rw [midxFact_zero, Nat.cast_one, mul_one]
        ring
      rw [heq, sum_midxEq_two, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hw : wirt (Pi.single j 1 + Pi.single k 1) 0 f 0 = dz j (dz k (cplx r)) 0 :=
        (dz_dz_eq_wirt_single hr_near j k).symm
      have hm : wirtMonomial (Pi.single j 1 + Pi.single k 1) 0 u = u j * u k := by
        simpa [wirtMonomial_single_left] using
          wirtMonomial_add (Pi.single j 1) (Pi.single k 1) 0 0 u
      rw [hw, hm]
      ring
    have h02 : (∑ β ∈ midxEq (Fin n) 2, term 0 β) = conj (q u) := by
      have heq : (∑ β ∈ midxEq (Fin n) 2, term 0 β) =
          ∑ β ∈ midxEq (Fin n) 2, (1 / (midxFact β : ℂ)) * (wirt 0 β f 0 * wirtMonomial 0 β u) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp [term]
        rw [midxFact_zero, Nat.cast_one, one_mul]
        ring
      rw [heq, sum_midxEq_two]
      dsimp only [q]
      simp only [map_sum, map_mul, map_div₀, map_one, map_ofNat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hw : wirt 0 (Pi.single j 1 + Pi.single k 1) f 0 = conj (dz j (dz k (cplx r)) 0) := by
        rw [← dzbar_dzbar_eq_wirt_single hr_near j k, conj_dz]
        have hfun : (fun y => conj (dz k (cplx r) y)) = dzbar k (cplx r) := by
          funext y
          rw [conj_dz]
          simp [cplx]
        rw [hfun]
      have hm : wirtMonomial 0 (Pi.single j 1 + Pi.single k 1) u = conj (u j) * conj (u k) := by
        simpa [wirtMonomial_single_right] using
          wirtMonomial_add 0 0 (Pi.single j 1) (Pi.single k 1) u
      rw [hw, hm]
      ring
    have h11 : (∑ α ∈ midxEq (Fin n) 1, ∑ β ∈ midxEq (Fin n) 1, term α β) =
        ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r)) 0 * u j * conj (u k) := by
      have heq : (∑ α ∈ midxEq (Fin n) 1, ∑ β ∈ midxEq (Fin n) 1, term α β) =
          ∑ α ∈ midxEq (Fin n) 1, (1 / (midxFact α : ℂ)) *
            ∑ β ∈ midxEq (Fin n) 1, (1 / (midxFact β : ℂ)) *
              (wirt α β f 0 * wirtMonomial α β u) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp [term]
        ring
      rw [heq, sum_midxEq_one]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_midxEq_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← dz_dzbar_eq_wirt_single hr_near j k]
      have hm : wirtMonomial (Pi.single j 1) (Pi.single k 1) u = u j * conj (u k) := by
        simpa [wirtMonomial_single_left, wirtMonomial_single_right] using
          wirtMonomial_add (Pi.single j 1) 0 0 (Pi.single k 1) u
      rw [hm]
      ring
    rw [h20, h11, h02]
    ring
  rw [hs0, hs1, hs2]
  ring

private theorem zcoeff_z {n : ℕ} (i : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z i : Poly (Fin n)) α β = if α = Pi.single i 1 ∧ β = 0 then 1 else 0 := by
  have hz : (Poly.z i : Poly (Fin n)) = Poly.zmono (Pi.single i 1) 0 := by
    unfold Poly.z Poly.zmono
    rw [MvPolynomial.X]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr m => simp [Poly.biIdx_inr]
  rw [hz, Poly.zcoeff_zmono]
  by_cases h : α = Pi.single i 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (Pi.single i 1 = α ∧ (0 : Fin n → ℕ) = β) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem zcoeff_zbar {n : ℕ} (i : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar i : Poly (Fin n)) α β = if α = 0 ∧ β = Pi.single i 1 then 1 else 0 := by
  have hz : (Poly.zbar i : Poly (Fin n)) = Poly.zmono 0 (Pi.single i 1) := by
    unfold Poly.zbar Poly.zmono
    rw [MvPolynomial.X]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl]
    | inr m => simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [hz, Poly.zcoeff_zmono]
  by_cases h : α = 0 ∧ β = Pi.single i 1
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ ((0 : Fin n → ℕ) = α ∧ Pi.single i 1 = β) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem zcoeff_z_mul_zbar {n : ℕ} (j k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff ((Poly.z j : Poly (Fin n)) * Poly.zbar k) α β =
      if α = Pi.single j 1 ∧ β = Pi.single k 1 then 1 else 0 := by
  have hmul : (Poly.z j : Poly (Fin n)) * Poly.zbar k =
      Poly.zmono (Pi.single j 1) (Pi.single k 1) := by
    unfold Poly.z Poly.zbar Poly.zmono
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr m => simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [hmul, Poly.zcoeff_zmono]
  by_cases h : α = Pi.single j 1 ∧ β = Pi.single k 1
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (Pi.single j 1 = α ∧ Pi.single k 1 = β) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem step5_taylor_unique {n : ℕ} (i₀ : Fin n) {U_u V_s V'_s : Set (Cn n)}
    {r_u : Cn n → ℝ} {F Ψ_s : Cn n → Cn n}
    (hUu_open : IsOpen U_u) (h0Uu : (0 : Cn n) ∈ U_u)
    (hr_u_smooth : ContDiffOn ℝ ∞ r_u U_u) (hr_u0 : r_u 0 = 0)
    (hdz_u : ∀ k : Fin n, dz k (cplx r_u) 0 = if k = i₀ then 1 else 0)
    (hbi_s : IsBiholomorphismOn V_s V'_s F Ψ_s) (hVs_sub : V_s ⊆ U_u) (h0V's : (0 : Cn n) ∈ V'_s)
    (hΨ0 : Ψ_s 0 = 0)
    (hFΨ : ∀ ζ ∈ V'_s,
      Ψ_s ζ + (∑ j : Fin n, ∑ k : Fin n, ((1 / 2 : ℂ) * dz j (dz k (cplx r_u)) 0) * (Ψ_s ζ) j * (Ψ_s ζ) k) • Cn.e i₀ = ζ)
    (hΨ_bound : ∃ C > 0, ∀ ζ ∈ V'_s, ‖Ψ_s ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2) :
    let P : Poly (Fin n) :=
      Poly.z i₀ + Poly.zbar i₀ +
        ∑ j : Fin n, ∑ k : Fin n,
          MvPolynomial.C (dz j (dzbar k (cplx r_u)) 0) * Poly.z j * Poly.zbar k
    Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun ζ => cplx r_u (Ψ_s ζ) - Poly.toFn P ζ) (fun ζ => ‖ζ‖ ^ 3) ∧
    P = wirtTaylorPoly 2 (fun ζ => cplx r_u (Ψ_s ζ)) 0 := by
  intro P
  obtain ⟨C, hC_pos, hC_le⟩ := hΨ_bound
  have hg_smooth_on : ContDiffOn ℝ ∞ (fun ζ => cplx r_u (Ψ_s ζ)) V'_s :=
    hr_u_smooth.cplx.comp (hbi_s.holo_inv.contDiffOn_real hbi_s.isOpen_target le_rfl)
      (hbi_s.mapsTo_inv.mono_right hVs_sub)
  have hr_u_near : SmoothNear (cplx r_u) 0 := ⟨U_u, hUu_open, h0Uu, hr_u_smooth.cplx⟩
  have hTay_O : Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun u => cplx r_u u - Poly.toFn (wirtTaylorPoly 2 (cplx r_u) 0) u)
      (fun u => ‖u‖ ^ 3) :=
    wirtTaylorPoly_isBigO hUu_open h0Uu (hr_u_smooth.cplx.of_le (by simp))
  have htend_Ψ : Filter.Tendsto Ψ_s (nhds 0) (nhds 0) := by
    have hc := (hbi_s.holo_inv.continuousOn.continuousAt (hbi_s.isOpen_target.mem_nhds h0V's)).tendsto
    rwa [hΨ0] at hc
  have hnhds : V'_s ∩ Metric.ball (0 : Cn n) 1 ∈ nhds (0 : Cn n) :=
    Filter.inter_mem (hbi_s.isOpen_target.mem_nhds h0V's) (Metric.ball_mem_nhds 0 zero_lt_one)
  have hΨ_lin : ∀ ζ ∈ V'_s ∩ Metric.ball (0 : Cn n) 1, ‖Ψ_s ζ‖ ≤ (1 + C) * ‖ζ‖ := by
    intro ζ ⟨hζV, hζB⟩
    have hζ1 : ‖ζ‖ ≤ 1 := le_of_lt (by simpa using hζB)
    have hsq : ‖ζ‖ ^ 2 ≤ ‖ζ‖ := by nlinarith [norm_nonneg ζ]
    calc ‖Ψ_s ζ‖ = ‖ζ + (Ψ_s ζ - ζ)‖ := by abel_nf
      _ ≤ ‖ζ‖ + ‖Ψ_s ζ - ζ‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ + C * ‖ζ‖ ^ 2 := add_le_add le_rfl (hC_le ζ hζV)
      _ ≤ ‖ζ‖ + C * ‖ζ‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (le_of_lt hC_pos))
      _ = (1 + C) * ‖ζ‖ := by ring
  have hΨ_pow3 : Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun ζ => ‖Ψ_s ζ‖ ^ 3) (fun ζ => ‖ζ‖ ^ 3) := by
    refine Asymptotics.IsBigO.of_bound ((1 + C) ^ 3) ?_
    filter_upwards [hnhds] with ζ hζ
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΨ_lin ζ hζ) 3
  have hRem1 : Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun ζ => cplx r_u (Ψ_s ζ) - Poly.toFn (wirtTaylorPoly 2 (cplx r_u) 0) (Ψ_s ζ))
      (fun ζ => ‖ζ‖ ^ 3) :=
    (hTay_O.comp_tendsto htend_Ψ).trans hΨ_pow3
  have hP_eval : ∀ ζ : Cn n,
      Poly.toFn P ζ =
        ζ i₀ + conj (ζ i₀) +
          ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r_u)) 0 * ζ j * conj (ζ k) := by
    intro ζ
    simp [P, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  have hRem2 : Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun ζ => Poly.toFn (wirtTaylorPoly 2 (cplx r_u) 0) (Ψ_s ζ) - Poly.toFn P ζ)
      (fun ζ => ‖ζ‖ ^ 3) := by
    let M_levi : ℝ := ∑ j : Fin n, ∑ k : Fin n, ‖dz j (dzbar k (cplx r_u)) 0‖
    refine Asymptotics.IsBigO.of_bound (M_levi * (C * (2 + C))) ?_
    filter_upwards [hnhds] with ζ hζ
    let q_val : ℂ := ∑ j : Fin n, ∑ k : Fin n, ((1 / 2 : ℂ) * dz j (dz k (cplx r_u)) 0) * (Ψ_s ζ) j * (Ψ_s ζ) k
    have hΨ_i0 : Ψ_s ζ i₀ + q_val = ζ i₀ := by
      have h := congrArg (fun v : Cn n => v i₀) (hFΨ ζ hζ.1)
      simpa [Cn.e, q_val] using h
    have hdiff_eq :
        Poly.toFn (wirtTaylorPoly 2 (cplx r_u) 0) (Ψ_s ζ) - Poly.toFn P ζ =
        ∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k (cplx r_u)) 0 * ((Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k)) := by
      rw [toFn_wirtTaylorPoly_two i₀ hr_u_near hr_u0 hdz_u (Ψ_s ζ), hP_eval ζ]
      change (Ψ_s ζ) i₀ + conj ((Ψ_s ζ) i₀) + q_val + conj q_val +
          (∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r_u)) 0 * (Ψ_s ζ) j * conj ((Ψ_s ζ) k)) -
          (ζ i₀ + conj (ζ i₀) +
            ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r_u)) 0 * ζ j * conj (ζ k)) = _
      have hlin_cancel :
          (Ψ_s ζ) i₀ + conj ((Ψ_s ζ) i₀) + q_val + conj q_val = ζ i₀ + conj (ζ i₀) := by
        calc (Ψ_s ζ) i₀ + conj ((Ψ_s ζ) i₀) + q_val + conj q_val
            = ((Ψ_s ζ) i₀ + q_val) + conj ((Ψ_s ζ) i₀ + q_val) := by rw [map_add]; ring
          _ = ζ i₀ + conj (ζ i₀) := by rw [hΨ_i0]
      have hsum_sub :
          (∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r_u)) 0 * (Ψ_s ζ) j * conj ((Ψ_s ζ) k)) -
            (∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx r_u)) 0 * ζ j * conj (ζ k)) =
          ∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k (cplx r_u)) 0 * ((Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination hlin_cancel + hsum_sub
    rw [hdiff_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) 3)]
    have hquad_bound : ∀ j k : Fin n,
        ‖(Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k)‖ ≤ (C * (2 + C)) * ‖ζ‖ ^ 3 := by
      intro j k
      have heq : (Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k) =
          ((Ψ_s ζ - ζ) j) * conj ((Ψ_s ζ) k) + ζ j * conj ((Ψ_s ζ - ζ) k) := by
        simp only [PiLp.sub_apply, map_sub]
        ring
      have h1 : ‖(Ψ_s ζ - ζ) j‖ ≤ C * ‖ζ‖ ^ 2 :=
        (PiLp.norm_apply_le (Ψ_s ζ - ζ) j).trans (hC_le ζ hζ.1)
      have h2 : ‖(Ψ_s ζ) k‖ ≤ (1 + C) * ‖ζ‖ :=
        (PiLp.norm_apply_le (Ψ_s ζ) k).trans (hΨ_lin ζ hζ)
      have h3 : ‖ζ j‖ ≤ ‖ζ‖ := PiLp.norm_apply_le ζ j
      have h4 : ‖(Ψ_s ζ - ζ) k‖ ≤ C * ‖ζ‖ ^ 2 :=
        (PiLp.norm_apply_le (Ψ_s ζ - ζ) k).trans (hC_le ζ hζ.1)
      rw [heq]
      calc ‖((Ψ_s ζ - ζ) j) * conj ((Ψ_s ζ) k) + ζ j * conj ((Ψ_s ζ - ζ) k)‖
          ≤ ‖(Ψ_s ζ - ζ) j‖ * ‖conj ((Ψ_s ζ) k)‖ + ‖ζ j‖ * ‖conj ((Ψ_s ζ - ζ) k)‖ := by
            simpa [norm_mul] using
              norm_add_le (((Ψ_s ζ - ζ) j) * conj ((Ψ_s ζ) k)) (ζ j * conj ((Ψ_s ζ - ζ) k))
        _ = ‖(Ψ_s ζ - ζ) j‖ * ‖(Ψ_s ζ) k‖ + ‖ζ j‖ * ‖(Ψ_s ζ - ζ) k‖ := by
            rw [Complex.norm_conj ((Ψ_s ζ) k), Complex.norm_conj ((Ψ_s ζ - ζ) k)]
        _ ≤ (C * ‖ζ‖ ^ 2) * ((1 + C) * ‖ζ‖) + ‖ζ‖ * (C * ‖ζ‖ ^ 2) :=
            add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (mul_le_mul h3 h4 (norm_nonneg _) (norm_nonneg _))
        _ = (C * (2 + C)) * ‖ζ‖ ^ 3 := by ring
    calc ‖∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k (cplx r_u)) 0 * ((Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k))‖
        ≤ ∑ j : Fin n, ‖∑ k : Fin n,
            dz j (dzbar k (cplx r_u)) 0 * ((Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin n,
            ‖dz j (dzbar k (cplx r_u)) 0‖ * ‖(Ψ_s ζ) j * conj ((Ψ_s ζ) k) - ζ j * conj (ζ k)‖ :=
          Finset.sum_le_sum fun j _ =>
            (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ => le_of_eq (norm_mul _ _))
      _ ≤ ∑ j : Fin n, ∑ k : Fin n,
            ‖dz j (dzbar k (cplx r_u)) 0‖ * ((C * (2 + C)) * ‖ζ‖ ^ 3) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hquad_bound j k) (norm_nonneg _)
      _ = M_levi * (C * (2 + C)) * ‖ζ‖ ^ 3 := by
          dsimp [M_levi]
          simp only [← Finset.sum_mul]
          ring
  have hBigO_P : Asymptotics.IsBigO (nhds (0 : Cn n))
      (fun ζ => cplx r_u (Ψ_s ζ) - Poly.toFn P ζ) (fun ζ => ‖ζ‖ ^ 3) := by
    refine (hRem1.add hRem2).congr_left fun ζ => ?_
    ring
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [Poly.z, MvPolynomial.totalDegree_X]; norm_num
      · rw [Poly.zbar, MvPolynomial.totalDegree_X]; norm_num
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C (dz j (dzbar k (cplx r_u)) 0) * (Poly.z j : Poly (Fin n))).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, Poly.z, MvPolynomial.totalDegree_X]
      have h2 : (Poly.zbar k : Poly (Fin n)).totalDegree = 1 := by
        rw [Poly.zbar, MvPolynomial.totalDegree_X]
      omega
  exact ⟨hBigO_P,
    wirtTaylorPoly_unique hbi_s.isOpen_target h0V's
      (hg_smooth_on.of_le (by simp)) hP_deg hBigO_P⟩

end Helpers

/-- [c84:aux:W1-low-multitype] At a boundary point of Levi rank `p`, `(1, 2, …, 2, 3, …, 3)` is
distinguished, `(1, 2, …, 2, ∞, …, ∞)` bounds all distinguished weights, and the multitype starts
with `(1, 2, …, 2)` followed by `m_{p+2} ≥ 3`. -/
theorem multitypeLowEntries {n : ℕ} {U : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hr₁ : IsLocalDefining U r₁) (hz₀ : z₀ ∈ U) (hr₁0 : r₁ z₀ = 0) :
    let p := leviRank r₁ z₀
    (∃ Λsharp ∈ Distinguished r₁ z₀,
      ∀ i : Fin n,
        Λsharp i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
    (∀ Λ ∈ Distinguished r₁ z₀,
      Λ.toTuple ≤ WeightTuple.mk (fun i : Fin n =>
        if i.val = 0 then 1 else if i.val ≤ p then 2 else ⊤)) ∧
    ((∀ hn : 0 < n, multitype r₁ z₀ ⟨0, hn⟩ = 1) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ p → multitype r₁ z₀ i = 2) ∧
      (∀ hp : p + 2 ≤ n, (3 : WithTop ℝ) ≤ multitype r₁ z₀ ⟨p + 1, by omega⟩)) := by
  let p := leviRank r₁ z₀
  obtain ⟨j₀, hj₀⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ z₀).mp (hr₁.dr_ne z₀ hz₀)
  have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
  let i₀ : Fin n := ⟨0, hn⟩
  let r₀ : Cn n → ℝ := fun w => r₁ (z₀ + w)
  let U₀ : Set (Cn n) := (fun w => z₀ + w) ⁻¹' U
  have hU₀_open : IsOpen U₀ := hr₁.isOpen.preimage (continuous_const.add continuous_id)
  have h0U₀ : (0 : Cn n) ∈ U₀ := by simpa [U₀] using hz₀
  have hr₀_smooth : ContDiffOn ℝ ∞ r₀ U₀ :=
    hr₁.smooth.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw => hw
  have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) z₀ :=
    (hr₁.smooth.cplx.contDiffAt (hr₁.isOpen.mem_nhds hz₀)).of_le (by simp)
  have hr₀_c2 : ContDiffAt ℝ 2 (cplx r₀) 0 :=
    (hr₀_smooth.cplx.contDiffAt (hU₀_open.mem_nhds h0U₀)).of_le (by simp)
  -- Step 1: Λsharp and W belong to Γ_n.
  have step1 :
      (∃ Λsharp : Weight n,
        ∀ i : Fin n, Λsharp i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
      (∃ W : Weight n,
        ∀ i : Fin n, W i = if i.val = 0 then 1 else if i.val ≤ p then 2 else ⊤) :=
    ⟨⟨Weight.ofIsWeightTuple (isWeightTuple_lamSharpFn n p), fun _ => rfl⟩,
      ⟨Weight.ofIsWeightTuple (isWeightTuple_wBoundFn n p), fun _ => rfl⟩⟩
  obtain ⟨⟨Λsharp, hΛsharp⟩, ⟨W, hW⟩⟩ := step1
  have hW_tuple :
      W.toTuple = WeightTuple.mk (fun i : Fin n =>
        if i.val = 0 then 1 else if i.val ≤ p then 2 else ⊤) := by
    ext i
    exact hW i
  -- Step 2: Linear isomorphism z ↦ u with u₁ = ℓ(z) so ∂r_{u1}(0) = du₁ and T^{1,0}_0 = {ξ₁ = 0}.
  have step2 :
      ∃ L₁ : Cn n ≃L[ℂ] Cn n,
        (∀ k : Fin n, dz k (cplx (r₀ ∘ L₁.symm)) 0 = if k = i₀ then 1 else 0) ∧
        (∀ ξ : Cn n, ξ ∈ holTangent (r₀ ∘ L₁.symm) 0 ↔ ξ i₀ = 0) ∧
        leviRank (r₀ ∘ L₁.symm) 0 = p :=
    exists_step2_coords hn hr₁_c2 hj₀ rfl hr₀_c2
  obtain ⟨L₁, hdz_u1, htan_u1, hrank_u1⟩ := step2
  have hU_u1_open : IsOpen (L₁.symm ⁻¹' U₀) := hU₀_open.preimage L₁.symm.continuous
  have h0U_u1 : (0 : Cn n) ∈ L₁.symm ⁻¹' U₀ := by simpa using h0U₀
  have hr_u1_smooth : ContDiffOn ℝ ∞ (r₀ ∘ L₁.symm) (L₁.symm ⁻¹' U₀) :=
    hr₀_smooth.comp (L₁.symm.restrictScalars ℝ).contDiff.contDiffOn fun _ hu => hu
  have hr_u1_c2 : ContDiffAt ℝ 2 (cplx (r₀ ∘ L₁.symm)) 0 :=
    (hr_u1_smooth.cplx.contDiffAt (hU_u1_open.mem_nhds h0U_u1)).of_le (by simp)
  -- Step 3: Further linear change on {ξ₁ = 0} putting the Levi matrix into block form diag(H, 0).
  have step3 :
      ∃ L₂_inv : Cn n ≃L[ℂ] Cn n,
        (∀ u : Cn n, L₂_inv u i₀ = u i₀) ∧
        (∀ k : Fin n, dz k (cplx ((r₀ ∘ L₁.symm) ∘ L₂_inv)) 0 = if k = i₀ then 1 else 0) ∧
        (∀ j k : Fin n, 1 ≤ j.val → 1 ≤ k.val → ¬ (j.val ≤ p ∧ k.val ≤ p) →
          dz j (dzbar k (cplx ((r₀ ∘ L₁.symm) ∘ L₂_inv))) 0 = 0) :=
    exists_step3_coords hn hr_u1_c2 hdz_u1 htan_u1 hrank_u1
  obtain ⟨L₂_inv, hL₂_i0, hdz_u, hlevi_vanish⟩ := step3
  let r_u : Cn n → ℝ := (r₀ ∘ L₁.symm) ∘ L₂_inv
  let U_u : Set (Cn n) := (L₁.symm ∘ L₂_inv) ⁻¹' U₀
  have hUu_open : IsOpen U_u :=
    hU₀_open.preimage (L₁.symm.continuous.comp L₂_inv.continuous)
  have h0Uu : (0 : Cn n) ∈ U_u := by simpa [U_u] using h0U₀
  have hr_u_smooth : ContDiffOn ℝ ∞ r_u U_u :=
    hr₀_smooth.comp ((L₁.symm.restrictScalars ℝ).contDiff.comp
      (L₂_inv.restrictScalars ℝ).contDiff).contDiffOn fun _ hu => hu
  -- Step 4: Quadratic shear ζ₁ = u₁ + q(u), ζ_j = u_j (j ≥ 2) is a local biholomorphism near 0.
  let q : Cn n → ℂ := fun u =>
    ∑ j : Fin n, ∑ k : Fin n, ((1 / 2 : ℂ) * dz j (dz k (cplx r_u)) 0) * u j * u k
  let F : Cn n → Cn n := fun u => u + q u • Cn.e i₀
  have step4 :
      ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
        IsBiholomorphismOn V V' F Ψ ∧
        (0 : Cn n) ∈ V ∧ V ⊆ U_u ∧ (0 : Cn n) ∈ V' ∧
        F 0 = 0 ∧ Ψ 0 = 0 ∧
        (∀ ζ ∈ V', Ψ ζ + q (Ψ ζ) • Cn.e i₀ = ζ) ∧
        ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
    obtain ⟨V, V', Ψ, hV, h0V, hVU, hV', h0V', hBi, hΨ, hMF, hMΨ, hΨ0, -, hL, hR, -, -, -, hC⟩ :=
      Catlin.Cited.inverseFunctionHolomorphic_quadForm_shear i₀ hUu_open h0Uu
        (fun j k => (1 / 2 : ℂ) * dz j (dz k (cplx r_u)) 0)
    refine ⟨V, V', Ψ,
      ⟨hV, hV', hBi.differentiableOn, hΨ, hMF, hMΨ, hL, hR⟩,
      h0V, hVU, h0V', by simp [F, q], hΨ0, hR, hC⟩
  obtain ⟨V_s, V'_s, Ψ_s, hbi_s, h0Vs, hVs_sub, h0V's, hF0, hΨ0, hFΨ, hΨ_bound⟩ := step4
  -- Step 5: Order-2 Taylor expansion gives r_u(Ψ ζ) = 2 Re ζ₁ + ∑ r_{u,jk̄}(0) ζ_j ζ̄_k + O(‖ζ‖³).
  let P : Poly (Fin n) :=
    Poly.z i₀ + Poly.zbar i₀ +
      ∑ j : Fin n, ∑ k : Fin n,
        MvPolynomial.C (dz j (dzbar k (cplx r_u)) 0) * Poly.z j * Poly.zbar k
  have hr_u0 : r_u 0 = 0 := by simp [r_u, r₀, hr₁0]
  have step5 :
      Asymptotics.IsBigO (nhds (0 : Cn n))
        (fun ζ => cplx r_u (Ψ_s ζ) - Poly.toFn P ζ) (fun ζ => ‖ζ‖ ^ 3) ∧
      P = Catlin.Standard.Calculus.wirtTaylorPoly 2 (fun ζ => cplx r_u (Ψ_s ζ)) 0 :=
    step5_taylor_unique i₀ hUu_open h0Uu hr_u_smooth hr_u0 hdz_u hbi_s hVs_sub h0V's hΨ0
      hFΨ hΨ_bound
  -- Step 6: Weight check shows r_u ∘ Ψ_s ∈ 𝒜(1; Λsharp), hence Λsharp ∈ Distinguished r₁ z₀.
  have step6 : Λsharp ∈ Distinguished r₁ z₀ := by
    let g : Cn n → ℂ := fun ζ => cplx r_u (Ψ_s ζ)
    have hg_smooth_on : ContDiffOn ℝ ∞ g V'_s :=
      hr_u_smooth.cplx.comp (hbi_s.holo_inv.contDiffOn_real hbi_s.isOpen_target le_rfl)
        (hbi_s.mapsTo_inv.mono_right hVs_sub)
    have hg_aclass : g ∈ Aclass Λsharp.recip 1 := by
      refine ⟨⟨V'_s, hbi_s.isOpen_target, h0V's, hg_smooth_on⟩, fun α β hlt => ?_⟩
      have hrecip_third : ∀ i : Fin n, (1 / 3 : ℝ) ≤ Λsharp.recip i := by
        intro i
        rw [Weight.recip_apply, hΛsharp i]
        split_ifs
        · rw [wtRecip_one]; norm_num
        · rw [wtRecip_two]; norm_num
        · rw [wtRecip_three]; norm_num
      have hdeg_le : midxAbs α + midxAbs β ≤ 2 := by
        have hsum_le : ((midxAbs α : ℝ) + (midxAbs β : ℝ)) * (1 / 3 : ℝ) ≤
            wt Λsharp.recip α β := by
          simp only [midxAbs, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.sum_mul, wt]
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hrecip_third i) (by positivity)
        have hlt3 : (midxAbs α : ℝ) + (midxAbs β : ℝ) < 3 := by linarith
        have hlt3_nat : midxAbs α + midxAbs β < 3 := by exact_mod_cast hlt3
        omega
      have hrem0 := Catlin.Standard.Calculus.wirt_remainder_zero hbi_s.isOpen_target h0V's
        hg_smooth_on hdeg_le
      have hsub := Catlin.Standard.Calculus.wirt_sub (α := α) (β := β) (f := g)
        (g := Poly.toFn (Catlin.Standard.Calculus.wirtTaylorPoly 2 g 0))
        (hg_smooth_on.of_le (by simp))
        ((Catlin.Standard.Calculus.contDiff_poly_toFn
          (Catlin.Standard.Calculus.wirtTaylorPoly 2 g 0)).contDiffOn.of_le (by simp))
        hbi_s.isOpen_target h0V's
      rw [hsub, sub_eq_zero] at hrem0
      rw [hrem0, ← step5.2, Catlin.Standard.Calculus.wirt_poly_toFn_zero]
      suffices hz0 : Poly.zcoeff P α β = 0 by rw [hz0, mul_zero]
      have hz_exp : Poly.zcoeff P α β =
          Poly.zcoeff (Poly.z i₀) α β + Poly.zcoeff (Poly.zbar i₀) α β +
            ∑ j : Fin n, ∑ k : Fin n,
              dz j (dzbar k (cplx r_u)) 0 * Poly.zcoeff (Poly.z j * Poly.zbar k) α β := by
        unfold Poly.zcoeff
        simp [P, mul_assoc]
      rw [hz_exp]
      have hz1 : Poly.zcoeff (Poly.z i₀) α β = 0 := by
        rw [zcoeff_z]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [wt_single_left, Weight.recip_apply, hΛsharp i₀] at hlt
          simp [i₀] at hlt
        · rfl
      have hz2 : Poly.zcoeff (Poly.zbar i₀) α β = 0 := by
        rw [zcoeff_zbar]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [wt_single_right, Weight.recip_apply, hΛsharp i₀] at hlt
          simp [i₀] at hlt
        · rfl
      have hz3 : (∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k (cplx r_u)) 0 * Poly.zcoeff (Poly.z j * Poly.zbar k) α β) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        rw [zcoeff_z_mul_zbar]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          by_cases hc : dz j (dzbar k (cplx r_u)) 0 = 0
          · simp [hc]
          · exfalso
            rw [wt_single_both] at hlt
            by_cases hj0 : j.val = 0
            · have hrec : Λsharp.recip j = 1 := by
                rw [Weight.recip_apply, hΛsharp j]
                simp [hj0]
              linarith [Λsharp.recip_nonneg k]
            · by_cases hk0 : k.val = 0
              · have hrec : Λsharp.recip k = 1 := by
                  rw [Weight.recip_apply, hΛsharp k]
                  simp [hk0]
                linarith [Λsharp.recip_nonneg j]
              · have hboth : j.val ≤ p ∧ k.val ≤ p := by
                  by_contra hnb
                  exact hc (hlevi_vanish j k (by omega) (by omega) hnb)
                have hrecj : Λsharp.recip j = (2 : ℝ)⁻¹ := by
                  rw [Weight.recip_apply, hΛsharp j]
                  simp [hj0, hboth.1, wtRecip_two]
                have hreck : Λsharp.recip k = (2 : ℝ)⁻¹ := by
                  rw [Weight.recip_apply, hΛsharp k]
                  simp [hk0, hboth.2, wtRecip_two]
                linarith
        · simp
      rw [hz1, hz2, hz3, add_zero, add_zero]
    let T : Cn n → Cn n := fun z => L₂_inv.symm (L₁ (z - z₀))
    let T_inv : Cn n → Cn n := fun u => z₀ + L₁.symm (L₂_inv u)
    have hT_holo : Differentiable ℂ T :=
      L₂_inv.symm.differentiable.comp (L₁.differentiable.comp (differentiable_id.sub (differentiable_const z₀)))
    have hT_inv_holo : Differentiable ℂ T_inv :=
      (differentiable_const z₀).add (L₁.symm.differentiable.comp L₂_inv.differentiable)
    have hT_left : ∀ z : Cn n, T_inv (T z) = z := fun z => by
      simp [T, T_inv]
    have hT_right : ∀ u : Cn n, T (T_inv u) = u := fun u => by
      simp [T, T_inv]
    have hTz0 : T z₀ = 0 := by simp [T]
    refine ⟨T ⁻¹' V_s, V'_s, F ∘ T, T_inv ∘ Ψ_s, ?_, ?_, ?_, hg_aclass⟩
    · exact
        { isOpen_source := hbi_s.isOpen_source.preimage hT_holo.continuous
          isOpen_target := hbi_s.isOpen_target
          holo_to := hbi_s.holo_to.comp hT_holo.differentiableOn fun _ hz => hz
          holo_inv := hT_inv_holo.differentiableOn.comp hbi_s.holo_inv (Set.mapsTo_univ _ _)
          mapsTo_to := fun _ hz => hbi_s.mapsTo_to hz
          mapsTo_inv := fun ζ hζ => by
            change T (T_inv (Ψ_s ζ)) ∈ V_s
            rw [hT_right]
            exact hbi_s.mapsTo_inv hζ
          left_inv := fun z hz => by
            change T_inv (Ψ_s (F (T z))) = z
            rw [hbi_s.left_inv (T z) hz, hT_left]
          right_inv := fun ζ hζ => by
            change F (T (T_inv (Ψ_s ζ))) = ζ
            rw [hT_right, hbi_s.right_inv ζ hζ] }
    · change T z₀ ∈ V_s
      rwa [hTz0]
    · change F (T z₀) = 0
      rw [hTz0, hF0]
  -- Step 7: Every distinguished weight Λ satisfies Λ₁ = 1 because d(r₁ ∘ Ψ)(0) ≠ 0.
  have step7 :
      ∀ {Λ : Weight n} {V_d V'_d : Set (Cn n)} {Φ_d Ψ_d : Cn n → Cn n},
        IsBiholomorphismOn V_d V'_d Φ_d Ψ_d → z₀ ∈ V_d → Φ_d z₀ = 0 →
        (fun w => cplx r₁ (Ψ_d w)) ∈ Aclass Λ.recip 1 →
        (∃ j : Fin n, dz j (fun w => cplx r₁ (Ψ_d w)) 0 ≠ 0) ∧ Λ i₀ = 1 := by
    intro Λ V_d V'_d Φ_d Ψ_d hbi hz₀V hΦ0 hA
    have h0V' : (0 : Cn n) ∈ V'_d := hbi.zero_mem_target hz₀V hΦ0
    have hΨ0 : Ψ_d 0 = z₀ := hbi.inv_zero_eq hz₀V hΦ0
    have hBiΨ : IsBiholomorphOn Ψ_d V'_d V_d :=
      ⟨hbi.isOpen_target, hbi.isOpen_source, hbi.holo_inv, hbi.mapsTo_inv,
        Φ_d, hbi.holo_to, hbi.mapsTo_to, hbi.right_inv, hbi.left_inv⟩
    obtain ⟨ξ, hξ⟩ := (hBiΨ.bijective_fderiv h0V').2 (Cn.e j₀)
    have hr_diff : DifferentiableAt ℝ (cplx r₁) (Ψ_d 0) := by
      rw [hΨ0]
      exact hr₁_c2.differentiableAt (by decide)
    have hΨ_diff : DifferentiableAt ℂ Ψ_d 0 :=
      hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
    have hd_ne : dAt (fun w => cplx r₁ (Ψ_d w)) 0 ξ ≠ 0 := by
      change dAt (cplx r₁ ∘ Ψ_d) 0 ξ ≠ 0
      rw [dAt_comp_holomorphic hr_diff hΨ_diff ξ, hΨ0, hξ]
      simpa [dAt_def, Cn.e_apply] using hj₀
    have hex_j : ∃ j : Fin n, dz j (fun w => cplx r₁ (Ψ_d w)) 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd_ne (by simp [dAt_def, hall])
    refine ⟨hex_j, ?_⟩
    obtain ⟨j, hj_ne⟩ := hex_j
    have h_not_lt : ¬ wt Λ.recip (Pi.single j 1) 0 < 1 := by
      intro hlt
      exact hj_ne ((dz_eq_wirt_single hA.1 j).trans (hA.2 _ _ hlt))
    rw [wt_single_left, not_lt] at h_not_lt
    have hrecip_eq : Λ.recip j = wtRecip 1 := by
      rw [wtRecip_one]
      exact le_antisymm (Λ.recip_le_one j) h_not_lt
    have hΛj : Λ j = 1 := wtRecip_inj (Λ.one_le j) le_rfl hrecip_eq
    have hi0_le : i₀ ≤ j := Fin.le_def.mpr (Nat.zero_le _)
    exact le_antisymm (hΛj ▸ Λ.mono hi0_le) (Λ.one_le i₀)
  -- Step 8: If W < Λ for Λ ∈ Distinguished r₁ z₀, the first difference k satisfies 1 ≤ k ≤ p
  -- and T^{1,0}_0(r₁ ∘ Ψ_d) = {ξ₁ = 0}.
  have step8 :
      ∀ {Λ : Weight n} {V_d V'_d : Set (Cn n)} {Φ_d Ψ_d : Cn n → Cn n},
        IsBiholomorphismOn V_d V'_d Φ_d Ψ_d → z₀ ∈ V_d → Φ_d z₀ = 0 →
        (fun w => cplx r₁ (Ψ_d w)) ∈ Aclass Λ.recip 1 →
        W < Λ →
        ∃ k : Fin n,
          1 ≤ k.val ∧ k.val ≤ p ∧
          (2 : WithTop ℝ) < Λ k ∧
          (∀ m : Fin n, 1 ≤ m.val → (2 : WithTop ℝ) ≤ Λ m) ∧
          (∀ ξ : Cn n, ξ ∈ holTangent (r₁ ∘ Ψ_d) 0 ↔ ξ i₀ = 0) := by
    intro Λ V_d V'_d Φ_d Ψ_d hbi hz₀V hΦ0 hA hWL
    obtain ⟨hex_j, hΛ0⟩ := step7 hbi hz₀V hΦ0 hA
    obtain ⟨k, hk_eq, hk_lt⟩ := Weight.lt_iff_lex.mp hWL
    have hk0 : k.val ≠ 0 := by
      intro hk0
      have hki : k = i₀ := Fin.ext hk0
      rw [hki, hΛ0, hW i₀] at hk_lt
      exact lt_irrefl (1 : WithTop ℝ) hk_lt
    have hkp : k.val ≤ p := by
      by_contra hnot
      rw [hW k] at hk_lt
      simp only [hk0, hnot, ↓reduceIte] at hk_lt
      exact not_top_lt hk_lt
    have hWk : W k = 2 := by
      rw [hW k]
      simp [hk0, hkp]
    rw [hWk] at hk_lt
    have h2_le : ∀ m : Fin n, 1 ≤ m.val → (2 : WithTop ℝ) ≤ Λ m := by
      intro m hm1
      let i₁ : Fin n := ⟨1, by omega⟩
      have hi1_le : i₁ ≤ m := Fin.le_def.mpr hm1
      have h2_i1 : (2 : WithTop ℝ) ≤ Λ i₁ := by
        by_cases h1k : 1 < k.val
        · have hi1_lt : i₁ < k := Fin.lt_def.mpr h1k
          rw [← hk_eq i₁ hi1_lt, hW i₁]
          have h10 : i₁.val ≠ 0 := by dsimp [i₁]; omega
          have h1p : i₁.val ≤ p := by dsimp [i₁]; omega
          simp [h10, h1p]
        · have hi1_eq : i₁ = k := Fin.ext (by dsimp [i₁]; omega)
          rw [hi1_eq]
          exact le_of_lt hk_lt
      exact le_trans h2_i1 (Λ.mono hi1_le)
    have hdz_zero : ∀ m : Fin n, m ≠ i₀ → dz m (fun w => cplx r₁ (Ψ_d w)) 0 = 0 := by
      intro m hm_ne
      have hm1 : 1 ≤ m.val := by
        have : m.val ≠ 0 := fun h0 => hm_ne (Fin.ext h0)
        omega
      have h1_lt : (1 : WithTop ℝ) < Λ m :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℝ) < 2)) (h2_le m hm1)
      have hrecip_lt : Λ.recip m < 1 := by
        have h := (wtRecip_lt_wtRecip_iff (le_rfl : (1 : WithTop ℝ) ≤ 1) (Λ.one_le m)).mpr h1_lt
        simpa using h
      rw [dz_eq_wirt_single hA.1 m]
      exact hA.2 _ _ (by rwa [wt_single_left])
    obtain ⟨j_ne, hj_ne⟩ := hex_j
    have hdz_i0 : dz i₀ (fun w => cplx r₁ (Ψ_d w)) 0 ≠ 0 := by
      by_cases hj : j_ne = i₀
      · rwa [← hj]
      · exact False.elim (hj_ne (hdz_zero j_ne hj))
    refine ⟨k, by omega, hkp, hk_lt, h2_le, fun ξ => ?_⟩
    rw [mem_holTangent, dAt_def]
    have hsum : (∑ m : Fin n, dz m (cplx (r₁ ∘ Ψ_d)) 0 * ξ m) =
        dz i₀ (fun w => cplx r₁ (Ψ_d w)) 0 * ξ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rfl
      · intro m _ hmi
        change dz m (fun w => cplx r₁ (Ψ_d w)) 0 * ξ m = 0
        rw [hdz_zero m hmi, zero_mul]
      · simp
    rw [hsum, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hdz_i0, fun h => Or.inr h⟩
  -- Step 9: Vanishing of Levi entries for indices ≥ k bounds the Levi rank by k - 1 < p,
  -- contradicting biholomorphic invariance; hence Λ ≤ W for all Λ ∈ Distinguished r₁ z₀.
  have step9 : ∀ Λ ∈ Distinguished r₁ z₀, Λ ≤ W := by
    intro Λ ⟨V_d, V'_d, Φ_d, Ψ_d, hbi, hz₀V, hΦ0, hA⟩
    by_contra hnot
    have hWL : W < Λ := lt_of_not_ge hnot
    obtain ⟨k, hk1, hkp, hk_lt, h2_le, htan_ρ⟩ := step8 hbi hz₀V hΦ0 hA hWL
    let ρ : Cn n → ℝ := r₁ ∘ Ψ_d
    have hvan : ∀ j m : Fin n, 1 ≤ j.val → 1 ≤ m.val → (k ≤ j ∨ k ≤ m) →
        dz j (dzbar m (cplx ρ)) 0 = 0 := by
      intro j m hj1 hm1 hkm
      have hj_le : Λ.recip j ≤ (2 : ℝ)⁻¹ := by
        have h := (wtRecip_le_wtRecip_iff (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℝ) ≤ 2))
          (Λ.one_le j)).mpr (h2_le j hj1)
        rwa [wtRecip_coe] at h
      have hm_le : Λ.recip m ≤ (2 : ℝ)⁻¹ := by
        have h := (wtRecip_le_wtRecip_iff (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℝ) ≤ 2))
          (Λ.one_le m)).mpr (h2_le m hm1)
        rwa [wtRecip_coe] at h
      have hwt_lt : wt Λ.recip (Pi.single j 1) (Pi.single m 1) < 1 := by
        rw [wt_single_both]
        rcases hkm with hkj | hkm'
        · have hj_lt : Λ.recip j < (2 : ℝ)⁻¹ := by
            have h := (wtRecip_lt_wtRecip_iff
              (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℝ) ≤ 2)) (Λ.one_le j)).mpr
              (lt_of_lt_of_le hk_lt (Λ.mono hkj))
            rwa [wtRecip_coe] at h
          linarith
        · have hm_lt : Λ.recip m < (2 : ℝ)⁻¹ := by
            have h := (wtRecip_lt_wtRecip_iff
              (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℝ) ≤ 2)) (Λ.one_le m)).mpr
              (lt_of_lt_of_le hk_lt (Λ.mono hkm'))
            rwa [wtRecip_coe] at h
          linarith
      change dz j (dzbar m (fun w => cplx r₁ (Ψ_d w))) 0 = 0
      rw [dz_dzbar_eq_wirt_single hA.1 j m]
      exact hA.2 _ _ hwt_lt
    have hρ_c2 : ContDiffAt ℝ 2 (cplx ρ) 0 := by
      obtain ⟨W_a, hW_a, h0W_a, hfW_a⟩ := hA.1
      exact (hfW_a.contDiffAt (hW_a.mem_nhds h0W_a)).of_le (by simp)
    have hle : leviRank ρ 0 ≤ k.val - 1 := leviRank_le_of_vanish_ge hn hρ_c2 htan_ρ hk1 hvan
    have heq : leviRank ρ 0 = p :=
      leviRank_comp_biholo hbi.symm (hbi.zero_mem_target hz₀V hΦ0) (hbi.inv_zero_eq hz₀V hΦ0)
        hr₁_c2
    omega
  -- Step 10: Lexicographic squeeze Λsharp ≤ multitype ≤ W yields m₁ = 1, m_i = 2 (2 ≤ i ≤ p+1),
  -- and m_{p+2} ≥ 3 when p + 2 ≤ n.
  have step10 :
      (∀ hn' : 0 < n, multitype r₁ z₀ ⟨0, hn'⟩ = 1) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ p → multitype r₁ z₀ i = 2) ∧
      (∀ hp : p + 2 ≤ n, (3 : WithTop ℝ) ≤ multitype r₁ z₀ ⟨p + 1, by omega⟩) := by
    obtain ⟨M₀, hLUB, -, -, -⟩ := multitypeExists ⟨Λsharp, step6⟩
    have hex : ∃ M : Weight n, IsLUB (Distinguished r₁ z₀) M := ⟨M₀, hLUB⟩
    have h_lo : Λsharp ≤ multitype r₁ z₀ := le_multitype hex step6
    have h_hi : multitype r₁ z₀ ≤ W := multitype_le hex step9
    have hLW : ∀ j : Fin n, j.val ≤ p → W j = Λsharp j := by
      intro j hj
      rw [hW j, hΛsharp j]
      split_ifs <;> rfl
    have h_agree : ∀ m : ℕ, m ≤ p → ∀ i : Fin n, i.val = m → multitype r₁ z₀ i = Λsharp i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm i him
        have h_prev : ∀ j < i, multitype r₁ z₀ j = Λsharp j := fun j hj =>
          ih j.val (him ▸ Fin.lt_def.mp hj) (le_trans (le_of_lt (Fin.lt_def.mp hj)) (him ▸ hm)) j rfl
        have h_not_lt1 : ¬ multitype r₁ z₀ i < Λsharp i := fun hlt =>
          not_lt_of_ge h_lo (Weight.lt_iff_lex.mpr ⟨i, h_prev, hlt⟩)
        have h_not_lt2 : ¬ Λsharp i < multitype r₁ z₀ i := by
          intro hlt
          have hW_prev : ∀ j < i, W j = multitype r₁ z₀ j := fun j hj =>
            (hLW j (le_trans (le_of_lt (Fin.lt_def.mp hj)) (him ▸ hm))).trans (h_prev j hj).symm
          exact not_lt_of_ge h_hi
            (Weight.lt_iff_lex.mpr ⟨i, hW_prev, (hLW i (him ▸ hm)).symm ▸ hlt⟩)
        exact le_antisymm (not_lt.mp h_not_lt2) (not_lt.mp h_not_lt1)
    refine ⟨?_, ?_, ?_⟩
    · intro hn'
      rw [h_agree 0 (Nat.zero_le p) ⟨0, hn'⟩ rfl, hΛsharp]
      simp
    · intro i hi1 hip
      have hi0 : i.val ≠ 0 := by omega
      rw [h_agree i.val hip i rfl, hΛsharp]
      simp [hi0, hip]
    · intro hp
      let k : Fin n := ⟨p + 1, by omega⟩
      by_contra hnot
      rw [not_le] at hnot
      have hk0 : k.val ≠ 0 := by dsimp [k]; omega
      have hkp : ¬ k.val ≤ p := by dsimp [k]; omega
      have hLk : Λsharp k = 3 := by
        rw [hΛsharp]
        simp [hk0, hkp]
      have h_prev : ∀ j < k, multitype r₁ z₀ j = Λsharp j := fun j hj =>
        h_agree j.val (by have := Fin.lt_def.mp hj; dsimp [k] at this; omega) j rfl
      exact not_lt_of_ge h_lo (Weight.lt_iff_lex.mpr ⟨k, h_prev, hLk.symm ▸ hnot⟩)
  refine ⟨⟨Λsharp, step6, hΛsharp⟩, ?_, step10⟩
  intro Λ hΛ
  rw [← hW_tuple]
  exact step9 Λ hΛ

end Catlin.C84
