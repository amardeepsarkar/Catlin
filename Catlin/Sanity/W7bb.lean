import Catlin.Sanity.W7a2
import Catlin.C87.W7bb.Thm73Setting

/-!
# Catlin.Sanity.W7bb

End-to-end non-vacuity and concrete evaluation sanity checks for all 3 definition/convention files
of chapter `W7bb` (Catlin 1987, §7 (II): Theorems 7.3 and 7.4):

1. **`CTnorm` (`CTnorm.lean`, `c87:aux:W7b-CT-norm`)**: computes exact closed-polydisc values
   `C1seminorm (closedPolydiscR 2 ρ) id = 1` and `CTnorm T (closedPolydiscR 2 ρ) id = max ρ 1`
   (`1 ≤ T`, `0 ≤ ρ`), bounds `CTnorm 2 (closedPolydiscR 2 ρ) (quadShear2 - id)` on the nonlinear
   polynomial shear `quadShear2(z_1, z_2) = (z_1 + z_2², z_2)`, and exercises both
   `supNorm_sub_id_le_CTnorm_closedPolydiscR` and `supNorm_sub_le_C1seminorm_closedPolydiscR`.
2. **`AdmissibleMap` & origin jet normal forms (`AdmissibleMap.lean`, `c87:aux:W7b-admissible-map`)**:
   constructs nonlinear coordinate shears at level `0` on `ℂ²` and level `1` on `ℂ³` (where both
   `fix_lt` and `tail_dep` act non-vacuously), composes with an invertible `tailLinear` block map,
   verifies inverse admissibility and `DependsOnTailFrom` ↔ `C84.W2.DependsOnZFrom`, proves
   `SatisfiesP1` and `SatisfiesP2At` on `siegelR`, and verifies non-vacuous `SatisfiesPJ` and
   `SatisfiesLJ` at `m = 1 < 2` on `ℂ³`.
3. **`thm73Setting` (`Thm73Setting.lean`, `c87:aux:W7b-73-setting`)**: instantiates a complete
   `thm73Setting` (`siegelThm73Setting`) at `(n, q, p, v) = (2, 1, 0, 1)` (`R₀ = 1, R = 2`) on the
   Siegel model hypersurface (`λ_2 = 2, ℓ = 2, p⁺ = 1`), and checks `IsPolyAutomorphism` for `E`
   and `ψNext`, `AdmissibleMap` for `G` and `GInv`, clauses `(E1)(a)(b)(e)`, `(E2)`, and `(E3)`
   (`seqPlus S.T st.Λ_ext < st.Λ_prime`).
4. **Non-polynomial biholomorphic chart test (`transSiegelThm73Setting`,
   `transSiegelThm73Setting_checks`)**: constructs the transcendental biholomorphism
   `transBihol(z_1, z_2) = (z_1 + (1/4)(exp z_2 - 1), z_2)` on `ℂ²`, proves
   `¬ IsPolyAutomorphism transBihol`, instantiates an `ApproxBoundarySystem` and `thm73Setting`
   with `sys.ψ = transBihol`, and verifies `IsPolyAutomorphism st.E`, `Differentiable ℂ st.ψNext`,
   `Differentiable ℂ st.ψNextInv`, `IsBiholomorphOn st.ψNext Set.univ Set.univ`, and
   `¬ IsPolyAutomorphism st.ψNext`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87 Catlin.C87.W7b

namespace Catlin.Sanity.W7bb

/-! ## 1. `CTnorm` and `C1seminorm` exact evaluations and displacement bounds -/

private theorem dzDir_const {n : ℕ} (v : Cn n) (c : ℂ) :
    dzDir v (fun _ : Cn n => c) = 0 := by
  funext x
  simp [dzDir]

private theorem dzbarDir_const {n : ℕ} (v : Cn n) (c : ℂ) :
    dzbarDir v (fun _ : Cn n => c) = 0 := by
  funext x
  simp [dzbarDir]

private theorem iterate_dzDir_zero {n : ℕ} (v : Cn n) :
    ∀ m : ℕ, (dzDir v)^[m] (0 : Cn n → ℂ) = 0
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_dzDir_zero v m]
    exact dzDir_const v 0

private theorem iterate_dzbarDir_zero {n : ℕ} (v : Cn n) :
    ∀ m : ℕ, (dzbarDir v)^[m] (0 : Cn n → ℂ) = 0
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_dzbarDir_zero v m]
    exact dzbarDir_const v 0

private theorem iterate_dzDir_const {n : ℕ} (v : Cn n) (c : ℂ) :
    ∀ m : ℕ, (dzDir v)^[m] (fun _ : Cn n => c) =
      if m = 0 then (fun _ : Cn n => c) else (0 : Cn n → ℂ)
  | 0 => rfl
  | 1 => by
    simp only [Function.iterate_one, one_ne_zero, ↓reduceIte]
    exact dzDir_const v c
  | m + 2 => by
    rw [Function.iterate_succ_apply', iterate_dzDir_const v c (m + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact dzDir_const v 0

private theorem wirt_zero_fn_all {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (0 : Cn n → ℂ) = 0 := by
  have hbar : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzbarDir (Cn.e j))^[β j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih, iterate_dzbarDir_zero]
  have hhol : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzDir (Cn.e j))^[α j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih, iterate_dzDir_zero]
  change (_root_.List.finRange n).foldr _ ((_root_.List.finRange n).foldr _ (0 : Cn n → ℂ)) = 0
  rw [hbar, hhol]

private theorem wirt_coord_two_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 2) (ν : Fin 2 → ℕ)
    {z : Cn 2} (hz : z ∈ closedPolydiscR 2 ρ) :
    ‖wirt ν 0 (fun w : Cn 2 => w i) z‖ ≤ max ρ 1 := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hdz0 : dzDir (Cn.e (0 : Fin 2)) (fun w : Cn 2 => w i) =
      fun _ => if i = 0 then (1 : ℂ) else 0 := by
    funext w; exact Sanity.dz_coord i 0 w
  have hdz1 : dzDir (Cn.e (1 : Fin 2)) (fun w : Cn 2 => w i) =
      fun _ => if i = 1 then (1 : ℂ) else 0 := by
    funext w; exact Sanity.dz_coord i 1 w
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
    Pi.zero_apply, Function.iterate_zero, id_eq]
  cases h1 : ν 1 with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases h0 : ν 0 with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact (hz i).trans (le_max_left ρ 1)
    | succ m =>
      rw [Function.iterate_succ_apply, hdz0, iterate_dzDir_const]
      by_cases hm : m = 0 <;> by_cases hi : i = 0 <;> simp [hm, hi, hρ]
  | succ m =>
    rw [Function.iterate_succ_apply, hdz1, iterate_dzDir_const]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, iterate_dzDir_const]
      by_cases h0 : ν 0 = 0 <;> by_cases hi : i = 1 <;> simp [h0, hi, hρ]
    · simp only [hm, ↓reduceIte]
      rw [iterate_dzDir_zero]
      simp [hρ]

/-- Exact evaluation `[id]_{1, ρ} = 1` on `P̄_ρ ⊂ ℂ²` for `0 ≤ ρ`. -/
theorem c1seminorm_id_two {ρ : ℝ} (hρ : 0 ≤ ρ) :
    C1seminorm (closedPolydiscR 2 ρ) (id : Cn 2 → Cn 2) = 1 := by
  apply le_antisymm
  · refine C1seminorm_le_of_bound zero_le_one fun i j z _ => ?_
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h]
  · have h0 := norm_dz_le_C1seminorm_of_differentiableOn (isCompact_closedPolydiscR ρ)
      isOpen_univ (Set.subset_univ _) (differentiableOn_id (s := Set.univ))
      (0 : Fin 2) (0 : Fin 2) (zero_mem_closedPolydiscR hρ)
    dsimp only [id] at h0
    rw [Sanity.dz_coord] at h0
    simpa using h0

/-- Exact evaluation `‖id‖_{C^T(P̄_ρ)} = max ρ 1` on `ℂ²` for `1 ≤ T` and `0 ≤ ρ`. -/
theorem ctnorm_id_two {T : ℕ} (hT : 1 ≤ T) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    CTnorm T (closedPolydiscR 2 ρ) (id : Cn 2 → Cn 2) = max ρ 1 := by
  apply le_antisymm
  · refine CTnorm_le_of_bound (le_max_of_le_right zero_le_one) fun i ν _ z hz => ?_
    exact wirt_coord_two_norm_le hρ i ν hz
  · refine max_le ?_ ?_
    · let zρ : Cn 2 := Cn.mk ![(ρ : ℂ), 0]
      have hzρ : zρ ∈ closedPolydiscR 2 ρ := by
        intro j
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [zρ, abs_of_nonneg hρ]
        · simp [zρ, hρ]
      have hval := norm_wirt_le_CTnorm_closedPolydiscR (T := T) differentiable_id
        (i := (0 : Fin 2)) (ν := 0) (by simp) hzρ
      simpa [zρ, abs_of_nonneg hρ] using hval
    · calc (1 : ℝ) = C1seminorm (closedPolydiscR 2 ρ) (id : Cn 2 → Cn 2) :=
            (c1seminorm_id_two hρ).symm
        _ ≤ CTnorm T (closedPolydiscR 2 ρ) (id : Cn 2 → Cn 2) :=
            C1seminorm_le_CTnorm hT _ _

/-! ## 2. Nonlinear `AdmissibleMap` checks and origin jet normal forms -/

/-- Nonlinear strict-tail polynomial `h(z_1, z_2) = z_2²` on `ℂ²`. -/
def quadH2 (z : Cn 2) : ℂ :=
  (z 1) ^ 2

/-- Nonlinear coordinate shear `quadShear2(z_1, z_2) = (z_1 + z_2², z_2)` on `ℂ²`. -/
noncomputable def quadShear2 : Cn 2 → Cn 2 :=
  coordShear (0 : Fin 2) 1 quadH2

/-- Explicit inverse `quadShear2Inv(w_1, w_2) = (w_1 - w_2², w_2)` of `quadShear2`. -/
noncomputable def quadShear2Inv : Cn 2 → Cn 2 :=
  coordShearInv (0 : Fin 2) 1 quadH2

theorem admissible_quadShear2 :
    AdmissibleMap (0 : Fin 2) quadShear2 ∧
    AdmissibleMap (0 : Fin 2) quadShear2Inv ∧
    IsUpperTriangularMap quadShear2 ∧
    Function.LeftInverse quadShear2Inv quadShear2 ∧
    Function.RightInverse quadShear2Inv quadShear2 := by
  have hpoly : IsHolPolyFn quadH2 := (isHolPolyFn_coord (1 : Fin 2)).pow 2
  have hstrict : ∀ z w : Cn 2, (∀ i : Fin 2, (0 : Fin 2) < i → z i = w i) →
      quadH2 z = quadH2 w := by
    intro z w hzw
    simp only [quadH2]
    rw [hzw 1 (by decide)]
  obtain ⟨h1, h2, h3⟩ := AdmissibleMap.coordShear (0 : Fin 2) one_ne_zero hpoly
    (by simp [quadH2]) hstrict
  exact ⟨h1, h2, h3, coordShear_leftInv (0 : Fin 2) one_ne_zero hstrict,
    coordShear_rightInv (0 : Fin 2) one_ne_zero hstrict⟩

/-- Exercise `supNorm_sub_id_le_CTnorm_closedPolydiscR` and
`supNorm_sub_le_C1seminorm_closedPolydiscR` on the nonlinear shear `quadShear2`. -/
theorem quadShear2_displacement_and_lip {ρ : ℝ} {z w : Cn 2}
    (hz : z ∈ closedPolydiscR 2 ρ) (hw : w ∈ closedPolydiscR 2 ρ) :
    supNorm (quadShear2 z - z) ≤ CTnorm 2 (closedPolydiscR 2 ρ) (quadShear2 - id) ∧
    quadShear2 z ∈ closedPolydiscR 2 (ρ + CTnorm 2 (closedPolydiscR 2 ρ) (quadShear2 - id)) ∧
    supNorm (quadShear2 z - quadShear2 w) ≤
      2 * C1seminorm (closedPolydiscR 2 ρ) quadShear2 * supNorm (z - w) := by
  have hadm := admissible_quadShear2.1
  obtain ⟨hd1, hd2⟩ := supNorm_sub_id_le_CTnorm_closedPolydiscR 2 hadm.differentiable.continuous hz
  have hlip := supNorm_sub_le_C1seminorm_closedPolydiscR hadm.differentiable hz hw
  exact ⟨hd1, hd2, by simpa using hlip⟩

/-- Nonlinear strict-tail polynomial `h(z_1, z_2, z_3) = z_3²` on `ℂ³`. -/
def quadH3 (z : Cn 3) : ℂ :=
  (z 2) ^ 2

/-- Level-`1` (`k = 1`, i.e., 1-based level `2`) nonlinear shear on `ℂ³` fixing `z_1` and mapping
`z_2 ↦ 2 z_2 + z_3²`. -/
noncomputable def quadShear3 : Cn 3 → Cn 3 :=
  coordShear (1 : Fin 3) 2 quadH3

/-- Non-vacuous level-`1` `AdmissibleMap` check on `ℂ³` (`fix_lt` fixes index `0 < 1`, `tail_dep`
controls indices `1, 2 ≥ 1`), including composition with `tailLinear`, inversion, and `mono_level`. -/
theorem admissible_quadShear3_checks :
    AdmissibleMap (1 : Fin 3) quadShear3 ∧
    AdmissibleMap (0 : Fin 3) quadShear3 ∧
    (∀ z : Cn 3, quadShear3 z 0 = z 0) ∧
    quadShear3 (Cn.mk ![5, 1, 3]) 1 = 11 := by
  have hpoly : IsHolPolyFn quadH3 := (isHolPolyFn_coord (2 : Fin 3)).pow 2
  have hstrict : ∀ z w : Cn 3, (∀ i : Fin 3, (1 : Fin 3) < i → z i = w i) →
      quadH3 z = quadH3 w := by
    intro z w hzw
    simp only [quadH3]
    rw [hzw 2 (by decide)]
  have hadm : AdmissibleMap (1 : Fin 3) quadShear3 :=
    (AdmissibleMap.coordShear (1 : Fin 3) (by norm_num : (2 : ℂ) ≠ 0) hpoly
      (by simp [quadH3]) hstrict).1
  refine ⟨hadm, hadm.mono_level (by decide), fun z => hadm.fix_lt 0 z (by decide), ?_⟩
  simp [quadShear3, quadH3]
  norm_num

/-- Bridge check between `DependsOnTailFrom` and `C84.W2.DependsOnZFrom` on `Poly.X (Sum.inl 1)`. -/
theorem dependsOnTailFrom_bridge_check :
    DependsOnTailFrom (1 : Fin 2) (Poly.toFn (MvPolynomial.X (Sum.inl (1 : Fin 2)))) ∧
    C84.W2.DependsOnZFrom 1 (MvPolynomial.X (Sum.inl (1 : Fin 2)) : Poly (Fin 2)) := by
  have h1 : DependsOnTailFrom (1 : Fin 2) (Poly.toFn (MvPolynomial.X (Sum.inl (1 : Fin 2)))) := by
    intro z w hzw
    simp [Poly.toFn, Poly.zeval, hzw 1 le_rfl]
  exact ⟨h1, (dependsOnTailFrom_toFn_iff_dependsOnZFrom (1 : Fin 2) _).mp h1⟩

/-! ### 2.1 Origin jet normal forms on `siegelR` (`ℂ²`) and `siegelR3` (`ℂ³`) -/

private theorem wirt_two_re_z0_split :
    ∀ (α β : Fin 2 → ℕ) (z : Cn 2),
      wirt α β (cplx W7a1.siegelR) z =
        wirt α β (fun w : Cn 2 => w 0 + conj (w 0)) z + wirt α β (W7a1.cm1 1 1 1) z := by
  intro α β z
  let f₀ : Cn 2 → ℂ := fun w => w 0 + conj (w 0)
  let g₀ : Cn 2 → ℂ := W7a1.cm1 1 1 1
  have hf₀_cd : ContDiff ℝ (midxAbs α + midxAbs β : ℕ) f₀ := by
    have hz0 : ContDiff ℝ (midxAbs α + midxAbs β : ℕ) (fun w : Cn 2 => w 0) :=
      ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact hz0.add (Complex.conjCLE.contDiff.comp hz0)
  have hg₀_cd : ContDiff ℝ (midxAbs α + midxAbs β : ℕ) g₀ := by
    have hz1 : ContDiff ℝ (midxAbs α + midxAbs β : ℕ) (fun w : Cn 2 => w 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have hcz1 : ContDiff ℝ (midxAbs α + midxAbs β : ℕ) (fun w : Cn 2 => conj (w 1)) :=
      Complex.conjCLE.contDiff.comp hz1
    change ContDiff ℝ (midxAbs α + midxAbs β : ℕ)
      (fun w : Cn 2 => (1 : ℂ) * (w 1) ^ 1 * conj (w 1) ^ 1)
    exact (contDiff_const.mul (hz1.pow 1)).mul (hcz1.pow 1)
  have hf_on : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) f₀ Set.univ :=
    hf₀_cd.contDiffOn
  have hng_on : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (fun w => -g₀ w) Set.univ :=
    hg₀_cd.neg.contDiffOn
  have hg_on : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) g₀ Set.univ :=
    hg₀_cd.contDiffOn
  have h0_on : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (fun _ : Cn 2 => (0 : ℂ)) Set.univ :=
    contDiffOn_const (c := (0 : ℂ))
  have hceq : cplx W7a1.siegelR = fun w => f₀ w - (-g₀ w) := by
    funext w
    rw [W7a1.cplx_siegelR]
    dsimp [f₀, g₀]
    ring
  have hsub1 := Catlin.Standard.Calculus.wirt_sub (α := α) (β := β)
    hf_on hng_on isOpen_univ (Set.mem_univ z)
  have hsub2 := Catlin.Standard.Calculus.wirt_sub (α := α) (β := β)
    h0_on hg_on isOpen_univ (Set.mem_univ z)
  have h0fn : (fun _ : Cn 2 => (0 : ℂ)) = (0 : Cn 2 → ℂ) := rfl
  rw [h0fn, wirt_zero_fn_all] at hsub2
  rw [hceq, hsub1]
  have hneg : wirt α β (fun w => -g₀ w) z = -wirt α β g₀ z := by simpa using hsub2
  rw [hneg, sub_neg_eq_add]

private theorem dz_f0_two (k : Fin 2) :
    dzDir (Cn.e k) (fun w : Cn 2 => w 0 + conj (w 0)) = fun _ => if k = 0 then 1 else 0 := by
  funext z
  have hz0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0) z :=
    ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hcz0 : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 0)) z :=
    Complex.conjCLE.differentiableAt.comp z hz0
  change dz k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) z = _
  have hadd : dz k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) z =
      dz k (fun w : Cn 2 => w 0) z + dz k (fun w : Cn 2 => conj (w 0)) z := by
    simp only [dz, dzDir, (hz0.hasFDerivAt.add hcz0.hasFDerivAt).fderiv, add_apply]
    ring
  have hconj : dz k (fun w : Cn 2 => conj (w 0)) z = 0 := by
    apply Complex.conjCLE.injective
    change conj _ = conj 0
    rw [conj_dz]
    have hcc : (fun y : Cn 2 => conj (conj (y 0))) = fun y => y 0 :=
      funext fun y => Complex.conj_conj (y 0)
    rw [hcc, Sanity.dzbar_coord, map_zero]
  rw [hadd, Sanity.dz_coord, hconj, add_zero]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

private theorem dzbar_f0_two (k : Fin 2) :
    dzbarDir (Cn.e k) (fun w : Cn 2 => w 0 + conj (w 0)) = fun _ => if k = 0 then 1 else 0 := by
  funext z
  have hz0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0) z :=
    ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hcz0 : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 0)) z :=
    Complex.conjCLE.differentiableAt.comp z hz0
  change dzbar k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) z = _
  have hadd : dzbar k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) z =
      dzbar k (fun w : Cn 2 => w 0) z + dzbar k (fun w : Cn 2 => conj (w 0)) z := by
    simp only [dzbar, dzbarDir, (hz0.hasFDerivAt.add hcz0.hasFDerivAt).fderiv, add_apply]
    ring
  have hconj : dzbar k (fun w : Cn 2 => conj (w 0)) z = if (0 : Fin 2) = k then 1 else 0 := by
    rw [← conj_dz (f := fun w : Cn 2 => w 0), Sanity.dz_coord]
    by_cases hk : (0 : Fin 2) = k <;> simp [hk]
  rw [hadd, Sanity.dzbar_coord, zero_add, hconj]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

private theorem wirt_f0_two_eq (α β : Fin 2 → ℕ) :
    wirt α β (fun w : Cn 2 => w 0 + conj (w 0)) =
      if α 1 = 0 ∧ β 1 = 0 then
        if α 0 = 0 ∧ β 0 = 0 then (fun w : Cn 2 => w 0 + conj (w 0))
        else if (α 0 = 1 ∧ β 0 = 0) ∨ (α 0 = 0 ∧ β 0 = 1) then (fun _ : Cn 2 => (1 : ℂ))
        else (0 : Cn 2 → ℂ)
      else (0 : Cn 2 → ℂ) := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
  cases hb1 : β 1 with
  | succ m =>
    rw [Function.iterate_succ_apply, dzbar_f0_two 1]
    have h0fn : (fun _ : Cn 2 => if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = (0 : Cn 2 → ℂ) := by
      funext u; simp
    rw [h0fn, iterate_dzbarDir_zero, iterate_dzbarDir_zero, iterate_dzDir_zero, iterate_dzDir_zero]
    simp
  | zero =>
    simp only [Function.iterate_zero, id_eq, and_true]
    cases hb0 : β 0 with
    | zero =>
      simp only [Function.iterate_zero, id_eq, and_true]
      cases ha1 : α 1 with
      | succ m =>
        rw [Function.iterate_succ_apply, dz_f0_two 1]
        have h0fn : (fun _ : Cn 2 => if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = (0 : Cn 2 → ℂ) := by
          funext u; simp
        rw [h0fn, iterate_dzDir_zero, iterate_dzDir_zero]
        simp
      | zero =>
        simp only [Function.iterate_zero, id_eq, ↓reduceIte]
        cases ha0 : α 0 with
        | zero => simp
        | succ m =>
          rw [Function.iterate_succ_apply, dz_f0_two 0]
          simp only [↓reduceIte, iterate_dzDir_const]
          by_cases hm : m = 0 <;> simp [hm]
    | succ m =>
      rw [Function.iterate_succ_apply, dzbar_f0_two 0]
      simp only [↓reduceIte]
      have hbar_m : (dzbarDir (Cn.e (0 : Fin 2)))^[m] (fun _ : Cn 2 => (1 : ℂ)) =
          if m = 0 then (fun _ : Cn 2 => (1 : ℂ)) else (0 : Cn 2 → ℂ) := by
        cases m with
        | zero => rfl
        | succ k =>
          rw [Function.iterate_succ_apply, dzbarDir_const, iterate_dzbarDir_zero]
          simp
      rw [hbar_m]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte, Nat.succ_ne_zero, and_false, and_true]
        cases ha1 : α 1 with
        | succ k =>
          rw [Function.iterate_succ_apply, dzDir_const, iterate_dzDir_zero, iterate_dzDir_zero]
          simp
        | zero =>
          rw [Function.iterate_zero, id_eq, iterate_dzDir_const]
          by_cases ha0 : α 0 = 0 <;> simp [ha0]
      · simp only [hm, ↓reduceIte]
        rw [iterate_dzDir_zero, iterate_dzDir_zero]
        simp [hm]

/-- `siegelR` satisfies `(P1)` and `(P2)` at coordinate `1` (`z_2`) for every order `T`. -/
theorem siegelR_jet_normal_forms (T : ℕ) :
    SatisfiesP1 T W7a1.siegelR ∧ SatisfiesP2At T (1 : Fin 2) W7a1.siegelR := by
  refine ⟨⟨by simp [W7a1.siegelR], fun _ => ⟨by simp [W7a1.dz_siegelR], ?_⟩⟩,
    ⟨by simp [W7a1.dz_dzbar_siegelR], satisfiesLJ_last T rfl W7a1.siegelR⟩⟩
  intro α h1 _ hzero
  have ha0 : α 0 = 0 := hzero 0 le_rfl
  rw [wirt_two_re_z0_split, wirt_f0_two_eq]
  have ha1_ne : α 1 ≠ 0 := by
    have habs : midxAbs α = α 0 + α 1 := by simp [midxAbs, Fin.sum_univ_two]
    omega
  have hcm0 : wirt α 0 (W7a1.cm1 1 1 1) 0 = 0 :=
    (W7a1.wirt_cm1_props α 0 1 1 1).2 (Or.inr (Or.inr (Or.inr (by simp))))
  simp [ha1_ne, hcm0]

/-- Three-variable Siegel cylinder `r(z_1, z_2, z_3) = 2 Re z_1 + ‖z_2‖²` on `ℂ³`, exercising
`SatisfiesPJ` and `SatisfiesLJ` non-vacuously at `m = 1 < 2` (`z_3` free). -/
noncomputable def siegelR3 (z : Cn 3) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 2

theorem siegelR3_pj_and_lj_at_one (T : ℕ) :
    SatisfiesPJ T (1 : Fin 3) siegelR3 ∧ SatisfiesLJ T (1 : Fin 3) siegelR3 := by
  have hindep_cplx : ∀ (z : Cn 3) (c : ℂ), cplx siegelR3 (z + c • Cn.e 2) = cplx siegelR3 z := by
    intro z c
    simp [cplx, siegelR3]
  have hdz2_cplx : dzDir (Cn.e (2 : Fin 3)) (cplx siegelR3) = 0 :=
    Catlin.dz_eq_zero_of_indep hindep_cplx
  have hf_diff : Differentiable ℝ (cplx siegelR3) := by
    have heq : cplx siegelR3 = fun z : Cn 3 => (z 0 + conj (z 0)) + z 1 * conj (z 1) := by
      funext z
      simp only [cplx, siegelR3, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1 : (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0) := by
        rw [Complex.add_conj]; push_cast; ring
      have h2 : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, h2]
    rw [heq]
    have hz : ∀ j : Fin 3, Differentiable ℝ (fun z : Cn 3 => z j) := fun j =>
      ((EuclideanSpace.proj j : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiable
    exact ((hz 0).add (Complex.conjCLE.differentiable.comp (hz 0))).add
      ((hz 1).mul (Complex.conjCLE.differentiable.comp (hz 1)))
  have hindep_dzb1 : ∀ (z : Cn 3) (c : ℂ),
      dzbar (1 : Fin 3) (cplx siegelR3) (z + c • Cn.e 2) = dzbar (1 : Fin 3) (cplx siegelR3) z := by
    intro z c
    have hshift : (cplx siegelR3 ∘ fun w : Cn 3 => w + c • Cn.e 2) = cplx siegelR3 :=
      funext fun w => hindep_cplx w c
    have htr : Differentiable ℂ (fun w : Cn 3 => w + c • Cn.e (2 : Fin 3)) :=
      differentiable_id.add (differentiable_const _)
    have hd_comp := dzbarDir_comp_holomorphic (E := Cn 3) (E' := Cn 3)
      (F := fun w => w + c • Cn.e 2) (f := cplx siegelR3) (w := z)
      (hf_diff (z + c • Cn.e 2)) (htr z) (Cn.e 1)
    have hdf : fderiv ℂ (fun w : Cn 3 => w + c • Cn.e 2) z = ContinuousLinearMap.id ℂ (Cn 3) := by
      have h1 : HasFDerivAt (fun w : Cn 3 => w + c • Cn.e 2)
          (ContinuousLinearMap.id ℂ (Cn 3)) z := by
        simpa using (hasFDerivAt_id z).add_const (c • Cn.e (2 : Fin 3))
      exact h1.fderiv
    rw [hshift, hdf, ContinuousLinearMap.id_apply] at hd_comp
    exact hd_comp.symm
  have hdz2_dzb1 : dzDir (Cn.e (2 : Fin 3)) (dzbar (1 : Fin 3) (cplx siegelR3)) = 0 :=
    Catlin.dz_eq_zero_of_indep hindep_dzb1
  have hfin3 : _root_.List.finRange 3 = [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] := by decide
  refine ⟨fun α h1 _ hzero => ?_, fun α h1 _ hzero => ?_⟩
  · have ha0 : α 0 = 0 := hzero 0 (by decide)
    have ha1 : α 1 = 0 := hzero 1 le_rfl
    have ha2 : 1 ≤ α 2 := by
      have habs : midxAbs α = α 0 + α 1 + α 2 := by
        simp [midxAbs, Fin.sum_univ_three, add_assoc]
      omega
    simp only [wirt, wirtDir, hfin3, _root_.List.foldr_cons, _root_.List.foldr_nil,
      Pi.zero_apply, Function.iterate_zero, id_eq, ha0, ha1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
    rw [hm, Function.iterate_succ_apply, hdz2_cplx, iterate_dzDir_zero]
    rfl
  · have ha0 : α 0 = 0 := hzero 0 (by decide)
    have ha1 : α 1 = 0 := hzero 1 le_rfl
    have ha2 : 1 ≤ α 2 := by
      have habs : midxAbs α = α 0 + α 1 + α 2 := by
        simp [midxAbs, Fin.sum_univ_three, add_assoc]
      omega
    simp only [wirt, wirtDir, hfin3, _root_.List.foldr_cons, _root_.List.foldr_nil,
      Pi.zero_apply, Function.iterate_zero, id_eq, ha0, ha1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
    rw [hm, Function.iterate_succ_apply, hdz2_dzb1, iterate_dzDir_zero]
    rfl

/-! ## 3. Full non-vacuous `thm73Setting` instance on `siegelStanding` -/

private theorem coordShear_one_zero {n : ℕ} (k : Fin n) :
    coordShear k 1 0 = (id : Cn n → Cn n) := by
  funext z
  apply Cn.ext
  intro j
  by_cases h : j = k <;> simp [coordShear, h]

private theorem coordShearInv_one_zero {n : ℕ} (k : Fin n) :
    coordShearInv k 1 0 = (id : Cn n → Cn n) := by
  funext z
  apply Cn.ext
  intro j
  by_cases h : j = k <;> simp [coordShearInv, h]

private theorem pullback_id_eq {n : ℕ} (L : VField n) :
    VField.pullback (id : Cn n → Cn n) L = L := by
  funext w
  rw [VField.pullback_eq_of_inv isOpen_univ isOpen_univ differentiableOn_id differentiableOn_id
    (Set.mapsTo_univ _ _) (fun _ _ => rfl) (fun _ _ => rfl) L (Set.mem_univ w)]
  simp

private theorem rescaledFnOf_siegel_zero {γ : ℝ} (hγ : 0 < γ) :
    rescaledFnOf [1] 2 γ (Real.rpow γ (1 / 2)) (fun _ => W7a1.siegelR) 0 = W7a1.siegelR := by
  funext w
  have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  have htw : tildeWeightOf [1] 2 (0 : Fin 2) = 1 := by simp [tildeWeightOf]
  have hp0 : phiScaleOf [1] γ (Real.rpow γ (1 / 2)) (0 : Fin 2) = γ := by
    simp [phiScaleOf]
  have hp1 : phiScaleOf [1] γ (Real.rpow γ (1 / 2)) (1 : Fin 2) = Real.rpow γ (1 / 2) := by
    simp [phiScaleOf]
  have hnn : 0 ≤ Real.rpow γ (1 / 2) := Real.rpow_nonneg hγ.le (1 / 2)
  have hsq : Real.rpow γ (1 / 2) ^ 2 = γ := by
    rw [hrp, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num
  have hrpow_inv : Real.rpow γ (-(1 / (1 : ℝ))) = γ⁻¹ := by
    rw [hrp]
    simpa using Real.rpow_neg_one γ
  simp only [rescaledFnOf, htw, hrpow_inv, W7a1.siegelR, phiMapOf, Cn.mk_apply,
    hp0, hp1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow, hsq]
  calc γ⁻¹ * (2 * (γ * (w 0).re) + γ * ‖w 1‖ ^ 2)
      = (γ⁻¹ * γ) * (2 * (w 0).re + ‖w 1‖ ^ 2) := by ring
    _ = 2 * (w 0).re + ‖w 1‖ ^ 2 := by rw [inv_mul_cancel₀ hγ.ne', one_mul]

private theorem norm_wirt_siegelR_le_four (α β : Fin 2 → ℕ) {w : Cn 2}
    (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx W7a1.siegelR) w‖ ≤ 4 := by
  rw [wirt_two_re_z0_split]
  have hf0_le : ‖wirt α β (fun u : Cn 2 => u 0 + conj (u 0)) w‖ ≤ 2 := by
    rw [wirt_f0_two_eq]
    by_cases h1 : α 1 = 0 ∧ β 1 = 0
    · simp only [h1, and_self, ↓reduceIte]
      by_cases h00 : α 0 = 0 ∧ β 0 = 0
      · simp only [h00, and_self, ↓reduceIte]
        have hw0 : ‖w 0‖ ≤ 1 := (hw 0).le
        calc ‖w 0 + conj (w 0)‖ ≤ ‖w 0‖ + ‖conj (w 0)‖ := norm_add_le _ _
          _ = ‖w 0‖ + ‖w 0‖ := by rw [RCLike.norm_conj]
          _ ≤ 1 + 1 := add_le_add hw0 hw0
          _ = 2 := by norm_num
      · simp only [h00, ↓reduceIte]
        by_cases h10 : (α 0 = 1 ∧ β 0 = 0) ∨ (α 0 = 0 ∧ β 0 = 1) <;> simp [h10]
    · simp [h1]
  have hcm_le : ‖wirt α β (W7a1.cm1 1 1 1) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 1 1).1 w hw
  calc ‖wirt α β (fun u : Cn 2 => u 0 + conj (u 0)) w + wirt α β (W7a1.cm1 1 1 1) w‖
      ≤ ‖wirt α β (fun u : Cn 2 => u 0 + conj (u 0)) w‖ + ‖wirt α β (W7a1.cm1 1 1 1) w‖ :=
        norm_add_le _ _
    _ ≤ 2 + 1 := add_le_add hf0_le hcm_le
    _ ≤ 4 := by norm_num

private theorem norm_wirt_siegelR_origin_S8 (α β : Fin 2 → ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖wirt α β (cplx W7a1.siegelR) 0‖ ≤
      4 * Real.rpow ε (1 / tildeWeightOf [1] 2 (0 : Fin 2) - listWt ([1] ++ [2]) (α + β)) := by
  have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  have htw0 : tildeWeightOf [1] 2 (0 : Fin 2) = 1 := by simp [tildeWeightOf]
  have hwt : listWt ([1] ++ [2]) (α + β) =
      ((α 0 + β 0 : ℕ) : ℝ) + ((α 1 + β 1 : ℕ) : ℝ) / 2 := by
    simp [listWt, Fin.sum_univ_two, listRecip]
    ring
  rw [htw0, div_one, hrp, wirt_two_re_z0_split]
  by_cases hcase1 : α 1 = 0 ∧ β 1 = 0 ∧ ((α 0 = 1 ∧ β 0 = 0) ∨ (α 0 = 0 ∧ β 0 = 1))
  · obtain ⟨ha1, hb1, h01⟩ := hcase1
    have hwt1 : listWt ([1] ++ [2]) (α + β) = 1 := by
      rw [hwt, ha1, hb1]
      rcases h01 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;> simp [ha0, hb0]
    have hcm0 : wirt α β (W7a1.cm1 1 1 1) 0 = 0 :=
      (W7a1.wirt_cm1_props α β 1 1 1).2 (Or.inr (Or.inr (Or.inl (by omega))))
    rw [hwt1, sub_self, Real.rpow_zero, mul_one, hcm0, add_zero, wirt_f0_two_eq]
    rcases h01 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;> simp [ha1, hb1, ha0, hb0]
  · have hf0_zero : wirt α β (fun u : Cn 2 => u 0 + conj (u 0)) 0 = 0 := by
      rw [wirt_f0_two_eq]
      by_cases h1 : α 1 = 0 ∧ β 1 = 0
      · simp only [h1, and_self, ↓reduceIte]
        by_cases h00 : α 0 = 0 ∧ β 0 = 0
        · simp [h00]
        · have hnot : ¬ ((α 0 = 1 ∧ β 0 = 0) ∨ (α 0 = 0 ∧ β 0 = 1)) := fun h =>
            hcase1 ⟨h1.1, h1.2, h⟩
          simp [h00, hnot]
      · simp [h1]
    rw [hf0_zero, zero_add]
    by_cases hcm_active : α 0 = 0 ∧ β 0 = 0 ∧ α 1 = 1 ∧ β 1 = 1
    · obtain ⟨ha0, hb0, ha1, hb1⟩ := hcm_active
      have hwt1 : listWt ([1] ++ [2]) (α + β) = 1 := by
        rw [hwt, ha0, hb0, ha1, hb1]; norm_num
      have h0_mem : (0 : Cn 2) ∈ unitPolydisc 2 := fun _ => by simp
      have hcm_le : ‖wirt α β (W7a1.cm1 1 1 1) 0‖ ≤ 1 := by
        simpa using (W7a1.wirt_cm1_props α β 1 1 1).1 0 h0_mem
      rw [hwt1, sub_self, Real.rpow_zero, mul_one]
      linarith
    · have hcm0 : wirt α β (W7a1.cm1 1 1 1) 0 = 0 := by
        apply (W7a1.wirt_cm1_props α β 1 1 1).2
        by_cases ha0 : α 0 = 0
        · by_cases hb0 : β 0 = 0
          · by_cases ha1 : α 1 = 1
            · by_cases hb1 : β 1 = 1
              · exact False.elim (hcm_active ⟨ha0, hb0, ha1, hb1⟩)
              · exact Or.inr (Or.inr (Or.inr hb1))
            · exact Or.inr (Or.inr (Or.inl ha1))
          · exact Or.inr (Or.inl hb0)
        · exact Or.inl ha0
      rw [hcm0, norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hε _)

private theorem contDiffOn_siegelL2 : ContDiffOn ℝ ∞ W7a1.siegelL2 (unitPolydisc 2) := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  have hz1 : ContDiff ℝ ∞ (fun w : Cn 2 => w 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hcz1 : ContDiff ℝ ∞ (fun w : Cn 2 => conj (w 1)) :=
    Complex.conjCLE.contDiff.comp hz1
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have heq : W7a1.siegelL2.coeff 0 = fun w : Cn 2 => -conj (w 1) := by
      funext w; simp [VField.coeff, W7a1.siegelL2]
    rw [heq]; exact hcz1.neg.contDiffOn
  · have heq : W7a1.siegelL2.coeff 1 = fun _ : Cn 2 => (1 : ℂ) := by
      funext w; simp [VField.coeff, W7a1.siegelL2]
    rw [heq]; exact contDiffOn_const (c := (1 : ℂ))

/-- Step 4 word `w_θ = [(1, false), (1, true)]` (`[L_θ, L̄_θ]`, `ℓ = 2`) for `siegelThm73Setting`. -/
def siegelThetaWord : C84.Word 2 :=
  [(1, false), (1, true)]

/-- Complete non-vacuous `thm73Setting` instance on `siegelStanding` at `(p, v) = (0, 1)`,
`R₀ = 1`, `R = 2`, `sys = siegelSysRank0.toOnROne`. -/
noncomputable def siegelThm73Setting :
    thm73Setting W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num))
      0 1 1 2 W7a1.siegelSysRank0.toOnROne := by
  let S := W7a1.siegelStanding
  let B := BoundDatum.constUnit 2 (by norm_num)
  let sys := W7a1.siegelSysRank0.toOnROne
  have hq : S.q = 1 := rfl
  have hU₀ : S.U₀ = Set.univ := rfl
  have hΛ : sys.Λ = [1] := rfl
  have hrSys : sys.rSys = fun _ => W7a1.siegelR := rfl
  have h3T : 3 ≤ S.T := by
    have hTeq := S.params.T_eq
    have h1 := S.one_le_T₀
    omega
  set γ₀ : ℝ := (S.delta (sys.Λ ++ [(S.T : ℝ)])) ^ (S.T ^ (2 - 1))
  have hγ₀_pos : 0 < γ₀ := pow_pos (S.delta_pos _) _
  have hγ₀_lt : γ₀ < 1 :=
    pow_lt_one₀ (S.delta_pos _).le (S.delta_lt_one _) (by simp; omega)
  have hs0_eq :
      rescaledFnOf sys.Λ 2 γ₀ (Real.rpow γ₀ (1 / 2)) sys.rSys ⟨0, S.n_pos⟩ = W7a1.siegelR := by
    simpa [hΛ, hrSys] using rescaledFnOf_siegel_zero hγ₀_pos
  let Sub1 := {i : Fin 2 // (⟨1, by decide⟩ : Fin 2) ≤ i}
  have hG0_id :
      tailLinear ⟨1, by decide⟩ (1 : Matrix Sub1 Sub1 ℂ) ∘
        coordShear ⟨1, by decide⟩ 1 0 = (id : Cn 2 → Cn 2) := by
    rw [tailLinear_one, coordShear_one_zero]
    rfl
  have hGInv0_id :
      coordShearInv ⟨1, by decide⟩ 1 0 ∘
        tailLinear ⟨1, by decide⟩ (1 : Matrix Sub1 Sub1 ℂ) =
        (id : Cn 2 → Cn 2) := by
    rw [coordShearInv_one_zero, tailLinear_one]
    rfl
  refine
    { hR₀ := by norm_num
      hR := by norm_num
      hv_le := by rw [hq]
      hψ_closed := fun _ _ => by rw [hU₀]; exact Set.mem_univ _
      c_Pi := 1
      hc_Pi := ⟨zero_lt_one, le_rfl⟩
      hPi_ge := by
        change 1 * Real.rpow _ (((1 - 1 : ℕ) : ℝ) * _) ≤ 1
        simp
      c_piv := 1
      hc_piv_pos := zero_lt_one
      hpiv := fun _ hk1 hkv => by omega
      lam_next := 2
      lam_succ := (S.T : ℝ)
      hΛ_ext_mem := by
        rw [hΛ, hq]
        simpa using W7a1.pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (T := S.T) (m := 2)
          (by decide) le_rfl S.two_le_T
      hΛ_prime_mem := by
        change seqPlus S.T sys.Λ ∈ GammaT 2 S.q S.T
        exact seqPlus_mem_GammaT sys.cl_i_mem
      hlam_ge_prev := show ([1] : _root_.List ℝ).getLast (by simp) ≤ 2 by norm_num
      hlam_ge_two := le_rfl
      hlam_le_T0v := by
        have h1 := S.one_le_T₀
        exact_mod_cast (by omega : 2 ≤ S.T₀ + 1)
      hlam_lt_succ := by exact_mod_cast (by omega : 2 < S.T)
      hlam_succ_le_T := le_rfl
      Dγ := Real.rpow γ₀ (1 / 2)
      hDγ_lower := by
        have hm_le : B.mScale 2 S.T ≤ 1 := min_le_left 1 _
        exact mul_le_of_le_one_left (Real.rpow_nonneg hγ₀_pos.le _) hm_le
      hDγ_upper :=
        Real.rpow_le_rpow_of_exponent_ge hγ₀_pos hγ₀_lt.le
          (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast S.two_le_T))
      K' := fun _ => 4
      hK'_mono := monotone_const
      hK'0 := by norm_num
      hS1_s := fun i hi α β w hw => by
        rcases hi with hi0 | ⟨hk1, hkv⟩
        · have hi_eq : i = ⟨0, S.n_pos⟩ := Fin.ext hi0
          subst hi_eq
          rw [hs0_eq]
          exact norm_wirt_siegelR_le_four α β hw
        · omega
      hS1_b := fun _ _ hj1 hjv => by omega
      hS2_P1 := by
        rw [hs0_eq]
        exact (siegelR_jet_normal_forms S.T).1
      hS2_P2 := fun _ hj1 hjp => by omega
      hS3 := fun _ hi1 hiv => by omega
      hS4_levi := fun _ hk1 hkp => by omega
      hS4_det := by
        rw [Matrix.det_isEmpty]
        norm_num
      hS5_tang := fun _ _ hi1 hiv => by omega
      hS5_orth := fun _ _ hj1 hjp => by omega
      hS6_amp := fun _ hk1 hkv => by omega
      hS6_xii := fun _ hk1 hkv => by omega
      hS8_s := fun i hi α β => by
        rcases hi with hi0 | ⟨hk1, hkv⟩
        · have hi_eq : i = ⟨0, S.n_pos⟩ := Fin.ext hi0
          subst hi_eq
          rw [hs0_eq]
          have hε_nn : 0 ≤ S.delta ([1] ++ [2]) / ((S.delta ([1] ++ [(S.T : ℝ)])) ^ (S.T ^ (2 - 1))) :=
            div_nonneg (S.delta_pos _).le hγ₀_pos.le
          exact norm_wirt_siegelR_origin_S8 α β hε_nn
        · omega
      hS8_b := fun _ _ hj1 hjv => by omega
      hS10 := by
        rw [hs0_eq]
        exact W7a1.leviPscOn_siegel.mono (Set.subset_univ _)
      c72 := 1
      hc72_pos := zero_lt_one
      ρ₀ := 1 / 2
      hρ₀ := ⟨by norm_num, le_rfl⟩
      U_θ := unitPolydisc 2
      hU_θ_open := isOpen_unitPolydisc
      hU_θ_sub := Set.Subset.rfl
      hρ₀_sub_U_θ := closedPolydiscR_subset_polydiscR_of_lt (by norm_num)
      K'' := fun _ => 2
      hK''_pos := fun _ => by norm_num
      θ := Cn.e (1 : Fin 2)
      hθ_head := fun j hj => by
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0; simp
      hθ_norm := by simp
      Lθ := W7a1.siegelL2
      hLθ_smooth := contDiffOn_siegelL2
      hLθ_tail := fun s hs w _ => by
        have hs1 : s = 1 := Fin.ext (by omega)
        subst hs1
        simp [VField.coeff, W7a1.siegelL2]
      hLθ_tang := fun i hi w _ => by
        rcases hi with hi0 | ⟨hk1, hkv⟩
        · have hi_eq : i = ⟨0, S.n_pos⟩ := Fin.ext hi0
          subst hi_eq
          rw [hs0_eq]
          simp [VField.apply_def, Fin.sum_univ_two, W7a1.dz_siegelR, W7a1.siegelL2]
        · omega
      hLθ_orth := fun _ hj1 hjp => by omega
      hLθ_bound := fun k α β w hw => by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · have heq : W7a1.siegelL2.coeff 0 = W7a1.cm1 (-1) 0 1 := by
            funext u; simp [VField.coeff, W7a1.siegelL2, W7a1.cm1]
          rw [heq]
          calc ‖wirt α β (W7a1.cm1 (-1) 0 1) w‖
              ≤ ‖(-1 : ℂ)‖ * ((0 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) :=
                (W7a1.wirt_cm1_props α β (-1) 0 1).1 w hw
            _ ≤ 2 := by norm_num
        · have heq : W7a1.siegelL2.coeff 1 = W7a1.cm1 1 0 0 := by
            funext u; simp [VField.coeff, W7a1.siegelL2, W7a1.cm1]
          rw [heq]
          calc ‖wirt α β (W7a1.cm1 1 0 0) w‖
              ≤ ‖(1 : ℂ)‖ * ((0 : ℕ).factorial : ℝ) * ((0 : ℕ).factorial : ℝ) :=
                (W7a1.wirt_cm1_props α β 1 0 0).1 w hw
            _ ≤ 2 := by norm_num
      hLθ_a0 := by simp [VField.coeff, W7a1.siegelL2]
      hLθ_head_zero := fun h3 => absurd h3 (by norm_num)
      w_θ := siegelThetaWord
      hw_θ_len := le_rfl
      hw_θ_range := by
        refine ⟨by decide, fun x hx => ?_⟩
        simp only [siegelThetaWord, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
      hw_θ_ord := by simp [C84.Word.IsOrdered, siegelThetaWord]
      hw_θ_wt := by
        have hcnt : siegelThetaWord.countIdx 1 = 2 := by decide
        refine ⟨by simp [hcnt], ?_⟩
        rw [hΛ]
        simp [Fin.sum_univ_two, hcnt]
      hw_θ_amp := by
        rw [hs0_eq]
        have hreal : C84.Word.realize
            (sharpFieldOf 1 (rescaledFieldOf sys.Λ 2 γ₀ (Real.rpow γ₀ (1 / 2)) sys.L)
              W7a1.siegelL2) siegelThetaWord =
            [CVField.ofHol W7a1.siegelL2, CVField.ofBar W7a1.siegelL2] := rfl
        rw [hreal]
        simp [C84.evalListDdbar, CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two,
          W7a1.dz_dzbar_siegelR, W7a1.siegelL2]
      A := 1
      AInv := 1
      hA_mul_inv := one_mul 1
      hAInv_mul := one_mul 1
      hA_col := fun s => by
        have hs_val : s.1.val = 1 := by
          have h1 : 1 ≤ s.1.val := s.2
          have h2 : s.1.val < 2 := s.1.isLt
          omega
        have hsub : s = ⟨⟨1, by decide⟩, le_rfl⟩ := Subtype.ext (Fin.ext hs_val)
        rw [hsub, Matrix.one_apply_eq]
        simp
      hA_entry := fun i j => by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      hAInv_entry := fun i j => by
        rw [Matrix.one_apply]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, norm_one]
          have hfac : (((2 - 1).factorial : ℕ) : ℝ) = 1 := by norm_num
          rw [hfac, one_mul]
          exact Real.one_le_sqrt.mpr (by norm_num)
        · simp only [hij, ↓reduceIte, norm_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      hA_det := by
        rw [Matrix.det_one, norm_one]
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
      h_l2_lam := fun _ => ⟨rfl, rfl⟩
      c_l2 := 1
      hc_l2_pos := zero_lt_one
      h_lgt2_lam := fun h => absurd h (by decide)
      useIm_θ := false
      h_lgt2_piv := fun h => absurd h (by decide)
      chiDiag := 1
      hchiDiag_ne := one_ne_zero
      c_chi := 1
      hc_chi_pos := zero_lt_one
      hchiDiag_ge := by simp
      chiShear := 0
      hchiShear_poly := isHolPolyFn_zero
      hchiShear_zero := rfl
      hchiShear_strict := fun _ _ _ => rfl
      hchiShear_deg := fun ν _ => wirt_zero_fn_all ν 0
      h_l2_norm := fun _ => by
        dsimp only
        rw [hG0_id, hs0_eq, Function.comp_id]
        have hLT1 : VField.pullback (id : Cn 2 → Cn 2)
            (sharpFieldOf 1 (rescaledFieldOf sys.Λ 2 γ₀ (Real.rpow γ₀ (1 / 2)) sys.L)
              W7a1.siegelL2 ⟨1, by decide⟩) = W7a1.siegelL2 := by
          rw [pullback_id_eq]; rfl
        refine ⟨(siegelR_jet_normal_forms S.T).1, fun j hj1 hjp => ?_, ?_, ?_⟩
        · have hj_eq : j = 1 := Fin.ext (by omega)
          subst hj_eq
          exact (siegelR_jet_normal_forms S.T).2
        · rw [hLT1]
          simp [CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two,
            W7a1.dz_dzbar_siegelR, W7a1.siegelL2]
        · have hdet : (leviSubmatrix
              (fun j => VField.pullback (id : Cn 2 → Cn 2)
                (sharpFieldOf 1 (rescaledFieldOf sys.Λ 2 γ₀ (Real.rpow γ₀ (1 / 2)) sys.L)
                  W7a1.siegelL2 j)) 1 (by decide) 0).det = 1 := by
            rw [Matrix.det_fin_one]
            simp [leviSubmatrix, pullback_id_eq, sharpFieldOf, VField.coeff, W7a1.siegelL2]
          rw [hdet]
          norm_num
      h_lgt2_norm := fun h => absurd h (by decide)
      C_Gchi := 4
      hC_Gchi_ge := by norm_num
      hG_CTnorm := by
        dsimp only
        rw [hG0_id, ctnorm_id_two S.one_le_T (by norm_num)]
        norm_num
      C_GInv := 2
      hC_GInv_pos := by norm_num
      hGInv_CTnorm := by
        dsimp only
        rw [hGInv0_id, ctnorm_id_two S.one_le_T (by norm_num)]
        norm_num
      ρ₃ := 1 / 8
      hρ₃_pos := by norm_num
      hρ₃_le := by norm_num
      hρ₃_levi_old := fun _ hk1 hkp => by omega
      hρ₃_levi_l2 := fun _ z _ => by
        dsimp only
        rw [hG0_id, hs0_eq, Function.comp_id, pullback_id_eq]
        change (2 : ℝ)⁻¹ * 1 ≤ (CVField.ddbar (cplx W7a1.siegelR)
          (CVField.ofHol W7a1.siegelL2) (CVField.ofBar W7a1.siegelL2) z).re
        simp [CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two,
          W7a1.dz_dzbar_siegelR, W7a1.siegelL2]
        norm_num
      hρ₃_det_lgt2 := fun h => absurd h (by decide)
      hρ₃_det_l2 := fun _ z _ => by
        dsimp only
        rw [hG0_id]
        have hdet : (leviSubmatrix
            (fun j => VField.pullback (id : Cn 2 → Cn 2)
              (sharpFieldOf 1 (rescaledFieldOf sys.Λ 2 γ₀ (Real.rpow γ₀ (1 / 2)) sys.L)
                W7a1.siegelL2 j)) 1 (by decide) z).det = 1 := by
          rw [Matrix.det_fin_one]
          simp [leviSubmatrix, pullback_id_eq, sharpFieldOf, VField.coeff, W7a1.siegelL2]
        rw [hdet]
        norm_num }

/-- End-to-end verification of `thm73Setting` structural, domain, and `(E1)`–`(E3)` API on
`siegelThm73Setting`. -/
theorem siegelThm73Setting_checks :
    let st := siegelThm73Setting
    st.ell = 2 ∧
    st.pPlus = 1 ∧
    st.Λ_ext = [1, 2] ∧
    seqPlus W7a1.siegelStanding.T st.Λ_ext < st.Λ_prime ∧
    0 < st.δ'' ∧ st.δ'' < st.δ' ∧ st.δ'' ≤ st.γ ∧ st.γ ≤ st.δ' ∧
    AdmissibleMap st.vIdx st.G ∧
    AdmissibleMap st.vIdx st.GInv ∧
    IsPolyAutomorphism st.E ∧
    Differentiable ℂ st.ψNext ∧
    Differentiable ℂ st.ψNextInv ∧
    IsPolyAutomorphism st.ψNext ∧
    Set.MapsTo st.E (closedPolydiscR 2 2) (polydiscR 2 (1 / 2)) ∧
    Set.MapsTo st.ψNext (closedPolydiscR 2 2) W7a1.siegelStanding.U₀ ∧
    (∀ z : Cn 2, st.rHat 0 z = (st.γ * st.κ)⁻¹ * W7a1.siegelR (st.E z)) := by
  intro st
  refine ⟨rfl, rfl, rfl, st.seqPlus_Λ_ext_lt_Λ_prime, st.δ''_pos, st.δ''_lt_δ', st.δ''_le_γ,
    st.γ_le_δ', st.admissible_G, st.admissible_GInv, st.isPolyAutomorphism_E,
    st.differentiable_ψNext, st.differentiable_ψNextInv,
    st.isPolyAutomorphism_ψNext IsPolyAutomorphism.id, ?_, st.ψNext_mapsTo_closedPolydiscR, ?_⟩
  · intro z hz
    exact st.E_mapsTo_closedPolydiscR_two.2.2
      (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz))
  · intro z
    have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
    have hr := st.rHat_eq_comp_E (i := (0 : Fin 2)) (by decide) z
    have htw0 : st.tildeWeight (0 : Fin 2) = 1 := st.tildeWeight_zero
    rw [hrp, htw0, div_one, Real.rpow_neg_one] at hr
    exact hr

/-! ## 4. Non-polynomial biholomorphic chart instance for `thm73Setting` -/

/-- Transcendental strict-tail shear term `(1 / 4) * (exp(z_2) - 1)` on `ℂ²`. -/
noncomputable def transShear (z : Cn 2) : ℂ :=
  (1 / 4 : ℂ) * (Complex.exp (z 1) - 1)

/-- Non-polynomial global biholomorphism `transBihol(z_1, z_2) = (z_1 + (1/4)(exp z_2 - 1), z_2)`
fixing `0 ∈ ℂ²`. -/
noncomputable def transBihol (z : Cn 2) : Cn 2 :=
  z + transShear z • Cn.e (0 : Fin 2)

/-- Explicit inverse `transBiholInv(w_1, w_2) = (w_1 - (1/4)(exp w_2 - 1), w_2)` of `transBihol`. -/
noncomputable def transBiholInv (w : Cn 2) : Cn 2 :=
  w - transShear w • Cn.e (0 : Fin 2)

private theorem transShear_transBihol (z : Cn 2) : transShear (transBihol z) = transShear z := by
  simp [transShear, transBihol]

private theorem transShear_transBiholInv (w : Cn 2) :
    transShear (transBiholInv w) = transShear w := by
  simp [transShear, transBiholInv]

theorem leftInverse_transBiholInv : Function.LeftInverse transBiholInv transBihol := fun z => by
  rw [transBiholInv, transShear_transBihol, transBihol, add_sub_cancel_right]

theorem rightInverse_transBiholInv : Function.RightInverse transBiholInv transBihol := fun w => by
  rw [transBihol, transShear_transBiholInv, transBiholInv, sub_add_cancel]

@[simp] theorem transBihol_zero : transBihol 0 = 0 := by
  simp [transBihol, transShear]

@[simp] theorem transBiholInv_zero : transBiholInv 0 = 0 := by
  simp [transBiholInv, transShear]

private theorem hasFDerivAt_transShear (z : Cn 2) :
    HasFDerivAt transShear
      ((1 / 4 : ℂ) • Complex.exp (z 1) •
        (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ)) z := by
  have hp : HasFDerivAt (fun w : Cn 2 => w 1)
      (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ) z :=
    (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).hasFDerivAt
  exact (((Complex.hasDerivAt_exp (z 1)).comp_hasFDerivAt z hp).sub_const 1).const_mul (1 / 4 : ℂ)

private theorem hasFDerivAt_transBihol (z : Cn 2) :
    HasFDerivAt transBihol
      (ContinuousLinearMap.id ℂ (Cn 2) +
        ((1 / 4 : ℂ) • Complex.exp (z 1) •
          (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ)).smulRight (Cn.e (0 : Fin 2))) z :=
  (hasFDerivAt_id z).add ((hasFDerivAt_transShear z).smul_const (Cn.e (0 : Fin 2)))

theorem differentiable_transBihol : Differentiable ℂ transBihol :=
  fun z => (hasFDerivAt_transBihol z).differentiableAt

theorem differentiable_transBiholInv : Differentiable ℂ transBiholInv :=
  fun w => ((hasFDerivAt_id w).sub
    ((hasFDerivAt_transShear w).smul_const (Cn.e (0 : Fin 2)))).differentiableAt

private theorem holJacMatrix_transBihol_apply (z : Cn 2) (i j : Fin 2) :
    holJacMatrix transBihol z i j =
      if i = 0 then (if j = 0 then 1 else (1 / 4 : ℂ) * Complex.exp (z 1))
      else (if j = 0 then 0 else 1) := by
  rw [← clmMatrix_fderiv_eq_holJacMatrix (differentiable_transBihol z), clmMatrix_apply,
    (hasFDerivAt_transBihol z).fderiv]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp
  · have hproj : (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ) (Cn.e 1) = 1 := by
      change (Cn.e (1 : Fin 2)) 1 = 1
      simp
    have hrhs :
        (if (0 : Fin 2) = 0 then
          (if (1 : Fin 2) = 0 then (1 : ℂ) else (1 / 4 : ℂ) * Complex.exp (z 1))
        else (if (1 : Fin 2) = 0 then 0 else 1)) = (1 / 4 : ℂ) * Complex.exp (z 1) := by
      simp
    rw [hrhs]
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, hproj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have he10 : (Cn.e (1 : Fin 2)) 0 = 0 := by simp
    have he00 : (Cn.e (0 : Fin 2)) 0 = 1 := by simp
    rw [he10, he00]
    ring
  · simp
  · simp

private theorem det_holJacMatrix_transBihol (z : Cn 2) :
    (holJacMatrix transBihol z).det = 1 := by
  rw [Matrix.det_fin_two,
    holJacMatrix_transBihol_apply z 0 0,
    holJacMatrix_transBihol_apply z 1 1,
    holJacMatrix_transBihol_apply z 0 1,
    holJacMatrix_transBihol_apply z 1 0]
  simp

private theorem norm_dz_transBihol_le_one (i j : Fin 2) {z : Cn 2} (hz : z ∈ unitPolydisc 2) :
    ‖dz j (fun w => transBihol w i) z‖ ≤ 1 := by
  rw [← holJacMatrix_apply, holJacMatrix_transBihol_apply]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp
  · have hif :
        (if (0 : Fin 2) = 0 then
          (if (1 : Fin 2) = 0 then (1 : ℂ) else (1 / 4 : ℂ) * Complex.exp (z 1))
        else (if (1 : Fin 2) = 0 then 0 else 1)) = (1 / 4 : ℂ) * Complex.exp (z 1) := by
      simp
    rw [hif, norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_exp]
    have hre1 : (z 1).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm (z 1)).trans (hz 1).le)
    have hexp_re : Real.exp (z 1).re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre1
    have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_half_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_neg hexp_half_pos.le
        _ = Real.exp (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.exp_add _ _).symm
        _ = 1 := by simp
    have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith [hmul]
    have hexp_one_le : Real.exp 1 ≤ 4 := by
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul hexp_half_le hexp_half_le hexp_half_pos.le (by norm_num)
        _ = 4 := by norm_num
    linarith [hexp_re, hexp_one_le]
  · simp
  · simp

/-- `transBihol` is a global biholomorphism of `ℂ²` that is *not* a polynomial automorphism. -/
theorem not_isPolyAutomorphism_transBihol : ¬ IsPolyAutomorphism transBihol := by
  intro hpoly
  have hexp_poly : IsHolPolyFn (fun z : Cn 2 => Complex.exp (z 1)) := by
    have h0 : IsHolPolyFn (fun z : Cn 2 => transBihol z 0) := hpoly.1 0
    have hsub : IsHolPolyFn (fun z : Cn 2 => transBihol z 0 - z 0) :=
      h0.sub_fn (isHolPolyFn_coord 0)
    have hmul : IsHolPolyFn (fun z : Cn 2 => (4 : ℂ) * (transBihol z 0 - z 0) + 1) :=
      ((isHolPolyFn_const 4).mul_fn hsub).add_fn (isHolPolyFn_const 1)
    have heq : (fun z : Cn 2 => Complex.exp (z 1)) =
        fun z : Cn 2 => (4 : ℂ) * (transBihol z 0 - z 0) + 1 := by
      funext z
      simp only [transBihol, transShear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have he0 : (Cn.e (0 : Fin 2)) 0 = 1 := by simp
      rw [he0]
      ring
    rw [heq]
    exact hmul
  rcases hexp_poly with ⟨p, hp, hp_eq⟩
  let D : ℕ := p.support.sup fun d => d (Sum.inl (1 : Fin 2))
  let S_coeff : ℝ := ∑ d ∈ p.support, ‖p.coeff d‖
  have hS_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B : ℝ := S_coeff + 1
  have h1B : 1 ≤ B := by dsimp [B]; linarith [hS_nn]
  have hD1_pos : (0 : ℝ) < (D + 1 : ℝ) := by positivity
  have h1D : 1 ≤ (D + 1 : ℝ) ^ (D + 1) := one_le_pow₀ (by linarith)
  let x : ℝ := B * (D + 1 : ℝ) ^ (D + 1)
  have hx1 : 1 ≤ x := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ B * (D + 1 : ℝ) ^ (D + 1) := mul_le_mul h1B h1D zero_le_one (by linarith)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let u : Cn 2 := (x : ℂ) • Cn.e (1 : Fin 2)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = (x : ℂ) := by simp [u]
  have h_upper : ‖p.toFn u‖ ≤ S_coeff * x ^ D := by
    rw [hp.toFn_eq_sum_support u]
    calc ‖∑ d ∈ p.support, p.coeff d * ∏ i : Fin 2, u i ^ d (Sum.inl i)‖
        ≤ ∑ d ∈ p.support, ‖p.coeff d * ∏ i : Fin 2, u i ^ d (Sum.inl i)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * x ^ D := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Fin.prod_univ_two, hu0, hu1, norm_mul, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hx_pos.le]
          have h0_le : ‖(0 : ℂ)‖ ^ d (Sum.inl 0) ≤ 1 := by
            cases d (Sum.inl 0) <;> simp
          have h1_le : x ^ d (Sum.inl 1) ≤ x ^ D :=
            pow_le_pow_right₀ hx1 (Finset.le_sup (f := fun d => d (Sum.inl (1 : Fin 2))) hd)
          calc ‖(0 : ℂ)‖ ^ d (Sum.inl 0) * x ^ d (Sum.inl 1)
              ≤ 1 * x ^ D := mul_le_mul h0_le h1_le (by positivity) zero_le_one
            _ = x ^ D := one_mul _
      _ = S_coeff * x ^ D := (Finset.sum_mul _ _ _).symm
  have h_eval : ‖p.toFn u‖ = Real.exp x := by
    have hpu : p.toFn u = Complex.exp (u 1) := congrFun hp_eq.symm u
    rw [hpu, hu1, Complex.norm_exp, Complex.ofReal_re]
  have hexp_pow : ∀ (m : ℕ) (y : ℝ), (Real.exp y) ^ m = Real.exp ((m : ℝ) * y) := by
    intro m y
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, ← Real.exp_add]
      congr 1; push_cast; ring
  have h_exp_ge : (x / (D + 1 : ℝ)) ^ (D + 1) ≤ Real.exp x := by
    have hstep : x / (D + 1 : ℝ) ≤ Real.exp (x / (D + 1 : ℝ)) := by
      linarith [Real.add_one_le_exp (x / (D + 1 : ℝ))]
    calc (x / (D + 1 : ℝ)) ^ (D + 1)
        ≤ (Real.exp (x / (D + 1 : ℝ))) ^ (D + 1) :=
          pow_le_pow_left₀ (div_nonneg hx_pos.le hD1_pos.le) hstep (D + 1)
      _ = Real.exp (((D + 1 : ℕ) : ℝ) * (x / (D + 1 : ℝ))) := hexp_pow (D + 1) _
      _ = Real.exp x := by
          congr 1
          push_cast
          exact mul_div_cancel₀ x hD1_pos.ne'
  have h_strict : S_coeff * x ^ D < (x / (D + 1 : ℝ)) ^ (D + 1) := by
    have hpow_pos : 0 < x ^ D := pow_pos hx_pos D
    have hB_lt : S_coeff * x ^ D < B * x ^ D := by
      have : S_coeff < B := by dsimp [B]; linarith
      exact mul_lt_mul_of_pos_right this hpow_pos
    have hB_eq : B * x ^ D = (x / (D + 1 : ℝ)) ^ (D + 1) := by
      rw [div_pow]
      have hd_ne : ((D + 1 : ℝ) ^ (D + 1)) ≠ 0 := pow_ne_zero (D + 1) hD1_pos.ne'
      have hx_div : x / (D + 1 : ℝ) ^ (D + 1) = B := mul_div_cancel_right₀ B hd_ne
      calc B * x ^ D = (x / (D + 1 : ℝ) ^ (D + 1)) * x ^ D := by rw [hx_div]
        _ = (x * x ^ D) / (D + 1 : ℝ) ^ (D + 1) := by ring
        _ = x ^ (D + 1) / (D + 1 : ℝ) ^ (D + 1) := by rw [← pow_succ' x D]
    linarith [hB_lt, hB_eq]
  linarith [h_upper, h_eval, h_exp_ge, h_strict]

/-- Defining function `transSiegelR := siegelR ∘ transBiholInv` of the image of the Siegel domain
under the transcendental biholomorphism `transBihol`. -/
noncomputable def transSiegelR (w : Cn 2) : ℝ :=
  W7a1.siegelR (transBiholInv w)

/-- Image domain `transSiegelOmega := {w ∈ ℂ² : transSiegelR w < 0}`. -/
def transSiegelOmega : Set (Cn 2) :=
  {w : Cn 2 | transSiegelR w < 0}

private theorem contDiff_transSiegelR : ContDiff ℝ ∞ transSiegelR :=
  W7a1.contDiff_siegelR.comp
    (contDiffOn_univ.mp (differentiable_transBiholInv.differentiableOn.contDiffOn_real
      isOpen_univ le_rfl))

theorem isDefiningOn_transSiegel : IsDefiningOn transSiegelOmega Set.univ transSiegelR where
  isOpen := isOpen_univ
  smooth := contDiff_transSiegelR.contDiffOn
  dr_ne w _ := by
    intro hf0
    let z : Cn 2 := transBiholInv w
    have hz_eq : transBihol z = w := rightInverse_transBiholInv w
    have hcomp_eq : W7a1.siegelR = transSiegelR ∘ transBihol :=
      funext fun u => by simp [transSiegelR, leftInverse_transBiholInv u]
    have hd_tr : DifferentiableAt ℝ transSiegelR (transBihol z) := by
      rw [hz_eq]
      exact contDiff_transSiegelR.differentiable (by simp) w
    have hd_bi : DifferentiableAt ℝ transBihol z :=
      ((differentiable_transBihol z).hasFDerivAt.restrictScalars ℝ).differentiableAt
    have hf_siegel : fderiv ℝ W7a1.siegelR z = 0 := by
      rw [hcomp_eq, fderiv_comp z hd_tr hd_bi, hz_eq, hf0, ContinuousLinearMap.zero_comp]
    exact W7a1.isDefiningOn_siegel.dr_ne z (Set.mem_univ z) hf_siegel
  mem_iff _ _ := Iff.rfl

theorem leviPscOn_transSiegel : LeviPscOn transSiegelR Set.univ := by
  intro w _ hr ξ hξ
  have hcplx_cd : ContDiff ℝ ∞ (cplx W7a1.siegelR) :=
    Complex.ofRealCLM.contDiff.comp W7a1.contDiff_siegelR
  have hd_s : DifferentiableAt ℝ (cplx W7a1.siegelR) (transBiholInv w) :=
    hcplx_cd.differentiable (by simp) (transBiholInv w)
  have hc2_s : ContDiffAt ℝ 2 (cplx W7a1.siegelR) (transBiholInv w) :=
    (hcplx_cd.of_le (by simp)).contDiffAt
  have hcplx_comp : cplx transSiegelR = cplx W7a1.siegelR ∘ transBiholInv := rfl
  have hξ_tan : fderiv ℂ transBiholInv w ξ ∈ holTangent W7a1.siegelR (transBiholInv w) := by
    rw [mem_holTangent] at hξ ⊢
    rwa [hcplx_comp, dAt_comp_holomorphic hd_s (differentiable_transBiholInv w) ξ] at hξ
  rw [hcplx_comp, leviAt_comp_holomorphic isOpen_univ differentiable_transBiholInv.differentiableOn
    (Set.mem_univ w) hc2_s ξ ξ]
  exact W7a1.leviPscOn_siegel (transBiholInv w) (Set.mem_univ _) hr _ hξ_tan

/-- Standing data on the transcendentally charted Siegel domain `transSiegelOmega`. -/
noncomputable def transSiegelStanding : StandingData 2 :=
  StandingData.mkOfEqZero
    W7a1.siegelStanding.params
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    isDefiningOn_transSiegel
    leviPscOn_transSiegel
    (Set.mem_univ (0 : Cn 2))
    (by simp [transSiegelR, W7a1.siegelR])

/-- Rank-`0`, dimension-`1` approximate boundary system on `transSiegelStanding` whose chart
`ψ = transBihol` is a non-polynomial global biholomorphism of `ℂ²`. -/
noncomputable def transSiegelSysRank0 :
    ApproxBoundarySystem transSiegelStanding (BoundDatum.constUnit 2 (by norm_num)) 0 1 where
  toApproxSystemData := W7a1.siegelSysRank0.toApproxSystemData
  hpv := W7a1.siegelSysRank0.hpv
  hvn := W7a1.siegelSysRank0.hvn
  smooth_r1 := W7a1.siegelSysRank0.smooth_r1
  smooth_rk := W7a1.siegelSysRank0.smooth_rk
  smooth_Lk := W7a1.siegelSysRank0.smooth_Lk
  Λ := W7a1.siegelSysRank0.Λ
  cl_i_len := W7a1.siegelSysRank0.cl_i_len
  cl_i_mem := W7a1.siegelSysRank0.cl_i_mem
  cl_i_two := W7a1.siegelSysRank0.cl_i_two
  ψ := transBihol
  ψInv := transBiholInv
  κ := 1
  cl_ii_hol_ψ := differentiable_transBihol
  cl_ii_hol_ψInv := differentiable_transBiholInv
  cl_ii_leftInv := leftInverse_transBiholInv
  cl_ii_rightInv := rightInverse_transBiholInv
  cl_ii_origin := transBihol_zero
  cl_ii_mapsTo := fun _ _ => Set.mem_univ _
  cl_ii_κ_pos := zero_lt_one
  cl_ii_r1 := fun z _ => by
    change W7a1.siegelR z = 1⁻¹ * transSiegelR (transBihol z)
    simp [transSiegelR, leftInverse_transBiholInv z]
  M := fun _ => 1
  cl_iii_a := W7a1.siegelSysRank0.cl_iii_a
  cl_iii_b := W7a1.siegelSysRank0.cl_iii_b
  cl_iii_c := W7a1.siegelSysRank0.cl_iii_c
  cl_iii_d := fun i j _ hz => by
    simpa using norm_dz_transBihol_le_one i j hz
  cl_iii_e := fun z _ => by
    rw [det_holJacMatrix_transBihol z]
    simp
  cl_iv := W7a1.siegelSysRank0.cl_iv
  R₁ := W7a1.siegelSysRank0.R₁
  cl_v_smooth := W7a1.siegelSysRank0.cl_v_smooth
  cl_v_zero := W7a1.siegelSysRank0.cl_v_zero
  cl_v_dzero := W7a1.siegelSysRank0.cl_v_dzero
  cl_v_eq := W7a1.siegelSysRank0.cl_v_eq
  cl_v_a := W7a1.siegelSysRank0.cl_v_a
  cl_v_b := W7a1.siegelSysRank0.cl_v_b
  cl_v_c := W7a1.siegelSysRank0.cl_v_c
  cl_v_d := W7a1.siegelSysRank0.cl_v_d
  Rk := W7a1.siegelSysRank0.Rk
  cl_vi_smooth := W7a1.siegelSysRank0.cl_vi_smooth
  cl_vi_eq := W7a1.siegelSysRank0.cl_vi_eq
  cl_vi_a := W7a1.siegelSysRank0.cl_vi_a
  cl_vi_b := W7a1.siegelSysRank0.cl_vi_b
  cl_vi_c := W7a1.siegelSysRank0.cl_vi_c
  cl_vii := W7a1.siegelSysRank0.cl_vii
  cl_viii_levi := W7a1.siegelSysRank0.cl_viii_levi
  cl_viii_det := W7a1.siegelSysRank0.cl_viii_det
  cl_ix_tang := W7a1.siegelSysRank0.cl_ix_tang
  cl_ix_orth := W7a1.siegelSysRank0.cl_ix_orth
  cl_x := W7a1.siegelSysRank0.cl_x
  w := W7a1.siegelSysRank0.w
  useIm := W7a1.siegelSysRank0.useIm
  cl_xi_len := W7a1.siegelSysRank0.cl_xi_len
  cl_xi_alpha := W7a1.siegelSysRank0.cl_xi_alpha
  cl_xi_beta := W7a1.siegelSysRank0.cl_xi_beta
  cl_xi_gamma := W7a1.siegelSysRank0.cl_xi_gamma
  cl_xi_delta := W7a1.siegelSysRank0.cl_xi_delta
  cl_xii := W7a1.siegelSysRank0.cl_xii

/-- Inhabited `thm73Setting` instance on `transSiegelSysRank0.toOnROne`, whose input chart
`sys.ψ = transBihol` is a non-polynomial biholomorphism of `ℂ²`. -/
noncomputable def transSiegelThm73Setting :
    thm73Setting transSiegelStanding (BoundDatum.constUnit 2 (by norm_num))
      0 1 1 2 transSiegelSysRank0.toOnROne :=
  let st₀ := siegelThm73Setting
  { hR₀ := st₀.hR₀
    hR := st₀.hR
    hv_le := st₀.hv_le
    hψ_closed := fun _ _ => Set.mem_univ _
    c_Pi := st₀.c_Pi
    hc_Pi := st₀.hc_Pi
    hPi_ge := st₀.hPi_ge
    c_piv := st₀.c_piv
    hc_piv_pos := st₀.hc_piv_pos
    hpiv := st₀.hpiv
    lam_next := st₀.lam_next
    lam_succ := st₀.lam_succ
    hΛ_ext_mem := st₀.hΛ_ext_mem
    hΛ_prime_mem := st₀.hΛ_prime_mem
    hlam_ge_prev := st₀.hlam_ge_prev
    hlam_ge_two := st₀.hlam_ge_two
    hlam_le_T0v := st₀.hlam_le_T0v
    hlam_lt_succ := st₀.hlam_lt_succ
    hlam_succ_le_T := st₀.hlam_succ_le_T
    Dγ := st₀.Dγ
    hDγ_lower := st₀.hDγ_lower
    hDγ_upper := st₀.hDγ_upper
    K' := st₀.K'
    hK'_mono := st₀.hK'_mono
    hK'0 := st₀.hK'0
    hS1_s := st₀.hS1_s
    hS1_b := st₀.hS1_b
    hS2_P1 := st₀.hS2_P1
    hS2_P2 := st₀.hS2_P2
    hS3 := st₀.hS3
    hS4_levi := st₀.hS4_levi
    hS4_det := st₀.hS4_det
    hS5_tang := st₀.hS5_tang
    hS5_orth := st₀.hS5_orth
    hS6_amp := st₀.hS6_amp
    hS6_xii := st₀.hS6_xii
    hS8_s := st₀.hS8_s
    hS8_b := st₀.hS8_b
    hS10 := st₀.hS10
    c72 := st₀.c72
    hc72_pos := st₀.hc72_pos
    ρ₀ := st₀.ρ₀
    hρ₀ := st₀.hρ₀
    U_θ := st₀.U_θ
    hU_θ_open := st₀.hU_θ_open
    hU_θ_sub := st₀.hU_θ_sub
    hρ₀_sub_U_θ := st₀.hρ₀_sub_U_θ
    K'' := st₀.K''
    hK''_pos := st₀.hK''_pos
    θ := st₀.θ
    hθ_head := st₀.hθ_head
    hθ_norm := st₀.hθ_norm
    Lθ := st₀.Lθ
    hLθ_smooth := st₀.hLθ_smooth
    hLθ_tail := st₀.hLθ_tail
    hLθ_tang := st₀.hLθ_tang
    hLθ_orth := st₀.hLθ_orth
    hLθ_bound := st₀.hLθ_bound
    hLθ_a0 := st₀.hLθ_a0
    hLθ_head_zero := st₀.hLθ_head_zero
    w_θ := st₀.w_θ
    hw_θ_len := st₀.hw_θ_len
    hw_θ_range := st₀.hw_θ_range
    hw_θ_ord := st₀.hw_θ_ord
    hw_θ_wt := st₀.hw_θ_wt
    hw_θ_amp := st₀.hw_θ_amp
    A := st₀.A
    AInv := st₀.AInv
    hA_mul_inv := st₀.hA_mul_inv
    hAInv_mul := st₀.hAInv_mul
    hA_col := st₀.hA_col
    hA_entry := st₀.hA_entry
    hAInv_entry := st₀.hAInv_entry
    hA_det := st₀.hA_det
    h_l2_lam := st₀.h_l2_lam
    c_l2 := st₀.c_l2
    hc_l2_pos := st₀.hc_l2_pos
    h_lgt2_lam := st₀.h_lgt2_lam
    useIm_θ := st₀.useIm_θ
    h_lgt2_piv := st₀.h_lgt2_piv
    chiDiag := st₀.chiDiag
    hchiDiag_ne := st₀.hchiDiag_ne
    c_chi := st₀.c_chi
    hc_chi_pos := st₀.hc_chi_pos
    hchiDiag_ge := st₀.hchiDiag_ge
    chiShear := st₀.chiShear
    hchiShear_poly := st₀.hchiShear_poly
    hchiShear_zero := st₀.hchiShear_zero
    hchiShear_strict := st₀.hchiShear_strict
    hchiShear_deg := st₀.hchiShear_deg
    h_l2_norm := st₀.h_l2_norm
    h_lgt2_norm := st₀.h_lgt2_norm
    C_Gchi := st₀.C_Gchi
    hC_Gchi_ge := st₀.hC_Gchi_ge
    hG_CTnorm := st₀.hG_CTnorm
    C_GInv := st₀.C_GInv
    hC_GInv_pos := st₀.hC_GInv_pos
    hGInv_CTnorm := st₀.hGInv_CTnorm
    ρ₃ := st₀.ρ₃
    hρ₃_pos := st₀.hρ₃_pos
    hρ₃_le := st₀.hρ₃_le
    hρ₃_levi_old := st₀.hρ₃_levi_old
    hρ₃_levi_l2 := st₀.hρ₃_levi_l2
    hρ₃_det_lgt2 := st₀.hρ₃_det_lgt2
    hρ₃_det_l2 := st₀.hρ₃_det_l2 }

/-- Verification that `thm73Setting` is inhabited on a non-polynomial biholomorphic chart `sys.ψ`,
still guarantees `IsPolyAutomorphism st.E` for `(E1)`, and produces a global biholomorphism
`st.ψNext = sys.ψ ∘ st.E` (which is itself non-polynomial). -/
theorem transSiegelThm73Setting_checks :
    let st := transSiegelThm73Setting
    ¬ IsPolyAutomorphism transSiegelSysRank0.toOnROne.ψ ∧
    IsPolyAutomorphism st.E ∧
    Differentiable ℂ st.ψNext ∧
    Differentiable ℂ st.ψNextInv ∧
    Function.LeftInverse st.ψNextInv st.ψNext ∧
    Function.RightInverse st.ψNextInv st.ψNext ∧
    IsBiholomorphOn st.ψNext Set.univ Set.univ ∧
    ¬ IsPolyAutomorphism st.ψNext ∧
    Set.MapsTo st.ψNext (closedPolydiscR 2 2) transSiegelStanding.U₀ := by
  intro st
  refine ⟨not_isPolyAutomorphism_transBihol, st.isPolyAutomorphism_E,
    st.differentiable_ψNext, st.differentiable_ψNextInv,
    st.leftInverse_ψNextInv, st.rightInverse_ψNextInv,
    st.isBiholomorphOn_ψNext, ?_, st.ψNext_mapsTo_closedPolydiscR⟩
  intro hpoly_next
  apply not_isPolyAutomorphism_transBihol
  have heq : transBihol = st.ψNext ∘ st.EInv := by
    funext w
    change transBihol w = transBihol (st.E (st.EInv w))
    rw [st.rightInverse_EInv w]
  rw [heq]
  exact hpoly_next.comp st.isPolyAutomorphism_EInv

end Catlin.Sanity.W7bb
