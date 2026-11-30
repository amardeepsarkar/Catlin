import Mathlib
import CConvexGromov.Standard.Mkh.Wirtinger
import Catlin.Sanity.Core
import Catlin.C87.W7a1.ApproxBoundarySystem

/-!
# Catlin.Sanity.W7a1

End-to-end non-vacuity and sign/index sanity checks for all 6 definition files of chapter `W7a1`
(Catlin 1987, §4):

1. **`Notation` & list weights (`Notation.lean`)**: `Notation 2 1`, polydisc inclusions, and exact
   head/tail weight decompositions `w_Λ(ν) = a(ν) + b(ν) / λ_v`.
2. **Exponents `T'`, `T₀`, `T` (`T0.lean`)**: explicit evaluation `W7a.T0OfD 2 2 1 = 3`,
   `W7a.TOfD 2 2 1 = 5`, and `W7a.T0Params.of_Dq` instantiated directly from `W7a.T0` and `W7a.T`.
3. **Admissible multitypes & lexicographic chain (`GammaPrime.lean`)**: `[1]`, `[1, 2]`, `[1, 4]`
   in `GammaPrime`, `[1, 2, T]` in `GammaT`, strict chain `[1] < [1, 2] < seqPlus T [1, 2]`, and
   immediate-successor verification for `[1] < [1, 2]` in `GammaT 2 1 T`.
4. **Scales `δ(Λ)` (`DeltaScale.lean`)**: strict inequality chain
   `0 < δ([1]) < δ([1, 2]) < δ([1, 2, T]) ≤ 1/2` and exact step identity `δ([1]) = δ([1, 2])^ϖ`.
5. **Standing data & bound data (`StandingData.lean`)**: `siegelStanding` (built with `W7a.T0` on
   the Siegel domain `{2 Re z_1 + ‖z_2‖² < 0} ⊂ ℂ²`) and `quarticStanding` (on the finite-type
   hypersurface `{2 Re z_1 + (1/2) ‖z_2‖⁴ < 0} ⊂ ℂ²`).
6. **Three non-vacuous `ApproxBoundarySystem` instances (`ApproxBoundarySystem.lean`)** covering
   every single clause `(i)`–`(xii)` non-vacuously:
   * `siegelSysRank0` (`p = 0, v = 1, Λ = [1]`): exercises repaired **clause (iv)** (`v = 1 ≤ n - q`)
     and clause (v) with nonzero remainder `R₁(z) = ‖z_2‖²`;
   * `siegelSysRank1` (`p = 1, v = 2, Λ = [1, 2]`): exercises **clauses (vii), (viii), (ix), (x)**
     with tangential Levi field `L_2 = -z̄_2 ∂_{z_1} + ∂_{z_2}`;
   * `quarticSys` (`p = 0, v = 2, Λ = [1, 4]`): exercises **clauses (vi), (xi), and (xii)** with
     the length-`4` ordered `2`-admissible word `w_2 = [(1, false), (1, true), (1, false), (1, true)]`,
     `|(𝓛_2 ∂∂̄r_1)(0)| = 2`, and `r_2(z) = Re((𝓛_2' ∂∂̄r_1)(z)) = 2 Re z_2`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.Sanity.W7a1

/-! ## 1. `Notation`, `T0`, `GammaPrime`, and `deltaScale` checks -/

theorem notation_two_one : Notation 2 1 :=
  ⟨le_rfl, le_rfl, by decide⟩

theorem listWt_examples :
    listWt [1, 2] (![1, 2] : Fin 2 → ℕ) = 2 ∧
    headWt [1] (![0, 2] : Fin 2 → ℕ) = 0 ∧
    tailAbs 1 (![0, 2] : Fin 2 → ℕ) = 2 ∧
    listWt [1] (![0, 2] : Fin 2 → ℕ) = 2 ∧
    listWt ([1] ++ [4]) (![0, 2] : Fin 2 → ℕ) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [listWt, Fin.sum_univ_two, listRecip]
    norm_num
  · simp [headWt]
  · simp [tailAbs, Fin.sum_univ_two]
  · simp [listWt, Fin.sum_univ_two, listRecip]
  · rw [listWt_append_singleton]
    simp [headWt, tailAbs, Fin.sum_univ_two]
    norm_num

theorem T0OfD_two_two_one : W7a.T0OfD 2 2 1 = 3 ∧ W7a.TOfD 2 2 1 = 5 := by
  refine ⟨?_, ?_⟩
  · rw [W7a.T0OfD_eq, W7a.TPrimeOfD_eq]
    norm_num
  · rw [W7a.TOfD_eq, W7a.T0OfD_eq, W7a.TPrimeOfD_eq]
    norm_num

/-- `[1, m] ∈ Γ'(T)` whenever `2 ≤ m ≤ T` and `1 ≤ n - q`. -/
theorem pair_one_nat_mem_GammaPrime {n q T m : ℕ} (hd : 1 ≤ n - q) (hm2 : 2 ≤ m) (hmT : m ≤ T) :
    ([1, (m : ℝ)] : _root_.List ℝ) ∈ GammaPrime n q T := by
  refine ⟨by simp, by simp; omega, fun _ => rfl, fun i hi h1 => ?_, fun i j hi hj h1 hij => ?_,
    fun k h1 hk => ?_⟩
  · simp only [_root_.List.length_cons, _root_.List.length_nil] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    simp only [_root_.List.getElem_cons_succ, _root_.List.getElem_cons_zero]
    exact ⟨by exact_mod_cast hm2, by exact_mod_cast hmT⟩
  · simp only [_root_.List.length_cons, _root_.List.length_nil] at hi hj
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1; subst hj1
    exact le_rfl
  · simp only [_root_.List.length_cons, _root_.List.length_nil] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨fun _ => m, by dsimp; omega, ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    simp [Finset.Icc_self, div_self hm_ne]

/-- `[1, 2]` is the immediate successor of `[1]` in `Γ(T)` for `(n, q) = (2, 1)` and `2 ≤ T`. -/
theorem pair_one_two_succ_singleton_one {T : ℕ} (hT : 2 ≤ T) :
    ([1, 2] : _root_.List ℝ) ∈ GammaT 2 1 T ∧
    ([1] : _root_.List ℝ) < [1, 2] ∧
    (∀ X ∈ GammaT 2 1 T, ¬ (([1] : _root_.List ℝ) < X ∧ X < [1, 2])) := by
  have hmemP : ([1, 2] : _root_.List ℝ) ∈ GammaPrime 2 1 T := by
    simpa using pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 2) (by decide) le_rfl hT
  refine ⟨subset_GammaT 2 1 T hmemP,
    Catlin.Cited.listLex_lt_append_singleton ([1] : _root_.List ℝ) 2, ?_⟩
  intro X hX
  have hb := mem_GammaT_bounds hT hX
  apply Catlin.Cited.listLex_not_between_append_singleton (s := ([1] : _root_.List ℝ)) (a := (2 : ℝ))
  intro x t hXt
  have hlen : 1 < X.length := by simp [hXt]
  have hx : X[1]'hlen = x := by simp [hXt]
  rw [← hx]
  exact (hb.2.2.1 1 hlen le_rfl).1

/-- Strict scale chain and immediate-successor power relation for `deltaScale`. -/
theorem deltaScale_chain_and_step {T : ℕ} (hT : 2 ≤ T) :
    0 < deltaScale 2 1 T (1 / 2) [1] ∧
    deltaScale 2 1 T (1 / 2) [1] =
      deltaScale 2 1 T (1 / 2) [1, 2] ^ deltaExpBase T 2 ∧
    deltaScale 2 1 T (1 / 2) [1] < deltaScale 2 1 T (1 / 2) [1, 2] ∧
    deltaScale 2 1 T (1 / 2) [1, 2] < deltaScale 2 1 T (1 / 2) (seqPlus T [1, 2]) ∧
    deltaScale 2 1 T (1 / 2) (seqPlus T [1, 2]) ≤ 1 / 2 := by
  obtain ⟨hmem12, hlt12, hsucc12⟩ := pair_one_two_succ_singleton_one hT
  have hmemP : ([1, 2] : _root_.List ℝ) ∈ GammaPrime 2 1 T := by
    simpa using pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 2) (by decide) le_rfl hT
  have hmemPlus : seqPlus T [1, 2] ∈ GammaT 2 1 T := seqPlus_mem_GammaT hmemP
  refine ⟨deltaScale_pos (by norm_num) [1],
    deltaScale_eq_pow_of_succ (1 / 2) hmem12 hlt12 hsucc12,
    deltaScale_lt_of_lt hT (by decide) (by norm_num) (by norm_num) hmem12 hlt12,
    deltaScale_lt_of_lt hT (by decide) (by norm_num) (by norm_num) hmemPlus (lt_seqPlus T [1, 2]),
    deltaScale_le_self (by omega) (by norm_num) (by norm_num) _⟩

/-! ## 2. Monomial calculus in `z_2, z̄_2` on `ℂ²` -/

/-- Monomial `c · z_2^a z̄_2^b` on `ℂ²` (`0`-based coordinate `1`). -/
def cm1 (c : ℂ) (a b : ℕ) (z : Cn 2) : ℂ :=
  c * (z 1) ^ a * conj (z 1) ^ b

private theorem diffAt_coord2 (j : Fin 2) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => w j) z :=
  ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt

private theorem diffAt_conj_coord2 (j : Fin 2) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => conj (w j)) z :=
  Complex.conjCLE.differentiableAt.comp z (diffAt_coord2 j z)

private theorem diffAt_pow_z1 (a : ℕ) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => (w 1) ^ a) z :=
  (diffAt_coord2 1 z).pow a

private theorem diffAt_pow_cz1 (b : ℕ) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => conj (w 1) ^ b) z :=
  (diffAt_conj_coord2 1 z).pow b

private theorem diffAt_const_mul_pow_z1 (c : ℂ) (a : ℕ) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => c * (w 1) ^ a) z :=
  (differentiableAt_const c).mul (diffAt_pow_z1 a z)

private theorem diffAt_z0_add_cz0 (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => w 0 + conj (w 0)) z :=
  (diffAt_coord2 0 z).add (diffAt_conj_coord2 0 z)

private theorem diffAt_cm1 (c : ℂ) (a b : ℕ) (z : Cn 2) :
    DifferentiableAt ℝ (cm1 c a b) z :=
  (diffAt_const_mul_pow_z1 c a z).mul (diffAt_pow_cz1 b z)

private theorem contDiff_cm1 (c : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (cm1 c a b) := by
  have hz1 : ContDiff ℝ ∞ (fun w : Cn 2 => w 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hcz1 : ContDiff ℝ ∞ (fun w : Cn 2 => conj (w 1)) :=
    Complex.conjCLE.contDiff.comp hz1
  exact ((contDiff_const.mul (hz1.pow a)).mul (hcz1.pow b))

private theorem dz_add_at2 {f g : Cn 2 → ℂ} {z : Cn 2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    dz j (fun w => f w + g w) z = dz j f z + dz j g z := by
  change dz j (f + g) z = dz j f z + dz j g z
  simp only [dz, dzDir, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]
  ring

private theorem dzbar_add_at2 {f g : Cn 2 → ℂ} {z : Cn 2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    dzbar j (fun w => f w + g w) z = dzbar j f z + dzbar j g z := by
  change dzbar j (f + g) z = dzbar j f z + dzbar j g z
  simp only [dzbar, dzbarDir, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]
  ring

private theorem dzbar_mul_at2 {f g : Cn 2 → ℂ} {z : Cn 2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    dzbar j (fun w => f w * g w) z = dzbar j f z * g z + f z * dzbar j g z := by
  simpa only [dzbar_eq_dbarPartial] using CConvexGromov.Standard.Mkh.dbarPartial_mul hf hg j

private theorem dz_mul_at2 {f g : Cn 2 → ℂ} {z : Cn 2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    dz j (fun w => f w * g w) z = dz j f z * g z + f z * dz j g z := by
  have hfc : DifferentiableAt ℝ (fun w => conj (f w)) z :=
    Complex.conjCLE.differentiableAt.comp z hf
  have hgc : DifferentiableAt ℝ (fun w => conj (g w)) z :=
    Complex.conjCLE.differentiableAt.comp z hg
  apply Complex.conjCLE.injective
  change conj _ = conj _
  rw [conj_dz]
  have hfg : (fun w => conj (f w * g w)) = fun w => conj (f w) * conj (g w) := by
    funext w; exact map_mul _ _ _
  rw [hfg, dzbar_mul_at2 hfc hgc j]
  simp only [map_add, map_mul, ← conj_dz]

private theorem dz_conj_coord2 (j k : Fin 2) (z : Cn 2) :
    dz k (fun w : Cn 2 => conj (w j)) z = 0 := by
  apply Complex.conjCLE.injective
  change conj _ = conj 0
  rw [conj_dz]
  simp

private theorem dzbar_conj_coord2 (j k : Fin 2) (z : Cn 2) :
    dzbar k (fun w : Cn 2 => conj (w j)) z = if j = k then 1 else 0 := by
  rw [← conj_dz (f := fun w : Cn 2 => w j), Sanity.dz_coord]
  by_cases h : j = k <;> simp [h]

private theorem dz_pow_z1 : ∀ (a : ℕ) (k : Fin 2) (z : Cn 2),
    dz k (fun w : Cn 2 => (w 1) ^ a) z =
      if k = 1 then (if a = 0 then 0 else (a : ℂ) * (z 1) ^ (a - 1)) else 0
  | 0, k, z => by simp [dz, dzDir]
  | a + 1, k, z => by
    have heq : (fun w : Cn 2 => (w 1) ^ (a + 1)) = fun w => (w 1) ^ a * w 1 := by
      funext w; exact pow_succ _ _
    rw [heq, dz_mul_at2 (diffAt_pow_z1 a z) (diffAt_coord2 1 z) k,
      dz_pow_z1 a k z, Sanity.dz_coord]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp
    · cases a with
      | zero => simp
      | succ a' =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring

private theorem dzbar_pow_z1 : ∀ (a : ℕ) (k : Fin 2) (z : Cn 2),
    dzbar k (fun w : Cn 2 => (w 1) ^ a) z = 0
  | 0, k, z => by simp [dzbar, dzbarDir]
  | a + 1, k, z => by
    have heq : (fun w : Cn 2 => (w 1) ^ (a + 1)) = fun w => (w 1) ^ a * w 1 := by
      funext w; exact pow_succ _ _
    rw [heq, dzbar_mul_at2 (diffAt_pow_z1 a z) (diffAt_coord2 1 z) k,
      dzbar_pow_z1 a k z, Sanity.dzbar_coord]
    simp

private theorem dz_pow_cz1 : ∀ (b : ℕ) (k : Fin 2) (z : Cn 2),
    dz k (fun w : Cn 2 => conj (w 1) ^ b) z = 0
  | 0, k, z => by simp [dz, dzDir]
  | b + 1, k, z => by
    have heq : (fun w : Cn 2 => conj (w 1) ^ (b + 1)) = fun w => conj (w 1) ^ b * conj (w 1) := by
      funext w; exact pow_succ _ _
    rw [heq, dz_mul_at2 (diffAt_pow_cz1 b z) (diffAt_conj_coord2 1 z) k,
      dz_pow_cz1 b k z, dz_conj_coord2]
    simp

private theorem dzbar_pow_cz1 : ∀ (b : ℕ) (k : Fin 2) (z : Cn 2),
    dzbar k (fun w : Cn 2 => conj (w 1) ^ b) z =
      if k = 1 then (if b = 0 then 0 else (b : ℂ) * conj (z 1) ^ (b - 1)) else 0
  | 0, k, z => by simp [dzbar, dzbarDir]
  | b + 1, k, z => by
    have heq : (fun w : Cn 2 => conj (w 1) ^ (b + 1)) = fun w => conj (w 1) ^ b * conj (w 1) := by
      funext w; exact pow_succ _ _
    rw [heq, dzbar_mul_at2 (diffAt_pow_cz1 b z) (diffAt_conj_coord2 1 z) k,
      dzbar_pow_cz1 b k z, dzbar_conj_coord2]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp
    · cases b with
      | zero => simp
      | succ b' =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring

@[simp] theorem cm1_zero_coeff (a b : ℕ) : cm1 0 a b = 0 := by
  funext z; simp [cm1]

theorem dz_cm1_zero (c : ℂ) (a b : ℕ) : dz 0 (cm1 c a b) = cm1 0 0 0 := by
  funext z
  change dz 0 (fun w : Cn 2 => (c * (w 1) ^ a) * conj (w 1) ^ b) z = cm1 0 0 0 z
  rw [dz_mul_at2 (diffAt_const_mul_pow_z1 c a z) (diffAt_pow_cz1 b z) 0,
    dz_mul_at2 (differentiableAt_const c) (diffAt_pow_z1 a z) 0,
    dz_pow_z1, dz_pow_cz1]
  simp [dz, dzDir, cm1]

theorem dzbar_cm1_zero (c : ℂ) (a b : ℕ) : dzbar 0 (cm1 c a b) = cm1 0 0 0 := by
  funext z
  change dzbar 0 (fun w : Cn 2 => (c * (w 1) ^ a) * conj (w 1) ^ b) z = cm1 0 0 0 z
  rw [dzbar_mul_at2 (diffAt_const_mul_pow_z1 c a z) (diffAt_pow_cz1 b z) 0,
    dzbar_mul_at2 (differentiableAt_const c) (diffAt_pow_z1 a z) 0,
    dzbar_pow_z1, dzbar_pow_cz1]
  simp [dzbar, dzbarDir, cm1]

theorem dz_cm1_one (c : ℂ) (a b : ℕ) :
    dz 1 (cm1 c a b) = if a = 0 then cm1 0 0 0 else cm1 (c * (a : ℂ)) (a - 1) b := by
  funext z
  have h1 := dz_mul_at2 (diffAt_const_mul_pow_z1 c a z) (diffAt_pow_cz1 b z) 1
  have h2 := dz_mul_at2 (differentiableAt_const c) (diffAt_pow_z1 a z) 1
  have hc0 : dz 1 (fun _ : Cn 2 => c) z = 0 := by simp [dz, dzDir]
  change dz 1 (fun w : Cn 2 => (c * (w 1) ^ a) * conj (w 1) ^ b) z = _
  rw [h1, h2, hc0, dz_pow_z1, dz_pow_cz1]
  cases a with
  | zero => simp [cm1]
  | succ a' =>
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, cm1]
    ring

theorem dzbar_cm1_one (c : ℂ) (a b : ℕ) :
    dzbar 1 (cm1 c a b) = if b = 0 then cm1 0 0 0 else cm1 (c * (b : ℂ)) a (b - 1) := by
  funext z
  have h1 := dzbar_mul_at2 (diffAt_const_mul_pow_z1 c a z) (diffAt_pow_cz1 b z) 1
  have h2 := dzbar_mul_at2 (differentiableAt_const c) (diffAt_pow_z1 a z) 1
  have hc0 : dzbar 1 (fun _ : Cn 2 => c) z = 0 := by simp [dzbar, dzbarDir]
  change dzbar 1 (fun w : Cn 2 => (c * (w 1) ^ a) * conj (w 1) ^ b) z = _
  rw [h1, h2, hc0, dzbar_pow_z1, dzbar_pow_cz1]
  cases b with
  | zero => simp [cm1]
  | succ b' =>
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, cm1]
    ring

private theorem iter_dzDir0_cm1 : ∀ (m : ℕ) (c : ℂ) (a b : ℕ),
    (dzDir (Cn.e (0 : Fin 2)))^[m] (cm1 c a b) = if m = 0 then cm1 c a b else cm1 0 0 0
  | 0, c, a, b => rfl
  | m + 1, c, a, b => by
    rw [Function.iterate_succ_apply]
    have hdz : dzDir (Cn.e (0 : Fin 2)) (cm1 c a b) = dz 0 (cm1 c a b) := rfl
    rw [hdz, dz_cm1_zero, iter_dzDir0_cm1 m 0 0 0]
    by_cases hm : m = 0 <;> simp [hm]

private theorem iter_dzbarDir0_cm1 : ∀ (m : ℕ) (c : ℂ) (a b : ℕ),
    (dzbarDir (Cn.e (0 : Fin 2)))^[m] (cm1 c a b) = if m = 0 then cm1 c a b else cm1 0 0 0
  | 0, c, a, b => rfl
  | m + 1, c, a, b => by
    rw [Function.iterate_succ_apply]
    have hdzb : dzbarDir (Cn.e (0 : Fin 2)) (cm1 c a b) = dzbar 0 (cm1 c a b) := rfl
    rw [hdzb, dzbar_cm1_zero, iter_dzbarDir0_cm1 m 0 0 0]
    by_cases hm : m = 0 <;> simp [hm]

private theorem iter_dzDir1_cm1 : ∀ (m : ℕ) (c : ℂ) (a b : ℕ),
    ∃ (c' : ℂ) (a' : ℕ),
      (dzDir (Cn.e (1 : Fin 2)))^[m] (cm1 c a b) = cm1 c' a' b ∧
      ‖c'‖ ≤ ‖c‖ * (a.factorial : ℝ) ∧
      (m ≤ a → a' = a - m) ∧
      (a < m → c' = 0)
  | 0, c, a, b =>
    ⟨c, a, rfl, by
      calc ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * (a.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_pos a) (norm_nonneg c),
      fun _ => (Nat.sub_zero a).symm, fun h => by omega⟩
  | m + 1, c, 0, b => by
    rw [Function.iterate_succ_apply]
    have hdz : dzDir (Cn.e (1 : Fin 2)) (cm1 c 0 b) = dz 1 (cm1 c 0 b) := rfl
    rw [hdz, dz_cm1_one]
    simp only [↓reduceIte]
    obtain ⟨c', a', heq, hnorm, _, _⟩ := iter_dzDir1_cm1 m 0 0 0
    have hc'0 : c' = 0 := le_antisymm (by simpa using hnorm) (norm_nonneg c') |> norm_eq_zero.mp
    subst hc'0
    refine ⟨0, 0, ?_, by simp only [norm_zero]; positivity, fun h => by omega, fun _ => rfl⟩
    rw [heq, cm1_zero_coeff, cm1_zero_coeff]
  | m + 1, c, a + 1, b => by
    rw [Function.iterate_succ_apply]
    have hdz : dzDir (Cn.e (1 : Fin 2)) (cm1 c (a + 1) b) = dz 1 (cm1 c (a + 1) b) := rfl
    rw [hdz, dz_cm1_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨c', a', heq, hnorm, hsub, hgt⟩ := iter_dzDir1_cm1 m (c * ((a + 1 : ℕ) : ℂ)) a b
    refine ⟨c', a', heq, ?_, fun hm => by have := hsub (by omega); omega,
      fun hm => hgt (by omega)⟩
    calc ‖c'‖ ≤ ‖c * ((a + 1 : ℕ) : ℂ)‖ * (a.factorial : ℝ) := hnorm
      _ = ‖c‖ * (((a + 1).factorial : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
          ring

private theorem iter_dzbarDir1_cm1 : ∀ (m : ℕ) (c : ℂ) (a b : ℕ),
    ∃ (c' : ℂ) (b' : ℕ),
      (dzbarDir (Cn.e (1 : Fin 2)))^[m] (cm1 c a b) = cm1 c' a b' ∧
      ‖c'‖ ≤ ‖c‖ * (b.factorial : ℝ) ∧
      (m ≤ b → b' = b - m) ∧
      (b < m → c' = 0)
  | 0, c, a, b =>
    ⟨c, b, rfl, by
      calc ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * (b.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_pos b) (norm_nonneg c),
      fun _ => (Nat.sub_zero b).symm, fun h => by omega⟩
  | m + 1, c, a, 0 => by
    rw [Function.iterate_succ_apply]
    have hdzb : dzbarDir (Cn.e (1 : Fin 2)) (cm1 c a 0) = dzbar 1 (cm1 c a 0) := rfl
    rw [hdzb, dzbar_cm1_one]
    simp only [↓reduceIte]
    obtain ⟨c', b', heq, hnorm, _, _⟩ := iter_dzbarDir1_cm1 m 0 0 0
    have hc'0 : c' = 0 := le_antisymm (by simpa using hnorm) (norm_nonneg c') |> norm_eq_zero.mp
    subst hc'0
    refine ⟨0, 0, ?_, by simp only [norm_zero]; positivity, fun h => by omega, fun _ => rfl⟩
    rw [heq, cm1_zero_coeff, cm1_zero_coeff]
  | m + 1, c, a, b + 1 => by
    rw [Function.iterate_succ_apply]
    have hdzb : dzbarDir (Cn.e (1 : Fin 2)) (cm1 c a (b + 1)) = dzbar 1 (cm1 c a (b + 1)) := rfl
    rw [hdzb, dzbar_cm1_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨c', b', heq, hnorm, hsub, hgt⟩ := iter_dzbarDir1_cm1 m (c * ((b + 1 : ℕ) : ℂ)) a b
    refine ⟨c', b', heq, ?_, fun hm => by have := hsub (by omega); omega,
      fun hm => hgt (by omega)⟩
    calc ‖c'‖ ≤ ‖c * ((b + 1 : ℕ) : ℂ)‖ * (b.factorial : ℝ) := hnorm
      _ = ‖c‖ * (((b + 1).factorial : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
          ring

/-- Complete Wirtinger multi-index bound and origin-vanishing theorem for `cm1 c a b`. -/
theorem wirt_cm1_props (α β : Fin 2 → ℕ) (c : ℂ) (a b : ℕ) :
    (∀ z ∈ unitPolydisc 2, ‖wirt α β (cm1 c a b) z‖ ≤ ‖c‖ * (a.factorial : ℝ) * (b.factorial : ℝ)) ∧
    ((α 0 ≠ 0 ∨ β 0 ≠ 0 ∨ α 1 ≠ a ∨ β 1 ≠ b) → wirt α β (cm1 c a b) 0 = 0) := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  obtain ⟨c₁, b', hb1, hnorm₁, hb_sub, hb_gt⟩ := iter_dzbarDir1_cm1 (β 1) c a b
  obtain ⟨c₂, a', ha1, hnorm₂, ha_sub, ha_gt⟩ :=
    iter_dzDir1_cm1 (α 1) (if β 0 = 0 then c₁ else 0) (if β 0 = 0 then a else 0)
      (if β 0 = 0 then b' else 0)
  have hwirt_eq : wirt α β (cm1 c a b) =
      if α 0 = 0 then cm1 c₂ a' (if β 0 = 0 then b' else 0) else cm1 0 0 0 := by
    simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
    rw [hb1, iter_dzbarDir0_cm1]
    have hmid : (if β 0 = 0 then cm1 c₁ a b' else cm1 0 0 0) =
        cm1 (if β 0 = 0 then c₁ else 0) (if β 0 = 0 then a else 0)
          (if β 0 = 0 then b' else 0) := by
      by_cases hb0 : β 0 = 0 <;> simp [hb0]
    rw [hmid, ha1, iter_dzDir0_cm1]
  have hc₂_le : ‖c₂‖ ≤ ‖c‖ * (a.factorial : ℝ) * (b.factorial : ℝ) := by
    by_cases hb0 : β 0 = 0
    · simp only [hb0, ↓reduceIte] at hnorm₂
      calc ‖c₂‖ ≤ ‖c₁‖ * (a.factorial : ℝ) := hnorm₂
        _ ≤ (‖c‖ * (b.factorial : ℝ)) * (a.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hnorm₁ (by positivity)
        _ = ‖c‖ * (a.factorial : ℝ) * (b.factorial : ℝ) := by ring
    · simp only [hb0, ↓reduceIte, norm_zero, zero_mul] at hnorm₂
      calc ‖c₂‖ ≤ 0 := hnorm₂
        _ ≤ ‖c‖ * (a.factorial : ℝ) * (b.factorial : ℝ) := by positivity
  refine ⟨fun z hz => ?_, fun hcond => ?_⟩
  · rw [hwirt_eq]
    by_cases hα0 : α 0 = 0
    · simp only [hα0, ↓reduceIte, cm1, norm_mul, norm_pow, RCLike.norm_conj]
      have hz1 : ‖z 1‖ ≤ 1 := (hz 1).le
      have hp1 : ‖z 1‖ ^ a' ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      have hp2 : ‖z 1‖ ^ (if β 0 = 0 then b' else 0) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      calc ‖c₂‖ * ‖z 1‖ ^ a' * ‖z 1‖ ^ (if β 0 = 0 then b' else 0)
          ≤ ‖c₂‖ * 1 * 1 := by gcongr
        _ = ‖c₂‖ := by ring
        _ ≤ ‖c‖ * (a.factorial : ℝ) * (b.factorial : ℝ) := hc₂_le
    · simp only [hα0, ↓reduceIte, cm1_zero_coeff, Pi.zero_apply, norm_zero]
      positivity
  · rw [hwirt_eq]
    by_cases hα0 : α 0 = 0
    · simp only [hα0, ↓reduceIte]
      by_cases hβ0 : β 0 = 0
      · simp only [hβ0, ↓reduceIte] at ha_sub ha_gt hnorm₂ ⊢
        rcases hcond with h1 | h2 | h3 | h4
        · exact False.elim (h1 hα0)
        · exact False.elim (h2 hβ0)
        · rcases lt_trichotomy (α 1) a with hlt | heq | hgt_a
          · have ha'_pos : 0 < a' := by have := ha_sub hlt.le; omega
            simp [cm1, zero_pow ha'_pos.ne']
          · exact False.elim (h3 heq)
          · simp [cm1, ha_gt hgt_a]
        · rcases lt_trichotomy (β 1) b with hlt | heq | hgt_b
          · have hb'_pos : 0 < b' := by have := hb_sub hlt.le; omega
            simp [cm1, zero_pow hb'_pos.ne']
          · exact False.elim (h4 heq)
          · have hc₁0 : c₁ = 0 := hb_gt hgt_b
            have hc₂0 : c₂ = 0 := by
              rw [hc₁0] at hnorm₂
              exact norm_eq_zero.mp (le_antisymm (by simpa using hnorm₂) (norm_nonneg c₂))
            simp [cm1, hc₂0]
      · have hc₂0 : c₂ = 0 := by
          simp only [hβ0, ↓reduceIte, norm_zero, zero_mul] at hnorm₂
          exact norm_eq_zero.mp (le_antisymm hnorm₂ (norm_nonneg c₂))
        simp [cm1, hc₂0]
    · simp [hα0]

@[simp] private theorem cplx_zero_fn : cplx (fun _ : Cn 2 => (0 : ℝ)) = 0 := rfl

@[simp] private theorem dz_zero_fn (j : Fin 2) : dz j (0 : Cn 2 → ℂ) = 0 := by
  funext z; simp [dz, dzDir]

@[simp] private theorem dzbar_zero_fn (j : Fin 2) : dzbar j (0 : Cn 2 → ℂ) = 0 := by
  funext z; simp [dzbar, dzbarDir]

@[simp] private theorem wirt_zero_fn (α β : Fin 2 → ℕ) : wirt α β (0 : Cn 2 → ℂ) = 0 := by
  have hdz : ∀ (v : Cn 2) (m : ℕ), (dzDir v)^[m] (0 : Cn 2 → ℂ) = 0 := by
    intro v m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [dzDir]
  have hdzb : ∀ (v : Cn 2) (m : ℕ), (dzbarDir v)^[m] (0 : Cn 2 → ℂ) = 0 := by
    intro v m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [dzbarDir]
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil, hdzb, hdz]

private theorem norm_sq_z1_eq_re_cm1 (z : Cn 2) : ‖z 1‖ ^ 2 = (cm1 1 1 1 z).re := by
  have h : cm1 1 1 1 z = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [cm1, one_mul, pow_one, pow_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]

/-- For any `α, β : Fin 2 → ℕ` with `α 0 = 0` and `β 0 = 0`, the `(α, β)`-Wirtinger derivative of
`2 Re z_1 + cm1 c a b z` at `0` equals that of `cm1 c a b` at `0`. -/
private theorem wirt_two_re_add_cm1_at_zero {α β : Fin 2 → ℕ}
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (c : ℂ) (a b : ℕ) :
    wirt α β (fun z : Cn 2 => (2 * (z 0).re : ℂ) + cm1 c a b z) 0 =
      wirt α β (cm1 c a b) 0 := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hcplx : (fun z : Cn 2 => (2 * (z 0).re : ℂ)) = fun z => z 0 + conj (z 0) := by
    funext z
    have h1 : (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0) := by
      rw [Complex.add_conj]; push_cast; ring
    simpa using h1
  have hdz1_step : dzDir (Cn.e (1 : Fin 2)) (fun z : Cn 2 => (2 * (z 0).re : ℂ) + cm1 c a b z) =
      dzDir (Cn.e (1 : Fin 2)) (cm1 c a b) := by
    funext z
    change dz 1 (fun w : Cn 2 => (2 * (w 0).re : ℂ) + cm1 c a b w) z = dz 1 (cm1 c a b) z
    have hsum : (fun w : Cn 2 => (2 * (w 0).re : ℂ) + cm1 c a b w) =
        fun w => (w 0 + conj (w 0)) + cm1 c a b w :=
      funext fun w => congrArg (· + cm1 c a b w) (congrFun hcplx w)
    rw [hsum, dz_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 c a b z) 1,
      dz_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) 1,
      Sanity.dz_coord, dz_conj_coord2]
    simp
  have hdzb1_step : dzbarDir (Cn.e (1 : Fin 2)) (fun z : Cn 2 => (2 * (z 0).re : ℂ) + cm1 c a b z) =
      dzbarDir (Cn.e (1 : Fin 2)) (cm1 c a b) := by
    funext z
    change dzbar 1 (fun w : Cn 2 => (2 * (w 0).re : ℂ) + cm1 c a b w) z = dzbar 1 (cm1 c a b) z
    have hsum : (fun w : Cn 2 => (2 * (w 0).re : ℂ) + cm1 c a b w) =
        fun w => (w 0 + conj (w 0)) + cm1 c a b w :=
      funext fun w => congrArg (· + cm1 c a b w) (congrFun hcplx w)
    rw [hsum, dzbar_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 c a b z) 1,
      dzbar_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) 1,
      Sanity.dzbar_coord, dzbar_conj_coord2]
    simp
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
    hα0, hβ0, Function.iterate_zero, id_eq]
  cases hβ1 : β 1 with
  | succ m =>
    rw [Function.iterate_succ_apply,
      Function.iterate_succ_apply (f := dzbarDir (Cn.e (1 : Fin 2))) m (cm1 c a b),
      hdzb1_step]
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases hα1 : α 1 with
    | succ m =>
      rw [Function.iterate_succ_apply,
        Function.iterate_succ_apply (f := dzDir (Cn.e (1 : Fin 2))) m (cm1 c a b),
        hdz1_step]
    | zero =>
      simp

/-! ## 3. Model Siegel hypersurface and standing data (`siegelStanding`) -/

/-- Siegel model defining function `r(z_1, z_2) = 2 Re z_1 + ‖z_2‖²` on `ℂ²`. -/
noncomputable def siegelR (z : Cn 2) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 2

/-- Siegel model domain `Ω = {z ∈ ℂ² : 2 Re z_1 + ‖z_2‖² < 0}`. -/
def siegelOmega : Set (Cn 2) :=
  {z : Cn 2 | siegelR z < 0}

theorem cplx_siegelR (z : Cn 2) :
    cplx siegelR z = z 0 + conj (z 0) + cm1 1 1 1 z := by
  simp only [cplx, siegelR, cm1, pow_one, one_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h1 : (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0) := by
    rw [Complex.add_conj]; push_cast; ring
  have h2 : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2]

theorem dz_siegelR (k : Fin 2) (z : Cn 2) :
    dz k (cplx siegelR) z = if k = 0 then 1 else conj (z 1) := by
  have heq : cplx siegelR = fun w : Cn 2 => (w 0 + conj (w 0)) + cm1 1 1 1 w :=
    funext cplx_siegelR
  rw [heq, dz_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 1 1 1 z) k,
    dz_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) k,
    Sanity.dz_coord, dz_conj_coord2]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [dz_cm1_zero]; simp [cm1]
  · rw [dz_cm1_one]; simp [cm1]

theorem dzbar_siegelR (k : Fin 2) (z : Cn 2) :
    dzbar k (cplx siegelR) z = if k = 0 then 1 else z 1 := by
  have heq : cplx siegelR = fun w : Cn 2 => (w 0 + conj (w 0)) + cm1 1 1 1 w :=
    funext cplx_siegelR
  rw [heq, dzbar_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 1 1 1 z) k,
    dzbar_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) k,
    Sanity.dzbar_coord, dzbar_conj_coord2]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [dzbar_cm1_zero]; simp [cm1]
  · rw [dzbar_cm1_one]; simp [cm1]

theorem dz_dzbar_siegelR (j k : Fin 2) (z : Cn 2) :
    dz j (dzbar k (cplx siegelR)) z = if j = 1 ∧ k = 1 then 1 else 0 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hb0 : dzbar 0 (cplx siegelR) = fun _ => 1 := funext fun w => by simp [dzbar_siegelR]
    rw [hb0]; simp [dz, dzDir]
  · have hb1 : dzbar 1 (cplx siegelR) = fun w : Cn 2 => w 1 := funext fun w => by simp [dzbar_siegelR]
    rw [hb1, Sanity.dz_coord]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

theorem contDiff_siegelR : ContDiff ℝ ∞ siegelR := by
  have h0 : ContDiff ℝ ∞ (fun z : Cn 2 => (z 0).re) :=
    Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have h1 : ContDiff ℝ ∞ (fun z : Cn 2 => ‖z 1‖ ^ 2) := by
    have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (cm1 1 1 1 z).re :=
      funext norm_sq_z1_eq_re_cm1
    rw [heq]
    exact Complex.reCLM.contDiff.comp (contDiff_cm1 1 1 1)
  exact (contDiff_const.mul h0).add h1

private theorem fderiv_cplx_of_contDiff {g : Cn 2 → ℝ} (hg : ContDiff ℝ ∞ g) (z : Cn 2) :
    fderiv ℝ (cplx g) z = Complex.ofRealCLM.comp (fderiv ℝ g z) := by
  have hd : DifferentiableAt ℝ g z := hg.differentiable (by simp) z
  exact (Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv

private theorem fderiv_zero_of_cplx_eq_cm1 {g : Cn 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    {c : ℂ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcplx : cplx g = cm1 c a b) :
    fderiv ℝ g 0 = 0 := by
  have hd0 : dzDir (Cn.e (0 : Fin 2)) (cm1 c a b) 0 = 0 := by
    change dz 0 (cm1 c a b) 0 = 0; rw [dz_cm1_zero]; simp
  have hd1 : dzDir (Cn.e (1 : Fin 2)) (cm1 c a b) 0 = 0 := by
    change dz 1 (cm1 c a b) 0 = 0
    rw [dz_cm1_one]
    by_cases ha0 : a = 0
    · omega
    · simp [ha0, cm1, zero_pow (by omega : b ≠ 0)]
  have hdb0 : dzbarDir (Cn.e (0 : Fin 2)) (cm1 c a b) 0 = 0 := by
    change dzbar 0 (cm1 c a b) 0 = 0; rw [dzbar_cm1_zero]; simp
  have hdb1 : dzbarDir (Cn.e (1 : Fin 2)) (cm1 c a b) 0 = 0 := by
    change dzbar 1 (cm1 c a b) 0 = 0
    rw [dzbar_cm1_one]
    by_cases hb0 : b = 0
    · omega
    · simp [hb0, cm1, zero_pow (by omega : a ≠ 0)]
  ext v
  have hre : fderiv ℝ g 0 v = (fderiv ℝ (cplx g) 0 v).re := by
    have hv := congrArg (fun L : Cn 2 →L[ℝ] ℂ => (L v).re) (fderiv_cplx_of_contDiff hg 0)
    simpa using hv.symm
  rw [hre, ← dzDir_add_dzbarDir, hcplx, Cn.eq_sum_smul_e v]
  simp [Fin.sum_univ_two, dzDir_add_dir, dzDir_smul_dir, dzbarDir_add_dir, dzbarDir_smul_dir,
    hd0, hd1, hdb0, hdb1]

theorem isDefiningOn_siegel : IsDefiningOn siegelOmega Set.univ siegelR where
  isOpen := isOpen_univ
  smooth := contDiff_siegelR.contDiffOn
  dr_ne z _ := by
    intro hf0
    have hdz0 : dz 0 (cplx siegelR) z = 0 := by
      have hc : fderiv ℝ (cplx siegelR) z = 0 := by
        rw [fderiv_cplx_of_contDiff contDiff_siegelR z, hf0]; ext w; simp
      simp [dz, dzDir, hc]
    rw [dz_siegelR] at hdz0
    simp at hdz0
  mem_iff _ _ := Iff.rfl

theorem leviPscOn_siegel : LeviPscOn siegelR Set.univ := by
  intro z _ _ ξ _
  have h : leviAt (cplx siegelR) z ξ ξ = ((‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [leviAt_def]
    simp [Fin.sum_univ_two, dz_dzbar_siegelR, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]
  exact sq_nonneg _

/-- Standing data on the Siegel hypersurface instantiated directly with `W7a.T0` and `W7a.T`. -/
noncomputable def siegelStanding : StandingData 2 :=
  StandingData.mkOfEqZero
    (W7a.T0Params.of_Dq notation_two_one siegelR 0)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    isDefiningOn_siegel
    leviPscOn_siegel
    (Set.mem_univ (0 : Cn 2))
    (by simp [siegelR])

@[simp] private theorem siegelStanding_q : siegelStanding.q = 1 := rfl
@[simp] private theorem siegelStanding_U₀ : siegelStanding.U₀ = Set.univ := rfl
@[simp] private theorem siegelStanding_r : siegelStanding.r = siegelR := rfl
@[simp] private theorem siegelStanding_z₀' : siegelStanding.z₀' = 0 := rfl

/-! ## 4. Non-vacuous System 1: `siegelSysRank0` (`p = 0, v = 1`, exercising Clause (iv)) -/

/-- Rank-`0`, dimension-`1` approximate boundary system on `siegelStanding` (`v = 1 ≤ n - q = 1`,
so repaired clause (iv) on the coordinate tail `1`-disc `M^1_η` is non-vacuously active). -/
noncomputable def siegelSysRank0 :
    ApproxBoundarySystem siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 0 1 where
  rSys := fun _ => siegelR
  L := fun _ => 0
  hpv := le_rfl
  hvn := by decide
  smooth_r1 := contDiff_siegelR.contDiffOn
  smooth_rk := fun k hk1 hkv => by omega
  smooth_Lk := fun k hk1 hkv => by omega
  Λ := [1]
  cl_i_len := rfl
  cl_i_mem := singleton_one_mem_GammaPrime _ _ _
  cl_i_two := fun i _ h1 hp => by omega
  ψ := id
  ψInv := id
  κ := 1
  cl_ii_hol_ψ := differentiable_id
  cl_ii_hol_ψInv := differentiable_id
  cl_ii_leftInv := fun _ => rfl
  cl_ii_rightInv := fun _ => rfl
  cl_ii_origin := rfl
  cl_ii_mapsTo := fun _ _ => by simp
  cl_ii_κ_pos := zero_lt_one
  cl_ii_r1 := fun z _ => by simp
  M := fun _ => 1
  cl_iii_a := ⟨Real.rpow_le_one (siegelStanding.delta_pos _).le
      (siegelStanding.delta_lt_one _).le (by norm_num), fun _ => le_rfl⟩
  cl_iii_b := fun _ _ => rfl
  cl_iii_c := fun _ _ _ => by simp
  cl_iii_d := fun i j z _ => by
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h]
  cl_iii_e := fun z _ => by
    have hJ : Catlin.holJacMatrix (id : Cn 2 → Cn 2) z = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Catlin.holJacMatrix_apply]
      dsimp only [id]
      rw [Sanity.dz_coord, Matrix.one_apply]
    rw [hJ, Matrix.det_one]
    simp
  cl_iv := by
    intro _ η hη
    obtain ⟨hη_pos, hη_le⟩ := hη
    have hd_pos : 0 < siegelStanding.delta (seqPlus siegelStanding.T [1]) :=
      siegelStanding.delta_pos _
    have hd_lt : siegelStanding.delta (seqPlus siegelStanding.T [1]) < 1 :=
      siegelStanding.delta_lt_one _
    have hT0v_pos : 0 < ((siegelStanding.T₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos siegelStanding.T₀
    have hη_lt_one : η < 1 := by
      have hrpow_lt :
          Real.rpow (siegelStanding.delta (seqPlus siegelStanding.T [1]))
            (((siegelStanding.T₀ + 1 : ℕ) : ℝ)⁻¹) < 1 :=
        Real.rpow_lt_one hd_pos.le hd_lt (inv_pos.mpr hT0v_pos)
      exact lt_of_le_of_lt hη_le hrpow_lt
    have hbdd : BddAbove ((fun z => |siegelR z|) '' tailDisc 2 1 η) := by
      refine ⟨4, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzu : z ∈ unitPolydisc 2 := tailDisc_subset_unitPolydisc hη_pos hη_lt_one.le hz
      have hz0 : |(z 0).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hzu 0).le
      have hz1 : ‖z 1‖ ≤ 1 := (hzu 1).le
      have hsq : ‖z 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      have hre2 : |2 * (z 0).re| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsq_abs : |‖z 1‖ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact hsq
      calc |siegelR z| = |2 * (z 0).re + ‖z 1‖ ^ 2| := rfl
        _ ≤ |2 * (z 0).re| + |‖z 1‖ ^ 2| := abs_add_le _ _
        _ ≤ 2 + 1 := add_le_add hre2 hsq_abs
        _ ≤ 4 := by norm_num
    have hsq_le : η ^ 2 ≤ sSup ((fun z => |siegelR z|) '' tailDisc 2 1 η) := by
      refine le_of_forall_lt fun c hc => ?_
      set mid : ℝ := (max 0 c + η ^ 2) / 2
      have hmid_pos : 0 < mid := by
        have h0 : 0 ≤ max 0 c := le_max_left 0 c
        have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη_pos
        dsimp [mid]; linarith
      have hmid_lt : mid < η ^ 2 := by
        have hmax_lt : max 0 c < η ^ 2 := max_lt (sq_pos_of_pos hη_pos) hc
        dsimp [mid]; linarith
      have hc_lt_mid : c < mid := by
        have hc_le : c ≤ max 0 c := le_max_right 0 c
        dsimp [mid]; linarith
      let zc : Cn 2 := Cn.mk ![0, (Real.sqrt mid : ℂ)]
      have hzc_mem : zc ∈ tailDisc 2 1 η := by
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by omega
          subst hj0; simp [zc]
        · simp [Fin.sum_univ_two, zc, Real.sq_sqrt hmid_pos.le, hmid_lt]
      have hzc_val : |siegelR zc| = mid := by
        simp [siegelR, zc, Real.sq_sqrt hmid_pos.le, abs_of_pos hmid_pos]
      have hle_sup : |siegelR zc| ≤ sSup ((fun z => |siegelR z|) '' tailDisc 2 1 η) :=
        le_csSup hbdd ⟨zc, hzc_mem, rfl⟩
      rw [hzc_val] at hle_sup
      exact lt_of_lt_of_le hc_lt_mid hle_sup
    have h2le : 2 ≤ siegelStanding.T₀ + 1 := by
      have := siegelStanding.one_le_T₀; omega
    exact (pow_le_pow_of_le_one hη_pos.le hη_lt_one.le h2le).trans hsq_le
  R₁ := fun z => ‖z 1‖ ^ 2
  cl_v_smooth := by
    have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (cm1 1 1 1 z).re :=
      funext norm_sq_z1_eq_re_cm1
    rw [heq]
    exact (Complex.reCLM.contDiff.comp (contDiff_cm1 1 1 1)).contDiffOn
  cl_v_zero := by simp
  cl_v_dzero := by
    have hcplx_eq : (cplx fun z : Cn 2 => ‖z 1‖ ^ 2) = cm1 1 1 1 := by
      funext z; simp [cplx, cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hg : ContDiff ℝ ∞ (fun z : Cn 2 => ‖z 1‖ ^ 2) := by
      have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (cm1 1 1 1 z).re :=
        funext norm_sq_z1_eq_re_cm1
      rw [heq]; exact Complex.reCLM.contDiff.comp (contDiff_cm1 1 1 1)
    exact fderiv_zero_of_cplx_eq_cm1 hg le_rfl le_rfl hcplx_eq
  cl_v_eq := fun z _ => by simp [siegelR]
  cl_v_a := fun α _ hα1 _ => by
    have hcplx_eq : (cplx fun z : Cn 2 => ‖z 1‖ ^ 2) = cm1 1 1 1 := by
      funext z; simp [cplx, cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcplx_eq]
    exact (wirt_cm1_props α 0 1 1 1).2 (Or.inr (Or.inr (Or.inr (by simp))))
  cl_v_b := fun j hj1 hjp => by omega
  cl_v_c := fun j _ hj1 hjp => by omega
  cl_v_d := fun α β z hz => by
    have hcplx_eq : (cplx fun w : Cn 2 => ‖w 1‖ ^ 2) = cm1 1 1 1 := by
      funext w; simp [cplx, cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcplx_eq]
    calc ‖wirt α β (cm1 1 1 1) z‖
        ≤ ‖(1 : ℂ)‖ * ((1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) :=
          (wirt_cm1_props α β 1 1 1).1 z hz
      _ ≤ (BoundDatum.constUnit 2 (by norm_num)).C (midxAbs α + midxAbs β) := by
          simp
  Rk := fun _ _ => 0
  cl_vi_smooth := fun k hk1 hkv => by omega
  cl_vi_eq := fun k hk1 hkv => by omega
  cl_vi_a := fun k hk1 hkv => by omega
  cl_vi_b := fun k hk1 hkv => by omega
  cl_vi_c := fun k hk1 hkv => by omega
  cl_vii := fun k _ hk1 hkv => by omega
  cl_viii_levi := fun k hk1 hkp => by omega
  cl_viii_det := fun z _ => by simp
  cl_ix_tang := fun i _ hi1 hiv => by omega
  cl_ix_orth := fun _ j hj1 hjp => by omega
  cl_x := fun α β hw => by
    have hw_sum : listWt [1] (α + β) = ((α 0 + β 0 + (α 1 + β 1) : ℕ) : ℝ) := by
      simp [listWt, Fin.sum_univ_two, listRecip]
    rw [hw_sum] at hw
    have hsum0 : α 0 + β 0 + (α 1 + β 1) = 0 := by
      have hlt1 : α 0 + β 0 + (α 1 + β 1) < 1 := by exact_mod_cast hw
      omega
    have hα0 : α = 0 := funext fun j => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
    have hβ0 : β = 0 := funext fun j => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
    subst hα0; subst hβ0
    simp only [wirt_zero, cplx, siegelR, PiLp.zero_apply, Complex.zero_re, mul_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Complex.ofReal_zero]
    exact mul_nonneg (by simp) (Real.rpow_nonneg (siegelStanding.delta_pos _).le _)
  w := fun _ => []
  useIm := fun _ => false
  cl_xi_len := fun k hk1 hkv => by omega
  cl_xi_alpha := fun k hk1 hkv => by omega
  cl_xi_beta := fun k hk1 hkv => by omega
  cl_xi_gamma := fun k hk1 hkv => by omega
  cl_xi_delta := fun k hk1 hkv => by omega
  cl_xii := fun k hk1 hkv => by omega

/-! ## 5. Non-vacuous System 2: `siegelSysRank1` (`p = 1, v = 2`, Clauses (vii)–(x)) -/

/-- Tangential Levi `(1,0)` field `L_2 = -z̄_2 ∂_{z_1} + ∂_{z_2}` for `siegelR`. -/
def siegelL2 : VField 2 :=
  fun z => Cn.mk ![-conj (z 1), 1]

/-- Vector-field family for `siegelSysRank1` (`L_2 = siegelL2` at index `1`). -/
def siegelLFam (k : Fin 2) : VField 2 :=
  if k = 1 then siegelL2 else 0

@[simp] private theorem siegelLFam_zero : siegelLFam 0 = 0 := rfl
@[simp] private theorem siegelLFam_one : siegelLFam 1 = siegelL2 := rfl

private theorem contDiff_siegelL2 : ContDiffOn ℝ ∞ siegelL2 (unitPolydisc 2) := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have heq : siegelL2.coeff 0 = cm1 (-1) 0 1 := by funext z; simp [VField.coeff, siegelL2, cm1]
    rw [heq]; exact (contDiff_cm1 (-1) 0 1).contDiffOn
  · have heq : siegelL2.coeff 1 = cm1 1 0 0 := by funext z; simp [VField.coeff, siegelL2, cm1]
    rw [heq]; exact (contDiff_cm1 1 0 0).contDiffOn

/-- Rank-`1`, dimension-`2` approximate boundary system on `siegelStanding` (`Λ = [1, 2]`),
exercising clauses (vii), (viii), (ix), and (x) non-vacuously. -/
noncomputable def siegelSysRank1 :
    ApproxBoundarySystem siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 1 2 where
  rSys := fun _ => siegelR
  L := siegelLFam
  hpv := le_rfl
  hvn := le_rfl
  smooth_r1 := contDiff_siegelR.contDiffOn
  smooth_rk := fun k hk1 hkv => by omega
  smooth_Lk := fun k hk1 hkv => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    exact contDiff_siegelL2
  Λ := [1, 2]
  cl_i_len := rfl
  cl_i_mem := by
    rw [siegelStanding_q]
    simpa using pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 2)
      (by decide) le_rfl siegelStanding.two_le_T
  cl_i_two := fun i _ h1 hp => by
    have hi1 : i = 1 := by omega
    subst hi1; rfl
  ψ := id
  ψInv := id
  κ := 1
  cl_ii_hol_ψ := differentiable_id
  cl_ii_hol_ψInv := differentiable_id
  cl_ii_leftInv := fun _ => rfl
  cl_ii_rightInv := fun _ => rfl
  cl_ii_origin := rfl
  cl_ii_mapsTo := fun _ _ => by simp
  cl_ii_κ_pos := zero_lt_one
  cl_ii_r1 := fun z _ => by simp
  M := fun _ => 1
  cl_iii_a := ⟨Real.rpow_le_one (siegelStanding.delta_pos _).le
      (siegelStanding.delta_lt_one _).le (by norm_num), fun _ => le_rfl⟩
  cl_iii_b := fun _ _ => rfl
  cl_iii_c := fun _ _ _ => by simp
  cl_iii_d := fun i j z _ => by
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h]
  cl_iii_e := fun z _ => by
    have hJ : Catlin.holJacMatrix (id : Cn 2 → Cn 2) z = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Catlin.holJacMatrix_apply]
      dsimp only [id]
      rw [Sanity.dz_coord, Matrix.one_apply]
    rw [hJ, Matrix.det_one]
    simp
  cl_iv := fun hv => by
    rw [siegelStanding_q] at hv
    omega
  R₁ := fun _ => 0
  cl_v_smooth := contDiffOn_const
  cl_v_zero := rfl
  cl_v_dzero := by simp
  cl_v_eq := fun z _ => by simp [siegelR, Fin.sum_univ_two]
  cl_v_a := fun _ _ _ _ => by simp
  cl_v_b := fun _ _ _ => by simp
  cl_v_c := fun _ _ _ _ _ _ => by simp
  cl_v_d := fun _ _ _ _ => by simp
  Rk := fun _ _ => 0
  cl_vi_smooth := fun k hk1 hkv => by omega
  cl_vi_eq := fun k hk1 hkv => by omega
  cl_vi_a := fun k hk1 hkv => by omega
  cl_vi_b := fun k hk1 hkv => by omega
  cl_vi_c := fun k hk1 hkv => by omega
  cl_vii := fun k i hk1 hkv α β z hz => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [siegelLFam_one]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : siegelL2.coeff 0 = cm1 (-1) 0 1 := by
        funext w; simp [VField.coeff, siegelL2, cm1]
      rw [heq]
      calc ‖wirt α β (cm1 (-1) 0 1) z‖
          ≤ ‖(-1 : ℂ)‖ * ((0 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) :=
            (wirt_cm1_props α β (-1) 0 1).1 z hz
        _ ≤ (BoundDatum.constUnit 2 (by norm_num)).C (midxAbs α + midxAbs β) := by simp
    · have heq : siegelL2.coeff 1 = cm1 1 0 0 := by
        funext w; simp [VField.coeff, siegelL2, cm1]
      rw [heq]
      calc ‖wirt α β (cm1 1 0 0) z‖
          ≤ ‖(1 : ℂ)‖ * ((0 : ℕ).factorial : ℝ) * ((0 : ℕ).factorial : ℝ) :=
            (wirt_cm1_props α β 1 0 0).1 z hz
        _ ≤ (BoundDatum.constUnit 2 (by norm_num)).C (midxAbs α + midxAbs β) := by simp
  cl_viii_levi := fun k hk1 hkp z _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    simp [CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two, dz_dzbar_siegelR, siegelL2]
  cl_viii_det := fun z _ => by
    have hdet : (leviSubmatrix siegelLFam 1 (by decide) z).det = 1 := by
      rw [Matrix.det_fin_one]
      simp [leviSubmatrix, VField.coeff, siegelL2]
    rw [hdet]
    simp
  cl_ix_tang := fun i k hi1 hiv hk _ z _ => by
    have hi : i = 1 := Fin.ext (by omega)
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hi; subst hk0
    simp [VField.apply_def, Fin.sum_univ_two, dz_siegelR, siegelL2]
  cl_ix_orth := fun i j hj1 hjp hi1 hiv hne => by
    have hi : i = 1 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    exact False.elim (hne (hi.trans hj.symm))
  cl_x := fun α β hw => by
    have hw_sum : listWt [1, 2] (α + β) =
        ((α 0 + β 0 : ℕ) : ℝ) + ((α 1 + β 1 : ℕ) : ℝ) / 2 := by
      simp [listWt, Fin.sum_univ_two, listRecip]
      ring
    rw [hw_sum] at hw
    have h0_zero : α 0 = 0 ∧ β 0 = 0 := by
      have : (α 0 + β 0 : ℕ) = 0 := by
        by_contra hne
        have hpos : (1 : ℝ) ≤ ((α 0 + β 0 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        have hnn : (0 : ℝ) ≤ ((α 1 + β 1 : ℕ) : ℝ) / 2 := by positivity
        linarith
      omega
    have h1_le : α 1 + β 1 ≤ 1 := by
      have h0r : ((α 0 + β 0 : ℕ) : ℝ) = 0 := by simp [h0_zero.1, h0_zero.2]
      rw [h0r, zero_add] at hw
      have hlt2 : ((α 1 + β 1 : ℕ) : ℝ) < 2 := by linarith
      have : α 1 + β 1 < 2 := by exact_mod_cast hlt2
      omega
    have hsplit_r : cplx siegelR =
        fun z : Cn 2 => (2 * (z 0).re : ℂ) + cm1 1 1 1 z := by
      funext z
      simp [cplx, siegelR, cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change ‖wirt α β (cplx siegelR) 0‖ ≤ _
    rw [hsplit_r, wirt_two_re_add_cm1_at_zero h0_zero.1 h0_zero.2,
      (wirt_cm1_props α β 1 1 1).2 (by
        by_cases ha1 : α 1 = 1
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl ha1))),
      norm_zero]
    exact mul_nonneg (by simp) (Real.rpow_nonneg (siegelStanding.delta_pos _).le _)
  w := fun _ => []
  useIm := fun _ => false
  cl_xi_len := fun k hk1 hkv => by omega
  cl_xi_alpha := fun k hk1 hkv => by omega
  cl_xi_beta := fun k hk1 hkv => by omega
  cl_xi_gamma := fun k hk1 hkv => by omega
  cl_xi_delta := fun k hk1 hkv => by omega
  cl_xii := fun k hk1 hkv => by omega

/-! ## 6. Non-vacuous System 3: `quarticSys` (`p = 0, v = 2`, Clauses (vi), (xi), (xii)) -/

/-- Finite-type quartic model `r(z_1, z_2) = 2 Re z_1 + (1/2) ‖z_2‖⁴` on `ℂ²`. -/
noncomputable def quarticR (z : Cn 2) : ℝ :=
  2 * (z 0).re + (1 / 2 : ℝ) * ‖z 1‖ ^ 4

/-- Quartic model domain `{z ∈ ℂ² : quarticR z < 0}`. -/
def quarticOmega : Set (Cn 2) :=
  {z : Cn 2 | quarticR z < 0}

theorem cplx_quarticR_eq (z : Cn 2) :
    cplx quarticR z = (2 * (z 0).re : ℂ) + cm1 (1 / 2) 2 2 z := by
  simp only [cplx, quarticR, cm1, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1
  have hsq : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ((‖z 1‖ ^ 4 : ℝ) : ℂ) = (((‖z 1‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
  rw [h4, hsq]
  ring

theorem dz_quarticR (k : Fin 2) (z : Cn 2) :
    dz k (cplx quarticR) z = if k = 0 then 1 else z 1 * conj (z 1) ^ 2 := by
  have heq : cplx quarticR = fun w : Cn 2 => (w 0 + conj (w 0)) + cm1 (1 / 2) 2 2 w := by
    funext w
    rw [cplx_quarticR_eq]
    have h1 : (2 : ℂ) * ((w 0).re : ℂ) = w 0 + conj (w 0) := by
      rw [Complex.add_conj]; push_cast; ring
    simpa using congrArg (· + cm1 (1 / 2) 2 2 w) h1
  rw [heq, dz_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 (1 / 2) 2 2 z) k,
    dz_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) k,
    Sanity.dz_coord, dz_conj_coord2]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [dz_cm1_zero]; simp [cm1]
  · rw [dz_cm1_one]; simp [cm1]

theorem dzbar_quarticR (k : Fin 2) (z : Cn 2) :
    dzbar k (cplx quarticR) z = if k = 0 then 1 else (z 1) ^ 2 * conj (z 1) := by
  have heq : cplx quarticR = fun w : Cn 2 => (w 0 + conj (w 0)) + cm1 (1 / 2) 2 2 w := by
    funext w
    rw [cplx_quarticR_eq]
    have h1 : (2 : ℂ) * ((w 0).re : ℂ) = w 0 + conj (w 0) := by
      rw [Complex.add_conj]; push_cast; ring
    simpa using congrArg (· + cm1 (1 / 2) 2 2 w) h1
  rw [heq, dzbar_add_at2 (diffAt_z0_add_cz0 z) (diffAt_cm1 (1 / 2) 2 2 z) k,
    dzbar_add_at2 (diffAt_coord2 0 z) (diffAt_conj_coord2 0 z) k,
    Sanity.dzbar_coord, dzbar_conj_coord2]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [dzbar_cm1_zero]; simp [cm1]
  · rw [dzbar_cm1_one]; simp [cm1]

theorem dz_dzbar_quarticR (j k : Fin 2) (z : Cn 2) :
    dz j (dzbar k (cplx quarticR)) z = if j = 1 ∧ k = 1 then cm1 2 1 1 z else 0 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hb0 : dzbar 0 (cplx quarticR) = fun _ => 1 := funext fun w => by simp [dzbar_quarticR]
    rw [hb0]; simp [dz, dzDir]
  · have hb1 : dzbar 1 (cplx quarticR) = cm1 1 2 1 := by
      funext w; simp [dzbar_quarticR, cm1]
    rw [hb1]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [dz_cm1_zero]; simp [cm1]
    · rw [dz_cm1_one]; simp [cm1]

theorem contDiff_quarticR : ContDiff ℝ ∞ quarticR := by
  have heq : quarticR = fun z : Cn 2 => 2 * (z 0).re + (cm1 (1 / 2) 2 2 z).re := by
    funext z
    have h := congrArg Complex.re (cplx_quarticR_eq z)
    simpa [cplx] using h
  rw [heq]
  have h0 : ContDiff ℝ ∞ (fun z : Cn 2 => (z 0).re) :=
    Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  exact (contDiff_const.mul h0).add (Complex.reCLM.contDiff.comp (contDiff_cm1 (1 / 2) 2 2))

theorem isDefiningOn_quartic : IsDefiningOn quarticOmega Set.univ quarticR where
  isOpen := isOpen_univ
  smooth := contDiff_quarticR.contDiffOn
  dr_ne z _ := by
    intro hf0
    have hdz0 : dz 0 (cplx quarticR) z = 0 := by
      have hc : fderiv ℝ (cplx quarticR) z = 0 := by
        rw [fderiv_cplx_of_contDiff contDiff_quarticR z, hf0]; ext w; simp
      simp [dz, dzDir, hc]
    rw [dz_quarticR] at hdz0
    simp at hdz0
  mem_iff _ _ := Iff.rfl

theorem leviPscOn_quartic : LeviPscOn quarticR Set.univ := by
  intro z _ _ ξ _
  have h : leviAt (cplx quarticR) z ξ ξ = ((2 * ‖z 1‖ ^ 2 * ‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [leviAt_def]
    simp only [Fin.sum_univ_two, dz_dzbar_quarticR, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
      false_and, and_false, and_self, ↓reduceIte, zero_mul, zero_add, cm1, pow_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hz1 : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hξ1 : ξ 1 * conj (ξ 1) = ((‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc 2 * z 1 * conj (z 1) * ξ 1 * conj (ξ 1)
        = 2 * (z 1 * conj (z 1)) * (ξ 1 * conj (ξ 1)) := by ring
      _ = 2 * ((‖z 1‖ ^ 2 : ℝ) : ℂ) * ((‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by rw [hz1, hξ1]
  rw [h, Complex.ofReal_re]
  positivity

/-- Standing data for the quartic model with `T₀ = 2`, `T = 4`, `δ₀ = 1/2`. -/
noncomputable def quarticStanding : StandingData 2 :=
  StandingData.mkOfEqZero
    (⟨notation_two_one, by decide, rfl⟩ : W7a.T0Params 2 1 2 4)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    isDefiningOn_quartic
    leviPscOn_quartic
    (Set.mem_univ (0 : Cn 2))
    (by simp [quarticR])

@[simp] private theorem quarticStanding_q : quarticStanding.q = 1 := rfl
@[simp] private theorem quarticStanding_T₀ : quarticStanding.T₀ = 2 := rfl
@[simp] private theorem quarticStanding_T : quarticStanding.T = 4 := rfl
@[simp] private theorem quarticStanding_U₀ : quarticStanding.U₀ = Set.univ := rfl
@[simp] private theorem quarticStanding_r : quarticStanding.r = quarticR := rfl
@[simp] private theorem quarticStanding_z₀' : quarticStanding.z₀' = 0 := rfl

/-- Tangential `(1,0)` field `L_2 = -z_2 z̄_2² ∂_{z_1} + ∂_{z_2}` for `quarticR`. -/
def quarticL2 : VField 2 :=
  fun z => Cn.mk ![-z 1 * conj (z 1) ^ 2, 1]

/-- Bound datum for `quarticSys` (`C_k = 4`, `C_xi = 2`, all other constants `1`). -/
def quarticBounds : BoundDatum :=
  { BoundDatum.constUnit 4 (by norm_num) with
    C_xi := 2
    one_le_C_xi := by norm_num }

@[simp] private theorem quarticBounds_C (k : ℕ) : quarticBounds.C k = 4 := rfl
@[simp] private theorem quarticBounds_C_iii : quarticBounds.C_iii = 1 := rfl
@[simp] private theorem quarticBounds_c_iii : quarticBounds.c_iii = 1 := rfl
@[simp] private theorem quarticBounds_C_ord : quarticBounds.C_ord = 1 := rfl
@[simp] private theorem quarticBounds_C_x : quarticBounds.C_x = 1 := rfl
@[simp] private theorem quarticBounds_c_viii : quarticBounds.c_viii = 1 := rfl
@[simp] private theorem quarticBounds_C_viii : quarticBounds.C_viii = 1 := rfl
@[simp] private theorem quarticBounds_c_xi : quarticBounds.c_xi = 1 := rfl
@[simp] private theorem quarticBounds_C_xi : quarticBounds.C_xi = 2 := rfl

/-- Defining word `w_2 = [(1, false), (1, true), (1, false), (1, true)]` (`[L_2, L̄_2, L_2, L̄_2]`). -/
def quarticWord : C84.Word 2 :=
  [(1, false), (1, true), (1, false), (1, true)]

/-- Function family `rSys` (`r_1 = quarticR` at `0`, `r_2 = 2 Re z_2` at `1`) for `quarticSys`. -/
noncomputable def quarticR12 (k : Fin 2) : Cn 2 → ℝ :=
  if k = 0 then quarticR else fun z => 2 * (z 1).re

@[simp] private theorem quarticR12_zero : quarticR12 0 = quarticR := rfl
@[simp] private theorem quarticR12_one : quarticR12 1 = fun z : Cn 2 => 2 * (z 1).re := rfl
@[simp] private theorem quarticR12_mk_zero {h : 0 < 2} : quarticR12 ⟨0, h⟩ = quarticR := rfl

/-- Vector-field family `L` (`L_2 = quarticL2` at `1`) for `quarticSys`. -/
def quarticLFam (k : Fin 2) : VField 2 :=
  if k = 1 then quarticL2 else 0

@[simp] private theorem quarticLFam_zero : quarticLFam 0 = 0 := rfl
@[simp] private theorem quarticLFam_one : quarticLFam 1 = quarticL2 := rfl

private theorem evalListDdbar_quartic_tail :
    C84.evalListDdbar (cplx quarticR)
      (C84.Word.realize quarticLFam quarticWord.tail) =
      cm1 2 1 0 := by
  have hrealize : C84.Word.realize quarticLFam quarticWord.tail =
      [CVField.ofBar quarticL2, CVField.ofHol quarticL2, CVField.ofBar quarticL2] := rfl
  rw [hrealize]
  have hpair : C84.evalListDdbar (cplx quarticR)
      [CVField.ofHol quarticL2, CVField.ofBar quarticL2] = cm1 2 1 1 := by
    funext z
    simp [C84.evalListDdbar, CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two,
      dz_dzbar_quarticR, quarticL2]
  change (CVField.ofBar quarticL2).apply
      (C84.evalListDdbar (cplx quarticR) [CVField.ofHol quarticL2, CVField.ofBar quarticL2]) =
    cm1 2 1 0
  rw [hpair, CVField.apply_ofBar]
  funext z
  rw [VField.applyBar_def, Fin.sum_univ_two, dzbar_cm1_zero, dzbar_cm1_one]
  simp [quarticL2, cm1]

private theorem evalListDdbar_quartic_full :
    C84.evalListDdbar (cplx quarticR)
      (C84.Word.realize quarticLFam quarticWord) =
      cm1 2 0 0 := by
  change (CVField.ofHol quarticL2).apply
      (C84.evalListDdbar (cplx quarticR)
        (C84.Word.realize quarticLFam quarticWord.tail)) =
    cm1 2 0 0
  rw [evalListDdbar_quartic_tail, CVField.apply_ofHol]
  funext z
  rw [VField.apply_def, Fin.sum_univ_two, dz_cm1_zero, dz_cm1_one]
  simp [quarticL2, cm1]

/-- Rank-`0`, dimension-`2` approximate boundary system on `quarticStanding` (`Λ = [1, 4]`),
exercising clauses (vi), (xi), and (xii) non-vacuously with `r_2(z) = 2 Re z_2`. -/
noncomputable def quarticSys :
    ApproxBoundarySystem quarticStanding quarticBounds 0 2 where
  rSys := quarticR12
  L := quarticLFam
  hpv := by decide
  hvn := le_rfl
  smooth_r1 := contDiff_quarticR.contDiffOn
  smooth_rk := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [quarticR12_one]
    exact (contDiff_const.mul (Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff))).contDiffOn
  smooth_Lk := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [quarticLFam_one, VField.contDiffOn_iff_coeff]
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : quarticL2.coeff 0 = cm1 (-1) 1 2 := by
        funext z; simp [VField.coeff, quarticL2, cm1]
      rw [heq]; exact (contDiff_cm1 (-1) 1 2).contDiffOn
    · have heq : quarticL2.coeff 1 = cm1 1 0 0 := by
        funext z; simp [VField.coeff, quarticL2, cm1]
      rw [heq]; exact (contDiff_cm1 1 0 0).contDiffOn
  Λ := [1, 4]
  cl_i_len := rfl
  cl_i_mem := by
    rw [quarticStanding_q, quarticStanding_T]
    simpa using pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 4)
      (by decide) (by decide) le_rfl
  cl_i_two := fun i _ h1 hp => by omega
  ψ := id
  ψInv := id
  κ := 1
  cl_ii_hol_ψ := differentiable_id
  cl_ii_hol_ψInv := differentiable_id
  cl_ii_leftInv := fun _ => rfl
  cl_ii_rightInv := fun _ => rfl
  cl_ii_origin := rfl
  cl_ii_mapsTo := fun _ _ => by simp
  cl_ii_κ_pos := zero_lt_one
  cl_ii_r1 := fun z _ => by simp
  M := fun _ => 1
  cl_iii_a := ⟨Real.rpow_le_one (quarticStanding.delta_pos _).le
      (quarticStanding.delta_lt_one _).le (by norm_num), fun _ => le_rfl⟩
  cl_iii_b := fun _ _ => rfl
  cl_iii_c := fun _ _ _ => by simp
  cl_iii_d := fun i j z _ => by
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h]
  cl_iii_e := fun z _ => by
    have hJ : Catlin.holJacMatrix (id : Cn 2 → Cn 2) z = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Catlin.holJacMatrix_apply]
      dsimp only [id]
      rw [Sanity.dz_coord, Matrix.one_apply]
    rw [hJ, Matrix.det_one]
    simp
  cl_iv := fun hv => by
    rw [quarticStanding_q] at hv
    omega
  R₁ := fun z => (1 / 2 : ℝ) * ‖z 1‖ ^ 4
  cl_v_smooth := by
    have heq : (fun z : Cn 2 => (1 / 2 : ℝ) * ‖z 1‖ ^ 4) = fun z => (cm1 (1 / 2) 2 2 z).re := by
      funext z
      have h := congrArg Complex.re (cplx_quarticR_eq z)
      simp only [cplx, quarticR, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at h
      linarith
    rw [heq]
    exact (Complex.reCLM.contDiff.comp (contDiff_cm1 (1 / 2) 2 2)).contDiffOn
  cl_v_zero := by simp
  cl_v_dzero := by
    have hcplx_eq : (cplx fun z : Cn 2 => (1 / 2 : ℝ) * ‖z 1‖ ^ 4) = cm1 (1 / 2) 2 2 := by
      funext z
      have h := cplx_quarticR_eq z
      simp only [cplx, quarticR, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at h ⊢
      linear_combination h
    have hg : ContDiff ℝ ∞ (fun z : Cn 2 => (1 / 2 : ℝ) * ‖z 1‖ ^ 4) := by
      have heq : (fun z : Cn 2 => (1 / 2 : ℝ) * ‖z 1‖ ^ 4) = fun z => (cm1 (1 / 2) 2 2 z).re := by
        funext z
        have h := congrArg Complex.re (cplx_quarticR_eq z)
        simp only [cplx, quarticR, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at h
        linarith
      rw [heq]; exact Complex.reCLM.contDiff.comp (contDiff_cm1 (1 / 2) 2 2)
    exact fderiv_zero_of_cplx_eq_cm1 hg (by decide) (by decide) hcplx_eq
  cl_v_eq := fun z _ => by simp [quarticR]
  cl_v_a := fun α _ _ _ => by
    have hcplx_eq : (cplx fun z : Cn 2 => (1 / 2 : ℝ) * ‖z 1‖ ^ 4) = cm1 (1 / 2) 2 2 := by
      funext z
      have h := cplx_quarticR_eq z
      simp only [cplx, quarticR, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at h ⊢
      linear_combination h
    rw [hcplx_eq]
    exact (wirt_cm1_props α 0 (1 / 2) 2 2).2 (Or.inr (Or.inr (Or.inr (by simp))))
  cl_v_b := fun _ hj1 hjp => by omega
  cl_v_c := fun _ _ hj1 hjp => by omega
  cl_v_d := fun α β z hz => by
    have hcplx_eq : (cplx fun w : Cn 2 => (1 / 2 : ℝ) * ‖w 1‖ ^ 4) = cm1 (1 / 2) 2 2 := by
      funext w
      have h := cplx_quarticR_eq w
      simp only [cplx, quarticR, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at h ⊢
      linear_combination h
    rw [hcplx_eq]
    calc ‖wirt α β (cm1 (1 / 2) 2 2) z‖
        ≤ ‖(1 / 2 : ℂ)‖ * ((2 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ) :=
          (wirt_cm1_props α β (1 / 2) 2 2).1 z hz
      _ ≤ quarticBounds.C (midxAbs α + midxAbs β) := by
          simp only [quarticBounds_C]
          norm_num
  Rk := fun _ _ => 0
  cl_vi_smooth := fun _ _ _ => contDiffOn_const
  cl_vi_eq := fun k hk1 _ z _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk; simp
  cl_vi_a := fun _ _ _ _ _ _ _ => by simp
  cl_vi_b := fun _ _ _ => by simp
  cl_vi_c := fun _ _ _ _ _ _ _ => by simp
  cl_vii := fun k i hk1 _ α β z hz => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [quarticLFam_one]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : quarticL2.coeff 0 = cm1 (-1) 1 2 := by
        funext w; simp [VField.coeff, quarticL2, cm1]
      rw [heq]
      calc ‖wirt α β (cm1 (-1) 1 2) z‖
          ≤ ‖(-1 : ℂ)‖ * ((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ) :=
            (wirt_cm1_props α β (-1) 1 2).1 z hz
        _ ≤ quarticBounds.C (midxAbs α + midxAbs β) := by
          simp only [quarticBounds_C]
          norm_num
    · have heq : quarticL2.coeff 1 = cm1 1 0 0 := by
        funext w; simp [VField.coeff, quarticL2, cm1]
      rw [heq]
      calc ‖wirt α β (cm1 1 0 0) z‖
          ≤ ‖(1 : ℂ)‖ * ((0 : ℕ).factorial : ℝ) * ((0 : ℕ).factorial : ℝ) :=
            (wirt_cm1_props α β 1 0 0).1 z hz
        _ ≤ quarticBounds.C (midxAbs α + midxAbs β) := by
          simp only [quarticBounds_C]
          norm_num
  cl_viii_levi := fun _ hk1 hkp => by omega
  cl_viii_det := fun _ _ => by simp
  cl_ix_tang := fun i k hi1 _ hk hlt z _ => by
    have hi : i = 1 := Fin.ext (by omega)
    subst hi
    rcases hk with hk0 | ⟨hk1, _⟩
    · have hkeq : k = 0 := Fin.ext hk0
      subst hkeq
      have h0 : dz 0 (cplx quarticR) z = 1 := by simp [dz_quarticR]
      have h1 : dz 1 (cplx quarticR) z = z 1 * conj (z 1) ^ 2 := by simp [dz_quarticR]
      have hl0 : quarticL2 z 0 = -z 1 * conj (z 1) ^ 2 := by simp [quarticL2]
      have hl1 : quarticL2 z 1 = 1 := by simp [quarticL2]
      rw [quarticLFam_one, quarticR12_zero, VField.apply_def, Fin.sum_univ_two, h0, h1, hl0, hl1]
      ring
    · have hkeq : k = 1 := Fin.ext (by omega)
      subst hkeq
      exact False.elim (lt_irrefl _ hlt)
  cl_ix_orth := fun _ _ hj1 hjp => by omega
  cl_x := fun α β hw => by
    have hw_sum : listWt [1, 4] (α + β) =
        ((α 0 + β 0 : ℕ) : ℝ) + ((α 1 + β 1 : ℕ) : ℝ) / 4 := by
      simp [listWt, Fin.sum_univ_two, listRecip]
      ring
    rw [hw_sum] at hw
    have h0_zero : α 0 = 0 ∧ β 0 = 0 := by
      have : (α 0 + β 0 : ℕ) = 0 := by
        by_contra hne
        have hpos : (1 : ℝ) ≤ ((α 0 + β 0 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        have hnn : (0 : ℝ) ≤ ((α 1 + β 1 : ℕ) : ℝ) / 4 := by positivity
        linarith
      omega
    have h1_le : α 1 + β 1 ≤ 3 := by
      have h0r : ((α 0 + β 0 : ℕ) : ℝ) = 0 := by simp [h0_zero.1, h0_zero.2]
      rw [h0r, zero_add] at hw
      have hlt4 : ((α 1 + β 1 : ℕ) : ℝ) < 4 := by linarith
      have : α 1 + β 1 < 4 := by exact_mod_cast hlt4
      omega
    have hsplit_r : cplx quarticR =
        fun z : Cn 2 => (2 * (z 0).re : ℂ) + cm1 (1 / 2) 2 2 z :=
      funext cplx_quarticR_eq
    rw [quarticR12_mk_zero, hsplit_r, wirt_two_re_add_cm1_at_zero h0_zero.1 h0_zero.2,
      (wirt_cm1_props α β (1 / 2) 2 2).2 (by
        by_cases ha1 : α 1 = 2
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl ha1))),
      norm_zero]
    exact mul_nonneg (by simp) (Real.rpow_nonneg (quarticStanding.delta_pos _).le _)
  w := fun _ => quarticWord
  useIm := fun _ => false
  cl_xi_len := fun _ _ _ => by decide
  cl_xi_alpha := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    refine ⟨by decide, fun x hx => ?_⟩
    simp only [quarticWord, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  cl_xi_beta := fun _ _ _ => by simp [C84.Word.IsOrdered, quarticWord]
  cl_xi_gamma := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    have hcnt : quarticWord.countIdx 1 = 4 := by decide
    refine ⟨by omega, ?_⟩
    simp [Fin.sum_univ_two, hcnt]
  cl_xi_delta := fun _ _ _ => by
    rw [quarticR12_mk_zero, evalListDdbar_quartic_full]
    simp only [quarticBounds_c_xi, quarticBounds_C_xi]
    norm_num [cm1]
  cl_xii := fun k hk1 _ z _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [quarticR12_one, quarticR12_mk_zero, evalListDdbar_quartic_tail,
      C84.realPartChoice_false]
    simp [cm1]

/-- Exercise `toOnROne`, `ApproxBoundarySystemOnR.toApproxBoundarySystem`, and `mono_boundDatum`. -/
noncomputable def siegelSysRoundTrip :
    ApproxBoundarySystem siegelStanding quarticBounds 0 1 :=
  (siegelSysRank0.toOnROne.toApproxBoundarySystem le_rfl).mono_boundDatum
    ⟨fun _ => by simp; norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by simp⟩

theorem siegelSysRoundTrip_r1_zero : siegelSysRoundTrip.r1 0 = 0 :=
  siegelSysRoundTrip.r1_zero_eq_zero

end Catlin.Sanity.W7a1
