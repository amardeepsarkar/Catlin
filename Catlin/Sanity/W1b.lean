import Mathlib
import Catlin.Sanity.W1a
import Catlin.C84.W1b.HypW

/-!
# Catlin.Sanity.W1b

Non-vacuity, multi-block, infinite-entry, positive-codimension, and rejection sanity checks for
chapter `W1b` (`Catlin.C84.HypW` and `Catlin.C84.HypWv`, blueprint convention `c84:conv:W1-W`):

1. **Siegel model hypersurface on `ℂ²` (`n = 2, p = 1, v = 2`, reusing `Catlin.Sanity.W1a`):**
   `HypW 1 weight12` and `HypWv weight12 siegelBS`.
2. **Simultaneous three-block witness on `ℂ³` (`n = 3, p = 1`):**
   `weight123 = (1, 2, 3) ∈ Γ_3` satisfies `HypW 1 weight123` with all three index blocks
   `{1}`, `{2..p+1}`, and `{p+2..n}` simultaneously non-empty, exercising `recip_add_le_five_sixths`
   (`1/2 + 1/3 = 5/6 < 1`).
3. **Positive-codimension (`p + 1 ≤ v ≤ n - 1`) finite and infinite witnesses on `ℂ²`
   (`n = 2, p = 0, v = 1`):**
   flat hyperplane `flatR1(z_1, z_2) = 2 Re z_1` (`leviRank flatR1 0 = 0`), boundary system
   `flatBS : BoundarySystem 2 Set.univ 0 0 1`, finite weight `weight13 = (1, 3) ∈ Γ_2`, and
   infinite weight `weight1Top = (1, ∞) ∈ Γ_2` (`¬ weight1Top.IsFinite`), proving both
   `HypWv weight13 flatBS` and `HypWv weight1Top flatBS`.
4. **Rejection checks:**
   * `HasBaseWeights 0 weight12 ∧ ¬ HypW 0 weight12` (`λ_2 = 2 < 3` is rejected when `p = 0`);
   * `¬ HypW 2 weight12` (`p + 1 > n` is rejected);
   * `¬ HypW 0 (⊥ : Weight 2) ∧ ¬ HypW 1 (⊥ : Weight 2)` (`(1, 1)` is rejected for all `p`);
   * `∀ (p : ℕ) (Λ : Weight 0), ¬ HypW p Λ` (`n = 0` is rejected).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.Sanity.W1a

namespace Catlin.Sanity.W1b

/-! ## 1. Siegel hypersurface on `ℂ²` (`n = 2, p = 1, v = 2`) -/

/-- `weight12 = (1, 2) ∈ Γ_2` satisfies Hypothesis `(W)` at Levi rank `p = 1`. -/
theorem hypW_weight12 : HypW 1 weight12 := by
  refine HypW.of_commutatorMultitypeV_eq_prefix siegelBS ?_ (fun h => by omega)
  rw [Weight.prefixTuple_self]
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [commutatorMultitypeV, Weight.toTuple]
  · simp [commutatorMultitypeV, commutatorEntry_of_le_p siegelBS (k := 1) le_rfl le_rfl,
      Weight.toTuple]

/-- `siegelBS : BoundarySystem 2 Set.univ 0 1 2` satisfies Hypothesis `(W_2)` with `weight12`. -/
theorem hypWv_siegelBS : HypWv weight12 siegelBS :=
  HypWv.of_mem_homogeneousSystem hypW_weight12 siegelBS_mem_HomogeneousSystem

/-! ## 2. Three-block witness `weight123 = (1, 2, 3) ∈ Γ_3` (`n = 3, p = 1`) -/

/-- The weight `Λ = (1, 2, 3) ∈ Γ_3` exercising all three index blocks of `(W)` simultaneously. -/
noncomputable def weight123 : Weight 3 where
  val := ![1, ((2 : ℝ) : WithTop ℝ), ((3 : ℝ) : WithTop ℝ)]
  one_le i := by
    fin_cases i
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · right
      refine ⟨![1, 0, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · right
      refine ⟨![0, 2, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      simp
    · right
      refine ⟨![0, 0, 3], by simp, ?_⟩
      have hIic : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hIic]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      simp
      change (3 : ℝ) * (3 : ℝ)⁻¹ = 1
      norm_num

/-- `weight123 = (1, 2, 3)` satisfies `HypW 1 weight123` with non-empty `{1}`, `{2}`, and `{3}`. -/
theorem hypW_weight123 : HypW 1 weight123 := by
  refine HypW.of_three_le_first (by decide) rfl ?_ ?_
  · intro j hj1 hjp
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    rfl
  · intro _
    exact le_rfl

/-- Exact equality `1 / λ_2 + 1 / λ_3 = 5 / 6 < 1` on `weight123`, showing sharpness of
`HypW.recip_add_le_five_sixths`. -/
theorem weight123_recip_sum :
    weight123.recip 1 + weight123.recip 2 = 5 / 6 ∧
      weight123.recip 1 + weight123.recip 2 < 1 := by
  refine ⟨?_, hypW_weight123.recip_add_lt_one (m := 1) (q := 2) le_rfl (by decide) (Or.inr le_rfl)⟩
  change wtRecip ((2 : ℝ) : WithTop ℝ) + wtRecip ((3 : ℝ) : WithTop ℝ) = 5 / 6
  rw [wtRecip_coe, wtRecip_coe]
  norm_num

/-! ## 3. Positive-codimension (`v = 1 < n = 2`) finite and infinite witnesses -/

/-- Flat hyperplane defining function `r_1(z_1, z_2) = 2 Re z_1` on `ℂ²` (`p = 0`). -/
def flatR1 (z : Cn 2) : ℝ :=
  2 * (z 0).re

theorem cplx_flatR1 (z : Cn 2) : cplx flatR1 z = z 0 + conj (z 0) := by
  simp only [cplx, flatR1, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.add_conj]
  push_cast
  ring

private theorem diffAt_coord2 (j : Fin 2) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => w j) z :=
  ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt

private theorem diffAt_conj_coord2 (j : Fin 2) (z : Cn 2) :
    DifferentiableAt ℝ (fun w : Cn 2 => conj (w j)) z :=
  Complex.conjCLE.differentiableAt.comp z (diffAt_coord2 j z)

theorem dz_flatR1 (k : Fin 2) (z : Cn 2) :
    dz k (cplx flatR1) z = if k = 0 then 1 else 0 := by
  have heq : cplx flatR1 = fun w : Cn 2 => w 0 + conj (w 0) := funext cplx_flatR1
  have hadd : dz k (fun w : Cn 2 => w 0 + conj (w 0)) z =
      dz k (fun w : Cn 2 => w 0) z + dz k (fun w : Cn 2 => conj (w 0)) z := by
    change dz k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) z = _
    simp only [dz, dzDir,
      ((diffAt_coord2 0 z).hasFDerivAt.add (diffAt_conj_coord2 0 z).hasFDerivAt).fderiv,
      add_apply]
    ring
  have hconj : dz k (fun w : Cn 2 => conj (w 0)) z = 0 := by
    apply Complex.conjCLE.injective
    change conj _ = conj 0
    rw [conj_dz]
    simpa using Sanity.dzbar_coord (0 : Fin 2) k z
  rw [heq, hadd, Sanity.dz_coord, hconj, add_zero]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

theorem dzbar_flatR1 (k : Fin 2) (z : Cn 2) :
    dzbar k (cplx flatR1) z = if k = 0 then 1 else 0 := by
  have h : conj (dz k (cplx flatR1) z) = dzbar k (cplx flatR1) z := by
    simpa [cplx] using (conj_dz k (cplx flatR1) z)
  rw [← h, dz_flatR1]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

theorem LeviForm_flatR1 (z ξ η : Cn 2) : LeviForm flatR1 z ξ η = 0 := by
  rw [LeviForm_def]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have hconst : dzbar k (cplx flatR1) = fun _ => if k = 0 then (1 : ℂ) else 0 :=
    funext (dzbar_flatR1 k)
  rw [hconst]
  simp [dz, dzDir]

theorem contDiff_flatR1 : ContDiff ℝ ∞ flatR1 :=
  contDiff_const.mul
    (Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff))

theorem isLocalDefining_flatR1 : IsLocalDefining Set.univ flatR1 where
  isOpen := isOpen_univ
  smooth := contDiff_flatR1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_flatR1]⟩

theorem leviRank_flatR1_zero : leviRank flatR1 0 = 0 := by
  have hnull : leviNull flatR1 0 = holTangent flatR1 0 := by
    apply le_antisymm (leviNull_le_holTangent flatR1 0)
    intro ξ hξ
    exact ⟨hξ, fun η _ => LeviForm_flatR1 0 ξ η⟩
  unfold leviRank
  rw [hnull, Nat.sub_self]

/-- Codimension-1 (`v = 1 < n = 2`) boundary system of rank `p = 0` for `flatR1` at `0`. -/
noncomputable def flatBS : BoundarySystem 2 Set.univ 0 0 1 where
  r := fun k => if k.val = 0 then flatR1 else fun _ => 0
  L := fun _ => 0
  c := fun _ => 1
  w := fun _ => []
  useIm := fun _ => false
  hn := Nat.zero_lt_succ 1
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_flatR1
  r1_zero := by simp [flatR1]
  rank_eq := leviRank_flatR1_zero
  rk_smooth k hk1 hkv := by omega
  Lj_smooth j hj1 hjv := by omega
  ck_pos k hk1 hkv := by omega
  bs1_tang j hj1 hjp := by omega
  bs1_inv := by simp [Matrix.det_fin_zero]
  bs2_a k hk1 hkv := by omega
  bs2_b k hk1 hkv := by omega
  bs2_c k hk1 hkv := by omega
  bs2_d k hk1 hkv := by omega
  bs2_e k hk1 hkv := by omega

private theorem iter_dzDir_zero {n : ℕ} (v : Cn n) (k : ℕ) :
    (dzDir v)^[k] (0 : Cn n → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    funext x
    simp [dzDir]

private theorem iter_dzbarDir_zero {n : ℕ} (v : Cn n) (k : ℕ) :
    (dzbarDir v)^[k] (0 : Cn n → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    funext x
    simp [dzbarDir]

/-- For any weight `Λ : Weight 2` with `Λ 0 = 1`, `cplx flatR1 ∈ Aclass Λ.recip 1`. -/
theorem flatR1_mem_Aclass_of_lam_zero {Λ : Weight 2} (h0 : Λ 0 = 1) :
    cplx flatR1 ∈ Aclass Λ.recip 1 := by
  have hcplx : ContDiff ℝ ∞ (cplx flatR1) := Complex.ofRealCLM.contDiff.comp contDiff_flatR1
  refine ⟨SmoothNear.of_contDiff hcplx 0, fun α β hlt => ?_⟩
  have hrec1 : 0 ≤ Λ.recip 1 := Λ.recip_nonneg 1
  have hw : wt Λ.recip α β =
      (α 0 : ℝ) + (β 0 : ℝ) + ((α 1 : ℝ) + (β 1 : ℝ)) * Λ.recip 1 := by
    simp [wt, Fin.sum_univ_two, Weight.recip, h0]
  rw [hw] at hlt
  have hnonneg1 : 0 ≤ ((α 1 : ℝ) + (β 1 : ℝ)) * Λ.recip 1 :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hrec1
  have h0a : α 0 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have : (0 : ℝ) ≤ (β 0 : ℝ) := Nat.cast_nonneg _
    linarith
  have h0b : β 0 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (β 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have : (0 : ℝ) ≤ (α 0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), 1] := by decide
  change wirtDir (fun j => Cn.e j) α β (cplx flatR1) 0 = 0
  unfold wirtDir
  rw [hfin2]
  simp only [_root_.List.foldr_cons, _root_.List.foldr_nil, h0a, h0b, Function.iterate_zero, id_eq]
  rcases Nat.eq_zero_or_pos (β 1) with hb0 | hbpos
  · rw [hb0, Function.iterate_zero, id_eq]
    rcases Nat.eq_zero_or_pos (α 1) with ha0 | hapos
    · rw [ha0, Function.iterate_zero, id_eq]
      simp [cplx, flatR1]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hapos)
      rw [hm, Function.iterate_succ, Function.comp_apply]
      have hd0 : dzDir (Cn.e 1) (cplx flatR1) = 0 := by
        funext z
        change dz 1 (cplx flatR1) z = 0
        simp [dz_flatR1]
      rw [hd0, iter_dzDir_zero]
      rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hbpos)
    rw [hm, Function.iterate_succ, Function.comp_apply]
    have hdb0 : dzbarDir (Cn.e 1) (cplx flatR1) = 0 := by
      funext z
      change dzbar 1 (cplx flatR1) z = 0
      simp [dzbar_flatR1]
    rw [hdb0, iter_dzbarDir_zero, iter_dzDir_zero]
    rfl

/-- Finite weight `weight13 = (1, 3) ∈ Γ_2`. -/
noncomputable def weight13 : Weight 2 where
  val := ![1, ((3 : ℝ) : WithTop ℝ)]
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · right
      refine ⟨![1, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · right
      refine ⟨![0, 3], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      simp
      change (3 : ℝ) * (3 : ℝ)⁻¹ = 1
      norm_num

/-- Infinite weight `weight1Top = (1, ∞) ∈ Γ_2`. -/
def weight1Top : Weight 2 where
  val := ![1, ⊤]
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · right
      refine ⟨![1, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · exact Or.inl rfl

theorem not_isFinite_weight1Top : ¬ weight1Top.IsFinite :=
  fun h => h 1 rfl

theorem hypW_weight13 : HypW 0 weight13 :=
  HypW.of_three_le_first (by decide) rfl (fun _ hj1 hjp => by omega) (fun _ => le_rfl)

theorem hypW_weight1Top : HypW 0 weight1Top :=
  HypW.of_three_le_first (by decide) rfl (fun _ hj1 hjp => by omega) (fun _ => le_top)

/-- `flatBS` (`p = 0, v = 1 < n = 2`) satisfies `(W_1)` for both finite `weight13` and infinite
`weight1Top`. -/
theorem hypWv_flatBS_finite_and_infinite :
    HypWv weight13 flatBS ∧ HypWv weight1Top flatBS :=
  ⟨HypWv.of_r1_one hypW_weight13 (flatR1_mem_Aclass_of_lam_zero rfl) (fun _ hk1 hkv => by omega),
   HypWv.of_r1_one hypW_weight1Top (flatR1_mem_Aclass_of_lam_zero rfl) (fun _ hk1 hkv => by omega)⟩

/-! ## 4. Rejection checks -/

/-- `weight12 = (1, 2)` satisfies `HasBaseWeights 0 weight12` (`λ_1 = 1`), yet fails
`HypW 0 weight12` because `λ_2 = 2 < 3`: `HypW` is strictly stronger than `HasBaseWeights`. -/
theorem hasBaseWeights_zero_weight12_not_hypW :
    HasBaseWeights 0 weight12 ∧ ¬ HypW 0 weight12 := by
  refine ⟨⟨fun _ => rfl, fun _ hj1 hjp => by omega⟩, fun h => ?_⟩
  have h3 := h.three_le 1 le_rfl
  change ((3 : ℝ) : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ) at h3
  rw [WithTop.coe_le_coe] at h3
  norm_num at h3

/-- Out-of-range rank `p = 2` on `ℂ²` (`p + 1 > n`) is rejected by `HypW`. -/
theorem not_hypW_rank_two_weight12 : ¬ HypW 2 weight12 := by
  intro h
  have hp := h.hp
  omega

/-- The constant weight `(1, 1) = ⊥ : Weight 2` fails `HypW` for both `p = 0` and `p = 1`. -/
theorem not_hypW_bot_weight2 :
    ¬ HypW 0 (⊥ : Weight 2) ∧ ¬ HypW 1 (⊥ : Weight 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 := h.three_le 1 le_rfl
    change ((3 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) at h3
    rw [WithTop.coe_le_coe] at h3
    norm_num at h3
  · have h2 := h.lam_two 1 le_rfl le_rfl
    change ((1 : ℝ) : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) at h2
    rw [WithTop.coe_eq_coe] at h2
    norm_num at h2

/-- Ambient dimension `n = 0` admits no `HypW` witnesses. -/
theorem not_hypW_zero_dim_sanity (p : ℕ) (Λ : Weight 0) : ¬ HypW p Λ :=
  HypW.not_zero_dim p Λ

end Catlin.Sanity.W1b
