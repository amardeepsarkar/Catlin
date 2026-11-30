import Mathlib
import CConvexGromov.Standard.Mkh.Wirtinger
import Catlin.Sanity.Core
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.GermConvention
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.LambdaTriangular
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.Distinguished
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.DAngeloType
import Catlin.C84.W1a.List
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.Truncation

/-!
# Catlin.Sanity.W1a

End-to-end non-vacuity and sign/index sanity checks for all 15 definition files of chapter `W1a`
(Catlin 1984 §§1–2):

1. Explicit weight `weight12 = (1, 2) ∈ Γ_2`, strict lexicographic inequalities `(1, 1) < (1, 2) < (∞, ∞)`,
   `Γ_{2,2}` vs `Γ_{2,1}`, and `Λ`-triangular vs `Λ`-block-diagonal shear matrices (verifying row/column
   orientation).
2. Complete worked model hypersurface `r₁(z_1, z_2) = 2 Re z_1 + |z_2|²` on `ℂ²`:
   * `IsLocalDefining Set.univ siegelR1`, `LeviPscOn siegelR1 Set.univ`, `IsPshOn Set.univ siegelR1`;
   * `leviNull siegelR1 0 = ⊥` and `leviRank siegelR1 0 = 1`;
   * tangential `(1,0)` field `L_2 = −z̄_2 ∂_{z_1} + ∂_{z_2}` with `L_2 r_1 ≡ 0` and
     `∂∂̄r_1(L_2, L̄_2)(0) = 1`;
   * full `BoundarySystem 2 Set.univ 0 1 2` (`siegelBS`) with `commutatorMultitype siegelBS = (1, 2)`
     and `siegelBS.IsMaximal`;
   * `weight12 ∈ Distinguished siegelR1 0` and `siegelBS ∈ HomogeneousSystem 1 2 weight12`;
   * `truncPolyR` / `pi` non-trivial coefficient check at weight `1`.
3. Length-2 `evalListDdbar` evaluation on `[L_2, L̄_2]`, length-3 ordered admissible word
   `[X, X, X̄]` with `c(w) = 3`, and D'Angelo contact order `2 ≤ Δ_1(siegelR1, 0)` along `t ↦ (0, t)`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C84

namespace Catlin.Sanity.W1a

/-! ## 1. Weights `(1, 2) ∈ Γ_2` and `Λ`-triangular matrices -/

/-- The weight `Λ = (1, 2) ∈ Γ_2`. -/
noncomputable def weight12 : Weight 2 where
  val := fun k => if k.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp
    · simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by norm_num)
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
      refine ⟨![0, 2], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      have h2 : wtRecip (2 : WithTop ℝ) = (2 : ℝ)⁻¹ := rfl
      simp [h2]

@[simp] private theorem wtRecip_two : wtRecip (2 : WithTop ℝ) = (2 : ℝ)⁻¹ := rfl

@[simp] theorem weight12_zero : weight12 0 = 1 := rfl

@[simp] theorem weight12_one : weight12 1 = ((2 : ℝ) : WithTop ℝ) := rfl

theorem weight12_recip_zero : weight12.recip 0 = 1 := by simp

theorem weight12_recip_one : weight12.recip 1 = (2 : ℝ)⁻¹ := by simp

theorem bot_lt_weight12_lt_top : (⊥ : Weight 2) < weight12 ∧ weight12 < (⊤ : Weight 2) := by
  refine ⟨?_, ?_⟩
  · rw [Weight.lt_iff_lex]
    refine ⟨1, fun j hj => ?_, ?_⟩
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · change ((1 : ℝ) : WithTop ℝ) < ((2 : ℝ) : WithTop ℝ)
      exact WithTop.coe_lt_coe.mpr (by norm_num)
  · rw [Weight.lt_iff_lex]
    exact ⟨0, fun j hj => by omega, by simp⟩

theorem weight12_isFinite : weight12.IsFinite := by
  intro i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

theorem weight12_gammaNV : weight12.InGammaNV 2 ∧ ¬ weight12.InGammaNV 1 := by
  refine ⟨Weight.inGammaNV_self weight12, fun h => ?_⟩
  have h01 := h 0 1 (by simp) (by simp)
  change ((1 : ℝ) : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) at h01
  rw [WithTop.coe_eq_coe] at h01
  norm_num at h01

/-- Lower-triangular shear `A = !![1, 0; 1, 1]` is `(1, 2)`-triangular (`λ_2 > λ_1` forces `A 0 1 = 0`),
but NOT `(1, 2)`-block-diagonal (`A 1 0 = 1 ≠ 0` while `λ_1 ≠ λ_2`). -/
theorem shear_triangular_not_blockDiag :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
    LambdaTriangular weight12 A ∧ ¬ LambdaBlockDiag weight12 A := by
  dsimp only
  refine ⟨fun k j hlt => ?_, fun hbd => ?_⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · simp
    · exfalso
      change ((2 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) at hlt
      rw [WithTop.coe_lt_coe] at hlt
      norm_num at hlt
    · exact absurd hlt (lt_irrefl _)
  · have hne : weight12 0 ≠ weight12 1 := by
      change ((1 : ℝ) : WithTop ℝ) ≠ ((2 : ℝ) : WithTop ℝ)
      rw [ne_eq, WithTop.coe_eq_coe]
      norm_num
    have h10 := hbd 1 0 hne
    simp at h10

/-! ## 2. Worked Siegel hypersurface `r₁(z_1, z_2) = 2 Re z_1 + |z_2|²` on `ℂ²` -/

/-- `r₁(z_1, z_2) = 2 Re z_1 + ‖z_2‖²` on `ℂ²`. -/
noncomputable def siegelR1 (z : Cn 2) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 2

theorem cplx_siegelR1 (z : Cn 2) :
    cplx siegelR1 z = z 0 + conj (z 0) + z 1 * conj (z 1) := by
  simp only [cplx, siegelR1, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h1 : (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2]

private theorem diffAt_coord {n : ℕ} (j : Fin n) (z : Cn n) :
    DifferentiableAt ℝ (fun w : Cn n => w j) z :=
  ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt

private theorem diffAt_conj_coord {n : ℕ} (j : Fin n) (z : Cn n) :
    DifferentiableAt ℝ (fun w : Cn n => conj (w j)) z :=
  Complex.conjCLE.differentiableAt.comp z (diffAt_coord j z)

private theorem dz_add_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dz j (fun w => f w + g w) z = dz j f z + dz j g z := by
  change dz j (f + g) z = dz j f z + dz j g z
  simp only [dz, dzDir, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]
  ring

private theorem dzbar_add_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dzbar j (fun w => f w + g w) z = dzbar j f z + dzbar j g z := by
  change dzbar j (f + g) z = dzbar j f z + dzbar j g z
  simp only [dzbar, dzbarDir, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]
  ring

private theorem dzbar_mul_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dzbar j (fun w => f w * g w) z = dzbar j f z * g z + f z * dzbar j g z := by
  simpa only [dzbar_eq_dbarPartial] using CConvexGromov.Standard.Mkh.dbarPartial_mul hf hg j

private theorem dz_mul_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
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
  rw [hfg, dzbar_mul_at hfc hgc j]
  simp only [map_add, map_mul, ← conj_dz]

private theorem dz_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz k (fun w : Cn n => conj (w j)) z = 0 := by
  apply Complex.conjCLE.injective
  change conj _ = conj 0
  rw [conj_dz]
  simpa using Sanity.dzbar_coord j k z

private theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar k (fun w : Cn n => conj (w j)) z = if j = k then 1 else 0 := by
  rw [← conj_dz (f := fun w : Cn n => w j), Sanity.dz_coord]
  by_cases h : j = k <;> simp [h]

theorem dz_siegelR1 (k : Fin 2) (z : Cn 2) :
    dz k (cplx siegelR1) z = if k = 0 then 1 else conj (z 1) := by
  have h0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0 + conj (w 0)) z :=
    (diffAt_coord 0 z).add (diffAt_conj_coord 0 z)
  have h1 : DifferentiableAt ℝ (fun w : Cn 2 => w 1 * conj (w 1)) z :=
    (diffAt_coord 1 z).mul (diffAt_conj_coord 1 z)
  have heq : cplx siegelR1 = fun w : Cn 2 => (w 0 + conj (w 0)) + w 1 * conj (w 1) := by
    funext w; exact cplx_siegelR1 w
  rw [heq, dz_add_at h0 h1,
    dz_add_at (diffAt_coord 0 z) (diffAt_conj_coord 0 z),
    dz_mul_at (diffAt_coord 1 z) (diffAt_conj_coord 1 z),
    Sanity.dz_coord, dz_conj_coord, Sanity.dz_coord, dz_conj_coord]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

theorem dzbar_siegelR1 (k : Fin 2) (z : Cn 2) :
    dzbar k (cplx siegelR1) z = if k = 0 then 1 else z 1 := by
  have h0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0 + conj (w 0)) z :=
    (diffAt_coord 0 z).add (diffAt_conj_coord 0 z)
  have h1 : DifferentiableAt ℝ (fun w : Cn 2 => w 1 * conj (w 1)) z :=
    (diffAt_coord 1 z).mul (diffAt_conj_coord 1 z)
  have heq : cplx siegelR1 = fun w : Cn 2 => (w 0 + conj (w 0)) + w 1 * conj (w 1) := by
    funext w; exact cplx_siegelR1 w
  rw [heq, dzbar_add_at h0 h1,
    dzbar_add_at (diffAt_coord 0 z) (diffAt_conj_coord 0 z),
    dzbar_mul_at (diffAt_coord 1 z) (diffAt_conj_coord 1 z),
    Sanity.dzbar_coord, dzbar_conj_coord, Sanity.dzbar_coord, dzbar_conj_coord]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

theorem dz_dzbar_siegelR1 (j k : Fin 2) (z : Cn 2) :
    dz j (dzbar k (cplx siegelR1)) z = if j = 1 ∧ k = 1 then 1 else 0 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hb0 : dzbar 0 (cplx siegelR1) = fun _ => 1 := by
      funext w; simp [dzbar_siegelR1]
    rw [hb0]
    simp [dz, dzDir]
  · have hb1 : dzbar 1 (cplx siegelR1) = fun w : Cn 2 => w 1 := by
      funext w; simp [dzbar_siegelR1]
    rw [hb1, Sanity.dz_coord]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

theorem LeviForm_siegelR1 (z ξ η : Cn 2) :
    LeviForm siegelR1 z ξ η = ξ 1 * conj (η 1) := by
  rw [LeviForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [dz_dzbar_siegelR1]

theorem contDiff_siegelR1 : ContDiff ℝ ∞ siegelR1 := by
  have h0 : ContDiff ℝ ∞ (fun z : Cn 2 => (z 0).re) :=
    Complex.reCLM.contDiff.comp (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have h1 : ContDiff ℝ ∞ (fun z : Cn 2 => ‖z 1‖ ^ 2) := by
    have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (z 1).re ^ 2 + (z 1).im ^ 2 := by
      funext z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [heq]
    have hre : ContDiff ℝ ∞ (fun z : Cn 2 => (z 1).re) :=
      Complex.reCLM.contDiff.comp
        (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    have him : ContDiff ℝ ∞ (fun z : Cn 2 => (z 1).im) :=
      Complex.imCLM.contDiff.comp
        (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    exact (hre.pow 2).add (him.pow 2)
  exact (contDiff_const.mul h0).add h1

theorem isLocalDefining_siegelR1 : IsLocalDefining Set.univ siegelR1 where
  isOpen := isOpen_univ
  smooth := contDiff_siegelR1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_siegelR1]⟩

theorem isPshOn_siegelR1 : IsPshOn Set.univ siegelR1 := by
  refine ⟨(contDiff_siegelR1.of_le (by decide)).contDiffOn, fun z _ ξ => ?_⟩
  rw [LeviForm_siegelR1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

theorem leviPscOn_siegelR1 : LeviPscOn siegelR1 Set.univ :=
  fun z _ _ ξ _ => isPshOn_siegelR1.2 z (Set.mem_univ z) ξ

theorem mem_holTangent_siegelR1_zero (ξ : Cn 2) :
    ξ ∈ holTangent siegelR1 0 ↔ ξ 0 = 0 := by
  rw [mem_holTangent, dAt_def, Fin.sum_univ_two]
  simp [dz_siegelR1]

theorem holTangent_siegelR1_zero_eq_span :
    holTangent siegelR1 0 = Submodule.span ℂ ({Cn.e 1} : Set (Cn 2)) := by
  apply le_antisymm
  · intro ξ hξ
    have h0 : ξ 0 = 0 := (mem_holTangent_siegelR1_zero ξ).mp hξ
    have hξ_eq : ξ = ξ 1 • Cn.e 1 := by
      apply Cn.ext
      intro k
      fin_cases k <;> simp [h0]
    rw [hξ_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, mem_holTangent_siegelR1_zero]
    simp

theorem leviNull_siegelR1_zero : leviNull siegelR1 0 = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have h0 : ξ 0 = 0 := (mem_holTangent_siegelR1_zero ξ).mp hξ.1
  have he1 : (Cn.e 1 : Cn 2) ∈ holTangent siegelR1 0 := by
    rw [mem_holTangent_siegelR1_zero]
    simp
  have h1 := hξ.2 (Cn.e 1) he1
  rw [LeviForm_siegelR1] at h1
  simp at h1
  apply Cn.ext
  intro k
  fin_cases k <;> simp [h0, h1]

theorem leviRank_siegelR1_zero : leviRank siegelR1 0 = 1 := by
  have he1_ne : (Cn.e 1 : Cn 2) ≠ 0 := by
    intro h
    have := congrArg (fun v : Cn 2 => v 1) h
    simp at this
  rw [leviRank, holTangent_siegelR1_zero_eq_span, leviNull_siegelR1_zero,
    finrank_span_singleton he1_ne]
  simp

/-- Tangential `(1,0)` field `L_2 = −z̄_2 ∂_{z_1} + ∂_{z_2}` on `ℂ²`. -/
noncomputable def siegelL2 : VField 2 :=
  VField.ofCoeff ![fun z => -conj (z 1), fun _ => 1]

theorem siegelL2_tangential (z : Cn 2) :
    siegelL2.apply (cplx siegelR1) z = 0 := by
  rw [VField.apply_def, Fin.sum_univ_two]
  simp [siegelL2, dz_siegelR1]

theorem siegelL2_smooth : ContDiffOn ℝ ∞ siegelL2 Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  fin_cases k
  · simp only [siegelL2, VField.coeff_ofCoeff]
    have hc : ContDiff ℝ ∞ (fun z : Cn 2 => -conj (z 1)) :=
      (Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).neg
    exact hc.contDiffOn
  · simp only [siegelL2, VField.coeff_ofCoeff]
    exact contDiffOn_const

/-- Complete maximal `BoundarySystem` of rank `p = 1` and codimension `0` (`v = 2`) for `siegelR1`
at `0` on `ℂ²`. -/
noncomputable def siegelBS : BoundarySystem 2 Set.univ 0 1 2 where
  r := fun k => if k.val = 0 then siegelR1 else fun _ => 0
  L := fun k => if k.val = 1 then siegelL2 else 0
  c := fun k => if k.val = 0 then 1 else 2
  w := fun _ => []
  useIm := fun _ => false
  hn := Nat.zero_lt_succ 1
  hpv := le_rfl
  hvn := le_rfl
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_siegelR1
  r1_zero := by
    change siegelR1 0 = 0
    simp [siegelR1]
  rank_eq := leviRank_siegelR1_zero
  rk_smooth k hk1 hkv := by omega
  Lj_smooth j hj1 hjv := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    exact siegelL2_smooth
  ck_pos k hk1 hkv := by omega
  bs1_tang j hj1 hjp z _ := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    exact siegelL2_tangential z
  bs1_inv := by
    let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun (i j : Fin 1) =>
      CVField.ddbar (cplx siegelR1)
        (CVField.ofHol ((fun k : Fin 2 => if k.val = 1 then siegelL2 else 0) ⟨i.val + 1, by omega⟩))
        (CVField.ofBar ((fun k : Fin 2 => if k.val = 1 then siegelL2 else 0) ⟨j.val + 1, by omega⟩)) 0
    have hdet : M.det = 1 := by
      rw [Matrix.det_unique]
      change CVField.ddbar (cplx siegelR1) (CVField.ofHol siegelL2) (CVField.ofBar siegelL2) 0 = 1
      rw [CVField.ddbar_ofHol_ofBar]
      change LeviForm siegelR1 0 (siegelL2 0) (siegelL2 0) = 1
      simp [LeviForm_siegelR1, siegelL2]
    change IsUnit M.det
    rw [hdet]
    exact isUnit_one
  bs2_a k hk1 hkv := by omega
  bs2_b k hk1 hkv := by omega
  bs2_c k hk1 hkv := by omega
  bs2_d k hk1 hkv := by omega
  bs2_e k hk1 hkv := by omega

theorem siegelBS_isMaximal : siegelBS.IsMaximal := Or.inl rfl

theorem siegelBS_commutatorMultitype :
    commutatorMultitype siegelBS = weight12.toTuple := by
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [commutatorMultitype, Weight.toTuple]
  · simp [commutatorMultitype, commutatorEntry_of_le_p siegelBS (k := 1) le_rfl le_rfl,
      Weight.toTuple]

theorem siegelR1_mem_Aclass_weight12 : cplx siegelR1 ∈ Aclass weight12.recip 1 := by
  have hcplx : ContDiff ℝ ∞ (cplx siegelR1) :=
    Complex.ofRealCLM.contDiff.comp contDiff_siegelR1
  refine ⟨SmoothNear.of_contDiff hcplx 0, fun α β hlt => ?_⟩
  have hw : wt weight12.recip α β =
      (α 0 : ℝ) + (β 0 : ℝ) + ((α 1 : ℝ) + (β 1 : ℝ)) * (2 : ℝ)⁻¹ := by
    simp [wt, Fin.sum_univ_two]
  rw [hw] at hlt
  have h0a : α 0 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have : (0 : ℝ) ≤ (β 0 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((α 1 : ℝ) + (β 1 : ℝ)) * (2 : ℝ)⁻¹ :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    linarith
  have h0b : β 0 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (β 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have : (0 : ℝ) ≤ (α 0 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((α 1 : ℝ) + (β 1 : ℝ)) * (2 : ℝ)⁻¹ :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    linarith
  have h1ab : α 1 + β 1 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ α 1 + β 1 := by omega
    have h2r : (2 : ℝ) ≤ (α 1 : ℝ) + (β 1 : ℝ) := by exact_mod_cast h2
    simp only [h0a, h0b, Nat.cast_zero, add_zero, zero_add] at hlt
    linarith
  have hfin2 : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  interval_cases hsum : α 1 + β 1
  · have hα : α = 0 := by funext k; fin_cases k <;> simp <;> omega
    have hβ : β = 0 := by funext k; fin_cases k <;> simp <;> omega
    subst hα; subst hβ
    simp [cplx, siegelR1]
  · by_cases ha1 : α 1 = 1
    · have hb1 : β 1 = 0 := by omega
      have hβ : β = 0 := by funext k; fin_cases k <;> simp [h0b, hb1]
      subst hβ
      change wirtDir (fun j => Cn.e j) α 0 (cplx siegelR1) 0 = 0
      unfold wirtDir
      rw [hfin2]
      simp [h0a, ha1]
      change dz 1 (cplx siegelR1) 0 = 0
      simp [dz_siegelR1]
    · have ha1' : α 1 = 0 := by omega
      have hb1 : β 1 = 1 := by omega
      have hα : α = 0 := by funext k; fin_cases k <;> simp [h0a, ha1']
      subst hα
      change wirtDir (fun j => Cn.e j) 0 β (cplx siegelR1) 0 = 0
      unfold wirtDir
      rw [hfin2]
      simp [h0b, hb1]
      change dzbar 1 (cplx siegelR1) 0 = 0
      simp [dzbar_siegelR1]

theorem weight12_mem_Distinguished_siegelR1 : weight12 ∈ Distinguished siegelR1 0 :=
  ⟨Set.univ, Set.univ, id, id, IsBiholomorphismOn.refl isOpen_univ,
    Set.mem_univ 0, rfl, siegelR1_mem_Aclass_weight12⟩

theorem siegelBS_mem_HomogeneousSystem : siegelBS ∈ HomogeneousSystem 1 2 weight12 := by
  refine ⟨⟨⟨fun _ => rfl, fun j hj1 hjp => ?_⟩,
    by
      change cplx siegelR1 ∈ Aclass weight12.recip (weight12.recip 0)
      rw [weight12_recip_zero]
      exact siegelR1_mem_Aclass_weight12,
    fun k hk1 hkv => by omega⟩, ?_⟩
  · have hj : j = 1 := Fin.ext (by omega)
    subst hj; rfl
  · rw [isHomogRelativeTo_univ_iff]
    refine ⟨?_, fun k hk1 hkv => by omega, fun i hi1 hiv => ?_⟩
    · refine ⟨Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1, ?_, ?_⟩
      · have hz0 : (Poly.z (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip 1 := by
          simpa [Hclass, Poly.IsHomog, Poly.z] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 0))
        have hzb0 : (Poly.zbar (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip 1 := by
          simpa [Hclass, Poly.IsHomog, Poly.zbar] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 0))
        have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
          simpa [Hclass, Poly.IsHomog, Poly.z] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 1))
        have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
          simpa [Hclass, Poly.IsHomog, Poly.zbar] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
        have hprod : Poly.z (1 : Fin 2) * Poly.zbar 1 ∈ Hclass weight12.recip 1 := by
          have := Hclass.mul hz1 hzb1
          norm_num at this
          exact this
        simpa [weight12_recip_zero] using Hclass.add (Hclass.add hz0 hzb0) hprod
      · funext z
        change cplx siegelR1 z = _
        rw [cplx_siegelR1]
        simp [Poly.toFn]
    · have hi : i = 1 := Fin.ext (by omega)
      subst hi
      intro j
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · refine ⟨(-1 : ℂ) • Poly.zbar 1, ?_, ?_⟩
        · have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈
              Hclass weight12.recip (weight12.recip 0 - weight12.recip 1) := by
            have hdiff : weight12.recip 0 - weight12.recip 1 = (2 : ℝ)⁻¹ := by
              rw [weight12_recip_zero, weight12_recip_one]; norm_num
            rw [hdiff]
            simpa [Hclass, Poly.IsHomog, Poly.zbar] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
          exact Hclass.smul (-1 : ℂ) hzb1
        · funext z
          simp [siegelBS, siegelL2, Poly.toFn, Poly.zeval, Poly.zbar]
      · refine ⟨Poly.zmono 0 0, ?_, ?_⟩
        · rw [sub_self]
          simpa [Hclass] using Poly.isHomog_zmono weight12.recip (0 : Fin 2 → ℕ) 0
        · funext z
          simp [siegelBS, siegelL2, Poly.toFn, Poly.zeval_mono]

/-- Non-triviality check on `truncPolyR` / `pi`: the `z_1` coefficient of `Π_1(siegelR1)` is `1`. -/
theorem zcoeff_truncPolyR_siegel :
    Poly.zcoeff (truncPolyR weight12 siegelBS.toBoundaryData 0) ![1, 0] ![0, 0] = 1 := by
  have hpos : ∀ i : Fin 2, 0 < weight12.recip i :=
    (weight12.isFinite_iff_recip_pos).mp weight12_isFinite
  rw [truncPolyR, zcoeff_pi hpos]
  have hwt : wt weight12.recip ![1, 0] ![0, 0] = 1 := by
    simp [wt, Fin.sum_univ_two]
  have hwirt : wirt ![1, 0] ![0, 0] (cplx siegelR1) 0 = 1 := by
    have hfin2 : List.finRange 2 = [(0 : Fin 2), 1] := by decide
    change wirtDir (fun j => Cn.e j) ![1, 0] ![0, 0] (cplx siegelR1) 0 = 1
    unfold wirtDir
    rw [hfin2]
    simp
    change dz 0 (cplx siegelR1) 0 = 1
    simp [dz_siegelR1]
  have hfact1 : midxFact (![1, 0] : Fin 2 → ℕ) = 1 := by
    simp [midxFact, Fin.prod_univ_two]
  have hfact0 : midxFact (![0, 0] : Fin 2 → ℕ) = 1 := by
    simp [midxFact, Fin.prod_univ_two]
  have hr0 : siegelBS.r 0 = siegelR1 := rfl
  simp [hr0, hwt, hwirt, hfact1, hfact0]

/-! ## 3. List evaluation, ordered admissible word, and D'Angelo curve contact sanity checks -/

/-- Length-2 `evalListDdbar` evaluation `[L_2, L̄_2]` on `siegelR1` at `0` equals `1`. -/
theorem evalListDdbar_siegelL2 :
    evalListDdbar (cplx siegelR1) [CVField.ofHol siegelL2, CVField.ofBar siegelL2] 0 = 1 := by
  rw [evalListDdbar_pair, CVField.ddbar_ofHol_ofBar]
  change LeviForm siegelR1 0 (siegelL2 0) (siegelL2 0) = 1
  simp [LeviForm_siegelR1, siegelL2]

/-- A length-3 `[2, 2]`-word `w = [(1, false), (1, false), (1, true)]` (`p = 0`, 0-based target `1`)
is ordered and admissible with `c(w) = 3`. -/
theorem word_cubic_ordered_admissible :
    let w : Word 2 := [(1, false), (1, false), (1, true)]
    w.IsOrdered ∧ w.IsAdmissible 0 1 (fun _ => 1) ∧ w.cVal 0 1 (fun _ => 1) = 3 := by
  dsimp only
  refine ⟨by simp [Word.IsOrdered], ⟨⟨by simp, fun x hx => ?_⟩, by decide, ?_⟩, ?_⟩
  · simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · have hlow : Word.lowerWeightSum 0 (1 : Fin 2) (fun _ => 1)
        [(1, false), (1, false), (1, true)] = 0 := by
      simp [Word.lowerWeightSum, Fin.sum_univ_two]
    linarith
  · have hlow : Word.lowerWeightSum 0 (1 : Fin 2) (fun _ => 1)
        [(1, false), (1, false), (1, true)] = 0 := by
      simp [Word.lowerWeightSum, Fin.sum_univ_two]
    have hcnt : Word.countIdx ([(1, false), (1, false), (1, true)] : Word 2) 1 = 3 := by decide
    simp [Word.cVal, hlow, hcnt]

/-- Along the holomorphic curve `γ(t) = (0, t)` through `0 ∈ ℂ²`, `ν(γ) = 1` and
`ν(siegelR1 ∘ γ) = 2`, so `2 ≤ Δ_1(siegelR1, 0)`. -/
theorem dangeloOne_siegelR1_ge_two : (2 : WithTop ℝ) ≤ dangeloOne siegelR1 := by
  let γ : ℂ → Cn 2 := fun t => Cn.mk ![0, t]
  have hγ : IsNonconstHolCurve0 γ := by
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ 0, ?_⟩, ?_, ?_⟩
    · let L : ℂ →ₗ[ℂ] Cn 2 :=
        { toFun := γ
          map_add' := fun a b => by apply Cn.ext; intro k; fin_cases k <;> simp [γ]
          map_smul' := fun c a => by apply Cn.ext; intro k; fin_cases k <;> simp [γ] }
      exact L.toContinuousLinearMap.differentiable.differentiableOn
    · apply Cn.ext; intro k; fin_cases k <;> simp [γ]
    · intro hev
      obtain ⟨r, hr_pos, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
      have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have h0 := congrArg (fun v : Cn 2 => v 1) (hsub _ hmem)
      simp [γ] at h0
      linarith
  have hdz_id : dzDir (1 : ℂ) (fun t : ℂ => t) = fun _ => 1 := by
    funext t
    simp only [dzDir, fderiv_fun_id, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdzb_id : dzbarDir (1 : ℂ) (fun t : ℂ => t) = fun _ => 0 := by
    funext t
    simp only [dzbarDir, fderiv_fun_id, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hν_γ : vanishOrderCurve γ = 1 := by
    apply le_antisymm
    · refine iInf_le_of_le 1 ?_
      apply sInf_le
      refine ⟨1, 0, ?_, rfl⟩
      simp [γ, hdz_id]
    · exact one_le_vanishOrderCurve_of_eq_zero hγ.2.1
  have hfγ : (fun t : ℂ => (siegelR1 (γ t) : ℂ)) = fun t => t * conj t := by
    funext t
    have := cplx_siegelR1 (γ t)
    simpa [cplx, γ] using this
  have hfderiv_sq : ∀ t v : ℂ, fderiv ℝ (fun w : ℂ => w * conj w) t v = v * conj t + t * conj v := by
    intro t v
    have hd := (hasFDerivAt_id (𝕜 := ℝ) t).mul (Complex.conjCLE.hasFDerivAt (x := t))
    have hf := hd.fderiv
    change fderiv ℝ (id * ⇑Complex.conjCLE) t v = _
    rw [hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, id_eq, smul_eq_mul]
    ring
  have hdzb_sq : dzbarDir (1 : ℂ) (fun t : ℂ => t * conj t) = fun t => t := by
    funext t
    simp only [dzbarDir, hfderiv_sq, smul_eq_mul, mul_one, map_one, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdz_sq : dzDir (1 : ℂ) (fun t : ℂ => t * conj t) = fun t => conj t := by
    funext t
    simp only [dzDir, hfderiv_sq, smul_eq_mul, mul_one, map_one, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hν_f : vanishOrder1 (fun t => (siegelR1 (γ t) : ℂ)) = 2 := by
    rw [hfγ]
    apply le_antisymm
    · apply sInf_le
      refine ⟨1, 1, ?_, rfl⟩
      simp [hdzb_sq, hdz_id]
    · refine le_sInf ?_
      rintro k ⟨a, b, hne, rfl⟩
      by_contra hlt
      have hab : a + b < 2 := by exact_mod_cast (lt_of_not_ge hlt)
      interval_cases hsum : a + b
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hsum
        exact hne (by simp)
      · by_cases ha : a = 1
        · have hb : b = 0 := by omega
          subst ha; subst hb
          exact hne (by simp [hdz_sq])
        · have ha0 : a = 0 := by omega
          have hb1 : b = 1 := by omega
          subst ha0; subst hb1
          exact hne (by simp [hdzb_sq])
  have hle := le_dangeloOne siegelR1 hγ
  rw [hν_f, hν_γ] at hle
  simpa [ennrealToWithTopReal] using hle

end Catlin.Sanity.W1a
