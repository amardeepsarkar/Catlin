import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.SepModel
import Catlin.C87.W7bb.Initial
import Catlin.C87.W7bb.Thm73
import Catlin.C87.W7bb.Thm73Transport
import Catlin.C87.W7bb.Thm73Scales
import Catlin.C87.W7bb.Thm73Q5
import Catlin.C87.W7bb.Thm73E
import Catlin.C87.W7bb.NearIdComp
import Catlin.C87.W7bb.NormalPureJet
import Catlin.C87.W7bb.TailDisc
import Catlin.C87.W7bc.Lift
import Catlin.C87.W7bc.Renormalize
import Catlin.C87.W7bc.Transfer
import Catlin.C87.W7ba.InClass
import Catlin.C87.W7a3.Prop63
import Catlin.C87.W6d.Thm34Uniform
import Catlin.C87.W7a2.CandidatesFacts
import Catlin.C87.W7a2.EsetMembers
import Catlin.Cited.PolyCoeff
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87

namespace Catlin.C87.W7b

section Helpers

private theorem sepRun_alg {r₀ κ₁ κ₂ γ₁ γ₂ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hκ₁ : κ₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hκ₂ : κ₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let r : Cn 3 → ℝ := fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6
    let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (r₀ * γ₁ * κ₁) (1 / 2)
    let D₁ : ℝ := Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
    let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
    let m₁ : ℝ := r₀ * κ₁ * κ₂ * γ₁ * γ₂
    let m₂ : ℝ := 2 * r₀ * D₁ * Real.rpow κ₁ (1 / 4) * Real.rpow (γ₂ * κ₂) (1 / 4)
    let m₃ : ℝ := 2 * r₀ * D₁ * D₂ * Real.rpow κ₁ (1 / 4) * Real.rpow κ₂ (1 / 6)
    let ψ₃ : Cn 3 → Cn 3 := fun z => Cn.mk ![(m₁ : ℂ) * z 0, (m₂ : ℂ) * z 1, (m₃ : ℂ) * z 2]
    m₁ ≤ γ₁ * γ₂ ∧
    ∀ z : Cn 3, m₁⁻¹ * r (ψ₃ z) = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (16 / 9 : ℝ) * ‖z 2‖ ^ 6 := by
  intro r b₂ D₁ D₂ m₁ m₂ m₃ ψ₃
  have hr₀_pos : 0 < r₀ := hr₀.1
  have hκ₁_pos : 0 < κ₁ := hκ₁.1
  have hκ₂_pos : 0 < κ₂ := hκ₂.1
  have hb₂_pos : 0 < b₂ := by
    dsimp [b₂]; positivity
  have hD₁_pos : 0 < D₁ := by
    dsimp [D₁]; positivity
  have hD₂_pos : 0 < D₂ := by
    dsimp [D₂]; positivity
  have hm₁_pos : 0 < m₁ := by
    dsimp [m₁]; positivity
  have hm₂_nn : 0 ≤ m₂ := by
    dsimp [m₂]; positivity
  have hm₃_nn : 0 ≤ m₃ := by
    dsimp [m₃]; positivity
  refine ⟨?_, fun z => ?_⟩
  · have h01 : r₀ * κ₁ ≤ 1 := (mul_le_mul hr₀.2 hκ₁.2 hκ₁.1.le zero_le_one).trans_eq (one_mul 1)
    have hprod : r₀ * κ₁ * κ₂ ≤ 1 := (mul_le_mul h01 hκ₂.2 hκ₂.1.le zero_le_one).trans_eq (one_mul 1)
    calc m₁ = (r₀ * κ₁ * κ₂) * (γ₁ * γ₂) := by dsimp [m₁]; ring
      _ ≤ 1 * (γ₁ * γ₂) := mul_le_mul_of_nonneg_right hprod (mul_pos hγ₁ hγ₂).le
      _ = γ₁ * γ₂ := one_mul _
  · have hD1_4 : D₁ ^ 4 = γ₁ / (4 * r₀ ^ 3) := by
      have h1 : (Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ))) ^ 4 = (4 * r₀ ^ 3)⁻¹ := by
        change ((4 * r₀ ^ 3) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (4 * r₀ ^ 3)⁻¹
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_neg_one]
      have h2 : (Real.rpow γ₁ (1 / 4 : ℝ)) ^ 4 = γ₁ := by
        change (γ₁ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = γ₁
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hγ₁.le]
        norm_num
      calc D₁ ^ 4 = (Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ))) ^ 4 * (Real.rpow γ₁ (1 / 4 : ℝ)) ^ 4 := by
            dsimp [D₁]; ring
        _ = (4 * r₀ ^ 3)⁻¹ * γ₁ := by rw [h1, h2]
        _ = γ₁ / (4 * r₀ ^ 3) := by ring
    have hD1_6 : D₁ ^ 6 = (8 * Real.rpow r₀ (9 / 2 : ℝ))⁻¹ * Real.rpow γ₁ (3 / 2 : ℝ) := by
      have h4r : Real.rpow (4 * r₀ ^ 3) (-(3 / 2 : ℝ)) = (8 * Real.rpow r₀ (9 / 2 : ℝ))⁻¹ := by
        change (4 * r₀ ^ 3) ^ (-(3 / 2 : ℝ)) = (8 * r₀ ^ (9 / 2 : ℝ))⁻¹
        rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) (pow_nonneg hr₀_pos.le 3)]
        have h4_32 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hr_32 : (r₀ ^ 3) ^ (3 / 2 : ℝ) = r₀ ^ (9 / 2 : ℝ) := by
          rw [← Real.rpow_natCast r₀ 3, ← Real.rpow_mul hr₀_pos.le]
          norm_num
        rw [h4_32, hr_32]
      have h1 : (Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ))) ^ 6 = Real.rpow (4 * r₀ ^ 3) (-(3 / 2 : ℝ)) := by
        change ((4 * r₀ ^ 3) ^ (-(1 / 4 : ℝ))) ^ (6 : ℕ) = (4 * r₀ ^ 3) ^ (-(3 / 2 : ℝ))
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
        norm_num
      have h2 : (Real.rpow γ₁ (1 / 4 : ℝ)) ^ 6 = Real.rpow γ₁ (3 / 2 : ℝ) := by
        change (γ₁ ^ (1 / 4 : ℝ)) ^ (6 : ℕ) = γ₁ ^ (3 / 2 : ℝ)
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hγ₁.le]
        norm_num
      calc D₁ ^ 6 = (Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ))) ^ 6 * (Real.rpow γ₁ (1 / 4 : ℝ)) ^ 6 := by
            dsimp [D₁]; ring
        _ = (8 * Real.rpow r₀ (9 / 2 : ℝ))⁻¹ * Real.rpow γ₁ (3 / 2 : ℝ) := by rw [h1, h4r, h2]
    have hD2_6 : D₂ ^ 6 = γ₂ / (36 * b₂) := by
      have h1 : (Real.rpow (36 * b₂) (-(1 / 6 : ℝ))) ^ 6 = (36 * b₂)⁻¹ := by
        change ((36 * b₂) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = (36 * b₂)⁻¹
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
        have hexp : (-(1 / 6 : ℝ)) * (6 : ℕ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
      have h2 : (Real.rpow γ₂ (1 / 6 : ℝ)) ^ 6 = γ₂ := by
        change (γ₂ ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = γ₂
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hγ₂.le]
        have hexp : (1 / 6 : ℝ) * (6 : ℕ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      calc D₂ ^ 6 = (Real.rpow (36 * b₂) (-(1 / 6 : ℝ))) ^ 6 * (Real.rpow γ₂ (1 / 6 : ℝ)) ^ 6 := by
            dsimp [D₂]; ring
        _ = (36 * b₂)⁻¹ * γ₂ := by rw [h1, h2]
        _ = γ₂ / (36 * b₂) := by ring
    have hm2_4 : m₂ ^ 4 = 4 * m₁ := by
      have hk1_4 : (Real.rpow κ₁ (1 / 4 : ℝ)) ^ 4 = κ₁ := by
        change (κ₁ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = κ₁
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hκ₁_pos.le]; norm_num
      have hgk_4 : (Real.rpow (γ₂ * κ₂) (1 / 4 : ℝ)) ^ 4 = γ₂ * κ₂ := by
        change ((γ₂ * κ₂) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = γ₂ * κ₂
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (mul_pos hγ₂ hκ₂_pos).le]; norm_num
      calc m₂ ^ 4 = 16 * r₀ ^ 4 * D₁ ^ 4 * (Real.rpow κ₁ (1 / 4 : ℝ)) ^ 4 *
              (Real.rpow (γ₂ * κ₂) (1 / 4 : ℝ)) ^ 4 := by
            dsimp [m₂]; ring
        _ = 16 * r₀ ^ 4 * (γ₁ / (4 * r₀ ^ 3)) * κ₁ * (γ₂ * κ₂) := by
            rw [hD1_4, hk1_4, hgk_4]
        _ = 4 * m₁ := by
            dsimp [m₁]; field_simp [hr₀_pos.ne']; norm_num
    have hm3_6 : m₃ ^ 6 = (16 / 9 : ℝ) * m₁ := by
      have hk1_6 : (Real.rpow κ₁ (1 / 4 : ℝ)) ^ 6 = Real.rpow κ₁ (3 / 2 : ℝ) := by
        change (κ₁ ^ (1 / 4 : ℝ)) ^ (6 : ℕ) = κ₁ ^ (3 / 2 : ℝ)
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hκ₁_pos.le]
        have hexp : (1 / 4 : ℝ) * (6 : ℕ) = 3 / 2 := by norm_num
        rw [hexp]
      have hk2_6 : (Real.rpow κ₂ (1 / 6 : ℝ)) ^ 6 = κ₂ := by
        change (κ₂ ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = κ₂
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hκ₂_pos.le]
        have hexp : (1 / 6 : ℝ) * (6 : ℕ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      have hb2_eq : b₂ = (1 / 8 : ℝ) * Real.rpow r₀ (1 / 2) * Real.rpow γ₁ (1 / 2) * Real.rpow κ₁ (1 / 2) := by
        change (1 / 8 : ℝ) * (r₀ * γ₁ * κ₁) ^ (1 / 2 : ℝ) = _
        rw [Real.mul_rpow (mul_pos hr₀_pos hγ₁).le hκ₁_pos.le,
          Real.mul_rpow hr₀_pos.le hγ₁.le]
        change (1 / 8 : ℝ) * (Real.rpow r₀ (1 / 2) * Real.rpow γ₁ (1 / 2) * Real.rpow κ₁ (1 / 2)) = _
        ring
      have hr0_pow : r₀ ^ 6 * (Real.rpow r₀ (9 / 2 : ℝ))⁻¹ * (Real.rpow r₀ (1 / 2 : ℝ))⁻¹ = r₀ := by
        change r₀ ^ (6 : ℕ) * (r₀ ^ (9 / 2 : ℝ))⁻¹ * (r₀ ^ (1 / 2 : ℝ))⁻¹ = r₀
        rw [← Real.rpow_natCast r₀ 6, ← Real.rpow_neg hr₀_pos.le, ← Real.rpow_neg hr₀_pos.le,
          ← Real.rpow_add hr₀_pos, ← Real.rpow_add hr₀_pos]
        norm_num
      have hγ1_pow : Real.rpow γ₁ (3 / 2 : ℝ) * (Real.rpow γ₁ (1 / 2 : ℝ))⁻¹ = γ₁ := by
        change γ₁ ^ (3 / 2 : ℝ) * (γ₁ ^ (1 / 2 : ℝ))⁻¹ = γ₁
        rw [← Real.rpow_neg hγ₁.le, ← Real.rpow_add hγ₁]
        norm_num
      have hκ1_pow : Real.rpow κ₁ (3 / 2 : ℝ) * (Real.rpow κ₁ (1 / 2 : ℝ))⁻¹ = κ₁ := by
        change κ₁ ^ (3 / 2 : ℝ) * (κ₁ ^ (1 / 2 : ℝ))⁻¹ = κ₁
        rw [← Real.rpow_neg hκ₁_pos.le, ← Real.rpow_add hκ₁_pos]
        norm_num
      calc m₃ ^ 6 = 64 * r₀ ^ 6 * D₁ ^ 6 * D₂ ^ 6 * (Real.rpow κ₁ (1 / 4 : ℝ)) ^ 6 *
              (Real.rpow κ₂ (1 / 6 : ℝ)) ^ 6 := by
            dsimp [m₃]; ring
        _ = 64 * r₀ ^ 6 * ((8 * Real.rpow r₀ (9 / 2 : ℝ))⁻¹ * Real.rpow γ₁ (3 / 2 : ℝ)) *
              (γ₂ / (36 * ((1 / 8 : ℝ) * Real.rpow r₀ (1 / 2) * Real.rpow γ₁ (1 / 2) * Real.rpow κ₁ (1 / 2)))) *
              Real.rpow κ₁ (3 / 2 : ℝ) * κ₂ := by
            rw [hD1_6, hD2_6, hk1_6, hk2_6, ← hb2_eq]
        _ = (16 / 9 : ℝ) * (r₀ ^ 6 * (Real.rpow r₀ (9 / 2 : ℝ))⁻¹ * (Real.rpow r₀ (1 / 2 : ℝ))⁻¹) *
              (Real.rpow γ₁ (3 / 2 : ℝ) * (Real.rpow γ₁ (1 / 2 : ℝ))⁻¹) *
              (Real.rpow κ₁ (3 / 2 : ℝ) * (Real.rpow κ₁ (1 / 2 : ℝ))⁻¹) * κ₂ * γ₂ := by
            have h8ne : (8 : ℝ) ≠ 0 := by norm_num
            have h36ne : (36 : ℝ) ≠ 0 := by norm_num
            have hrp1 : (Real.rpow r₀ (9 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr₀_pos _).ne'
            have hrp2 : (Real.rpow r₀ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr₀_pos _).ne'
            have hrp3 : (Real.rpow γ₁ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hγ₁ _).ne'
            have hrp4 : (Real.rpow κ₁ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hκ₁_pos _).ne'
            field_simp [h8ne, h36ne, hrp1, hrp2, hrp3, hrp4]
            ring
        _ = (16 / 9 : ℝ) * m₁ := by
            rw [hr0_pow, hγ1_pow, hκ1_pow]
            dsimp [m₁]; ring
    have h0 : (ψ₃ z 0).re = m₁ * (z 0).re := by simp [ψ₃]
    have h1 : ‖ψ₃ z 1‖ ^ 4 = m₂ ^ 4 * ‖z 1‖ ^ 4 := by
      simp only [ψ₃, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hm₂_nn, mul_pow]
    have h2 : ‖ψ₃ z 2‖ ^ 6 = m₃ ^ 6 * ‖z 2‖ ^ 6 := by
      simp only [ψ₃, Matrix.cons_val, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hm₃_nn, mul_pow]
    dsimp [r]
    rw [h0, h1, h2, hm2_4, hm3_6]
    field_simp [hm₁_pos.ne']

private theorem contDiff_modelR (c₁ c₂ : ℝ) :
    ContDiff ℝ ∞ (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) := by
  have hproj : ∀ k : Fin 3, ContDiff ℝ ∞ (fun ζ : Cn 3 => ζ k) := fun k =>
    ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hre0 : ContDiff ℝ ∞ (fun ζ : Cn 3 => 2 * (ζ 0).re) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp (hproj 0))
  have hnsq : ∀ k : Fin 3, ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ k‖ ^ 2) := fun k => by
    have heq : (fun ζ : Cn 3 => ‖ζ k‖ ^ 2) = fun ζ => (ζ k * conj (ζ k)).re := by
      funext ζ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.contDiff.comp ((hproj k).mul (Complex.conjCLE.contDiff.comp (hproj k)))
  have hp4 : ContDiff ℝ ∞ (fun ζ : Cn 3 => c₁ * ‖ζ 1‖ ^ 4) := by
    have heq : (fun ζ : Cn 3 => c₁ * ‖ζ 1‖ ^ 4) = fun ζ => c₁ * (‖ζ 1‖ ^ 2) ^ 2 := by
      funext ζ; ring
    rw [heq]
    exact contDiff_const.mul ((hnsq 1).pow 2)
  have hp6 : ContDiff ℝ ∞ (fun ζ : Cn 3 => c₂ * ‖ζ 2‖ ^ 6) := by
    have heq : (fun ζ : Cn 3 => c₂ * ‖ζ 2‖ ^ 6) = fun ζ => c₂ * (‖ζ 2‖ ^ 2) ^ 3 := by
      funext ζ; ring
    rw [heq]
    exact contDiff_const.mul ((hnsq 2).pow 3)
  exact (hre0.add hp4).add hp6

private theorem cplx_modelR_eq (c₁ c₂ : ℝ) :
    cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) =
      fun ζ : Cn 3 =>
        (ζ 0 + conj (ζ 0)) + (c₁ : ℂ) * (ζ 1) ^ 2 * (conj (ζ 1)) ^ 2 +
          (c₂ : ℂ) * (ζ 2) ^ 3 * (conj (ζ 2)) ^ 3 := by
  funext ζ
  have h0 : ((2 * (ζ 0).re : ℝ) : ℂ) = ζ 0 + conj (ζ 0) := by
    rw [Complex.add_conj]
  have h1 : ((c₁ * ‖ζ 1‖ ^ 4 : ℝ) : ℂ) = (c₁ : ℂ) * (ζ 1) ^ 2 * (conj (ζ 1)) ^ 2 := by
    have hsq : ((‖ζ 1‖ ^ 2 : ℝ) : ℂ) = ζ 1 * conj (ζ 1) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h4 : ((‖ζ 1‖ ^ 4 : ℝ) : ℂ) = (ζ 1) ^ 2 * (conj (ζ 1)) ^ 2 := by
      calc ((‖ζ 1‖ ^ 4 : ℝ) : ℂ) = (((‖ζ 1‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
        _ = (ζ 1 * conj (ζ 1)) ^ 2 := by rw [hsq]
        _ = (ζ 1) ^ 2 * (conj (ζ 1)) ^ 2 := by ring
    rw [Complex.ofReal_mul, h4]; ring
  have h2 : ((c₂ * ‖ζ 2‖ ^ 6 : ℝ) : ℂ) = (c₂ : ℂ) * (ζ 2) ^ 3 * (conj (ζ 2)) ^ 3 := by
    have hsq : ((‖ζ 2‖ ^ 2 : ℝ) : ℂ) = ζ 2 * conj (ζ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h6 : ((‖ζ 2‖ ^ 6 : ℝ) : ℂ) = (ζ 2) ^ 3 * (conj (ζ 2)) ^ 3 := by
      calc ((‖ζ 2‖ ^ 6 : ℝ) : ℂ) = (((‖ζ 2‖ ^ 2 : ℝ) : ℂ)) ^ 3 := by push_cast; ring
        _ = (ζ 2 * conj (ζ 2)) ^ 3 := by rw [hsq]
        _ = (ζ 2) ^ 3 * (conj (ζ 2)) ^ 3 := by ring
    rw [Complex.ofReal_mul, h6]; ring
  simp only [cplx_apply, Complex.ofReal_add, h0, h1, h2]

private theorem dz_conj_coord {n : ℕ} (j k : Fin n) (x : Cn n) :
    dz j (fun z : Cn n => conj (z k)) x = 0 := by
  apply Complex.conjCLE.injective
  change conj _ = conj 0
  rw [conj_dz]
  have hcc : (fun y : Cn n => conj (conj (y k))) = fun y => y k :=
    funext fun y => Complex.conj_conj (y k)
  rw [hcc]
  have hdc : dzbar j (fun w : Cn n => w k) x = 0 := Catlin.dzbar_coord j k x
  rw [hdc, map_zero]

private theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (x : Cn n) :
    dzbar j (fun z : Cn n => conj (z k)) x = if k = j then 1 else 0 := by
  rw [← conj_dz (f := fun z : Cn n => z k), dz_coord]
  split_ifs <;> simp

private theorem dz_const_mul' {n : ℕ} (c : ℂ) {f : Cn n → ℂ} {ζ : Cn n}
    (hf : DifferentiableAt ℝ f ζ) (j : Fin n) :
    dz j (fun z => c * f z) ζ = c * dz j f ζ := by
  have hc : DifferentiableAt ℝ (fun _ : Cn n => c) ζ := differentiableAt_const _
  rw [dz_mul hc hf j]
  have hdc : dz j (fun _ : Cn n => c) ζ = 0 := by simp [dz, dzDir]
  rw [hdc, zero_mul, zero_add]

private theorem dz_pow_two' {n : ℕ} {f : Cn n → ℂ} {ζ : Cn n}
    (hf : DifferentiableAt ℝ f ζ) (j : Fin n) :
    dz j (fun z => (f z) ^ 2) ζ = 2 * f ζ * dz j f ζ := by
  have heq : (fun z : Cn n => (f z) ^ 2) = fun z => f z * f z := by funext z; ring
  rw [heq, dz_mul hf hf j]; ring

private theorem dz_pow_three' {n : ℕ} {f : Cn n → ℂ} {ζ : Cn n}
    (hf : DifferentiableAt ℝ f ζ) (j : Fin n) :
    dz j (fun z => (f z) ^ 3) ζ = 3 * (f ζ) ^ 2 * dz j f ζ := by
  have heq : (fun z : Cn n => (f z) ^ 3) = fun z => f z * (f z) ^ 2 := by funext z; ring
  have hf2 : DifferentiableAt ℝ (fun z : Cn n => (f z) ^ 2) ζ := hf.pow 2
  rw [heq, dz_mul hf hf2 j, dz_pow_two' hf j]; ring

private theorem dz_modelR (c₁ c₂ : ℝ) (j : Fin 3) (ζ : Cn 3) :
    dz j (cplx (fun z : Cn 3 => 2 * (z 0).re + c₁ * ‖z 1‖ ^ 4 + c₂ * ‖z 2‖ ^ 6)) ζ =
      if j = 0 then 1
      else if j = 1 then 2 * (c₁ : ℂ) * ζ 1 * (conj (ζ 1)) ^ 2
      else 3 * (c₂ : ℂ) * (ζ 2) ^ 2 * (conj (ζ 2)) ^ 3 := by
  rw [cplx_modelR_eq]
  have hproj : ∀ k : Fin 3, DifferentiableAt ℝ (fun z : Cn 3 => z k) ζ := fun k =>
    ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hconj : ∀ k : Fin 3, DifferentiableAt ℝ (fun z : Cn 3 => conj (z k)) ζ := fun k =>
    Complex.conjCLE.differentiableAt.comp ζ (hproj k)
  let F0 : Cn 3 → ℂ := fun z => z 0 + conj (z 0)
  let F1 : Cn 3 → ℂ := fun z => (c₁ : ℂ) * (z 1) ^ 2 * (conj (z 1)) ^ 2
  let F2 : Cn 3 → ℂ := fun z => (c₂ : ℂ) * (z 2) ^ 3 * (conj (z 2)) ^ 3
  have hf0 : DifferentiableAt ℝ F0 ζ := (hproj 0).add (hconj 0)
  have hf1 : DifferentiableAt ℝ F1 ζ :=
    ((differentiableAt_const _).mul ((hproj 1).pow 2)).mul ((hconj 1).pow 2)
  have hf2 : DifferentiableAt ℝ F2 ζ :=
    ((differentiableAt_const _).mul ((hproj 2).pow 3)).mul ((hconj 2).pow 3)
  have hdz0 : dz j F0 ζ = if j = 0 then 1 else 0 := by
    change dz j ((fun z : Cn 3 => z 0) + (fun z : Cn 3 => conj (z 0))) ζ = _
    rw [dz_add j (hproj 0) (hconj 0), dz_coord, dz_conj_coord, add_zero]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  have hdz1 : dz j F1 ζ = if j = 1 then 2 * (c₁ : ℂ) * ζ 1 * (conj (ζ 1)) ^ 2 else 0 := by
    have hF1a : DifferentiableAt ℝ (fun z : Cn 3 => (c₁ : ℂ) * (z 1) ^ 2) ζ :=
      (differentiableAt_const _).mul ((hproj 1).pow 2)
    have hF1b : DifferentiableAt ℝ (fun z : Cn 3 => (conj (z 1)) ^ 2) ζ := (hconj 1).pow 2
    change dz j (fun z => ((c₁ : ℂ) * (z 1) ^ 2) * (conj (z 1)) ^ 2) ζ = _
    rw [dz_mul hF1a hF1b j, dz_pow_two' (hconj 1) j, dz_conj_coord, mul_zero,
      mul_zero, add_zero, dz_const_mul' (c₁ : ℂ) (show DifferentiableAt ℝ (fun z : Cn 3 => (z 1) ^ 2) ζ from (hproj 1).pow 2) j, dz_pow_two' (hproj 1) j,
      dz_coord]
    by_cases hj : j = 1 <;> simp only [hj, eq_comm, ↓reduceIte, mul_one, mul_zero, zero_mul]; try ring
  have hdz2 : dz j F2 ζ = if j = 2 then 3 * (c₂ : ℂ) * (ζ 2) ^ 2 * (conj (ζ 2)) ^ 3 else 0 := by
    have hF2a : DifferentiableAt ℝ (fun z : Cn 3 => (c₂ : ℂ) * (z 2) ^ 3) ζ :=
      (differentiableAt_const _).mul ((hproj 2).pow 3)
    have hF2b : DifferentiableAt ℝ (fun z : Cn 3 => (conj (z 2)) ^ 3) ζ := (hconj 2).pow 3
    change dz j (fun z => ((c₂ : ℂ) * (z 2) ^ 3) * (conj (z 2)) ^ 3) ζ = _
    rw [dz_mul hF2a hF2b j, dz_pow_three' (hconj 2) j, dz_conj_coord, mul_zero,
      mul_zero, add_zero, dz_const_mul' (c₂ : ℂ) (show DifferentiableAt ℝ (fun z : Cn 3 => (z 2) ^ 3) ζ from (hproj 2).pow 3) j, dz_pow_three' (hproj 2) j,
      dz_coord]
    by_cases hj : j = 2 <;> simp only [hj, eq_comm, ↓reduceIte, mul_one, mul_zero, zero_mul]; try ring
  change dz j ((F0 + F1) + F2) ζ = _
  rw [dz_add j (hf0.add hf1) hf2, dz_add j hf0 hf1, hdz0, hdz1, hdz2]
  fin_cases j <;> simp

private theorem fderiv_modelR_ne_zero (c₁ c₂ : ℝ) (z : Cn 3) :
    fderiv ℝ (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) z ≠ 0 := by
  intro h0
  have hdz0 := dz_modelR c₁ c₂ 0 z
  simp only [↓reduceIte] at hdz0
  have hcplx : fderiv ℝ (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) z = 0 := by
    have hr_diff : DifferentiableAt ℝ (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) z :=
      (contDiff_modelR c₁ c₂).differentiable (by simp) z
    have hcomp : HasFDerivAt (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hr_diff.hasFDerivAt
    rw [hcomp.fderiv, h0]
    ext v; simp
  have hdz_zero : dz 0 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) z = 0 := by
    simp [dz, dzDir, hcplx]
  rw [hdz0] at hdz_zero
  exact one_ne_zero hdz_zero

private theorem dzbar_modelR (c₁ c₂ : ℝ) (j : Fin 3) (ζ : Cn 3) :
    dzbar j (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) ζ =
      if j = 0 then 1
      else if j = 1 then 2 * (c₁ : ℂ) * (ζ 1) ^ 2 * conj (ζ 1)
      else 3 * (c₂ : ℂ) * (ζ 2) ^ 3 * (conj (ζ 2)) ^ 2 := by
  rw [Catlin.dzbar_cplx, dz_modelR]
  fin_cases j
  · simp
  · simp [map_mul, map_pow, Complex.conj_ofReal, map_ofNat]; ring
  · simp [map_mul, map_pow, Complex.conj_ofReal, map_ofNat]; ring

private theorem leviAt_modelR (c₁ c₂ : ℝ) (z ξ η : Cn 3) :
    leviAt (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) z ξ η =
      4 * (c₁ : ℂ) * z 1 * conj (z 1) * ξ 1 * conj (η 1) +
        9 * (c₂ : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 2 * ξ 2 * conj (η 2) := by
  have hproj : ∀ k : Fin 3, DifferentiableAt ℝ (fun w : Cn 3 => w k) z := fun k =>
    ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hconj : ∀ k : Fin 3, DifferentiableAt ℝ (fun w : Cn 3 => conj (w k)) z := fun k =>
    Complex.conjCLE.differentiableAt.comp z (hproj k)
  have h0 : ∀ j : Fin 3,
      dz j (dzbar 0 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6))) z = 0 := by
    intro j
    have heq : dzbar 0 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) =
        fun _ => (1 : ℂ) := by
      funext w; rw [dzbar_modelR]; rfl
    rw [heq]
    exact dz_const j 1 z
  have h1 : ∀ j : Fin 3,
      dz j (dzbar 1 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6))) z =
        if j = 1 then 4 * (c₁ : ℂ) * z 1 * conj (z 1) else 0 := by
    intro j
    have heq : dzbar 1 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) =
        fun w => (2 * (c₁ : ℂ) * (w 1) ^ 2) * conj (w 1) := by
      funext w; rw [dzbar_modelR]; rfl
    rw [heq]
    have ha : DifferentiableAt ℝ (fun w : Cn 3 => 2 * (c₁ : ℂ) * (w 1) ^ 2) z :=
      (differentiableAt_const _).mul ((hproj 1).pow 2)
    have hp2 : DifferentiableAt ℝ (fun w : Cn 3 => (w 1) ^ 2) z := (hproj 1).pow 2
    rw [dz_mul ha (hconj 1) j, dz_conj_coord, mul_zero, add_zero,
      dz_const_mul' (2 * (c₁ : ℂ)) hp2 j, dz_pow_two' (hproj 1) j, dz_coord]
    by_cases hj : j = 1 <;> simp only [hj, eq_comm, ↓reduceIte, mul_one, mul_zero, zero_mul]
    ring
  have h2 : ∀ j : Fin 3,
      dz j (dzbar 2 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6))) z =
        if j = 2 then 9 * (c₂ : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 2 else 0 := by
    intro j
    have heq : dzbar 2 (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) =
        fun w => (3 * (c₂ : ℂ) * (w 2) ^ 3) * (conj (w 2)) ^ 2 := by
      funext w; rw [dzbar_modelR]; rfl
    rw [heq]
    have ha : DifferentiableAt ℝ (fun w : Cn 3 => 3 * (c₂ : ℂ) * (w 2) ^ 3) z :=
      (differentiableAt_const _).mul ((hproj 2).pow 3)
    have hb : DifferentiableAt ℝ (fun w : Cn 3 => (conj (w 2)) ^ 2) z := (hconj 2).pow 2
    have hp3 : DifferentiableAt ℝ (fun w : Cn 3 => (w 2) ^ 3) z := (hproj 2).pow 3
    rw [dz_mul ha hb j, dz_pow_two' (hconj 2) j, dz_conj_coord, mul_zero, mul_zero,
      add_zero, dz_const_mul' (3 * (c₂ : ℂ)) hp3 j, dz_pow_three' (hproj 2) j, dz_coord]
    by_cases hj : j = 2 <;> simp only [hj, eq_comm, ↓reduceIte, mul_one, mul_zero, zero_mul]
    ring
  rw [leviAt_def]
  simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2]
  simp [Fin.isValue]

private noncomputable def modelPoly (c₁ c₂ : ℝ) : Poly (Fin 3) :=
  Poly.zmono (unitMidx 0) 0 + Poly.zmono 0 (unitMidx 0) +
    MvPolynomial.C (c₁ : ℂ) * Poly.zmono (2 • unitMidx 1) (2 • unitMidx 1) +
    MvPolynomial.C (c₂ : ℂ) * Poly.zmono (3 • unitMidx 2) (3 • unitMidx 2)

private theorem toFn_modelPoly (c₁ c₂ : ℝ) :
    Poly.toFn (modelPoly c₁ c₂) =
      cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6) := by
  funext z
  change Poly.zeval (modelPoly c₁ c₂) (fun j => z j) = _
  have hm0 : Poly.zeval (Poly.zmono (unitMidx 0) (0 : Fin 3 → ℕ)) (fun j => z j) = z 0 := by
    simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
  have hm0b : Poly.zeval (Poly.zmono (0 : Fin 3 → ℕ) (unitMidx 0)) (fun j => z j) = conj (z 0) := by
    simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
  have hm1 : Poly.zeval (Poly.zmono (2 • unitMidx 1) (2 • unitMidx 1)) (fun j => z j) =
      (z 1) ^ 2 * (conj (z 1)) ^ 2 := by
    simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
  have hm2 : Poly.zeval (Poly.zmono (3 • unitMidx 2) (3 • unitMidx 2)) (fun j => z j) =
      (z 2) ^ 3 * (conj (z 2)) ^ 3 := by
    simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
  have hre : z 0 + conj (z 0) = ((2 * (z 0).re : ℝ) : ℂ) := Complex.add_conj (z 0)
  have h1 : (z 1) ^ 2 * (conj (z 1)) ^ 2 = ((‖z 1‖ ^ 4 : ℝ) : ℂ) := by
    calc (z 1) ^ 2 * (conj (z 1)) ^ 2 = (z 1 * conj (z 1)) ^ 2 := by ring
      _ = ((‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((‖z 1‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (z 2) ^ 3 * (conj (z 2)) ^ 3 = ((‖z 2‖ ^ 6 : ℝ) : ℂ) := by
    calc (z 2) ^ 3 * (conj (z 2)) ^ 3 = (z 2 * conj (z 2)) ^ 3 := by ring
      _ = ((‖z 2‖ ^ 2 : ℝ) : ℂ) ^ 3 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((‖z 2‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring
  simp only [modelPoly, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_C, hm0, hm0b, hm1, hm2]
  change (z 0 + conj (z 0)) + (c₁ : ℂ) * ((z 1) ^ 2 * (conj (z 1)) ^ 2) +
      (c₂ : ℂ) * ((z 2) ^ 3 * (conj (z 2)) ^ 3) =
    ((2 * (z 0).re + c₁ * ‖z 1‖ ^ 4 + c₂ * ‖z 2‖ ^ 6 : ℝ) : ℂ)
  rw [hre, h1, h2]
  push_cast
  ring

private theorem wirt_modelR_zero (c₁ c₂ : ℝ) (α β : Fin 3 → ℕ) :
    wirt α β (cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + c₁ * ‖ζ 1‖ ^ 4 + c₂ * ‖ζ 2‖ ^ 6)) 0 =
      ((if unitMidx 0 = α ∧ (0 : Fin 3 → ℕ) = β then (1 : ℂ) else 0) +
       (if (0 : Fin 3 → ℕ) = α ∧ unitMidx 0 = β then (1 : ℂ) else 0) +
       (c₁ : ℂ) * (if 2 • unitMidx 1 = α ∧ 2 • unitMidx 1 = β then (1 : ℂ) else 0) +
       (c₂ : ℂ) * (if 3 • unitMidx 2 = α ∧ 3 • unitMidx 2 = β then (1 : ℂ) else 0)) *
        ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  rw [← toFn_modelPoly c₁ c₂, Poly.wirt_toFn_zero]
  have hz : Poly.zcoeff (modelPoly c₁ c₂) α β =
      (if unitMidx 0 = α ∧ (0 : Fin 3 → ℕ) = β then (1 : ℂ) else 0) +
      (if (0 : Fin 3 → ℕ) = α ∧ unitMidx 0 = β then (1 : ℂ) else 0) +
      (c₁ : ℂ) * (if 2 • unitMidx 1 = α ∧ 2 • unitMidx 1 = β then (1 : ℂ) else 0) +
      (c₂ : ℂ) * (if 3 • unitMidx 2 = α ∧ 3 • unitMidx 2 = β then (1 : ℂ) else 0) := by
    dsimp [modelPoly]
    rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add,
      MvPolynomial.C_mul', MvPolynomial.C_mul', Poly.zcoeff_smul, Poly.zcoeff_smul]
    rw [Poly.zcoeff_zmono, Poly.zcoeff_zmono, Poly.zcoeff_zmono, Poly.zcoeff_zmono]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;>
      · split_ifs <;> rfl
  rw [hz]

private theorem pderiv_smul {ι : Type*} (x : ι ⊕ ι) (c : ℂ) (p : Poly ι) :
    MvPolynomial.pderiv x (c • p) = c • MvPolynomial.pderiv x p := by
  rw [← MvPolynomial.C_mul', MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, MvPolynomial.C_mul']

private theorem pderiv_iterate_smul {ι : Type*} (x : ι ⊕ ι) (k : ℕ) (c : ℂ) (p : Poly ι) :
    (MvPolynomial.pderiv x)^[k] (c • p) = c • ((MvPolynomial.pderiv x)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pderiv_smul, Function.iterate_succ_apply']

private theorem pderiv_iterate_zmono_inl {n : ℕ} (i : Fin n) (k : ℕ) (μ ν : Fin n → ℕ) :
    (MvPolynomial.pderiv (Sum.inl i))^[k] (Poly.zmono μ ν : Poly (Fin n)) =
      (Nat.descFactorial (μ i) k : ℂ) •
        Poly.zmono (fun j => if j = i then μ j - k else μ j) ν := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.descFactorial_zero, Nat.cast_one, one_smul,
      Nat.sub_zero, ite_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_smul, Poly.pderivZ_zmono, smul_smul]
    have hmu : (fun j : Fin n => if j = i then μ j - k else μ j) - Pi.single i 1 =
        (fun j => if j = i then μ j - (k + 1) else μ j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [Nat.sub_sub]
      · simp [hj]
    rw [hmu]
    simp only [↓reduceIte]
    have hmul : (Nat.descFactorial (μ i) k : ℂ) * ((μ i - k : ℕ) : ℂ) =
        (Nat.descFactorial (μ i) (k + 1) : ℂ) := by rw [Nat.descFactorial_succ]; push_cast; ring
    rw [hmul]

private theorem pderiv_iterate_zmono_inr {n : ℕ} (i : Fin n) (k : ℕ) (μ ν : Fin n → ℕ) :
    (MvPolynomial.pderiv (Sum.inr i))^[k] (Poly.zmono μ ν : Poly (Fin n)) =
      (Nat.descFactorial (ν i) k : ℂ) •
        Poly.zmono μ (fun j => if j = i then ν j - k else ν j) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.descFactorial_zero, Nat.cast_one, one_smul,
      Nat.sub_zero, ite_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_smul, Poly.pderivZbar_zmono, smul_smul]
    have hnu : (fun j : Fin n => if j = i then ν j - k else ν j) - Pi.single i 1 =
        (fun j => if j = i then ν j - (k + 1) else ν j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [Nat.sub_sub]
      · simp [hj]
    rw [hnu]
    simp only [↓reduceIte]
    have hmul : (Nat.descFactorial (ν i) k : ℂ) * ((ν i - k : ℕ) : ℂ) =
        (Nat.descFactorial (ν i) (k + 1) : ℂ) := by rw [Nat.descFactorial_succ]; push_cast; ring
    rw [hmul]

private theorem foldr_pderiv_zmono_inl {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (α μ ν : Fin n → ℕ) :
    l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[α j] q) (Poly.zmono μ ν : Poly (Fin n)) =
      (∏ j ∈ l.toFinset, (Nat.descFactorial (μ j) (α j) : ℂ)) •
        Poly.zmono (fun j => if j ∈ l then μ j - α j else μ j) ν := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    simp only [List.foldr_cons]
    rw [ih hl', pderiv_iterate_smul, pderiv_iterate_zmono_inl, smul_smul]
    have hif : (fun j => if j = a then (if j ∈ l' then μ j - α j else μ j) - α a
        else (if j ∈ l' then μ j - α j else μ j)) =
        (fun j => if j ∈ a :: l' then μ j - α j else μ j) := by
      ext j
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]
    have ha_val : (if a ∈ l' then μ a - α a else μ a) = μ a := by simp [ha]
    rw [hif, ha_val, List.toFinset_cons, Finset.prod_insert (by simp [ha]), mul_comm]

private theorem foldr_pderiv_zmono_inr {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (β μ ν : Fin n → ℕ) :
    l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inr j))^[β j] q) (Poly.zmono μ ν : Poly (Fin n)) =
      (∏ j ∈ l.toFinset, (Nat.descFactorial (ν j) (β j) : ℂ)) •
        Poly.zmono μ (fun j => if j ∈ l then ν j - β j else ν j) := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    simp only [List.foldr_cons]
    rw [ih hl', pderiv_iterate_smul, pderiv_iterate_zmono_inr, smul_smul]
    have hif : (fun j => if j = a then (if j ∈ l' then ν j - β j else ν j) - β a
        else (if j ∈ l' then ν j - β j else ν j)) =
        (fun j => if j ∈ a :: l' then ν j - β j else ν j) := by
      ext j
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]
    have ha_val : (if a ∈ l' then ν a - β a else ν a) = ν a := by simp [ha]
    rw [hif, ha_val, List.toFinset_cons, Finset.prod_insert (by simp [ha]), mul_comm]

private theorem foldr_pderiv_smul_inl {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (c : ℂ) (p : Poly (Fin n)) :
    l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[α j] q) (c • p) =
      c • l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[α j] q) p := by
  induction l with
  | nil => rfl
  | cons a l' ih => simp only [List.foldr_cons]; rw [ih, pderiv_iterate_smul]

private theorem wirtPoly_zmono {n : ℕ} (α β μ ν : Fin n → ℕ) :
    Poly.wirtPoly α β (Poly.zmono μ ν : Poly (Fin n)) =
      ((∏ j : Fin n, (Nat.descFactorial (μ j) (α j) : ℂ)) *
        (∏ j : Fin n, (Nat.descFactorial (ν j) (β j) : ℂ))) •
        Poly.zmono (fun j => μ j - α j) (fun j => ν j - β j) := by
  rw [Poly.wirtPoly, foldr_pderiv_zmono_inr (List.finRange n) (List.nodup_finRange n) β μ ν,
    foldr_pderiv_smul_inl, foldr_pderiv_zmono_inl (List.finRange n) (List.nodup_finRange n) α μ,
    smul_smul]
  have h1 : (List.finRange n).toFinset = Finset.univ := List.toFinset_finRange n
  have h2 : (fun j : Fin n => if j ∈ List.finRange n then μ j - α j else μ j) =
      fun j => μ j - α j := by ext j; simp
  have h3 : (fun j : Fin n => if j ∈ List.finRange n then ν j - β j else ν j) =
      fun j => ν j - β j := by ext j; simp
  rw [h1, h2, h3, mul_comm]

private theorem descFactorial_mul_factorial_sub (m k : ℕ) (hk : k ≤ m) :
    m.descFactorial k * (m - k).factorial = m.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hpos : 0 < m - k := Nat.sub_pos_of_lt hk
    have hfac : (m - k) * (m - (k + 1)).factorial = (m - k).factorial := by
      have h1 : m - (k + 1) = (m - k) - 1 := by omega
      rw [h1]
      exact Nat.mul_factorial_pred hpos.ne'
    calc m.descFactorial (k + 1) * (m - (k + 1)).factorial
        = (m.descFactorial k * (m - k)) * (m - (k + 1)).factorial := by
          rw [Nat.descFactorial_succ]; ring
      _ = m.descFactorial k * ((m - k) * (m - (k + 1)).factorial) := by ring
      _ = m.descFactorial k * (m - k).factorial := by rw [hfac]
      _ = m.factorial := ih hk'

private theorem descFactorial_le_factorial (m k : ℕ) : m.descFactorial k ≤ m.factorial := by
  by_cases h : m < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; exact Nat.zero_le _
  · have hk : k ≤ m := Nat.le_of_not_lt h
    have hmul := descFactorial_mul_factorial_sub m k hk
    have hpos : 0 < (m - k).factorial := Nat.factorial_pos _
    calc m.descFactorial k ≤ m.descFactorial k * (m - k).factorial := Nat.le_mul_of_pos_right _ hpos
      _ = m.factorial := hmul

private theorem norm_wirt_toFn_zmono_le {n : ℕ} (α β μ ν : Fin n → ℕ) (w : Cn n) :
    ‖wirt α β (Poly.toFn (Poly.zmono μ ν)) w‖ ≤
      ((midxFact μ : ℝ) * (midxFact ν : ℝ)) *
        ∏ j : Fin n, ‖w j‖ ^ ((μ j - α j) + (ν j - β j)) := by
  rw [Poly.wirt_toFn, wirtPoly_zmono]
  change ‖Poly.zeval _ (fun j => w j)‖ ≤ _
  have hsmul : ∀ (c : ℂ) (p : Poly (Fin n)) (x : Fin n → ℂ),
      Poly.zeval (c • p) x = c * Poly.zeval p x := by
    intro c p x; simp [Poly.zeval, Algebra.smul_def]
  rw [hsmul, Poly.zeval_mono, norm_mul, norm_mul]
  have hcoeff1 : ‖∏ j : Fin n, (Nat.descFactorial (μ j) (α j) : ℂ)‖ ≤ (midxFact μ : ℝ) := by
    rw [norm_prod]
    simp only [Complex.norm_natCast]
    have hnat : (∏ j : Fin n, Nat.descFactorial (μ j) (α j)) ≤ midxFact μ :=
      Finset.prod_le_prod fun j _ => descFactorial_le_factorial (μ j) (α j)
    exact_mod_cast hnat
  have hcoeff2 : ‖∏ j : Fin n, (Nat.descFactorial (ν j) (β j) : ℂ)‖ ≤ (midxFact ν : ℝ) := by
    rw [norm_prod]
    simp only [Complex.norm_natCast]
    have hnat : (∏ j : Fin n, Nat.descFactorial (ν j) (β j)) ≤ midxFact ν :=
      Finset.prod_le_prod fun j _ => descFactorial_le_factorial (ν j) (β j)
    exact_mod_cast hnat
  have hz : ‖(∏ i : Fin n, w i ^ (μ i - α i)) * ∏ i : Fin n, conj (w i) ^ (ν i - β i)‖ =
      ∏ j : Fin n, ‖w j‖ ^ ((μ j - α j) + (ν j - β j)) := by
    rw [norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
  rw [hz]
  have h12 : ‖∏ j : Fin n, (Nat.descFactorial (μ j) (α j) : ℂ)‖ *
      ‖∏ j : Fin n, (Nat.descFactorial (ν j) (β j) : ℂ)‖ ≤
      (midxFact μ : ℝ) * (midxFact ν : ℝ) :=
    mul_le_mul hcoeff1 hcoeff2 (norm_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right h12 (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)

private theorem norm_wirt_Ltheta1_coeff_le (k : Fin 3) (α β : Fin 3 → ℕ)
    {w : Cn 3} (hw : w ∈ polydiscR 3 (1 / 2)) :
    ‖wirt α β (VField.coeff (VField.ofCoeff fun (k' : Fin 3) (z : Cn 3) =>
      if k' = 0 then -(1 / 2 : ℂ) * z 1 * (conj (z 1)) ^ 2
      else if k' = 1 then 1 else 0) k) w‖ ≤ 2 := by
  fin_cases k <;> dsimp [VField.ofCoeff, VField.coeff]
  · have heq : (fun z : Cn 3 => -(1 / 2 : ℂ) * z 1 * (conj (z 1)) ^ 2) =
        fun z => (-(1 / 2 : ℂ)) * Poly.toFn (Poly.zmono (unitMidx 1) (2 • unitMidx 1)) z := by
      funext z
      change -(1 / 2 : ℂ) * z 1 * (conj (z 1)) ^ 2 =
        -(1 / 2 : ℂ) * Poly.zeval (Poly.zmono (unitMidx 1) (2 • unitMidx 1)) (fun j => z j)
      simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
      ring
    rw [heq, wirt_const_mul, norm_mul]
    have hc : ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by simp
    have hmon := norm_wirt_toFn_zmono_le α β (unitMidx 1) (2 • unitMidx 1) w
    have hfact : (midxFact (unitMidx (1 : Fin 3)) : ℝ) * (midxFact (2 • unitMidx (1 : Fin 3)) : ℝ) = 2 := by
      simp [midxFact, Fin.prod_univ_three, unitMidx]
    have hprod : ∏ j : Fin 3, ‖w j‖ ^ ((unitMidx 1 j - α j) + ((2 • unitMidx 1) j - β j)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ => pow_nonneg (norm_nonneg _) _) fun j _ => ?_
      have hwj : ‖w j‖ ≤ 1 := le_trans (hw j).le (by norm_num)
      exact pow_le_one₀ (norm_nonneg _) hwj
    rw [hfact] at hmon
    have hmon2 : ‖wirt α β (Poly.toFn (Poly.zmono (unitMidx 1) (2 • unitMidx 1))) w‖ ≤ 2 := by
      calc ‖wirt α β (Poly.toFn (Poly.zmono (unitMidx 1) (2 • unitMidx 1))) w‖
          ≤ 2 * ∏ j : Fin 3, ‖w j‖ ^ ((unitMidx 1 j - α j) + ((2 • unitMidx 1) j - β j)) := hmon
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 2 := by ring
    rw [hc]
    linarith
  · have heq : (fun _ : Cn 3 => (1 : ℂ)) = Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0) := by
      funext z; simp [Poly.toFn, Poly.zeval_mono]
    rw [heq]
    have hmon : ‖wirt α β (Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0)) w‖ ≤ 1 := by
      simpa [midxFact] using norm_wirt_toFn_zmono_le α β (0 : Fin 3 → ℕ) 0 w
    linarith
  · have hzero : (fun _ : Cn 3 => (0 : ℂ)) =
        fun z => (0 : ℂ) * Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0) z := by funext z; simp
    rw [hzero, wirt_const_mul]; simp

private theorem norm_wirt_Ltheta2_coeff_le (k : Fin 3) (α β : Fin 3 → ℕ)
    {w : Cn 3} (hw : w ∈ polydiscR 3 (1 / 2)) :
    ‖wirt α β (VField.coeff (VField.ofCoeff fun (k' : Fin 3) (z : Cn 3) =>
      if k' = 0 then -(1 / 12 : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 3
      else if k' = 2 then 1 else 0) k) w‖ ≤ 2 := by
  fin_cases k <;> dsimp [VField.ofCoeff, VField.coeff]
  · have heq : (fun z : Cn 3 => -(1 / 12 : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 3) =
        fun z => (-(1 / 12 : ℂ)) * Poly.toFn (Poly.zmono (2 • unitMidx 2) (3 • unitMidx 2)) z := by
      funext z
      change -(1 / 12 : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 3 =
        -(1 / 12 : ℂ) * Poly.zeval (Poly.zmono (2 • unitMidx 2) (3 • unitMidx 2)) (fun j => z j)
      simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
      ring
    rw [heq, wirt_const_mul, norm_mul]
    have hc : ‖-(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
    have hmon := norm_wirt_toFn_zmono_le α β (2 • unitMidx 2) (3 • unitMidx 2) w
    have hfact : (midxFact (2 • unitMidx (2 : Fin 3)) : ℝ) * (midxFact (3 • unitMidx (2 : Fin 3)) : ℝ) = 12 := by
      simp [midxFact, Fin.prod_univ_three, unitMidx]
      norm_num
    have hprod : ∏ j : Fin 3, ‖w j‖ ^ (((2 • unitMidx 2) j - α j) + ((3 • unitMidx 2) j - β j)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ => pow_nonneg (norm_nonneg _) _) fun j _ => ?_
      have hwj : ‖w j‖ ≤ 1 := le_trans (hw j).le (by norm_num)
      exact pow_le_one₀ (norm_nonneg _) hwj
    rw [hfact] at hmon
    have hmon12 : ‖wirt α β (Poly.toFn (Poly.zmono (2 • unitMidx 2) (3 • unitMidx 2))) w‖ ≤ 12 := by
      calc ‖wirt α β (Poly.toFn (Poly.zmono (2 • unitMidx 2) (3 • unitMidx 2))) w‖
          ≤ 12 * ∏ j : Fin 3, ‖w j‖ ^ (((2 • unitMidx 2) j - α j) + ((3 • unitMidx 2) j - β j)) := hmon
        _ ≤ 12 * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 12 := by ring
    rw [hc]
    linarith
  · have hzero : (fun _ : Cn 3 => (0 : ℂ)) =
        fun z => (0 : ℂ) * Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0) z := by funext z; simp
    rw [hzero, wirt_const_mul]; simp
  · have heq : (fun _ : Cn 3 => (1 : ℂ)) = Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0) := by
      funext z; simp [Poly.toFn, Poly.zeval_mono]
    rw [heq]
    have hmon : ‖wirt α β (Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) 0)) w‖ ≤ 1 := by
      simpa [midxFact] using norm_wirt_toFn_zmono_le α β (0 : Fin 3 → ℕ) 0 w
    linarith

private def diagLinear (a : Fin 3 → ℂ) : Cn 3 → Cn 3 :=
  fun z => Cn.mk ![a 0 * z 0, a 1 * z 1, a 2 * z 2]

private theorem CTnorm_diagLinear_le (T : ℕ) (a : Fin 3 → ℂ) :
    CTnorm T (closedPolydiscR 3 2) (diagLinear a) ≤
      2 * max ‖a 0‖ (max ‖a 1‖ ‖a 2‖) := by
  let M : ℝ := 2 * max ‖a 0‖ (max ‖a 1‖ ‖a 2‖)
  have hM0 : 0 ≤ M := mul_nonneg (by norm_num) (le_trans (norm_nonneg _) (le_max_left _ _))
  refine CTnorm_le_of_bound hM0 ?_
  intro i ν _ z hz
  have hcomp : (fun w => diagLinear a w i) = fun w => a i * Poly.toFn (Poly.zmono (unitMidx i) 0) w := by
    funext w
    have hmono : Poly.toFn (Poly.zmono (unitMidx i) 0) w = w i := by
      change Poly.zeval (Poly.zmono (unitMidx i) 0) (fun j => w j) = w i
      fin_cases i <;> simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
    rw [hmono]
    fin_cases i <;> simp [diagLinear]
  rw [hcomp, wirt_const_mul, norm_mul]
  have hmon := norm_wirt_toFn_zmono_le ν 0 (unitMidx i) 0 z
  have hfact : (midxFact (unitMidx i : Fin 3 → ℕ) : ℝ) * (midxFact (0 : Fin 3 → ℕ) : ℝ) = 1 := by
    fin_cases i <;> simp [midxFact, Fin.prod_univ_three, unitMidx]
  have hprod : ∏ j : Fin 3, ‖z j‖ ^ ((unitMidx i j - ν j) + (0 - 0)) ≤ 2 := by
    have hle : ∏ j : Fin 3, ‖z j‖ ^ ((unitMidx i j - ν j) + (0 - 0)) ≤ ‖z i‖ ^ (1 - ν i) * 1 := by
      fin_cases i <;> simp [Fin.prod_univ_three, unitMidx]
    have hzi : ‖z i‖ ^ (1 - ν i) ≤ 2 := by
      rcases Nat.eq_zero_or_pos (1 - ν i) with h0 | h1
      · rw [h0, pow_zero]; norm_num
      · have hle1 : 1 - ν i = 1 := by omega
        rw [hle1, pow_one]
        exact hz i
    linarith
  rw [hfact, one_mul] at hmon
  have hmon2 : ‖wirt ν 0 (Poly.toFn (Poly.zmono (unitMidx i) 0)) z‖ ≤ 2 := hmon.trans hprod
  have hai : ‖a i‖ ≤ max ‖a 0‖ (max ‖a 1‖ ‖a 2‖) := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  calc ‖a i‖ * ‖wirt ν 0 (Poly.toFn (Poly.zmono (unitMidx i) 0)) z‖
      ≤ ‖a i‖ * 2 := mul_le_mul_of_nonneg_left hmon2 (norm_nonneg _)
    _ ≤ max ‖a 0‖ (max ‖a 1‖ ‖a 2‖) * 2 := mul_le_mul_of_nonneg_right hai (by norm_num)
    _ = M := by ring

private noncomputable def sepStanding (β : ℝ → ℝ)
    (hβ_cd : ContDiff ℝ ∞ β)
    (hβ_01 : ∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1)
    (hβ_le1 : ∀ t : ℝ, t ≤ 1 → β t = 0)
    (hβ_ge2 : ∀ t : ℝ, 2 ≤ t → β t = 1) : standing 3 :=
  let r : Cn 3 → ℝ := fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6
  let χ₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, β u
  let ϱ : Cn 3 → ℝ := fun ζ => r ζ + χ₀ (‖ζ‖ ^ 2)
  let Ω : Set (Cn 3) := {ζ : Cn 3 | ϱ ζ < 0}
  let B : Set (Cn 3) := Metric.ball (0 : Cn 3) 1
  have hm := sepModel β hβ_cd hβ_01 hβ_le1 hβ_ge2
  have hr_eq : r = fun ζ : Cn 3 => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
    funext ζ; simp [r]
  { q := 1
    two_le_n := by omega
    one_le_q := le_rfl
    q_le_n_sub_one := by omega
    Ω := Ω
    U₀ := B
    r := r
    isDefiningOn :=
      { isOpen := Metric.isOpen_ball
        smooth := by rw [hr_eq]; exact (contDiff_modelR 1 1).contDiffOn
        dr_ne := fun z _ => by rw [hr_eq]; exact fderiv_modelR_ne_zero 1 1 z
        mem_iff := fun z hz => by
          have heq : ϱ z = r z := hm.1.2.2.2.2.2.2.1 hz
          change z ∈ {ζ : Cn 3 | ϱ ζ < 0} ↔ r z < 0
          change (ϱ z < 0) ↔ r z < 0
          rw [heq] }
    leviPscOn := by
      intro z hz _hrz ξ _hξ
      have hev : ϱ =ᶠ[𝓝 z] r :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy => hm.1.2.2.2.2.2.2.1 hy
      have hcplx_ev : cplx ϱ =ᶠ[𝓝 z] cplx r := hev.fun_comp Complex.ofReal
      have heq_levi : leviAt (cplx r) z ξ ξ = leviAt (cplx ϱ) z ξ ξ := by
        simp only [leviAt_def]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hbar : dzbar k (cplx ϱ) =ᶠ[𝓝 z] dzbar k (cplx r) := by
          obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hcplx_ev
          obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU_nhds
          refine Filter.eventually_of_mem (hVo.mem_nhds hzV) fun w hw => ?_
          have hnw : cplx ϱ =ᶠ[𝓝 w] cplx r :=
            Filter.eventually_of_mem (hVo.mem_nhds hw) fun y hy => hU_eq y (hVU hy)
          exact dzbar_congr_of_eventuallyEq hnw k
        rw [dz_congr_of_eventuallyEq hbar j]
      rw [heq_levi]
      exact hm.1.2.2.2.2.2.2.2.2.1 z ξ
    z₀ := 0
    z₀_mem_U₀ := Metric.mem_ball_self zero_lt_one
    z₀_mem_frontier := hm.1.2.2.2.2.2.2.2.1
    Dq_lt_top := by
      have h6 : Dq r (0 : Cn 3) 1 = 6 := hm.2.2.1
      rw [h6]
      exact WithTop.coe_lt_top 6 }

private theorem wirt_comp_add_left_pt' {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) (z₀ w : Cn n) :
    wirt α β (fun x => f (z₀ + x)) w = wirt α β f (z₀ + w) := by
  have hdz : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzDir v (fun x => g (z₀ + x)) = fun x => dzDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzDir, fderiv_comp_add_left]
  have hdzb : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzbarDir v (fun x => g (z₀ + x)) = fun x => dzbarDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzbarDir, fderiv_comp_add_left]
  have hiter : ∀ (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (v : Cn n) (k : ℕ) (g : Cn n → ℂ),
      (D v)^[k] (fun x => g (z₀ + x)) = fun x => (D v)^[k] g (z₀ + x) := by
    intro D hD v k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply' (D v) k, ih g, hD v ((D v)^[k] g)]
      funext x
      rw [Function.iterate_succ_apply' (D v) k]
  have hfold : ∀ (l : _root_.List (Fin n)) (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (γ : Fin n → ℕ) (g : Cn n → ℂ),
      l.foldr (fun j h => (D (Cn.e j))^[γ j] h) (fun x => g (z₀ + x)) =
        fun x => l.foldr (fun j h => (D (Cn.e j))^[γ j] h) g (z₀ + x) := by
    intro l D hD γ g
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact hiter D hD (Cn.e a) (γ a) _
  change (List.finRange n).foldr (fun j h => (dzDir (Cn.e j))^[α j] h)
    ((List.finRange n).foldr (fun j h => (dzbarDir (Cn.e j))^[β j] h) (fun x => f (z₀ + x))) w =
      wirt α β f (z₀ + w)
  rw [hfold (List.finRange n) dzbarDir hdzb β f, hfold (List.finRange n) dzDir hdz α _]
  rfl

private noncomputable def sepStage3 (S : standing 3)
    (hS_U0 : S.U₀ = Metric.ball (0 : Cn 3) 1)
    (hS_r : S.r = fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6)
    (hS_z0 : S.z₀ = 0) :
    { st3 : Stage3Data S //
      st3.initShearPoly 0 = 0 ∧ st3.rad_U₁ = 1 / 2 ∧ st3.c_dz1 = 1 } :=
  let hr_smooth : ContDiff ℝ ∞ S.r := by
    rw [hS_r]
    have heq : (fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6) =
        fun ζ => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
      funext ζ; ring
    rw [heq]
    exact contDiff_modelR 1 1
  let hcplx_smooth : ContDiff ℝ ∞ (cplx S.r) := Complex.ofRealCLM.contDiff.comp hr_smooth
  let r_norm : ℕ → ℝ := fun m => fullCTnormScalar m (Metric.closedBall (0 : Cn 3) 1) (cplx S.r)
  have hr_norm_nonneg : ∀ m : ℕ, 0 ≤ r_norm m := fun m => fullCTnormScalar_nonneg m _ _
  have hr_norm_bound : ∀ (m : ℕ) (α β : Fin 3 → ℕ), midxAbs α + midxAbs β ≤ m →
      ∀ z ∈ closure S.U₀, ‖wirt α β (cplx S.r) z‖ ≤ r_norm m := by
    intro m α β hαβ z hz
    rw [hS_U0, closure_ball (0 : Cn 3) one_ne_zero] at hz
    have hcd : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (cplx S.r) Set.univ :=
      (hcplx_smooth.contDiffOn).of_le (by simp)
    have hbdd : BddAbove ((fun u => ‖wirt α β (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1) :=
      bddAbove_wirt_image_of_contDiffOn (isCompact_closedBall (0 : Cn 3) 1) isOpen_univ (Set.subset_univ _) hcd
    have hle : ‖wirt α β (cplx S.r) z‖ ≤
        sSup ((fun u => ‖wirt α β (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1) :=
      le_csSup hbdd ⟨z, hz, rfl⟩
    have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt α β (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1) :=
      (norm_nonneg _).trans hle
    have hmem : (α, β) ∈ Standard.Calculus.biMidxLe 3 m := Standard.Calculus.mem_biMidxLe.mpr hαβ
    have hsup : Real.toNNReal (sSup ((fun u => ‖wirt α β (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1)) ≤
        (Standard.Calculus.biMidxLe 3 m).sup fun p =>
          Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1)) :=
      Finset.le_sup (f := fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1))) hmem
    have hcoe : (Real.toNNReal (sSup ((fun u => ‖wirt α β (cplx S.r) u‖) '' Metric.closedBall (0 : Cn 3) 1)) : ℝ) ≤
        r_norm m := by
      exact_mod_cast hsup
    rw [Real.coe_toNNReal _ hsup_nn] at hcoe
    exact hle.trans hcoe
  have hdz_one : ∀ z : Cn 3, dz ⟨0, S.n_pos⟩ (cplx S.r) z = 1 := by
    intro z
    rw [hS_r]
    have heq : (fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6) =
        fun ζ => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
      funext ζ; ring
    rw [heq]
    have h := dz_modelR 1 1 0 z
    simpa using h
  have hnp_ex := normalPureJet 3 S.T S.one_le_T
  let C_gen := hnp_ex.choose
  have hC_gen_pos : ∀ A M : ℝ, 0 < C_gen A M := hnp_ex.choose_spec.choose_spec.1
  let f_trans : Cn 3 → Cn 3 → ℝ := fun z₀' u => S.r (z₀' + u)
  have hf_trans_cd : ∀ z₀' : Cn 3, ContDiffAt ℝ (S.T + 1 : ℕ) (f_trans z₀') 0 := fun z₀' =>
    ((hr_smooth.comp (contDiff_const.add contDiff_id)).of_le (by simp)).contDiffAt
  have hdz_trans : ∀ z₀' : Cn 3,
      dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0 = dz ⟨0, S.n_pos⟩ (cplx S.r) z₀' := by
    intro z₀'
    have hc : cplx (f_trans z₀') = fun u => cplx S.r (z₀' + u) := rfl
    change dzDir (Cn.e ⟨0, S.n_pos⟩) (cplx (f_trans z₀')) 0 = dzDir (Cn.e ⟨0, S.n_pos⟩) (cplx S.r) z₀'
    simp [hc, dzDir, fderiv_comp_add_left]
  have hdz_trans_one : ∀ z₀' : Cn 3, dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0 = 1 := fun z₀' => by
    rw [hdz_trans z₀', hdz_one z₀']
  have hdz_trans_ne : ∀ z₀' : Cn 3, dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0 ≠ 0 := fun z₀' => by
    rw [hdz_trans_one]; exact one_ne_zero
  have hex : ∀ z₀' : Cn 3, ∃ h : Cn 3 → ℂ,
      IsHolPolyFn h ∧
      h 0 = 0 ∧
      (∀ z w : Cn 3, (∀ i : Fin 3, (⟨0, S.n_pos⟩ : Fin 3) < i → z i = w i) → h z = h w) ∧
      (∀ ν : Fin 3 → ℕ, S.T < midxAbs ν → wirt ν 0 h = 0) ∧
      SatisfiesPJ S.T ⟨0, S.n_pos⟩
        (f_trans z₀' ∘ coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0)⁻¹ h) := by
    intro z₀'
    have hs := (hnp_ex.choose_spec.choose_spec.2.2 (hf_trans_cd z₀') (hdz_trans_ne z₀')).1
    exact hs.exists
  let initShearPoly : Cn 3 → Cn 3 → ℂ := fun z₀' => (hex z₀').choose
  have hinit_spec : ∀ z₀' : Cn 3,
      IsHolPolyFn (initShearPoly z₀') ∧
      initShearPoly z₀' 0 = 0 ∧
      (∀ z w : Cn 3, (∀ i : Fin 3, (⟨0, S.n_pos⟩ : Fin 3) < i → z i = w i) →
        initShearPoly z₀' z = initShearPoly z₀' w) ∧
      (∀ ν : Fin 3 → ℕ, S.T < midxAbs ν → wirt ν 0 (initShearPoly z₀') = 0) ∧
      SatisfiesPJ S.T ⟨0, S.n_pos⟩
        (f_trans z₀' ∘ coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0)⁻¹ (initShearPoly z₀')) :=
    fun z₀' => (hex z₀').choose_spec
  have hinit0 : initShearPoly 0 = 0 := by
    have hspec := hnp_ex.choose_spec.choose_spec.2.2 (hf_trans_cd 0) (hdz_trans_ne 0)
    refine (hspec.1.unique (hinit_spec 0) ?_)
    refine ⟨?_, rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · refine ⟨0, fun _ _ h => absurd rfl h, funext fun z => ?_⟩
      change (0 : ℂ) = Poly.zeval (0 : Poly (Fin 3)) (fun j => z j)
      simp [Poly.zeval]
    · intro ν _
      have hzero : (0 : Cn 3 → ℂ) = fun z => (0 : ℂ) * (1 : Cn 3 → ℂ) z := by funext z; simp
      rw [hzero, wirt_const_mul]
      funext z; simp
    · have hid : coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx (f_trans 0)) 0)⁻¹ (0 : Cn 3 → ℂ) = _root_.id := by
        rw [hdz_trans_one 0, inv_one]
        funext z; ext i
        fin_cases i <;> simp [coordShear]
      have hf0 : f_trans 0 = S.r := by funext u; simp [f_trans]
      rw [hid, hf0, Function.comp_id]
      intro α hα1 _ hα0
      have ha0 : α 0 = 0 := hα0 ⟨0, S.n_pos⟩ le_rfl
      rw [hS_r]
      have heq : (fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6) =
          fun ζ => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
        funext ζ; ring
      rw [heq, wirt_modelR_zero 1 1 α 0]
      have hne1 : unitMidx (0 : Fin 3) ≠ α := fun h => by
        have h0 := congrFun h 0
        simp [unitMidx] at h0
        omega
      have hne2 : unitMidx (0 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
        have h0 := congrFun h 0
        simp [unitMidx] at h0
      have hne3 : 2 • unitMidx (1 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
        have h1 := congrFun h 1
        simp [unitMidx] at h1
      have hne4 : 3 • unitMidx (2 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
        have h2 := congrFun h 2
        simp [unitMidx] at h2
      simp only [hne1, hne2, hne3, hne4, false_and, and_false, ↓reduceIte, mul_zero, add_zero,
        zero_mul]
  let C_np : ℝ := C_gen 1 (r_norm S.T)
  have hC_np_pos : 0 < C_np := hC_gen_pos 1 (r_norm S.T)
  let r₀ : ℝ := min 1 (1 / (4 * (Real.sqrt 3 * 6 * C_np)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min zero_lt_one ?_
    positivity
  have hr₀_le_one : r₀ ≤ 1 := min_le_left _ _
  have h_mapsTo : ∀ z₀' ∈ Metric.closedBall S.z₀ (1 / 2) ∩ frontier S.Ω,
      Set.MapsTo
        (fun ζ : Cn 3 => z₀' + coordShear ⟨0, S.n_pos⟩
          (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (initShearPoly z₀') ((r₀ : ℂ) • ζ))
        (closedPolydiscR 3 2) S.U₀ := by
    intro z₀' hz₀' ζ hζ
    have hsp := hinit_spec z₀'
    have hprop := (hnp_ex.choose_spec.choose_spec.2.2 (hf_trans_cd z₀') (hdz_trans_ne z₀')).2
      (initShearPoly z₀') hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
    let χ : Cn 3 → Cn 3 := coordShear ⟨0, S.n_pos⟩
      (dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0)⁻¹ (initShearPoly z₀')
    have hχ_eq : coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (initShearPoly z₀') = χ := by
      rw [← hdz_trans z₀']
    rw [hχ_eq]
    have hM_full : fullCTnormScalar S.T {0} (cplx (f_trans z₀')) ≤ r_norm S.T := by
      unfold fullCTnormScalar
      have hnn : 0 ≤ r_norm S.T := hr_norm_nonneg S.T
      rw [← NNReal.coe_mk (r_norm S.T) hnn, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro p hp
      rw [Standard.Calculus.mem_biMidxLe] at hp
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [Set.image_singleton, csSup_singleton]
      have hc : cplx (f_trans z₀') = fun u => cplx S.r (z₀' + u) := rfl
      rw [hc, wirt_comp_add_left_pt', add_zero]
      have hz₀'_ball : z₀' ∈ Metric.closedBall (0 : Cn 3) 1 := by
        have h1 : z₀' ∈ Metric.closedBall (0 : Cn 3) (1 / 2) := by
          simpa [hS_z0] using hz₀'.1
        exact Metric.closedBall_subset_closedBall (by norm_num) h1
      have hz₀'_cl : z₀' ∈ closure S.U₀ := by
        rw [hS_U0, closure_ball (0 : Cn 3) one_ne_zero]; exact hz₀'_ball
      exact hr_norm_bound S.T p.1 p.2 hp z₀' hz₀'_cl
    have hA_inv : (1 : ℝ)⁻¹ ≤ ‖dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0‖ := by
      rw [hdz_trans_one z₀']; simp
    have hct_sum := hprop.2.2.1 zero_lt_one hA_inv hM_full
    have hχ_CT : CTnorm S.T (closedPolydiscR 3 8) χ ≤ C_np := by
      have hinv_nn : 0 ≤ CTnorm S.T (closedPolydiscR 3 8)
          (coordShearInv ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx (f_trans z₀')) 0)⁻¹ (initShearPoly z₀')) :=
        CTnorm_nonneg _ _ _
      linarith
    have hχ_diff : Differentiable ℂ χ := hprop.1.1.differentiable
    have hχ_0 : χ 0 = 0 := by
      ext i
      fin_cases i <;> simp [χ, coordShear, hsp.2.1]
    have h_scaled_in_P8 : (r₀ : ℂ) • ζ ∈ closedPolydiscR 3 8 := by
      intro j
      have hj : ((r₀ : ℂ) • ζ) j = (r₀ : ℂ) * ζ j := rfl
      rw [hj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      calc r₀ * ‖ζ j‖ ≤ 1 * 2 := mul_le_mul hr₀_le_one (hζ j) (norm_nonneg _) zero_le_one
        _ ≤ 8 := by norm_num
    have h0_in_P8 : (0 : Cn 3) ∈ closedPolydiscR 3 8 := fun j => by simp
    have hsup_lip := supNorm_sub_le_C1seminorm_closedPolydiscR hχ_diff h_scaled_in_P8 h0_in_P8
    have hC1_le : C1seminorm (closedPolydiscR 3 8) χ ≤ C_np :=
      (C1seminorm_le_CTnorm S.one_le_T (closedPolydiscR 3 8) χ).trans hχ_CT
    have hsup_u : supNorm ((r₀ : ℂ) • ζ - 0) ≤ 2 * r₀ := by
      rw [sub_zero, Catlin.Cited.cnSupNorm_le_iff (by positivity)]
      intro j
      have hj : ((r₀ : ℂ) • ζ) j = (r₀ : ℂ) * ζ j := rfl
      rw [hj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      calc r₀ * ‖ζ j‖ ≤ r₀ * 2 := mul_le_mul_of_nonneg_left (hζ j) hr₀_pos.le
        _ = 2 * r₀ := by ring
    have hsup_χ : supNorm (χ ((r₀ : ℂ) • ζ)) ≤ 6 * C_np * r₀ := by
      have heq0 : χ ((r₀ : ℂ) • ζ) = χ ((r₀ : ℂ) • ζ) - χ 0 := by rw [hχ_0, sub_zero]
      rw [heq0]
      calc supNorm (χ ((r₀ : ℂ) • ζ) - χ 0)
          ≤ (3 : ℝ) * C1seminorm (closedPolydiscR 3 8) χ * supNorm ((r₀ : ℂ) • ζ - 0) := by
            simpa using hsup_lip
        _ ≤ (3 : ℝ) * C_np * (2 * r₀) := by
            refine mul_le_mul ?_ hsup_u (Catlin.Cited.cnSupNorm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hC1_le (by norm_num)
        _ = 6 * C_np * r₀ := by ring
    have hnorm_χ : ‖χ ((r₀ : ℂ) • ζ)‖ ≤ 1 / 4 := by
      have hns := norm_le_sqrt_mul_supNorm (χ ((r₀ : ℂ) • ζ))
      have hr₀_bd : r₀ ≤ 1 / (4 * (Real.sqrt 3 * 6 * C_np)) := min_le_right _ _
      have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      calc ‖χ ((r₀ : ℂ) • ζ)‖
          ≤ Real.sqrt 3 * supNorm (χ ((r₀ : ℂ) • ζ)) := by simpa using hns
        _ ≤ Real.sqrt 3 * (6 * C_np * r₀) :=
            mul_le_mul_of_nonneg_left hsup_χ hsqrt_pos.le
        _ = (Real.sqrt 3 * 6 * C_np) * r₀ := by ring
        _ ≤ (Real.sqrt 3 * 6 * C_np) * (1 / (4 * (Real.sqrt 3 * 6 * C_np))) :=
            mul_le_mul_of_nonneg_left hr₀_bd (by positivity)
        _ = 1 / 4 := by
            have hne : Real.sqrt 3 * 6 * C_np ≠ 0 := by positivity
            field_simp [hne]
    have hz₀'_norm : ‖z₀'‖ ≤ 1 / 2 := by
      have hz' := hz₀'.1
      rw [hS_z0, Metric.mem_closedBall, dist_zero_right] at hz'
      exact hz'
    rw [hS_U0, Metric.mem_ball, dist_zero_right]
    calc ‖z₀' + χ ((r₀ : ℂ) • ζ)‖
        ≤ ‖z₀'‖ + ‖χ ((r₀ : ℂ) • ζ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 4 := add_le_add hz₀'_norm hnorm_χ
      _ < 1 := by norm_num
  ⟨{ dr_ne_closure := fun z _ => by
       rw [hS_r]
       have heq : (fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6) =
           fun ζ => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
         funext ζ; ring
       rw [heq]
       exact fderiv_modelR_ne_zero 1 1 z
     r_norm := r_norm
     hr_norm_nonneg := hr_norm_nonneg
     hr_norm_bound := hr_norm_bound
     rad_U₁ := 1 / 2
     hrad_U₁_pos := by norm_num
     closedBall_U₁_sub := by
       rw [hS_z0, hS_U0]
       exact Metric.closedBall_subset_ball (by norm_num)
     c_dz1 := 1
     hc_dz1_pos := zero_lt_one
     h_dz1_ge := fun z _ => by rw [hdz_one z]; norm_num
     initShearPoly := initShearPoly
     h_initShear_poly := fun z₀' _ => (hinit_spec z₀').1
     h_initShear_zero := fun z₀' _ => (hinit_spec z₀').2.1
     h_initShear_tail := fun z₀' _ z w hzw => by
       refine (hinit_spec z₀').2.2.1 z w fun i hi => hzw i ?_
       exact Nat.succ_le_of_lt hi
     h_initShear_deg := fun z₀' _ => (hinit_spec z₀').2.2.2.1
     h_initShear_pj := fun z₀' _ => by
       have h := (hinit_spec z₀').2.2.2.2
       rwa [← hdz_trans z₀']
     r₀ := r₀
     hr₀_mem := ⟨hr₀_pos, hr₀_le_one⟩
     h_initChart_mapsTo := h_mapsTo },
   hinit0, rfl, rfl⟩

private noncomputable def sepκ (T : ℕ) : ℝ :=
  ((1 / 48 : ℝ) / 2) ^ T

private theorem sepκ_pos (T : ℕ) : 0 < sepκ T := by
  dsimp [sepκ]; positivity

private theorem sepκ_le_one (T : ℕ) : sepκ T ≤ 1 := by
  dsimp [sepκ]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private noncomputable def sepF73Pkg (T : ℕ) (K : ConstPackage) : ConstPackage :=
  have hin : IsPackageSeq (W7b.inClass 3 T K).choose := (W7b.inClass 3 T K).choose_spec.1
  have htr_ex := W7b.thm73Transport 3 T (K''_max := fun _ => 2) hin
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 48)
  have hsc_ex := W7b.thm73Scales 3 T K.B
    (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 2)
  let C_tr := htr_ex.choose
  let c_viii_tr := htr_ex.choose_spec.choose
  let C_viii_tr := htr_ex.choose_spec.choose_spec.choose
  let c_xi_tr := htr_ex.choose_spec.choose_spec.choose_spec.choose
  let C_xi_tr := htr_ex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have htr_props := htr_ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let C_ord_plus := hsc_ex.choose
  let C_iii_plus := hsc_ex.choose_spec.choose
  let c_iii_plus := hsc_ex.choose_spec.choose_spec.choose
  have hsc_props := hsc_ex.choose_spec.choose_spec.choose_spec
  { B :=
      { C := fun m => max 1 (C_tr m)
        C_pos := fun m => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        C_iii := C_iii_plus
        c_iii := c_iii_plus
        C_ord := C_ord_plus
        C_x := 1
        c_viii := c_viii_tr
        C_viii := C_viii_tr
        c_xi := c_xi_tr
        C_xi := C_xi_tr
        one_le_C_iii := hsc_props.2.1
        c_iii_pos := hsc_props.2.2.1.1
        c_iii_le_one := hsc_props.2.2.1.2
        one_le_C_ord := hsc_props.1
        one_le_C_x := le_rfl
        c_viii_pos := htr_props.2.1.1
        c_viii_le_one := htr_props.2.1.2
        one_le_C_viii := htr_props.2.2.1
        c_xi_pos := htr_props.2.2.2.1.1
        c_xi_le_one := htr_props.2.2.2.1.2
        one_le_C_xi := htr_props.2.2.2.2.1 }
    hCx := rfl
    c_Pi := K.c_Pi * sepκ T
    c_Pi_pos := mul_pos K.c_Pi_pos (sepκ_pos T)
    c_Pi_le_one := by
      have h := mul_le_mul K.c_Pi_le_one (sepκ_le_one T) (sepκ_pos T).le zero_le_one
      simpa using h
    c_piv := min K.c_piv (1 / 2)
    c_piv_pos := lt_min K.c_piv_pos (by norm_num) }

private noncomputable def sepF73Gen (T : ℕ) : ConstPackage → ConstPackage :=
  (Catlin.C87.thm73 3 T).choose

private noncomputable def sepκGen (T : ℕ) : ConstPackage → ℝ :=
  (Catlin.C87.thm73 3 T).choose_spec.choose

private noncomputable def sepCEGen (T : ℕ) : ConstPackage → ℝ :=
  (Catlin.C87.thm73 3 T).choose_spec.choose_spec.choose

private noncomputable def sepδ73Gen (T : ℕ) : ConstPackage → ℝ :=
  (Catlin.C87.thm73 3 T).choose_spec.choose_spec.choose_spec.choose

private noncomputable def sepCQ5 (T : ℕ) (K : ConstPackage) : ℝ :=
  have hin : IsPackageSeq (W7b.inClass 3 T K).choose := (W7b.inClass 3 T K).choose_spec.1
  have hMK'_nn : 0 ≤ (W7b.inClass 3 T K).choose T :=
    le_trans zero_le_one (le_trans hin.2 (hin.1 (Nat.zero_le T)))
  (W7b.thm73Q5 3 T hMK'_nn (by norm_num : (0 : ℝ) ≤ 12)).choose

private theorem sepCQ5_ge_one (T : ℕ) (K : ConstPackage) : 1 ≤ sepCQ5 T K := by
  have hin : IsPackageSeq (W7b.inClass 3 T K).choose := (W7b.inClass 3 T K).choose_spec.1
  have hMK'_nn : 0 ≤ (W7b.inClass 3 T K).choose T :=
    le_trans zero_lt_one.le (le_trans hin.2 (hin.1 (Nat.zero_le T)))
  exact (W7b.thm73Q5 3 T hMK'_nn (by norm_num : (0 : ℝ) ≤ 12)).choose_spec.1

private noncomputable def sepStage4Ops (S : standing 3) (st3 : Stage3Data S) : Stage4Ops :=
  have h73_props := (Catlin.C87.thm73 3 S.T).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hren_ex := W7b.renormalize 3 S.T
  have hren_props := hren_ex.choose_spec.choose_spec.choose_spec.1
  have hcomp_ex := W7b.nearIdComp 3 S.T
  { K₁ := W7b.initial.choose 3 S.T st3.r₀ st3.c_dz1 st3.r_norm
    F73 := fun K => (sepF73Gen S.T K).sup (sepF73Pkg S.T K)
    Fren := hren_ex.choose
    κ_fn := fun K => min (sepκGen S.T K) (sepκ S.T)
    hκ_fn := fun K =>
      ⟨lt_min (h73_props K).1.1 (sepκ_pos S.T), (min_le_right _ _).trans (sepκ_le_one S.T)⟩
    C_E_fn := fun K => max (sepCEGen S.T K) 12
    hCE_fn := fun K => (h73_props K).2.1.trans (le_max_left _ _)
    C_ren_fn := hren_ex.choose_spec.choose_spec.choose
    hC_ren_fn := fun K => (hren_props K).2
    η_ren_fn := hren_ex.choose_spec.choose
    hη_ren_fn := fun K => (hren_props K).1
    C_lift_fn := fun P => (W7b.lift 3 P).choose
    hC_lift_fn := fun P => (W7b.lift 3 P).choose_spec.1
    C_comp := hcomp_ex.choose
    hC_comp := hcomp_ex.choose_spec.1 }

private theorem satisfiesX_mono_hCx {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : ConstPackage} {p v : ℕ} (hdom : P₁.Dominates P₂)
    (pre : PreTrackedNoIvX R S_pt P₁ p v) (hsat : pre.SatisfiesX) :
    (pre.mono_package hdom).SatisfiesX := by
  intro α β hwt
  have hx := hsat α β hwt
  change ‖wirt α β (cplx (pre.rSys ⟨0, S_pt.n_pos⟩)) 0‖ ≤
    P₂.B.C_x * Real.rpow (S_pt.delta pre.Λ) ((1 - listWt pre.Λ (α + β)) / 2)
  rw [P₂.hCx]
  rw [P₁.hCx] at hx
  exact hx

private noncomputable def extStepCoreOut_sup_left {n : ℕ} {S_pt : StandingData n}
    {R₀ R : ℝ} {K : ConstPackage} {p v : ℕ} {hv : v ≤ n - S_pt.q}
    {sys : Tracked R₀ S_pt K p v} {P₁ : ConstPackage} (P₂ : ConstPackage)
    {κ₁ κ₂ C₁ C₂ : ℝ} (hC_le : C₁ ≤ max C₁ C₂)
    (out : ExtStepCoreOut R P₁ hv sys κ₁ C₁) :
    ExtStepCoreOut R (P₁.sup P₂) hv sys (min κ₁ κ₂) (max C₁ C₂) :=
  let pre' := out.pre.mono_package (ConstPackage.dominates_sup_left P₁ P₂)
  { i₀ := out.i₀
    hi_succ := out.hi_succ
    crossing := out.crossing
    pPlus := out.pPlus
    pre := pre'
    satX := satisfiesX_mono_hCx (ConstPackage.dominates_sup_left P₁ P₂) out.pre out.satX
    pre_Λ := out.pre_Λ
    κ := out.κ
    κ_mem := ⟨(min_le_left _ _).trans out.κ_mem.1, out.κ_mem.2⟩
    E := out.E
    EInv := out.EInv
    E_poly := out.E_poly
    EInv_poly := out.EInv_poly
    E_leftInv := out.E_leftInv
    E_rightInv := out.E_rightInv
    E_zero := out.E_zero
    pre_ψ := out.pre_ψ
    E_head := out.E_head
    E_tail := out.E_tail
    E_norm := out.E_norm.trans
      (mul_le_mul_of_nonneg_right hC_le
        (Real.rpow_nonneg
          (pow_nonneg
            (StandingData.delta_pos S_pt
              (sys.Λ ++ [(sys.toSec5Standing hv).candLam ⟨out.i₀.val + 1, out.hi_succ⟩])).le _) _))
    E_mapsTo := out.E_mapsTo
    tw3 := out.tw3 }

private theorem sepStage4Sound (S : standing 3) (st3 : Stage3Data S) :
    Stage4Sound S st3 (sepStage4Ops S st3) := by
  have hcomp_ex := W7b.nearIdComp 3 S.T
  have hinit_ex := W7b.initial
  have hren_ex := W7b.renormalize 3 S.T
  have h73_ex := Catlin.C87.thm73 3 S.T
  refine
    { comp_sound := ?_
      lift_sound := ?_
      ren_sound := ?_
      init_sound := ?_
      ext_sound := ?_ }
  · intro ρ s hρ hs f G hf hG hG_le
    exact (hcomp_ex.choose_spec.2 hρ hs hf hG hf hG_le).2.1
  · intro δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f g P Ctow C_E_star κ_star Λ_d T₀ z' hC_lt hdist idx
    have hlift_ex := W7b.lift 3 P
    have h12 := (hlift_ex.choose_spec.2 T₀ hdist).1 hC_lt.le idx
    exact h12.1.trans h12.2
  · intro δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f R R' K p μ sys w₀ η _ hR1 _ hη_le hw₀ hz'U hz'f hR'1 hR'R
    obtain ⟨hz'U', Θ, ΘInv, N_step, _, _, hΘ_hol, hΘInv_hol, hΘ_L, hΘ_R, hΘ_UT, hΘ_tail,
      hΘ_zero, hΘ_ct, hΘInv_ct, _, hpre_fn⟩ :=
      hren_ex.choose_spec.choose_spec.choose_spec.2 K rfl hR1 sys hw₀ hη_le hz'f
    obtain ⟨pre, hrSys, _, hψ, _, _, hκ, hΛ, hsatX1, _⟩ := hpre_fn hR'1 hR'R
    exact ⟨{
      pre := pre
      pre_Λ := hΛ
      pre_Pi := hκ
      satX_one := hsatX1
      Θ := Θ
      ΘInv := ΘInv
      Θ_poly := hΘ_hol
      ΘInv_poly := hΘInv_hol
      Θ_leftInv := hΘ_L
      Θ_rightInv := hΘ_R
      Θ_upper := hΘ_UT
      Θ_trans := hΘ_tail
      Θ_zero := hΘ_zero
      Θ_norm := hΘ_ct
      ΘInv_norm := hΘInv_ct
      pre_ψ := hψ
      pre_rSys := fun i _ z _ => by rw [hrSys]; rfl }⟩
  · obtain ⟨δ_init_core, hδ_pos, hinit_at, _⟩ := (hinit_ex.choose_spec S st3).1
    exact ⟨δ_init_core, hδ_pos, hinit_at⟩
  · have h73_props := h73_ex.choose_spec.choose_spec.choose_spec.choose_spec.1
    have h73_at := (h73_ex.choose_spec.choose_spec.choose_spec.choose_spec.2.1 (S := S) rfl).2.1
    refine ⟨sepδ73Gen S.T, fun K => (h73_props K).2.2, ?_⟩
    intro K δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f R₀ R p v hv sys hR hδ₆ hδ_c
    obtain ⟨out⟩ := h73_at K hδ₀_pos hδ₀_lt hz₀U hz₀f hv sys hR hδ₆ hδ_c
    exact ⟨extStepCoreOut_sup_left (sepF73Pkg S.T K) (le_max_left _ 12) out⟩

private noncomputable def sepStage6 (S : standing 3) (st3 : Stage3Data S) :
    ConstantOrderUpToStage6 S :=
  let ops := sepStage4Ops S st3
  have h4 := sepStage4Sound S st3
  have hlevi : W6.IsLeviPseudoconvexNear S.r S.z₀ :=
    ⟨S.U₀, S.isDefiningOn.isOpen, S.z₀_mem_U₀, S.leviPscOn⟩
  have h34_ex := W6.thm34Uniform S.toW6Setting hlevi S.Dq_lt_top
    (ops.one_le_C_cl S) (ops.c_0_star_mem_Ioc S)
  let ρ_V := h34_ex.choose
  let c34 := h34_ex.choose_spec.choose
  have h34_spec := h34_ex.choose_spec.choose_spec
  ConstantOrderUpToStage6.ofThm34ENNReal st3 ops h4 h34_spec.1 h34_spec.2.1
    (fun {ζ} hζ {σ} hσ {g} hnorm hmaps hg0 => by
      have hres := h34_spec.2.2.2 ζ hζ.1 σ hσ g hnorm.holo hmaps hg0 hnorm.fderiv_le
        hnorm.exists_minor
      exact hres)

private noncomputable def sepStage7Thresholds {S : standing 3} (st6 : ConstantOrderUpToStage6 S)
    (δ_init_thr : ℝ) (hδ_init_pos : 0 < δ_init_thr) : Stage7Thresholds :=
  have htail_ex := W7b.tailDisc 3 S.T (st6.ops.one_le_C_star S) (st6.ops.c_star_mem_Ioc S)
    st6.KStarAll.hc_Pi st6.hc34_pos (st6.toStage3Data.hr_norm_nonneg 1)
  have htr_ex := W7b.transfer
  have htr_Cpos := htr_ex.choose_spec.choose_spec.1
  have htr_Nge := htr_ex.choose_spec.choose_spec.2.1
  let δ_tail := htail_ex.choose
  have hδ_tail_pos : 0 < δ_tail := htail_ex.choose_spec.1
  let δ_73 : ConstPackage → ℝ := fun K =>
    min (sepδ73Gen S.T K)
      (min (sepκ S.T ^ 5) ((sepκ S.T / sepCQ5 S.T K) ^ (4 * S.T ^ 3)))
  have hδ_73_pos : ∀ K : ConstPackage, 0 < δ_73 K := fun K => by
    have hgen := (Catlin.C87.thm73 3 S.T).choose_spec.choose_spec.choose_spec.choose_spec.1 K
    have hκ := sepκ_pos S.T
    have hcq5 : 0 < sepCQ5 S.T K := lt_of_lt_of_le zero_lt_one (sepCQ5_ge_one S.T K)
    exact lt_min hgen.2.2 (lt_min (pow_pos hκ 5) (pow_pos (div_pos hκ hcq5) _))
  let δ_tr : ℕ → ℝ := fun g =>
    let C_val := htr_ex.choose 3 S.T (st6.Ctow (g + 1)) st6.C_E_star
    let N_val := htr_ex.choose_spec.choose 3 S.T
    let c1_flat := st6.κ_star / (C_val ^ S.T * N_val ^ 2)
    let K_T := (st6.KStar (g + 1)).toSeq S.T
    min (1 / 2) (min ((c1_flat / 2) ^ (S.T ^ 3)) ((c1_flat / (2 * max 1 K_T)) ^ (6 * S.T ^ 3)))
  have hδ_tr_pos : ∀ g : ℕ, 0 < δ_tr g := fun g => by
    dsimp only [δ_tr]
    have hCpos : 0 < htr_ex.choose 3 S.T (st6.Ctow (g + 1)) st6.C_E_star := htr_Cpos _ _ _ _
    have hNge : 1 ≤ htr_ex.choose_spec.choose 3 S.T := htr_Nge _ _
    have hNpos : 0 < htr_ex.choose_spec.choose 3 S.T := lt_of_lt_of_le zero_lt_one hNge
    have hκ_pos : 0 < st6.κ_star := st6.ops.κ_star_mem_Ioc S |>.1
    have hc1_pos : 0 < st6.κ_star / ((htr_ex.choose 3 S.T (st6.Ctow (g + 1)) st6.C_E_star) ^ S.T *
        (htr_ex.choose_spec.choose 3 S.T) ^ 2) := by positivity
    have hmax_pos : 0 < max 1 ((st6.KStar (g + 1)).toSeq S.T) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine lt_min (by norm_num) (lt_min (pow_pos (half_pos hc1_pos) _) ?_)
    exact pow_pos (div_pos hc1_pos (mul_pos (by norm_num) hmax_pos)) _
  let k63_of : ℕ → ℝ := fun g =>
    Catlin.C87.Prop63.choose 3 S.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x (st6.KStar g).B.C 0
  let C_63 : ℝ := max 1 (((_root_.List.range (S.NGammaVal + 1)).map k63_of).foldr max 1)
  have hC_63_pos : 0 < C_63 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  { δ_init := δ_init_thr
    hδ_init_pos := hδ_init_pos
    δ_tail := δ_tail
    hδ_tail_pos := hδ_tail_pos
    δ_73 := δ_73
    hδ_73_pos := hδ_73_pos
    δ_tr := δ_tr
    hδ_tr_pos := hδ_tr_pos
    C_63 := C_63
    hC_63_pos := hC_63_pos }

private theorem sepStage7Sound {S : standing 3} (st3 : Stage3Data S)
    (δ_init_thr : ℝ) (hδ_init_pos : 0 < δ_init_thr)
    (hinit_thr : IsInitialStage4At S st3 (sepStage4Ops S st3).K₁ δ_init_thr) :
    Stage7Sound (sepStage6 S st3)
      (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos) := by
  let st6 := sepStage6 S st3
  let thr := sepStage7Thresholds st6 δ_init_thr hδ_init_pos
  have h73_ex := Catlin.C87.thm73 3 S.T
  have htail_ex := W7b.tailDisc 3 S.T (st6.ops.one_le_C_star S) (st6.ops.c_star_mem_Ioc S)
    st6.KStarAll.hc_Pi st6.hc34_pos (st6.toStage3Data.hr_norm_nonneg 1)
  have htr_ex := W7b.transfer
  refine
    { init_thr_sound := hinit_thr
      ext_thr_sound := ?_
      tail_sound := ?_
      tr_sound := ?_
      c63_sound := ?_ }
  · intro K _ δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f R₀ R p v hv sys hR hδ₆ hδ_73
    have h73_at := (h73_ex.choose_spec.choose_spec.choose_spec.choose_spec.2.1 (S := S) rfl).2.1
    have hδ_gen : δ₀ ≤ sepδ73Gen S.T K := hδ_73.trans (min_le_left _ _)
    obtain ⟨out⟩ := h73_at K hδ₀_pos hδ₀_lt hz₀U hz₀f hv sys hR hδ₆ hδ_gen
    exact ⟨extStepCoreOut_sup_left (sepF73Pkg S.T K) (le_max_left _ 12) out⟩

  · intro δ₀ hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf R P p μ pre hdom hv_le η hη
    let S_pt : StandingData 3 := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf
    let pre' : PreTrackedNoIvX R S_pt st6.KStarAll p μ := pre.mono_package hdom
    have hM_nn : ∀ j : Fin 3, 0 ≤ pre'.M j := fun j => by
      have hpos0 : 0 < pre'.M ⟨0, S_pt.n_pos⟩ :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) pre'.cl_iii_a.1
      have h0j : pre'.M ⟨0, S_pt.n_pos⟩ ≤ st6.KStarAll.B.C_ord * pre'.M j :=
        pre'.cl_iii_c ⟨0, S_pt.n_pos⟩ j (Nat.zero_le j.val)
      have hC_pos : 0 < st6.KStarAll.B.C_ord := lt_of_lt_of_le zero_lt_one st6.KStarAll.B.one_le_C_ord
      by_contra hlt
      push Not at hlt
      have : st6.KStarAll.B.C_ord * pre'.M j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_pos.le hlt.le
      linarith
    have hμ1 : 1 ≤ μ := pre.cl_i_len ▸ pre.cl_i_mem.1
    have hμd : μ ≤ 3 - S_pt.q + 1 := pre.cl_i_len ▸ pre.cl_i_mem.2.1
    have hψ0_mem : pre'.ψ 0 ∈ st6.V ∩ frontier S_pt.Ω := by
      rw [pre'.cl_ii_origin]
      exact ⟨hzV, hzf⟩
    have hψ_maps1 : Set.MapsTo pre'.ψ (closedPolydiscR 3 1) S_pt.U₀ :=
      pre'.mapsTo_closed.mono_left (W7b.closedPolydiscR_mono pre'.hR.1)
    have hC_ord_le : st6.KStarAll.B.C_ord ≤ st6.C_star := st6.KStarAll.C_ord_le_CSharp
    have hC_iii_le : st6.KStarAll.B.C_iii ≤ st6.C_star := st6.KStarAll.C_iii_le_CSharp
    have hdz0 : dz ⟨0, S_pt.n_pos⟩ (cplx (pre'.rSys ⟨0, S_pt.n_pos⟩)) 0 = 1 := by
      have hR1 := pre'.cl_v_smooth.cplx.contDiffAt
        ((isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre'.hR.1)))
      have hev : cplx (pre'.rSys ⟨0, S_pt.n_pos⟩) =ᶠ[𝓝 0]
          fun z => (2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ)) +
            ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then (‖z k‖ ^ 2 : ℝ) else 0 : ℝ) : ℂ) +
            cplx pre'.R₁ z := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre'.hR.1))] with z hz
        simp only [cplx, pre'.cl_v_eq z hz]
        push_cast
        rfl
      rw [dz_congr_of_eventuallyEq hev]
      have hd1 : DifferentiableAt ℝ (fun z : Cn 3 => 2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ)) 0 := by
        have hproj0 : ContDiff ℝ ∞ (fun z : Cn 3 => z ⟨0, S_pt.n_pos⟩) :=
          ((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
        exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hproj0))).differentiable
          (by simp) 0
      have hd2 : DifferentiableAt ℝ
          (fun z : Cn 3 => ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ)) 0 := by
        have hd_r : DifferentiableAt ℝ
            (fun z : Cn 3 => ∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) 0 := by
          refine DifferentiableAt.fun_sum fun k _ => ?_
          split_ifs
          · exact ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.norm_sq ℝ
          · exact differentiableAt_const _
        exact Complex.ofRealCLM.differentiableAt.comp 0 hd_r
      have hd12 : DifferentiableAt ℝ
          (fun z : Cn 3 => 2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ) +
            ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ)) 0 :=
        hd1.add hd2
      have hd3 : DifferentiableAt ℝ (cplx pre'.R₁) 0 := hR1.differentiableAt (by simp)
      change dz ⟨0, S_pt.n_pos⟩
          ((fun z : Cn 3 => 2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ) +
              ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ)) +
            cplx pre'.R₁) 0 = 1
      rw [dz_add _ hd12 hd3]
      change dz ⟨0, S_pt.n_pos⟩ ((fun z : Cn 3 => 2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ)) +
          (fun z : Cn 3 => ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ))) 0 +
          dz ⟨0, S_pt.n_pos⟩ (cplx pre'.R₁) 0 = 1
      rw [dz_add _ hd1 hd2]
      have hzR1 : dz ⟨0, S_pt.n_pos⟩ (cplx pre'.R₁) 0 = 0 := by
        have hdf : fderiv ℝ (cplx pre'.R₁) 0 = 0 := by
          have hc : cplx pre'.R₁ = Complex.ofRealCLM ∘ pre'.R₁ := rfl
          have hr_diff : DifferentiableAt ℝ pre'.R₁ 0 :=
            (pre'.cl_v_smooth.contDiffAt
              ((isOpen_polydiscR R).mem_nhds (zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre'.hR.1)))).differentiableAt
              (by simp)
          have hf := (Complex.ofRealCLM.hasFDerivAt.comp 0 hr_diff.hasFDerivAt).fderiv
          rw [hc, hf, pre'.cl_v_dzero]
          ext v; simp
        simp [dz, dzDir, hdf]
      have hz2 : dz ⟨0, S_pt.n_pos⟩
          (fun z : Cn 3 => ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ)) 0 = 0 := by
        have hdf : fderiv ℝ
            (fun z : Cn 3 => ∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) 0 = 0 := by
          have hsum_eq : (fun z : Cn 3 => ∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) =
              ∑ k : Fin 3, fun z : Cn 3 => if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 := by
            funext z; simp
          rw [hsum_eq, fderiv_sum]
          · refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs
            · have hprojk : HasFDerivAt (fun z : Cn 3 => z k)
                  ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ) 0 :=
                ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
              have hre : HasFDerivAt (fun z : Cn 3 => (z k).re)
                  (Complex.reCLM.comp ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)) 0 :=
                Complex.reCLM.hasFDerivAt.comp 0 hprojk
              have him : HasFDerivAt (fun z : Cn 3 => (z k).im)
                  (Complex.imCLM.comp ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)) 0 :=
                Complex.imCLM.hasFDerivAt.comp 0 hprojk
              have hsq : (fun z : Cn 3 => ‖z k‖ ^ 2) =
                  (fun z : Cn 3 => (z k).re ^ 2) + (fun z : Cn 3 => (z k).im ^ 2) := by
                funext z
                change ‖z k‖ ^ 2 = (z k).re ^ 2 + (z k).im ^ 2
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              have hder := (hre.pow 2).add (him.pow 2)
              rw [hsq, hder.fderiv]
              ext v
              simp
            · exact fderiv_const_apply _
          · intro k _
            split_ifs
            · exact ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.norm_sq ℝ
            · exact differentiableAt_const _
        have hcomp : HasFDerivAt
            (fun z : Cn 3 => ((∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ))
            (0 : Cn 3 →L[ℝ] ℂ) 0 := by
          have hd_r : DifferentiableAt ℝ
              (fun z : Cn 3 => ∑ k : Fin 3, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) 0 := by
            refine DifferentiableAt.fun_sum fun k _ => ?_
            split_ifs
            · exact ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.norm_sq ℝ
            · exact differentiableAt_const _
          have h := Complex.ofRealCLM.hasFDerivAt.comp 0 hd_r.hasFDerivAt
          rw [hdf, ContinuousLinearMap.comp_zero] at h
          exact h
        rw [dz, dzDir, hcomp.fderiv]; simp
      have hz1 : dz ⟨0, S_pt.n_pos⟩ (fun z : Cn 3 => 2 * ((z ⟨0, S_pt.n_pos⟩).re : ℂ)) 0 = 1 := by
        have hproj0 : DifferentiableAt ℝ (fun z : Cn 3 => z 0) 0 :=
          ((EuclideanSpace.proj 0 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
        have hconj0 : DifferentiableAt ℝ (fun z : Cn 3 => conj (z 0)) 0 :=
          Complex.conjCLE.differentiableAt.comp 0 hproj0
        have heq : (fun z : Cn 3 => 2 * ((z 0).re : ℂ)) =
            (fun z : Cn 3 => z 0) + (fun z : Cn 3 => conj (z 0)) := by
          funext z
          change (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0)
          rw [Complex.add_conj (z 0)]
          push_cast; ring
        rw [show (⟨0, S_pt.n_pos⟩ : Fin 3) = 0 from rfl, heq, dz_add 0 hproj0 hconj0,
          dz_coord, dz_conj_coord, add_zero]
        rfl
      rw [hz1, hz2, hzR1, add_zero, add_zero]
    exact htail_ex.choose_spec.2 S_pt rfl hδ₀_le
      (fun {ζ} hζ {σ} hσ {g} hnorm hmaps hg0 hbdd => st6.thm34_est_on_V hζ hσ hnorm hmaps hg0 hbdd)
      (fun z hz α β hord => st6.toStage3Data.hr_norm_bound 1 α β hord z (subset_closure hz))
      hμ1 hμd pre'.cl_i_len pre'.cl_i_mem
      (pre'.cl_ii_hol_ψ.differentiableOn.mono (Set.subset_univ _))
      pre'.cl_ii_hol_ψ.continuous.continuousOn
      hψ0_mem hψ_maps1
      pre'.cl_iii_a.1 pre'.cl_iii_a.2
      (fun j hj => by simpa using pre'.cl_iii_b j hj)
      (fun i j hij => (pre'.cl_iii_c i j hij).trans
        (mul_le_mul_of_nonneg_right hC_ord_le (hM_nn j)))
      (fun i j z hz => (pre'.cl_iii_d i j z (unitPolydisc_subset_polydiscR pre'.hR.1 hz)).trans
        (mul_le_mul_of_nonneg_right hC_iii_le (hM_nn j)))
      (fun z hz => (pre'.cl_iii_e z (unitPolydisc_subset_polydiscR pre'.hR.1 hz)).1)
      pre'.cl_ii_κ_pos pre'.record_ge
      (fun z hz => pre'.cl_ii_r1 z (unitPolydisc_subset_polydiscR pre'.hR.1 hz))
      hdz0 η hη
  · intro g hg δ₀ hδ₀_pos hδ₀_lt hδ_tr _ hδ₆_next hCtow hCE z₀' hz₀V hz₀f Λ_d T₀ z' hz'V hz'f
      hdist idx η ren_v ren_succ sys_v hdata hΛ hviol_succ htw2 htw3 hv l hl_lam
    have htr_Cpos := htr_ex.choose_spec.choose_spec.1
    have htr_Nge := htr_ex.choose_spec.choose_spec.2.1
    let C_val := htr_ex.choose 3 S.T (st6.Ctow (g + 1)) st6.C_E_star
    let N_val := htr_ex.choose_spec.choose 3 S.T
    let c1_flat := st6.κ_star / (C_val ^ S.T * N_val ^ 2)
    let K_T := (st6.KStar (g + 1)).toSeq S.T
    have hCpos : 0 < C_val := htr_Cpos 3 S.T _ _
    have hNpos : 0 < N_val := lt_of_lt_of_le zero_lt_one (htr_Nge 3 S.T)
    have hκ_pos : 0 < st6.κ_star := (st6.ops.κ_star_mem_Ioc S).1
    have hc1_pos : 0 < c1_flat := by dsimp only [c1_flat]; positivity
    have hmax_pos : 0 < max 1 K_T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hT3_pos : (0 : ℝ) < (S.T : ℝ) ^ 3 := pow_pos hT_pos 3
    have hthr1 : Real.rpow (thr.δ_tr g) (((S.T : ℝ) ^ 3)⁻¹) < c1_flat := by
      have hle : thr.δ_tr g ≤ (c1_flat / 2) ^ (S.T ^ 3) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h1 : Real.rpow (thr.δ_tr g) (((S.T : ℝ) ^ 3)⁻¹) ≤
          ((c1_flat / 2) ^ (S.T ^ 3 : ℕ)) ^ (((S.T : ℝ) ^ 3)⁻¹) :=
        Real.rpow_le_rpow (thr.hδ_tr_pos g).le hle (by positivity)
      have h2 : ((c1_flat / 2) ^ (S.T ^ 3 : ℕ)) ^ (((S.T : ℝ) ^ 3)⁻¹) = c1_flat / 2 := by
        rw [← Real.rpow_natCast _ (S.T ^ 3), ← Real.rpow_mul (half_pos hc1_pos).le,
          Nat.cast_pow, mul_inv_cancel₀ hT3_pos.ne', Real.rpow_one]
      linarith [h1, h2]
    have hthr2 : c1_flat⁻¹ * max 1 K_T * Real.rpow (thr.δ_tr g) (((S.T : ℝ) ^ 3)⁻¹ / 6) < 1 := by
      have hle : thr.δ_tr g ≤ (c1_flat / (2 * max 1 K_T)) ^ (6 * S.T ^ 3) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h1 : Real.rpow (thr.δ_tr g) (((S.T : ℝ) ^ 3)⁻¹ / 6) ≤
          ((c1_flat / (2 * max 1 K_T)) ^ (6 * S.T ^ 3 : ℕ)) ^ (((S.T : ℝ) ^ 3)⁻¹ / 6) :=
        Real.rpow_le_rpow (thr.hδ_tr_pos g).le hle (by positivity)
      have h2 : ((c1_flat / (2 * max 1 K_T)) ^ (6 * S.T ^ 3 : ℕ)) ^ (((S.T : ℝ) ^ 3)⁻¹ / 6) =
          c1_flat / (2 * max 1 K_T) := by
        rw [← Real.rpow_natCast _ (6 * S.T ^ 3),
          ← Real.rpow_mul (div_pos hc1_pos (mul_pos (by norm_num) hmax_pos)).le,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        have hexp : ((6 : ℝ) * (S.T : ℝ) ^ 3) * (((S.T : ℝ) ^ 3)⁻¹ / 6) = 1 := by
          field_simp [hT3_pos.ne']
        rw [hexp, Real.rpow_one]
      have hmul : c1_flat⁻¹ * max 1 K_T * (c1_flat / (2 * max 1 K_T)) = 1 / 2 := by
        field_simp [hc1_pos.ne', hmax_pos.ne']
      have hbd : c1_flat⁻¹ * max 1 K_T * Real.rpow (thr.δ_tr g) (((S.T : ℝ) ^ 3)⁻¹ / 6) ≤
          c1_flat⁻¹ * max 1 K_T * (c1_flat / (2 * max 1 K_T)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
      linarith
    have hsatX_v : ren_v.pre.SatisfiesX := by
      intro α β hwt
      have hr : ren_v.pre.rSys ⟨0, S.n_pos⟩ = sys_v.rSys ⟨0, S.n_pos⟩ := by
        rw [hdata]
      have hL : ren_v.pre.Λ = sys_v.Λ := hΛ.symm
      rw [hr, hL]
      have hsys := sys_v.cl_x α β (hL ▸ hwt)
      have hCx1 : ((sepStage6 S st3).KStar (g + 1)).B.C_x = 1 := ((sepStage6 S st3).KStar (g + 1)).hCx
      have hCx2 : ((sepStage6 S st3).ops.Fren ((sepStage6 S st3).KStar g)).B.C_x = 1 :=
        ((sepStage6 S st3).ops.Fren ((sepStage6 S st3).KStar g)).hCx
      rw [hCx2]
      rw [hCx1] at hsys
      exact hsys
    have htr_res := htr_ex.choose_spec.choose_spec.2.2 st6 hg (thr.hδ_tr_pos g) hthr1 hthr2 hδ₀_pos hδ₀_lt hδ_tr
      hCtow hCE hz₀V hz₀f T₀ hz'V hz'f hdist idx ren_v ren_succ hsatX_v hviol_succ htw2 htw3
    let H := sys_v.toSec5Standing hv
    have hδ₅₁ : (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f).δ₀ ≤ H.deltaFiveOne :=
      hδ₆_next.trans (deltaSix_le_deltaFiveOne 3 S.q S.T (st6.KStar (g + 1)).B)
    have hcf := candidatesFacts H hδ₅₁
    refine ⟨(hcf.2.2.1 l).1, fun j hj => ?_⟩
    have hj_eq : envelopeT S.T H.Λ H.r1 (H.candScale l) =
        tauT S.T H.Λ H.r1 (H.candLam j) (H.candScale l) :=
      (Catlin.C87.mem_candidateMinSet_iff (n := 3)
        (q := (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f).q) (T := S.T)
        (δ₀ := (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f).δ₀)
        (Λ := H.Λ) (r₁ := H.r1) (i := l) (j := j)).mp hj
    have hΛ_H : H.Λ = ren_v.pre.Λ := hΛ
    have hr1_H : H.r1 = ren_v.pre.rSys ⟨0, S.n_pos⟩ := by
      change sys_v.rSys ⟨0, S.n_pos⟩ = ren_v.pre.rSys ⟨0, S.n_pos⟩
      rw [hdata]
    have hseq : (T₀.sys idx.succ).Λ = candidateSeq S.T H.Λ l := by
      rw [T₀.tw1_multitype idx.succ]
      change Λ_d.take (idx.val + 1 + 1) = H.Λ ++ [H.candLam l]
      have hlt_len : idx.val + 1 < Λ_d.length := by
        rw [T₀.hΛ_d_len]; change idx.val + 1 < 3 - S.q + 1; omega
      rw [_root_.List.take_add_one, _root_.List.getElem?_eq_getElem hlt_len, Option.toList_some]
      have htake : Λ_d.take (idx.val + 1) = H.Λ := by
        have h1 : (T₀.sys idx.castSucc).Λ = Λ_d.take (idx.val + 1) := T₀.tw1_multitype idx.castSucc
        rw [hΛ_H, ren_v.pre_Λ, h1]
      rw [htake, hl_lam]
    have hscale : H.candScale l =
        (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f).delta ((T₀.sys idx.succ).Λ) := by
      change deltaScale 3 S.q S.T _ (candidateSeq S.T H.Λ l) = _
      rw [hseq]; rfl
    rw [hΛ_H, hr1_H, hscale] at hj_eq
    have hlt_lam : H.candLam j < Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; exact Nat.succ_lt_succ idx.isLt) :=
      htr_res.2.1 (H.candLam j) hj_eq
    rw [← hl_lam] at hlt_lam
    exact (candidateLam_strictMono S.T H.Λ).lt_iff_lt.mp hlt_lam
  · intro g hg δ₀ hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f hδ₆ p v sys i hi1 hiv
    have hP63 := Catlin.C87.Prop63.choose_spec
    have hk_le : Catlin.C87.Prop63.choose 3 S.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x
        (st6.KStar g).B.C 0 ≤ thr.C_63 := by
      have hg_mem : g ∈ _root_.List.range (S.NGammaVal + 1) :=
        _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg)
      have hmap_mem :
          Catlin.C87.Prop63.choose 3 S.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x
            (st6.KStar g).B.C 0 ∈
          ((_root_.List.range (S.NGammaVal + 1)).map fun g' =>
            Catlin.C87.Prop63.choose 3 S.T (st6.KStar g').B.c_viii (st6.KStar g').B.C_x
              (st6.KStar g').B.C 0) :=
        _root_.List.mem_map.mpr ⟨g, hg_mem, rfl⟩
      have hfold : ∀ (l : _root_.List ℝ) (a : ℝ), a ∈ l → a ≤ l.foldr max 1 := by
        intro l a ha
        induction l with
        | nil => simp at ha
        | cons x xs ih =>
          rcases _root_.List.mem_cons.mp ha with rfl | hxs
          · exact le_max_left _ _
          · exact (ih hxs).trans (le_max_right _ _)
      exact (hfold _ _ hmap_mem).trans (le_max_right _ _)
    have hcond : p + 2 ≤ v →
        Real.rpow (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).δ₀ (1 / 2) ≤
          epsSixTwo 3 (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).T 1
            (st6.KStar g).B.c_viii
            (max (st6.KStar g).B.C_x ((st6.KStar g).B.derivBoundMax 3 2))
            ((st6.KStar g).B.C 0) ((st6.KStar g).B.derivBoundMax 3 2) := fun _ =>
      deltaSix_rpow_half_le_epsSixTwo_one 3 S.q S.T (st6.KStar g).B hδ₀_pos.le hδ₆
    have h0 := (hP63.2.2 sys hcond 0).1 i (Or.inr ⟨hi1, hiv⟩) 0 0 (by simp)
    have hw0 : ‖wirt 0 0 (cplx (sys.rSys i)) 0‖ = |sys.rSys i 0| := by
      simp [wirt_zero, cplx]
    rw [hw0] at h0
    have hrp_nn : 0 ≤ Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
        (listRecip 3 sys.Λ i / 2) :=
      Real.rpow_nonneg (StandingData.delta_pos _ _).le _
    calc |sys.rSys i 0|
        ≤ Catlin.C87.Prop63.choose 3 S.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x
            (st6.KStar g).B.C 0 *
            Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
              ((listRecip 3 sys.Λ i - listWt sys.Λ (0 + 0)) / 2) := h0
      _ = Catlin.C87.Prop63.choose 3 S.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x
            (st6.KStar g).B.C 0 *
            Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
              (listRecip 3 sys.Λ i / 2) := by
          simp [listWt]
      _ ≤ thr.C_63 *
            Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
              (listRecip 3 sys.Λ i / 2) :=
          mul_le_mul_of_nonneg_right hk_le hrp_nn

private theorem sepStepNext {S : standing 3}
    (st3 : Stage3Data S) (δ_init_thr : ℝ) (hδ_init_pos : 0 < δ_init_thr)
    (hinit_thr : IsInitialStage4At S st3 (sepStage4Ops S st3).K₁ δ_init_thr)
    (hS_q : S.q = 1)
    {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ)
      ((sepStage6 S st3).toConstantOrder
        (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
        (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).δ₀_star)
    {p v : ℕ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    {sys : Tracked 2
      (((sepStage6 S st3).toConstantOrder
        (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
        (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).standingAt hδ₀ S.z₀
          ((sepStage6 S st3).toConstantOrder
            (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
            (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).z₀_mem_V
          S.z₀_mem_frontier)
      ((sepStage4Ops S st3).K_mu (v - 1)) p v}
    (st : thm73Setting
      (((sepStage6 S st3).toConstantOrder
        (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
        (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).standingAt hδ₀ S.z₀
          ((sepStage6 S st3).toConstantOrder
            (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
            (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).z₀_mem_V
          S.z₀_mem_frontier)
      ((sepStage4Ops S st3).K_mu (v - 1)).B p v 2 2 sys.toApproxBoundarySystemOnR)
    (hK' : ∀ m, st.K' m ≤ (W7b.inClass 3 S.T ((sepStage4Ops S st3).K_mu (v - 1))).choose m)
    (hK'' : ∀ m, st.K'' m ≤ 2)
    (hc72 : 1 ≤ st.c72)
    (hcl2 : 1 ≤ st.c_l2)
    (hCG : st.C_Gchi ≤ 12)
    (hCGInv : st.C_GInv ≤ 2)
    (hρ₃ : (1 / 48 : ℝ) ≤ st.ρ₃)
    (hc_chi : 2 ≤ st.c_chi)
    (hκ : st.κ = ((1 / 48 : ℝ) / 2) ^ S.T) :
    ∃ sys_next : Tracked 2
      (((sepStage6 S st3).toConstantOrder
        (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
        (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).standingAt hδ₀ S.z₀
          ((sepStage6 S st3).toConstantOrder
            (sepStage7Thresholds (sepStage6 S st3) δ_init_thr hδ_init_pos)
            (sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr)).z₀_mem_V
          S.z₀_mem_frontier)
      ((sepStage4Ops S st3).K_mu v) st.pPlus (v + 1),
      sys_next.toApproxSystemData = st.newSysData ∧
      sys_next.Λ = st.Λ_ext ∧
      sys_next.ψ = st.ψNext ∧
      sys_next.Pi = st.PiNext := by
  let st6 := sepStage6 S st3
  let thr := sepStage7Thresholds st6 δ_init_thr hδ_init_pos
  have h7 := sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_thr
  let ord := st6.toConstantOrder thr h7
  let S_pt := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
  let K := (sepStage4Ops S st3).K_mu (v - 1)
  have hK_mem : K ∈ ord.toConstantOrderUpToStage6.frakK :=
    ord.ops.K_mu_mem_frakK S (by rw [hS_q]; omega)
  have hin : IsPackageSeq (W7b.inClass 3 S.T K).choose := (W7b.inClass 3 S.T K).choose_spec.1
  have htr_ex := W7b.thm73Transport 3 S.T (K''_max := fun _ => 2) hin
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 48)
  have hsc_ex := W7b.thm73Scales 3 S.T K.B
    (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 2)
  have htr_all := htr_ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
    st rfl hK' hK'' hc72 hcl2 hCG hCGInv hρ₃
  have hδ_73 : δ₀ ≤ thr.δ_73 K := hδ₀.2.trans (ord.hδ₀_le_73 K hK_mem)
  have hδ_tail : δ₀ ≤ thr.δ_tail := hδ₀.2.trans ord.hδ₀_le_tail
  have hδ_κ : δ₀ ≤ (sepκ S.T) ^ 5 :=
    hδ_73.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_q5 : δ₀ ≤ (sepκ S.T / sepCQ5 S.T K) ^ (4 * S.T ^ 3) :=
    hδ_73.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ_ge : Real.rpow S_pt.δ₀ ((1 : ℝ) / 5) ≤ st.κ := by
    rw [hκ]
    calc Real.rpow S_pt.δ₀ ((1 : ℝ) / 5)
        ≤ ((sepκ S.T) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow hδ₀.1.le hδ_κ (by norm_num)
      _ = sepκ S.T := by
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (sepκ_pos S.T).le]
          norm_num
  have hsc_all := hsc_ex.choose_spec.choose_spec.choose_spec.2.2.2 st rfl hCG hc_chi hκ_ge
  have hMK'_nn : 0 ≤ (W7b.inClass 3 S.T K).choose S.T :=
    le_trans zero_le_one (le_trans hin.2 (hin.1 (Nat.zero_le S.T)))
  have hq5_ex := W7b.thm73Q5 3 S.T hMK'_nn (by norm_num : (0 : ℝ) ≤ 12)
  have hCQ5_pos : 0 < sepCQ5 S.T K := lt_of_lt_of_le zero_lt_one (sepCQ5_ge_one S.T K)
  have hrpow_q5 : Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ 3)⁻¹ / 4) ≤ sepκ S.T / sepCQ5 S.T K := by
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hT3_pos : (0 : ℝ) < (S.T : ℝ) ^ 3 := pow_pos hT_pos 3
    change S_pt.δ₀ ^ (((S.T : ℝ) ^ 3)⁻¹ / 4) ≤ sepκ S.T / sepCQ5 S.T K
    calc S_pt.δ₀ ^ (((S.T : ℝ) ^ 3)⁻¹ / 4)
        ≤ ((sepκ S.T / sepCQ5 S.T K) ^ (4 * S.T ^ 3 : ℕ)) ^ (((S.T : ℝ) ^ 3)⁻¹ / 4) :=
          Real.rpow_le_rpow hδ₀.1.le hδ_q5 (by positivity)
      _ = sepκ S.T / sepCQ5 S.T K := by
          rw [← Real.rpow_natCast _ (4 * S.T ^ 3),
            ← Real.rpow_mul (div_pos (sepκ_pos S.T) hCQ5_pos).le]
          have hexp : (((4 * S.T ^ 3 : ℕ) : ℝ)) * (((S.T : ℝ) ^ 3)⁻¹ / 4) = 1 := by
            push_cast; field_simp [hT3_pos.ne']
          rw [hexp, Real.rpow_one]
  have hq5_cond : sepCQ5 S.T K * st.κ⁻¹ * Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ 3)⁻¹ / 4) ≤ 1 := by
    rw [hκ]
    calc sepCQ5 S.T K * (sepκ S.T)⁻¹ * Real.rpow S_pt.δ₀ (((S_pt.T : ℝ) ^ 3)⁻¹ / 4)
        ≤ sepCQ5 S.T K * (sepκ S.T)⁻¹ * (sepκ S.T / sepCQ5 S.T K) :=
          mul_le_mul_of_nonneg_left hrpow_q5 (mul_nonneg hCQ5_pos.le (inv_nonneg.mpr (sepκ_pos S.T).le))
      _ = 1 := by field_simp [hCQ5_pos.ne', (sepκ_pos S.T).ne']
  have hq5_res := hq5_ex.choose_spec.2 st rfl (hK' S.T) hCG hq5_cond
  have hcl_i_two : ∀ (i : ℕ) (hi : i < st.Λ_ext.length), 1 ≤ i → i ≤ st.pPlus → st.Λ_ext[i]'hi = 2 := by
    intro i hi hi1 hip
    rcases lt_or_eq_of_le hip with hi_lt | hi_eq
    · have hi_p : i ≤ p := by
        rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
        · rw [st.pPlus_eq_of_l2 hl2] at hi_lt; omega
        · rw [st.pPlus_eq_of_lgt2 hlgt2] at hi_lt; omega
      have hi_sys : i < sys.Λ.length := by
        rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
        · rw [sys.cl_i_len, (st.h_l2_lam hl2).2]; rw [st.pPlus_eq_of_l2 hl2] at hi_lt; omega
        · rw [sys.cl_i_len]; exact Nat.lt_of_le_of_lt hi_p (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) sys.hpv)
      have hget : (sys.Λ ++ [st.lam_next])[i]'(by simpa [thm73Setting.Λ_ext] using hi) = sys.Λ[i]'hi_sys :=
        _root_.List.getElem_append_left hi_sys
      exact hget.trans (sys.cl_i_two i hi_sys hi1 hi_p)
    · subst hi_eq
      by_cases hp_eq : st.pPlus = p
      · have hi_sys : st.pPlus < sys.Λ.length := by rw [sys.cl_i_len, hp_eq]; exact sys.hpv
        have hget : (sys.Λ ++ [st.lam_next])[st.pPlus]'(by simpa [thm73Setting.Λ_ext] using hi) = sys.Λ[st.pPlus]'hi_sys :=
          _root_.List.getElem_append_left hi_sys
        exact hget.trans (sys.cl_i_two st.pPlus hi_sys hi1 hp_eq.le)
      · have hl2 : st.ell = 2 := by
          by_contra hne2
          exact hp_eq (st.pPlus_eq_of_lgt2 (lt_of_le_of_ne st.two_le_ell (fun h => hne2 h.symm)))
        have hpp : st.pPlus = v := by rw [st.pPlus_eq_of_l2 hl2, (st.h_l2_lam hl2).2]
        have hlen : sys.Λ.length = st.pPlus := sys.cl_i_len.trans hpp.symm
        have hi' : st.pPlus < (sys.Λ ++ [st.lam_next]).length := by
          simp only [_root_.List.length_append, _root_.List.length_singleton, hlen, Nat.lt_succ_self]
        have hget : (sys.Λ ++ [st.lam_next])[st.pPlus]'hi' =
            [st.lam_next][st.pPlus - sys.Λ.length]'(by
              simp only [hlen, Nat.sub_self, _root_.List.length_singleton, Nat.zero_lt_one]) :=
          _root_.List.getElem_append_right hlen.le
        change (sys.Λ ++ [st.lam_next])[st.pPlus]'hi' = 2
        rw [hget]
        simp only [hlen, Nat.sub_self, _root_.List.getElem_cons_zero, (st.h_l2_lam hl2).1]
  have hcl_ii_r1 : ∀ z ∈ polydiscR 3 2, st.rHat ⟨0, S_pt.n_pos⟩ z = st.PiNext⁻¹ * S_pt.r (st.ψNext z) := by
    intro z hz
    have hz2 : z ∈ closedPolydiscR 3 2 := polydiscR_subset_closedPolydiscR 2 hz
    have hEz : st.E z ∈ polydiscR 3 2 :=
      polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) (st.E_mapsTo_closedPolydiscR_two.2.2
        (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz2)))
    have hrp1 : Real.rpow (st.γ * st.κ) (-1) = (st.γ * st.κ)⁻¹ := Real.rpow_neg_one (st.γ * st.κ)
    rw [st.rHat_eq_comp_E (show (⟨0, S_pt.n_pos⟩ : Fin 3).val < v from st.one_le_v) z,
      st.tildeWeight_zero, div_one, hrp1, sys.cl_ii_r1 (st.E z) hEz]
    change (st.γ * st.κ)⁻¹ * (sys.κ⁻¹ * S_pt.r (st.ψNext z)) = (sys.κ * st.γ * st.κ)⁻¹ * S_pt.r (st.ψNext z)
    rw [← mul_assoc, ← mul_inv, mul_comm (st.γ * st.κ) sys.κ, mul_assoc]
  have hrec_ge : (sepF73Pkg S.T K).c_Pi *
      Real.rpow (S_pt.delta (seqPlus S_pt.T st.Λ_ext)) (((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹) ≤ st.PiNext := by
    have hcPi_eq : (sepF73Pkg S.T K).c_Pi = K.c_Pi * st.κ := by
      rw [hκ]; rfl
    let Δ_ext := S_pt.delta (seqPlus S_pt.T st.Λ_ext)
    let Δ_v := S_pt.delta (seqPlus S_pt.T sys.Λ)
    have hΔ_ext_pos : 0 < Δ_ext := S_pt.delta_pos _
    have hΛ_ext_mem : seqPlus S_pt.T st.Λ_ext ∈ GammaT 3 S_pt.q S_pt.T :=
      Or.inr ⟨st.Λ_ext, st.hΛ_ext_mem, rfl⟩
    have hΛ_v_mem : seqPlus S_pt.T sys.Λ ∈ GammaT 3 S_pt.q S_pt.T :=
      Or.inr ⟨sys.Λ, sys.cl_i_mem, rfl⟩
    have hΔ_ext_le_v : Δ_ext ≤ Δ_v :=
      ((W7b.deltaMonotone S_pt).1 hΛ_ext_mem hΛ_v_mem
        (lt_of_lt_of_le st.seqPlus_Λ_ext_lt_Λ_prime st.Λ_prime_le_seqPlus_Λ)).2.le
    have hΔ_ext_pow : Δ_ext ≤ st.δ' ^ (S_pt.T ^ 6) :=
      ((W7b.deltaMonotone S_pt).1 hΛ_ext_mem st.hΛ_prime_mem st.seqPlus_Λ_ext_lt_Λ_prime).1
    have hexp_split : ((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹ =
        ((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹ + ((S_pt.T : ℝ) ^ 4)⁻¹ := by
      have hv_cast : ((v : ℕ) : ℝ) = ((v - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hv1).symm
      rw [hv_cast, add_mul, one_mul]
    have hrpow_le_v :
        Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹) ≤
          Real.rpow Δ_v (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹) :=
      Real.rpow_le_rpow hΔ_ext_pos.le hΔ_ext_le_v (by positivity)
    have hT_pos : (0 : ℝ) < (S_pt.T : ℝ) := by exact_mod_cast S_pt.one_le_T
    have hTpow_pos : (0 : ℝ) < (S_pt.T : ℝ) ^ 4 := by positivity
    have hrpow_le_γ : Real.rpow Δ_ext (((S_pt.T : ℝ) ^ 4)⁻¹) ≤ st.γ := by
      calc Δ_ext ^ (((S_pt.T : ℝ) ^ 4)⁻¹)
          ≤ (st.δ' ^ (S_pt.T ^ 6)) ^ (((S_pt.T : ℝ) ^ 4)⁻¹) :=
            Real.rpow_le_rpow hΔ_ext_pos.le hΔ_ext_pow (by positivity)
        _ = (st.γ ^ (S_pt.T ^ 4)) ^ (((S_pt.T : ℝ) ^ 4)⁻¹) := by
            congr 1; rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, pow_mul]; rfl
        _ = st.γ := by
            rw [← Real.rpow_natCast st.γ (S_pt.T ^ 4), ← Real.rpow_mul st.γ_pos.le,
              Nat.cast_pow, mul_inv_cancel₀ hTpow_pos.ne', Real.rpow_one]
    have hrec_le : K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹) ≤ sys.κ :=
      (mul_le_mul_of_nonneg_left hrpow_le_v K.c_Pi_pos.le).trans sys.record_ge
    calc (sepF73Pkg S.T K).c_Pi * Real.rpow Δ_ext (((v : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹)
        = (K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹)) *
            Real.rpow Δ_ext (((S_pt.T : ℝ) ^ 4)⁻¹) * st.κ := by
          have hadd : Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹ + ((S_pt.T : ℝ) ^ 4)⁻¹) =
              Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹) *
              Real.rpow Δ_ext (((S_pt.T : ℝ) ^ 4)⁻¹) := Real.rpow_add hΔ_ext_pos _ _
          rw [hcPi_eq, hexp_split, hadd]; ring
      _ ≤ sys.κ * st.γ * st.κ := by
          have h12 : (K.c_Pi * Real.rpow Δ_ext (((v - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ 4)⁻¹)) *
              Real.rpow Δ_ext (((S_pt.T : ℝ) ^ 4)⁻¹) ≤ sys.κ * st.γ :=
            mul_le_mul hrec_le hrpow_le_γ (Real.rpow_nonneg hΔ_ext_pos.le _) sys.cl_ii_κ_pos.le
          exact mul_le_mul_of_nonneg_right h12 st.κ_pos.le
  have hpiv_ge : ∀ k : Fin 3, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
      (sepF73Pkg S.T K).c_piv ≤ ‖(st.LHat k).apply (cplx (st.rHat k)) 0‖ := by
    intro k hk1 hk_lt
    have hcpiv_eq : (sepF73Pkg S.T K).c_piv = min K.c_piv (1 / 2) := rfl
    rw [hcpiv_eq]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_lt) with hk_eq | hk_lt_v
    · have hne2 : st.ell ≠ 2 := fun hl2 => by
        have hp_eq := st.pPlus_eq_of_l2 hl2
        have hv_eq := (st.h_l2_lam hl2).2
        omega
      have hgt2 : 2 < st.w_θ.length := lt_of_le_of_ne st.two_le_ell hne2.symm
      have hrHat_cd : ContDiffAt ℝ ∞ (cplx (st.rHat k)) 0 :=
        (htr_all.2.1 k hk1 hk_lt).cplx.contDiffAt ((isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num)))
      have hrTilde_eq : cplx (st.rTilde k) =
          fun y => (Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) * cplx (st.rHat k) (st.DeltaKappaInv y) := by
        funext y
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        simp only [cplx, thm73Setting.rHat, st.rightInverse_DeltaKappaInv y, ← Complex.ofReal_mul, ← mul_assoc]
        simp only [hrp, ← Real.rpow_add st.κ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have hdkInv_poly : IsPolyAutomorphism st.DeltaKappaInv :=
        IsPolyAutomorphism.diag fun j => inv_ne_zero (Complex.ofReal_ne_zero.mpr (st.deltaKappaScale_pos j).ne')
      have hdkInv_zero : st.DeltaKappaInv 0 = 0 := by
        apply Cn.ext; intro j; simp [thm73Setting.DeltaKappaInv]
      have hrHat_cd0 : ContDiffAt ℝ ∞ (cplx (st.rHat k)) (st.DeltaKappaInv 0) := by
        rw [hdkInv_zero]; exact hrHat_cd
      have hrT_cd : ContDiffAt ℝ ∞ (cplx (st.rTilde k)) 0 := by
        rw [hrTilde_eq]
        exact contDiffAt_const.mul (hrHat_cd0.comp (0 : Cn 3) hdkInv_poly.contDiff.contDiffAt)
      have hrTilde_diff : DifferentiableAt ℝ (cplx (st.rTilde k)) (st.DeltaKappa 0) := by
        rw [st.DeltaKappa_zero]; exact hrT_cd.differentiableAt (by simp)
      have hsFull_eq : cplx (st.sFull k) = fun y => cplx (st.rTilde k) (st.GInv y) := by
        funext y
        change ((st.sFull k y : ℝ) : ℂ) = ((st.sFull k (st.G (st.GInv y)) : ℝ) : ℂ)
        rw [st.rightInverse_GInv y]
      have hsFull_diff : DifferentiableAt ℝ (cplx (st.sFull k)) (st.G 0) := by
        rw [st.admissible_G.map_zero, hsFull_eq]
        have hrT_cd0 : ContDiffAt ℝ ∞ (cplx (st.rTilde k)) (st.GInv 0) := by
          rw [st.admissible_GInv.map_zero]; exact hrT_cd
        exact (hrT_cd0.comp (0 : Cn 3) st.admissible_GInv.isPolyAutomorphism.contDiff.contDiffAt).differentiableAt (by simp)
      have hrHat_eq_smul : cplx (st.rHat k) =
          fun y => (Real.rpow st.κ (-(1 / st.tildeWeight k)) : ℂ) * (cplx (st.rTilde k) ∘ st.DeltaKappa) y := by
        funext y; simp [thm73Setting.rHat, cplx]
      have hLHat_apply : (st.LHat k).apply (cplx (st.rHat k)) 0 = (st.LSharp k).apply (cplx (st.sFull k)) 0 := by
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        change ((Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) • VField.pullback st.DeltaKappa (st.LTilde k)).apply
          (cplx (st.rHat k)) 0 = _
        rw [Catlin.Standard.Holomorphic.VField.smul_apply, hrHat_eq_smul,
          VField.apply_const_mul _ _ _ 0,
          VField.pullback_apply st.isPolyAutomorphism_DeltaKappa.isBiholomorphOn_univ (st.LTilde k) (Set.mem_univ 0) hrTilde_diff,
          ← mul_assoc, ← Complex.ofReal_mul]
        simp only [hrp, ← Real.rpow_add st.κ_pos, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul,
          st.DeltaKappa_zero]
        exact (VField.pullback_apply st.isBiholomorphOn_G (st.LSharp k) (Set.mem_univ 0) hsFull_diff).trans
          (by rw [st.admissible_G.map_zero])
      have hLSharp_k : st.LSharp k = st.Lθ := by simp [thm73Setting.LSharp, sharpFieldOf, hk_eq]
      have hsFull_k : st.sFull k = st.sNext := by simp [thm73Setting.sFull, hk_eq]
      rw [hLHat_apply, hLSharp_k, hsFull_k]
      exact (min_le_right _ _).trans (le_trans (by linarith [hc72] : (1 / 2 : ℝ) ≤ st.c72 / 2) (st.h_lgt2_piv hgt2))
    · have hk1' : p + 1 ≤ k.val := by
        rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
        · have := st.pPlus_eq_of_l2 hl2; omega
        · have := st.pPlus_eq_of_lgt2 hlgt2; omega
      have hrk_diff : DifferentiableAt ℝ (cplx (sys.rSys k)) (st.E 0) := by
        rw [st.E_zero]
        exact ((sys.smooth_rk k hk1' hk_lt_v).cplx.contDiffAt
          ((isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num)))).differentiableAt (by simp)
      have hLHat_comp : st.LHat k =
          (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight k) : ℂ) • VField.pullback st.E (sys.L k) := by
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        have hLSharp_k : st.LSharp k = st.LPrime k := by
          simp [thm73Setting.LSharp, sharpFieldOf, hk_lt_v.ne]
        have hpb : VField.pullback st.DeltaKappa (VField.pullback st.G (VField.pullback st.Φ (sys.L k))) =
            VField.pullback st.E (sys.L k) := by
          have hc : VField.pullback st.G (VField.pullback st.Φ (sys.L k)) =
              VField.pullback (st.Φ ∘ st.G) (sys.L k) := by
            funext y
            exact (VField.pullback_comp st.isPolyAutomorphism_Φ.isBiholomorphOn_univ st.isBiholomorphOn_G (sys.L k) (Set.mem_univ y)).symm
          funext w
          rw [hc]
          exact (VField.pullback_comp (st.isPolyAutomorphism_Φ.comp st.admissible_G.isPolyAutomorphism).isBiholomorphOn_univ
            st.isPolyAutomorphism_DeltaKappa.isBiholomorphOn_univ (sys.L k) (Set.mem_univ w)).symm
        dsimp only [thm73Setting.LHat, thm73Setting.LTilde]
        rw [hLSharp_k]
        dsimp only [thm73Setting.LPrime, rescaledFieldOf]
        have hpb' : VField.pullback st.DeltaKappa (VField.pullback st.G (VField.pullback (phiMapOf sys.Λ st.γ st.Dγ) (sys.L k))) = VField.pullback st.E (sys.L k) := hpb
        rw [VField.pullback_smul, VField.pullback_smul, smul_smul, hpb', ← Complex.ofReal_mul]
        have hpow : Real.rpow st.κ (1 / st.tildeWeight k) * Real.rpow st.γ (1 / st.tildeWeight k) =
            Real.rpow (st.γ * st.κ) (1 / st.tildeWeight k) := by
          rw [mul_comm]; simp only [hrp, ← Real.mul_rpow st.γ_pos.le st.κ_pos.le]
        change ((Real.rpow st.κ (1 / st.tildeWeight k) * Real.rpow st.γ (1 / st.tildeWeight k) : ℝ) : ℂ) •
          VField.pullback st.E (sys.L k) = _
        rw [hpow]
      have hrHat_eq : cplx (st.rHat k) =
          fun y => (Real.rpow (st.γ * st.κ) (-(1 / st.tildeWeight k)) : ℂ) * (cplx (sys.rSys k) ∘ st.E) y := by
        funext y; simp [cplx, st.rHat_eq_comp_E hk_lt_v y]
      have hLHat_apply : (st.LHat k).apply (cplx (st.rHat k)) 0 = (sys.L k).apply (cplx (sys.rSys k)) 0 := by
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        rw [hLHat_comp, hrHat_eq, Catlin.Standard.Holomorphic.VField.smul_apply,
          VField.apply_const_mul _ _ _ 0,
          VField.pullback_apply st.isBiholomorphOn_E (sys.L k) (Set.mem_univ 0) hrk_diff,
          ← mul_assoc, ← Complex.ofReal_mul, st.E_zero]
        simp only [hrp, ← Real.rpow_add (mul_pos st.γ_pos st.κ_pos), add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one, one_mul]
      rw [hLHat_apply]
      exact (min_le_left _ _).trans (sys.pivots_ge k hk1' hk_lt_v)
  rcases htr_all.2.2.2.1 with ⟨R₁_hat, hR1_s, hR1_z, hR1_dz, hR1_eq, hR1_va, hR1_vb, hR1_vc, hR1_vd⟩
  rcases htr_all.2.2.2.2.1 with ⟨Rk_hat, hRk_s, hRk_eq, hRk_va, hRk_vb, hRk_vc⟩
  let pre_sep : PreTrackedNoIvX 2 S_pt (sepF73Pkg S.T K) st.pPlus (v + 1) :=
    { rSys := st.rHat, L := st.LHat, hR := ⟨by norm_num, le_rfl⟩,
      hpv := st.pPlus_add_one_le_v_add_one, hvn := st.v_add_one_le_n,
      smooth_r1 := htr_all.1, smooth_rk := htr_all.2.1, smooth_Lk := htr_all.2.2.1,
      Λ := st.Λ_ext, cl_i_len := st.Λ_ext_length, cl_i_mem := st.hΛ_ext_mem, cl_i_two := hcl_i_two,
      ψ := st.ψNext, ψInv := st.ψNextInv, κ := st.PiNext,
      cl_ii_hol_ψ := st.differentiable_ψNext, cl_ii_hol_ψInv := st.differentiable_ψNextInv,
      cl_ii_leftInv := st.leftInverse_ψNextInv, cl_ii_rightInv := st.rightInverse_ψNextInv,
      cl_ii_origin := st.ψNext_zero,
      cl_ii_mapsTo := st.ψNext_mapsTo_closedPolydiscR.mono_left (polydiscR_subset_closedPolydiscR 2),
      cl_ii_κ_pos := mul_pos (mul_pos sys.cl_ii_κ_pos st.γ_pos) st.κ_pos,
      cl_ii_r1 := hcl_ii_r1,
      M := st.MPlus, cl_iii_a := hsc_all.1,
      cl_iii_b := fun j hj => hsc_all.2.1 j (by omega),
      cl_iii_c := hsc_all.2.2.1, cl_iii_d := hsc_all.2.2.2.1, cl_iii_e := hsc_all.2.2.2.2,
      R₁ := R₁_hat, cl_v_smooth := hR1_s, cl_v_zero := hR1_z, cl_v_dzero := hR1_dz,
      cl_v_eq := hR1_eq, cl_v_a := hR1_va, cl_v_b := hR1_vb, cl_v_c := hR1_vc,
      cl_v_d := fun α β z hz => (hR1_vd α β z hz).trans (le_max_right _ _),
      Rk := Rk_hat, cl_vi_smooth := hRk_s, cl_vi_eq := hRk_eq, cl_vi_a := hRk_va, cl_vi_b := hRk_vb,
      cl_vi_c := fun k hk1 hk2 α β z hz => (hRk_vc k hk1 hk2 α β z hz).trans (le_max_right _ _),
      cl_vii := fun k i hk1 hk2 α β z hz =>
        (htr_all.2.2.2.2.2.1 k i hk1 hk2 α β z hz).trans (le_max_right _ _),
      cl_viii_levi := htr_all.2.2.2.2.2.2.1.1, cl_viii_det := htr_all.2.2.2.2.2.2.1.2,
      cl_ix_tang := htr_all.2.2.2.2.2.2.2.1.1, cl_ix_orth := htr_all.2.2.2.2.2.2.2.1.2,
      w := st.wNext, useIm := st.useImNext,
      cl_xi_len := htr_all.2.2.2.2.2.2.2.2.1, cl_xi_alpha := htr_all.2.2.2.2.2.2.2.2.2.1,
      cl_xi_beta := htr_all.2.2.2.2.2.2.2.2.2.2.1, cl_xi_gamma := htr_all.2.2.2.2.2.2.2.2.2.2.2.1,
      cl_xi_delta := htr_all.2.2.2.2.2.2.2.2.2.2.2.2.1, cl_xii := htr_all.2.2.2.2.2.2.2.2.2.2.2.2.2,
      mapsTo_closed := st.ψNext_mapsTo_closedPolydiscR, record_ge := hrec_ge, pivots_ge := hpiv_ge }
  let pre_sup : PreTrackedNoIvX 2 S_pt (ord.ops.F73 K) st.pPlus (v + 1) :=
    pre_sep.mono_package (ConstPackage.dominates_sup_right (sepF73Gen S.T K) (sepF73Pkg S.T K))
  have hsatX_sep : pre_sep.SatisfiesX := by
    intro α β hwt
    have hCx : (sepF73Pkg S.T K).B.C_x = 1 := (sepF73Pkg S.T K).hCx
    change ‖wirt α β (cplx (st.rHat ⟨0, S_pt.n_pos⟩)) 0‖ ≤
      (sepF73Pkg S.T K).B.C_x * Real.rpow (S_pt.delta st.Λ_ext) ((1 - listWt st.Λ_ext (α + β)) / 2)
    rw [hCx, one_mul]
    exact hq5_res α β hwt
  have hsatX : pre_sup.SatisfiesX :=
    satisfiesX_mono_hCx (ConstPackage.dominates_sup_right (sepF73Gen S.T K) (sepF73Pkg S.T K)) pre_sep hsatX_sep
  have hiv : pre_sup.SatisfiesIv :=
    ord.h7.tail_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) hδ_tail ord.z₀_mem_V S.z₀_mem_frontier
      pre_sup (ord.toConstantOrderUpToStage6.F73_frakK_dominates_KStarAll hK_mem)
  let sys_raw : Tracked 2 S_pt (ord.ops.F73 K) st.pPlus (v + 1) := pre_sup.toTracked hiv hsatX
  rcases (by omega : v = 1 ∨ v = 2) with rfl | rfl
  · exact ⟨sys_raw, rfl, rfl, rfl, rfl⟩
  · exact ⟨sys_raw, rfl, rfl, rfl, rfl⟩

private noncomputable def sepConstantOrder (S : standing 3)
    (hS_r : S.r = fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6)
    (hS_U0 : S.U₀ = Metric.ball (0 : Cn 3) 1)
    (hS_z0 : S.z₀ = 0) (hS_q : S.q = 1) :
    { ord : constantOrder S //
      ord.initShearPoly 0 = 0 ∧
      (∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
        {p v : ℕ} {sys : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)) p v},
        1 ≤ v → v ≤ 2 →
        ∀ (st : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)).B p v 2 2 sys.toApproxBoundarySystemOnR),
          (∀ m, st.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu (v - 1))).choose m) →
          (∀ m, st.K'' m ≤ 2) →
          1 ≤ st.c72 →
          1 ≤ st.c_l2 →
          st.C_Gchi ≤ 12 →
          st.C_GInv ≤ 2 →
          (1 / 48 : ℝ) ≤ st.ρ₃ →
          2 ≤ st.c_chi →
          st.κ = ((1 / 48 : ℝ) / 2) ^ S.T →
          ∃ sys_next : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu v) st.pPlus (v + 1),
            sys_next.toApproxSystemData = st.newSysData ∧
            sys_next.Λ = st.Λ_ext ∧
            sys_next.ψ = st.ψNext ∧
            sys_next.Pi = st.PiNext) } :=
  let s3 := sepStage3 S hS_U0 hS_r hS_z0
  let st3 := s3.1
  have hinit0 : st3.initShearPoly 0 = 0 := s3.2.1
  have hinit_ex := W7b.initial
  let δ_init_thr := (hinit_ex.choose_spec S st3).1.choose
  have hδ_init_pos : 0 < δ_init_thr := (hinit_ex.choose_spec S st3).1.choose_spec.1
  have hinit_at : IsInitialStage4At S st3 (sepStage4Ops S st3).K₁ δ_init_thr :=
    (hinit_ex.choose_spec S st3).1.choose_spec.2.1
  let st6 := sepStage6 S st3
  let thr := sepStage7Thresholds st6 δ_init_thr hδ_init_pos
  have h7 := sepStage7Sound st3 δ_init_thr hδ_init_pos hinit_at
  ⟨st6.toConstantOrder thr h7, hinit0,
    fun {_δ₀} hδ₀ {_p _v} {_sys} hv1 hv2 st hK' hK'' hc72 hcl2 hCG hCGInv hρ₃ hc_chi hκ =>
      sepStepNext st3 δ_init_thr hδ_init_pos hinit_at hS_q hδ₀ hv1 hv2 st hK' hK'' hc72 hcl2
        hCG hCGInv hρ₃ hc_chi hκ⟩

private theorem biInf_pair {α : Type*} (f : α → ℝ≥0∞) (a b : α) :
    (⨅ x ∈ ({a, b} : Set α), f x) = min (f a) (f b) := by
  refine le_antisymm ?_ ?_
  · exact le_min (iInf₂_le a (Set.mem_insert a {b}))
      (iInf₂_le b (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  · refine le_iInf₂ fun x hx => ?_
    rcases hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem vfield_apply_congr {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {x : Cn n}
    (h : f =ᶠ[𝓝 x] g) : L.apply f x = L.apply g x := by
  simp only [VField.apply_def, dz, dzDir, h.fderiv_eq]

private theorem vfield_applyBar_congr {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {x : Cn n}
    (h : f =ᶠ[𝓝 x] g) : L.applyBar f x = L.applyBar g x := by
  simp only [VField.applyBar_def, dzbar, dzbarDir, h.fderiv_eq]

private theorem ddbar_ofHol_ofBar_congr {n : ℕ} {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (h : ∀ x ∈ U, f x = g x) (X Y : VField n) {x : Cn n} (hx : x ∈ U) :
    CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) x =
      CVField.ddbar g (CVField.ofHol X) (CVField.ofBar Y) x := by
  simp only [CVField.ddbar_ofHol_ofBar, leviAt_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hdzb : dzbar j f =ᶠ[𝓝 x] dzbar j g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [dzbar, dzbarDir, (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) h).fderiv_eq]
  simp only [dz, dzDir, hdzb.fderiv_eq]

private theorem dz_re_coord {n : ℕ} (j k : Fin n) (x : Cn n) :
    dz j (cplx fun w : Cn n => (w k).re) x = if k = j then (1 / 2 : ℂ) else 0 := by
  have hproj : DifferentiableAt ℝ (fun w : Cn n => w k) x :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hconj : DifferentiableAt ℝ (fun w : Cn n => conj (w k)) x :=
    Complex.conjCLE.differentiableAt.comp x hproj
  have heq : cplx (fun w : Cn n => (w k).re) =
      fun w => (1 / 2 : ℂ) * ((fun y : Cn n => y k) + (fun y : Cn n => conj (y k))) w := by
    funext w
    simp only [cplx, Pi.add_apply]
    rw [Complex.add_conj]
    push_cast; ring
  rw [heq, dz_const_mul' (1 / 2 : ℂ) (hproj.add hconj) j, dz_add j hproj hconj,
    dz_coord, dz_conj_coord, add_zero]
  split_ifs <;> ring

private theorem sep_one_le_sub (S : standing 3) (hS_q : S.q = 1) : 1 ≤ 3 - S.q := by
  rw [hS_q]; omega

private theorem sepRun_step1_4
    (S : standing 3)
    (hS_r_eq : S.r = fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6)
    (hS_z0_eq : S.z₀ = 0)
    (hS_q_eq : S.q = 1)
    (hST : S.T = 22)
    (ord : constantOrder S)
    (hord_shear : ord.initShearPoly 0 = 0)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) (hδ₀_481 : δ₀ < 4 / 81) :
    let S_pt : StandingData 3 := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    ∃ sys₁ : Tracked 2 S_pt (ord.ops.K_mu 0) 0 1,
      sys₁.Λ = [1] ∧
      sys₁.ψ = (fun ζ : Cn 3 => (ord.r₀ : ℂ) • ζ) ∧
      sys₁.Pi = ord.r₀ ∧
      (∀ z ∈ polydiscR 3 2,
        sys₁.rSys 0 z = 2 * (z 0).re + ord.r₀ ^ 3 * ‖z 1‖ ^ 4 + ord.r₀ ^ 5 * ‖z 2‖ ^ 6) ∧
      ∃ (i₀₁ : Fin (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candCount)
        (hi_succ₁ : i₀₁.val + 1 < (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candCount),
        IsProp53Crossing (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)) i₀₁ hi_succ₁ ∧
        (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam i₀₁ = 4 ∧
        (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).DReal
          ((S_pt.delta ((sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).Λ ++
            [(sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam ⟨i₀₁.val + 1, hi_succ₁⟩])) ^
            (S_pt.T ^ (3 - 1))) =
          Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) *
            Real.rpow ((S_pt.delta ((sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).Λ ++
              [(sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam ⟨i₀₁.val + 1, hi_succ₁⟩])) ^
              (S_pt.T ^ (3 - 1))) (1 / 4) := by
  intro S_pt
  let r : Cn 3 → ℝ := fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hr₀_le_one : ord.r₀ ≤ 1 := ord.toConstantOrderUpToStage6.toStage3Data.r₀_le_one
  have hδ₀_lt1 : δ₀ < 1 := ord.lt_one_of_mem hδ₀
  -- Step 1: Initial system
  have step1 :
      ∃ sys₁ : Tracked 2 S_pt (ord.ops.K_mu 0) 0 1,
        sys₁.Λ = [1] ∧
        sys₁.ψ = (fun ζ : Cn 3 => (ord.r₀ : ℂ) • ζ) ∧
        sys₁.Pi = ord.r₀ ∧
        ∀ z ∈ polydiscR 3 2,
          sys₁.rSys 0 z = 2 * (z 0).re + ord.r₀ ^ 3 * ‖z 1‖ ^ 4 + ord.r₀ ^ 5 * ‖z 2‖ ^ 6 := by
    have hz_cb : S.z₀ ∈ Metric.closedBall S.z₀ ord.toConstantOrderUpToStage6.toStage3Data.rad_U₁ ∩ frontier S.Ω :=
      ⟨Metric.mem_closedBall_self ord.toConstantOrderUpToStage6.toStage3Data.hrad_U₁_pos.le, S.z₀_mem_frontier⟩
    obtain ⟨pre, hpre_x, hpre_Λ, hpre_ψ, _, hpre_κ, _⟩ :=
      ord.h7.init_thr_sound hz_cb hδ₀.1 hδ₀_lt1 (hδ₀.2.trans ord.hδ₀_le_init) (hδ₀.2.trans ord.hδ₀_le_r₀_pow)
    have hK0_mem : ord.ops.K_mu 0 ∈ ord.toConstantOrderUpToStage6.frakK :=
      ord.ops.K_mu_mem_frakK S (by rw [hS_q_eq]; omega)
    have hdom0 : (ord.ops.K_mu 0).Dominates (ord.ops.KStarAll S) :=
      ord.ops.frakK_dominates_KStarAll S hK0_mem
    have hiv : pre.SatisfiesIv := fun hv_le η hη =>
      ord.h7.tail_sound hδ₀.1 hδ₀_lt1 (hδ₀.2.trans ord.hδ₀_le_tail) ord.z₀_mem_V S.z₀_mem_frontier
        pre hdom0 hv_le η hη
    let sys₁ : Tracked 2 S_pt (ord.ops.K_mu 0) 0 1 := pre.toTracked hiv hpre_x
    have hdz0 : dz ⟨0, S.n_pos⟩ (cplx S.r) 0 = 1 := by
      have heq : S.r = fun ζ : Cn 3 => 2 * (ζ 0).re + (1 : ℝ) * ‖ζ 1‖ ^ 4 + (1 : ℝ) * ‖ζ 2‖ ^ 6 := by
        funext ζ; rw [hS_r_eq]; simp only [one_mul]
      rw [heq]
      simpa using dz_modelR 1 1 0 0
    have hψ_eq : sys₁.ψ = fun ζ : Cn 3 => (ord.r₀ : ℂ) • ζ := by
      change pre.ψ = _
      rw [hpre_ψ]
      funext ζ
      dsimp only [Stage3Data.ψ₁]
      rw [hS_z0_eq, zero_add, hord_shear, hdz0, inv_one]
      ext i
      fin_cases i <;> simp [coordShear]
    have hPi_eq : sys₁.Pi = ord.r₀ := by
      change pre.κ = ord.r₀
      exact hpre_κ
    refine ⟨sys₁, hpre_Λ, hψ_eq, hPi_eq, fun z hz => ?_⟩
    rw [show sys₁.rSys 0 = sys₁.r1 from rfl, sys₁.r1_eq_Pi_inv hz, hPi_eq, hψ_eq]
    have hr_Spt : S_pt.r = r := hS_r_eq
    rw [hr_Spt]
    have hsmul : ∀ k : Fin 3, ((ord.r₀ : ℂ) • z) k = (ord.r₀ : ℂ) * z k := fun _ => rfl
    simp only [r, hsmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, mul_pow]
    have hr₀_ne : ord.r₀ ≠ 0 := hr₀_pos.ne'
    field_simp [hr₀_ne]
  rcases step1 with ⟨sys₁, hsys1_Λ, hsys1_ψ, hsys1_Pi, hsys1_r1⟩
  let H₁ : Sec5Standing S_pt (ord.ops.K_mu 0).B 0 1 := sys₁.toSec5Standing (by change (1 : ℕ) ≤ 3 - S.q; rw [hS_q_eq]; omega)
  -- Step 2: Level v = 1 envelope
  let p₄ : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (2 • unitMidx 1, 2 • unitMidx 1)
  let p₆ : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (3 • unitMidx 2, 3 • unitMidx 2)
  have hr1_eq : (H₁.r1 : Cn 3 → ℝ) = sys₁.rSys 0 := rfl
  have hΛ1_eq : H₁.Λ = [1] := hsys1_Λ
  have hev1 : cplx H₁.r1 =ᶠ[𝓝 0]
      cplx (fun z : Cn 3 => 2 * (z 0).re + ord.r₀ ^ 3 * ‖z 1‖ ^ 4 + ord.r₀ ^ 5 * ‖z 2‖ ^ 6) := by
    filter_upwards [(isOpen_polydiscR (2 : ℝ)).mem_nhds (zero_mem_polydiscR (by norm_num))] with z hz
    simp only [cplx, hr1_eq, hsys1_r1 z hz]
  have hjet1 (α β : Fin 3 → ℕ) :=
    (wirt_congr_of_eventuallyEq α β hev1).trans (wirt_modelR_zero (ord.r₀ ^ 3) (ord.r₀ ^ 5) α β)
  have hp4_hw : headWt [1] (p₄.1 + p₄.2) = 0 := by
    simp [p₄, headWt, unitMidx]
  have hp4_ta : tailAbs ([1] : _root_.List ℝ).length (p₄.1 + p₄.2) = 4 := by
    simp [p₄, tailAbs, unitMidx, Fin.sum_univ_three]
  have hp4_pw : pairWeight [1] p₄.1 p₄.2 = 4 := by
    rw [pairWeight, hp4_hw, hp4_ta]; norm_num
  have hp6_hw : headWt [1] (p₆.1 + p₆.2) = 0 := by
    simp [p₆, headWt, unitMidx]
  have hp6_ta : tailAbs ([1] : _root_.List ℝ).length (p₆.1 + p₆.2) = 6 := by
    simp [p₆, tailAbs, unitMidx, Fin.sum_univ_three]
  have hp6_pw : pairWeight [1] p₆.1 p₆.2 = 6 := by
    rw [pairWeight, hp6_hw, hp6_ta]; norm_num
  have hp4_jet : jetCoeff H₁.r1 p₄.1 p₄.2 = ((4 * ord.r₀ ^ 3 : ℝ) : ℂ) := by
    change wirt p₄.1 p₄.2 (cplx H₁.r1) 0 = _
    rw [hjet1]
    have hn1 : ¬ (unitMidx (0 : Fin 3) = p₄.1 ∧ (0 : Fin 3 → ℕ) = p₄.2) := fun h => by
      have := congrFun h.1 0; simp [p₄, unitMidx] at this
    have hn2 : ¬ ((0 : Fin 3 → ℕ) = p₄.1 ∧ unitMidx (0 : Fin 3) = p₄.2) := fun h => by
      have := congrFun h.2 0; simp [p₄, unitMidx] at this
    have hn4 : ¬ (3 • unitMidx (2 : Fin 3) = p₄.1 ∧ 3 • unitMidx (2 : Fin 3) = p₄.2) := fun h => by
      have := congrFun h.1 2; simp [p₄, unitMidx] at this
    simp only [hn1, hn2, hn4, ↓reduceIte]
    simp [p₄, midxFact, Fin.prod_univ_three, unitMidx]
    ring
  have hp6_jet : jetCoeff H₁.r1 p₆.1 p₆.2 = ((36 * ord.r₀ ^ 5 : ℝ) : ℂ) := by
    change wirt p₆.1 p₆.2 (cplx H₁.r1) 0 = _
    rw [hjet1]
    have hn1 : ¬ (unitMidx (0 : Fin 3) = p₆.1 ∧ (0 : Fin 3 → ℕ) = p₆.2) := fun h => by
      have := congrFun h.1 0; simp [p₆, unitMidx] at this
    have hn2 : ¬ ((0 : Fin 3 → ℕ) = p₆.1 ∧ unitMidx (0 : Fin 3) = p₆.2) := fun h => by
      have := congrFun h.2 0; simp [p₆, unitMidx] at this
    have hn3 : ¬ (2 • unitMidx (1 : Fin 3) = p₆.1 ∧ 2 • unitMidx (1 : Fin 3) = p₆.2) := fun h => by
      have := congrFun h.1 1; simp [p₆, unitMidx] at this
    simp only [hn1, hn2, hn3, ↓reduceIte]
    simp [p₆, midxFact, Fin.prod_univ_three, unitMidx]
    ring
  have step2 :
      PsetT 3 S.T H₁.Λ H₁.r1 = {p₄, p₆} ∧
      ∀ ε : ℝ, 0 < ε →
        envelopeT S.T H₁.Λ H₁.r1 ε =
          min (tauT S.T H₁.Λ H₁.r1 4 ε) (tauT S.T H₁.Λ H₁.r1 6 ε) := by
    have hPset : PsetT 3 S.T H₁.Λ H₁.r1 = {p₄, p₆} := by
      ext p
      rw [mem_PsetT_iff, hΛ1_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hhw, _, hj⟩
        change wirt p.1 p.2 (cplx H₁.r1) 0 ≠ 0 at hj
        rw [hjet1] at hj
        by_cases h1 : unitMidx (0 : Fin 3) = p.1 ∧ (0 : Fin 3 → ℕ) = p.2
        · exfalso
          have hhw1 : headWt [1] (p.1 + p.2) = 1 := by
            rw [← h1.1, ← h1.2]; simp [headWt, unitMidx]
          linarith
        · by_cases h2 : (0 : Fin 3 → ℕ) = p.1 ∧ unitMidx (0 : Fin 3) = p.2
          · exfalso
            have hhw2 : headWt [1] (p.1 + p.2) = 1 := by
              rw [← h2.1, ← h2.2]; simp [headWt, unitMidx]
            linarith
          · by_cases h3 : 2 • unitMidx (1 : Fin 3) = p.1 ∧ 2 • unitMidx (1 : Fin 3) = p.2
            · exact Or.inl (Prod.ext h3.1.symm h3.2.symm)
            · by_cases h4 : 3 • unitMidx (2 : Fin 3) = p.1 ∧ 3 • unitMidx (2 : Fin 3) = p.2
              · exact Or.inr (Prod.ext h4.1.symm h4.2.symm)
              · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, mul_zero, zero_mul,
                  ne_eq, not_true_eq_false] at hj
      · rintro (rfl | rfl)
        · refine ⟨?_, by linarith, by rw [hp4_ta]; omega, ?_⟩
          · rw [hST]; simp [p₄, midxAbs, unitMidx, Fin.sum_univ_three]
          · rw [hp4_jet]; norm_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hr₀_pos.ne')
        · refine ⟨?_, by linarith, by rw [hp6_ta]; omega, ?_⟩
          · rw [hST]; simp [p₆, midxAbs, unitMidx, Fin.sum_univ_three]
          · rw [hp6_jet]; norm_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hr₀_pos.ne')
    refine ⟨hPset, fun ε hε => ?_⟩
    have hF4 : FsetT 3 S.T H₁.Λ H₁.r1 4 = {p₄} := by
      ext p
      rw [mem_FsetT_iff, hPset]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hpw⟩
        · rfl
        · exfalso; rw [hΛ1_eq, hp6_pw] at hpw; norm_num at hpw
      · rintro rfl; exact ⟨Or.inl rfl, by rw [hΛ1_eq, hp4_pw]⟩
    have hF6 : FsetT 3 S.T H₁.Λ H₁.r1 6 = {p₆} := by
      ext p
      rw [mem_FsetT_iff, hPset]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hpw⟩
        · exfalso; rw [hΛ1_eq, hp4_pw] at hpw; norm_num at hpw
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by rw [hΛ1_eq, hp6_pw]⟩
    have htau4 : tauT S.T H₁.Λ H₁.r1 4 ε = ENNReal.ofReal (thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2) := by
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hε, hF4]
      simp
    have htau6 : tauT S.T H₁.Λ H₁.r1 6 ε = ENNReal.ofReal (thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2) := by
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hε, hF6]
      simp
    rw [htau4, htau6, envelopeT, hPset, biInf_pair]
  -- Step 3: For 0 < ε < 4 / (81 * r₀), τ(4, ε) < τ(6, ε)
  have htheta4 : ∀ {ε : ℝ}, 0 < ε →
      thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2 =
        Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow ε (1 / 4) := fun {ε} _ => by
    rw [thetaPair_eq_pairWeight, hΛ1_eq, hp4_pw, hp4_ta, hp4_jet]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr₀_pos.le 3)), mul_comm]
    norm_num
  have htheta6 : ∀ {ε : ℝ}, 0 < ε →
      thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2 =
        Real.rpow (36 * ord.r₀ ^ 5) (-(1 / 6 : ℝ)) * Real.rpow ε (1 / 6) := fun {ε} _ => by
    rw [thetaPair_eq_pairWeight, hΛ1_eq, hp6_pw, hp6_ta, hp6_jet]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr₀_pos.le 5)), mul_comm]
    norm_num
  have step3 :
      ∀ {ε : ℝ}, 0 < ε → ε ≤ δ₀ →
        tauT S.T H₁.Λ H₁.r1 4 ε < tauT S.T H₁.Λ H₁.r1 6 ε ∧
        (∀ lam : ℝ, lam ≠ 4 →
          envelopeT S.T H₁.Λ H₁.r1 ε < tauT S.T H₁.Λ H₁.r1 lam ε) := by
    intro ε hε hεδ
    have ha_pos : 0 < 4 * ord.r₀ ^ 3 := mul_pos (by norm_num) (pow_pos hr₀_pos 3)
    have hb_pos : 0 < 36 * ord.r₀ ^ 5 := mul_pos (by norm_num) (pow_pos hr₀_pos 5)
    have hth4_pos : 0 < thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2 := by
      rw [htheta4 hε]
      exact mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hε _)
    have hth6_pos : 0 < thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2 := by
      rw [htheta6 hε]
      exact mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos hε _)
    have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
    have hpow12 : (thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2) ^ 12 <
        (thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2) ^ 12 := by
      have hlhs : (thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2) ^ 12 = ε ^ 3 / (64 * ord.r₀ ^ 9) := by
        rw [htheta4 hε, mul_pow]
        simp only [hrp]
        have h1 : ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) ^ (12 : ℕ) = (64 * ord.r₀ ^ 9)⁻¹ := by
          rw [← Real.rpow_natCast ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) 12,
            ← Real.rpow_mul ha_pos.le]
          norm_num; ring
        have h2 : (ε ^ (1 / 4 : ℝ)) ^ (12 : ℕ) = ε ^ 3 := by
          rw [← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) 12, ← Real.rpow_mul hε.le]
          norm_num
        rw [h1, h2, div_eq_inv_mul]
      have hrhs : (thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2) ^ 12 = ε ^ 2 / (1296 * ord.r₀ ^ 10) := by
        rw [htheta6 hε, mul_pow]
        simp only [hrp]
        have h1 : ((36 * ord.r₀ ^ 5) ^ (-(1 / 6 : ℝ))) ^ (12 : ℕ) = (1296 * ord.r₀ ^ 10)⁻¹ := by
          rw [← Real.rpow_natCast ((36 * ord.r₀ ^ 5) ^ (-(1 / 6 : ℝ))) 12,
            ← Real.rpow_mul hb_pos.le]
          norm_num; ring
        have h2 : (ε ^ (1 / 6 : ℝ)) ^ (12 : ℕ) = ε ^ 2 := by
          rw [← Real.rpow_natCast (ε ^ (1 / 6 : ℝ)) 12, ← Real.rpow_mul hε.le]
          norm_num
        rw [h1, h2, div_eq_inv_mul]
      rw [hlhs, hrhs, div_lt_div_iff₀ (mul_pos (by norm_num) (pow_pos hr₀_pos 9))
        (mul_pos (by norm_num) (pow_pos hr₀_pos 10))]
      have hcore : 1296 * ord.r₀ * ε < 64 := by
        calc 1296 * ord.r₀ * ε ≤ 1296 * 1 * δ₀ := by nlinarith
          _ < 1296 * 1 * (4 / 81) := by linarith
          _ = 64 := by norm_num
      have he2_pos : 0 < ε ^ 2 * ord.r₀ ^ 9 := mul_pos (pow_pos hε 2) (pow_pos hr₀_pos 9)
      calc ε ^ 3 * (1296 * ord.r₀ ^ 10)
          = (1296 * ord.r₀ * ε) * (ε ^ 2 * ord.r₀ ^ 9) := by ring
        _ < 64 * (ε ^ 2 * ord.r₀ ^ 9) := mul_lt_mul_of_pos_right hcore he2_pos
        _ = ε ^ 2 * (64 * ord.r₀ ^ 9) := by ring
    have hlt_th : thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2 < thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2 :=
      (pow_lt_pow_iff_left₀ hth4_pos.le hth6_pos.le (by norm_num : 12 ≠ 0)).mp hpow12
    have hF4 : FsetT 3 S.T H₁.Λ H₁.r1 4 = {p₄} := by
      ext p; rw [mem_FsetT_iff, step2.1]
      exact ⟨fun ⟨hp, hpw⟩ => hp.elim id fun h => by subst h; rw [hΛ1_eq, hp6_pw] at hpw; norm_num at hpw,
        fun h => by subst h; exact ⟨Or.inl rfl, by rw [hΛ1_eq, hp4_pw]⟩⟩
    have hF6 : FsetT 3 S.T H₁.Λ H₁.r1 6 = {p₆} := by
      ext p; rw [mem_FsetT_iff, step2.1]
      exact ⟨fun ⟨hp, hpw⟩ => hp.elim (fun h => by subst h; rw [hΛ1_eq, hp4_pw] at hpw; norm_num at hpw) id,
        fun h => by subst h; exact ⟨Or.inr rfl, by rw [hΛ1_eq, hp6_pw]⟩⟩
    have htau4 : tauT S.T H₁.Λ H₁.r1 4 ε = ENNReal.ofReal (thetaPair H₁.Λ H₁.r1 ε p₄.1 p₄.2) := by
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hε, hF4]; simp
    have htau6 : tauT S.T H₁.Λ H₁.r1 6 ε = ENNReal.ofReal (thetaPair H₁.Λ H₁.r1 ε p₆.1 p₆.2) := by
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hε, hF6]; simp
    have hlt_tau : tauT S.T H₁.Λ H₁.r1 4 ε < tauT S.T H₁.Λ H₁.r1 6 ε := by
      rw [htau4, htau6]
      exact (ENNReal.ofReal_lt_ofReal_iff hth6_pos).mpr hlt_th
    refine ⟨hlt_tau, fun lam hlam4 => ?_⟩
    rw [step2.2 ε hε, min_eq_left hlt_tau.le]
    by_cases hlam6 : lam = 6
    · simpa [hlam6] using hlt_tau
    · have hF_empty : FsetT 3 S.T H₁.Λ H₁.r1 lam = ∅ := by
        ext p; simp only [mem_FsetT_iff, step2.1, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, hpw⟩
        · rw [hΛ1_eq, hp4_pw] at hpw; exact hlam4 hpw.symm
        · rw [hΛ1_eq, hp6_pw] at hpw; exact hlam6 hpw.symm
      have hamp_top : ampT S.T H₁.Λ H₁.r1 lam = ⊤ :=
        (ampT_eq_top_iff S.T H₁.Λ H₁.r1 lam).mpr hF_empty
      have hrpow_ne : ENNReal.ofReal (Real.rpow ε (1 / lam)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'
      have htau_top : tauT S.T H₁.Λ H₁.r1 lam ε = ⊤ := by
        unfold tauT; rw [hamp_top, ENNReal.top_mul hrpow_ne]
      rw [htau_top, htau4]
      exact ENNReal.ofReal_lt_top
  -- Step 4: Selection of λ₂ = 4
  have step4 :
      ∃ (i₀ : Fin H₁.candCount) (hi_succ : i₀.val + 1 < H₁.candCount),
        IsProp53Crossing H₁ i₀ hi_succ ∧
        H₁.candLam i₀ = 4 ∧
        let lam_succ := H₁.candLam ⟨i₀.val + 1, hi_succ⟩
        let γ₁ := (S_pt.delta (H₁.Λ ++ [lam_succ])) ^ (S_pt.T ^ (3 - 1))
        H₁.DReal γ₁ = Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4) := by
    have hK0_mem : ord.ops.K_mu 0 ∈ ord.toConstantOrderUpToStage6.frakK :=
      ord.ops.K_mu_mem_frakK S (by rw [hS_q_eq]; omega)
    have hδ₆ : S_pt.δ₀ ≤ H₁.deltaSix :=
      hδ₀.2.trans (ord.hδ₀_le_deltaSix_frakK (ord.ops.K_mu 0) hK0_mem)
    have hin := (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.2 rfl sys₁
      (by change (1 : ℕ) ≤ 3 - S.q; rw [hS_q_eq]; omega) hδ₆
    obtain ⟨i₀, hi_succ, hcross⟩ := hin.1
    have hmem_4 : (4 : ℝ) ∈ candidates S.T H₁.Λ := by
      refine (mem_candidates_iff_of_mem_GammaPrime H₁.cl_i_mem).mpr ⟨?_, ?_, ?_⟩
      · simpa using natCast_mem_Eset H₁.Λ (by norm_num : 1 ≤ 4)
      · rw [hΛ1_eq]; simp [tildeLam]; norm_num
      · rw [hST]; norm_num
    obtain ⟨k4, hk4_lt, hk4_eq⟩ := _root_.List.mem_iff_getElem.mp hmem_4
    let j4 : Fin H₁.candCount := ⟨k4, hk4_lt⟩
    have hj4_lam : H₁.candLam j4 = 4 := hk4_eq
    have hT2 : 2 ≤ S.T := by rw [hST]; norm_num
    have h1_cnt : 1 ≤ H₁.candCount := one_le_candidateCount hT2 H₁.cl_i_mem
    have hlast_T : H₁.candLam ⟨H₁.candCount - 1, Nat.sub_lt h1_cnt Nat.one_pos⟩ = (S.T : ℝ) :=
      candidateLam_last_eq_T hT2 H₁.cl_i_mem
    have hj4_ne_last : j4.val ≠ H₁.candCount - 1 := fun h => by
      have hidx : j4 = ⟨H₁.candCount - 1, Nat.sub_lt h1_cnt Nat.one_pos⟩ := Fin.ext h
      have h4T : (4 : ℝ) = (S.T : ℝ) := by rw [← hj4_lam, hidx, hlast_T]
      rw [hST] at h4T
      norm_num at h4T
    have hj4_succ : j4.val + 1 < H₁.candCount := by omega
    have hmin_is_j4 : ∀ (k : Fin H₁.candCount) (j : Fin H₁.candCount),
        j ∈ H₁.candMinSet k → j = j4 := by
      intro k j hj
      have hk_pos : 0 < H₁.candScale k := candidateScale_pos S_pt.δ₀_pos H₁.Λ k
      have hk_bd : H₁.candScale k ≤ S_pt.delta (seqPlus S.T H₁.Λ) :=
        (candidateScale_bounds (by omega) hT2 S_pt.δ₀_pos S_pt.δ₀_lt_one H₁.cl_i_mem
          (by rw [H₁.cl_i_len]; exact H₁.v_le_n_sub_q) k).2
      have hk_le : H₁.candScale k ≤ δ₀ :=
        hk_bd.trans (deltaScale_le_self S_pt.one_le_T hδ₀.1.le hδ₀_lt1.le _)
      have hj_eq : envelopeT S.T H₁.Λ H₁.r1 (H₁.candScale k) =
          tauT S.T H₁.Λ H₁.r1 (H₁.candLam j) (H₁.candScale k) :=
        (mem_candidateMinSet_iff (n := 3) (q := S_pt.q) (T := S.T) (δ₀ := S_pt.δ₀)
          (Λ := H₁.Λ) (r₁ := H₁.r1) (i := k) (j := j)).mp hj
      have hlam_eq : H₁.candLam j = 4 := by
        by_contra hne
        exact ((step3 hk_pos hk_le).2 (H₁.candLam j) hne).ne hj_eq
      exact candidateLam_injective S.T H₁.Λ (by change H₁.candLam j = H₁.candLam j4; rw [hlam_eq, hj4_lam])
    have hi0_le_j4 : i₀ ≤ j4 := hcross.2.1 j4 hj4_succ fun j hj => by
      rw [hmin_is_j4 _ j hj]
      exact Nat.lt_succ_self _
    have hδ₅₁ : S_pt.δ₀ ≤ H₁.deltaFiveOne := hδ₆.trans (deltaSix_le_deltaFiveOne 3 S.q S.T _)
    obtain ⟨j_wit, hj_wit⟩ := ((candidatesFacts H₁ hδ₅₁).2.2.1 ⟨i₀.val + 1, hi_succ⟩).1
    have hj_wit_lt := hcross.1 j_wit hj_wit
    rw [hmin_is_j4 _ j_wit hj_wit] at hj_wit_lt
    have hi0_eq_j4 : i₀ = j4 := le_antisymm hi0_le_j4 (Fin.le_def.mpr (by omega))
    have hlam_i0 : H₁.candLam i₀ = 4 := by rw [hi0_eq_j4, hj4_lam]
    refine ⟨i₀, hi_succ, hcross, hlam_i0, ?_⟩
    let lam_succ := H₁.candLam ⟨i₀.val + 1, hi_succ⟩
    let γ₁ := (S_pt.delta (H₁.Λ ++ [lam_succ])) ^ (S_pt.T ^ (3 - 1))
    have hδ'_pos : 0 < S_pt.delta (H₁.Λ ++ [lam_succ]) := S_pt.delta_pos _
    have hδ'_le : S_pt.delta (H₁.Λ ++ [lam_succ]) ≤ δ₀ :=
      deltaScale_le_self S_pt.one_le_T hδ₀.1.le hδ₀_lt1.le _
    have hγ₁_pos : 0 < γ₁ := pow_pos hδ'_pos _
    have hγ₁_le : γ₁ ≤ δ₀ := by
      have hpow_le : γ₁ ≤ S_pt.delta (H₁.Λ ++ [lam_succ]) := by
        dsimp only [γ₁]
        exact pow_le_of_le_one hδ'_pos.le (hδ'_le.trans hδ₀_lt1.le)
          (pow_ne_zero _ (Nat.ne_of_gt S_pt.one_le_T))
      exact hpow_le.trans hδ'_le
    have hD_eq : H₁.D γ₁ =
        ENNReal.ofReal (Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)) := by
      change envelopeT S.T H₁.Λ H₁.r1 γ₁ = _
      rw [step2.2 γ₁ hγ₁_pos, min_eq_left ((step3 hγ₁_pos hγ₁_le).1.le)]
      have hF4 : FsetT 3 S.T H₁.Λ H₁.r1 4 = {p₄} := by
        ext p; rw [mem_FsetT_iff, step2.1]
        exact ⟨fun ⟨hp, hpw⟩ => hp.elim id fun h => by subst h; rw [hΛ1_eq, hp6_pw] at hpw; norm_num at hpw,
          fun h => by subst h; exact ⟨Or.inl rfl, by rw [hΛ1_eq, hp4_pw]⟩⟩
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hγ₁_pos, hF4]
      simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
      rw [htheta4 hγ₁_pos]
    have hnn : 0 ≤ Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr₀_pos.le 3)) _)
        (Real.rpow_nonneg hγ₁_pos.le _)
    change (H₁.D γ₁).toReal = _
    rw [hD_eq, ENNReal.toReal_ofReal hnn]
  rcases step4 with ⟨i₀₁, hi_succ₁, hcross₁, hlam1_eq, hD1_eq⟩
  exact ⟨sys₁, hsys1_Λ, hsys1_ψ, hsys1_Pi, hsys1_r1, i₀₁, hi_succ₁, hcross₁, hlam1_eq, hD1_eq⟩

private theorem sepRun_step5_8
    (S : standing 3)
    (hS_q_eq : S.q = 1)
    (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₁ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0) 0 1)
    (hsys1_Λ : sys₁.Λ = [1])
    (hsys1_r1 : ∀ z ∈ polydiscR 3 2,
      sys₁.rSys 0 z = 2 * (z 0).re + ord.r₀ ^ 3 * ‖z 1‖ ^ 4 + ord.r₀ ^ 5 * ‖z 2‖ ^ 6)
    (i₀₁ : Fin (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candCount)
    (hi_succ₁ : i₀₁.val + 1 < (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candCount)
    (hcross₁ : IsProp53Crossing (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)) i₀₁ hi_succ₁)
    (hlam1_eq : (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam i₀₁ = 4)
    (hD1_eq :
      (sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).DReal
        (((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).delta
          ((sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).Λ ++
            [(sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam ⟨i₀₁.val + 1, hi_succ₁⟩])) ^
          ((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).T ^ (3 - 1))) =
        Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) *
          Real.rpow (((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).delta
            ((sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).Λ ++
              [(sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)).candLam ⟨i₀₁.val + 1, hi_succ₁⟩])) ^
            ((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).T ^ (3 - 1))) (1 / 4)) :
    let S_pt : StandingData 3 := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    let H₁ := sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)
    let lam_succ₁ := H₁.candLam ⟨i₀₁.val + 1, hi_succ₁⟩
    let γ₁ : ℝ := (S_pt.delta (sys₁.Λ ++ [lam_succ₁])) ^ (S_pt.T ^ (3 - 1))
    let D₁ : ℝ := Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
    ∃ st₁ : thm73Setting S_pt (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR,
      st₁.c72 ≤ 1 ∧
      st₁.θ = Cn.mk ![0, 1, 0] ∧
      st₁.w_θ = [(1, false), (1, true), (1, false), (1, true)] ∧
      st₁.useIm_θ = false ∧
      st₁.lam_next = 4 ∧
      st₁.γ = γ₁ ∧
      st₁.Dγ = D₁ ∧
      st₁.ell = 4 ∧
      st₁.pPlus = 0 ∧
      st₁.κ = ((1 / 48 : ℝ) / 2) ^ S.T ∧
      (∀ m, st₁.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose m) ∧
      (∀ m, st₁.K'' m ≤ 2) ∧
      1 ≤ st₁.c72 ∧ 1 ≤ st₁.c_l2 ∧ st₁.C_Gchi ≤ 12 ∧ st₁.C_GInv ≤ 2 ∧
      (1 / 48 : ℝ) ≤ st₁.ρ₃ ∧ 2 ≤ st₁.c_chi ∧
      (∀ w ∈ polydiscR 3 (1 / 2), st₁.sNext w = (w 1).re) ∧
      (∀ z : Cn 3, st₁.G z = Cn.mk ![z 0, 2 * z 1, z 2]) ∧
      (∀ w ∈ polydiscR 3 2,
        rescaledFnOf sys₁.Λ 4 st₁.γ st₁.Dγ sys₁.rSys 0 w =
          2 * (w 0).re + (1 / 4 : ℝ) * ‖w 1‖ ^ 4 +
            ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ) (1 / 2)) * ‖w 2‖ ^ 6) := by
  intro S_pt H₁
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hr₀_le_one : ord.r₀ ≤ 1 := ord.toConstantOrderUpToStage6.toStage3Data.r₀_le_one
  have hδ₀_lt1 : δ₀ < 1 := ord.lt_one_of_mem hδ₀
  let lam_succ₁ := H₁.candLam ⟨i₀₁.val + 1, hi_succ₁⟩
  let γ₁ : ℝ := (S_pt.delta (sys₁.Λ ++ [lam_succ₁])) ^ (S_pt.T ^ (3 - 1))
  let D₁ : ℝ := Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
  have hK0_mem : ord.ops.K_mu 0 ∈ ord.toConstantOrderUpToStage6.frakK :=
    ord.ops.K_mu_mem_frakK S (by rw [hS_q_eq]; omega)
  have hδ₆₁ : S_pt.δ₀ ≤ H₁.deltaSix :=
    hδ₀.2.trans (ord.hδ₀_le_deltaSix_frakK (ord.ops.K_mu 0) hK0_mem)
  have hin₁ := (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.2 rfl sys₁
    (by change (1 : ℕ) ≤ 3 - S.q; rw [hS_q_eq]; omega) hδ₆₁
  obtain ⟨hP65₁, _, _, res₁, hres1_r, _, _, _⟩ := hin₁.2 i₀₁ hi_succ₁ hcross₁
  have hδ'_pos₁ : 0 < S_pt.delta (sys₁.Λ ++ [lam_succ₁]) := S_pt.delta_pos _
  have hδ'_le₁ : S_pt.delta (sys₁.Λ ++ [lam_succ₁]) ≤ δ₀ :=
    deltaScale_le_self S_pt.one_le_T hδ₀.1.le hδ₀_lt1.le _
  have hγ₁_pos : 0 < γ₁ := pow_pos hδ'_pos₁ _
  have hγ₁_lt1 : γ₁ < 1 :=
    ((pow_le_of_le_one hδ'_pos₁.le (hδ'_le₁.trans hδ₀_lt1.le)
      (pow_ne_zero _ (Nat.ne_of_gt S_pt.one_le_T))).trans hδ'_le₁).trans_lt hδ₀_lt1
  have hD₁_pos : 0 < D₁ := mul_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (pow_pos hr₀_pos 3)) _)
    (Real.rpow_pos_of_pos hγ₁_pos _)
  have hD₁_le1 : D₁ ≤ 1 := by
    have h := hP65₁.Dγ_bounds
    dsimp only at h
    rw [hD1_eq] at h
    exact h.2.1.trans h.2.2
  -- Step 5: Dilation at level 1
  have step5 :
      let s₁ : Cn 3 → ℝ := rescaledFnOf sys₁.Λ 4 γ₁ D₁ sys₁.rSys 0
      let ε₁ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * γ₁) (1 / 2)
      ∀ w ∈ polydiscR 3 2,
        s₁ w = 2 * (w 0).re + (1 / 4 : ℝ) * ‖w 1‖ ^ 4 + ε₁ * ‖w 2‖ ^ 6 := by
    intro s₁ ε₁ w hw
    have hΦw : phiMapOf sys₁.Λ γ₁ D₁ w ∈ polydiscR 3 2 := by
      intro j
      fin_cases j
      · simp only [phiMapOf, Cn.mk_apply, phiScaleOf, hsys1_Λ,
          _root_.List.length_cons, _root_.List.length_nil, zero_add, Nat.lt_one_iff, ↓reduceDIte,
          _root_.List.getElem_cons_zero, div_one, norm_mul, Complex.norm_real]
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        rw [hrp, Real.rpow_one, Real.norm_of_nonneg hγ₁_pos.le]
        calc γ₁ * ‖w 0‖ ≤ 1 * ‖w 0‖ := mul_le_mul_of_nonneg_right hγ₁_lt1.le (norm_nonneg _)
          _ = ‖w 0‖ := one_mul _
          _ < 2 := hw 0
      · simp only [phiMapOf, Cn.mk_apply, phiScaleOf, hsys1_Λ,
          _root_.List.length_cons, _root_.List.length_nil, zero_add, Nat.not_lt.mpr le_rfl,
          ↓reduceDIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD₁_pos.le]
        calc D₁ * ‖w 1‖ ≤ 1 * ‖w 1‖ := mul_le_mul_of_nonneg_right hD₁_le1 (norm_nonneg _)
          _ = ‖w 1‖ := one_mul _
          _ < 2 := hw 1
      · simp only [phiMapOf, Cn.mk_apply, phiScaleOf, hsys1_Λ,
          _root_.List.length_cons, _root_.List.length_nil, zero_add,
          Nat.not_lt.mpr (by omega : 1 ≤ 2), ↓reduceDIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hD₁_pos.le]
        calc D₁ * ‖w 2‖ ≤ 1 * ‖w 2‖ := mul_le_mul_of_nonneg_right hD₁_le1 (norm_nonneg _)
          _ = ‖w 2‖ := one_mul _
          _ < 2 := hw 2
    have hr_Φ := hsys1_r1 (phiMapOf sys₁.Λ γ₁ D₁ w) hΦw
    have htw0 : tildeWeightOf sys₁.Λ 4 (0 : Fin 3) = 1 := by simp [tildeWeightOf, hsys1_Λ]
    have hsc0 : phiMapOf sys₁.Λ γ₁ D₁ w 0 = (γ₁ : ℂ) * w 0 := by
      simp [phiMapOf, phiScaleOf, hsys1_Λ]
    have hsc1 : phiMapOf sys₁.Λ γ₁ D₁ w 1 = (D₁ : ℂ) * w 1 := by
      simp [phiMapOf, phiScaleOf, hsys1_Λ]
    have hsc2 : phiMapOf sys₁.Λ γ₁ D₁ w 2 = (D₁ : ℂ) * w 2 := by
      simp [phiMapOf, phiScaleOf, hsys1_Λ]
    have hD1_4 : D₁ ^ 4 = (4 * ord.r₀ ^ 3)⁻¹ * γ₁ := by
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      have ha_pos : 0 < 4 * ord.r₀ ^ 3 := mul_pos (by norm_num) (pow_pos hr₀_pos 3)
      dsimp only [D₁]
      rw [mul_pow]
      simp only [hrp]
      have h1 : ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (4 * ord.r₀ ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul ha_pos.le]
        norm_num
        rw [Real.rpow_neg_one]; ring
      have h2 : (γ₁ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = γ₁ := by
        rw [← Real.rpow_natCast (γ₁ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hγ₁_pos.le]
        norm_num
      rw [h1, h2]
    have hD1_6 : D₁ ^ 6 = (1 / 8 : ℝ) * Real.rpow ord.r₀ (-(9 / 2 : ℝ)) * (γ₁ * Real.rpow γ₁ (1 / 2)) := by
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      have ha_pos : 0 < 4 * ord.r₀ ^ 3 := mul_pos (by norm_num) (pow_pos hr₀_pos 3)
      dsimp only [D₁]
      rw [mul_pow]
      simp only [hrp]
      have h1 : ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) ^ (6 : ℕ) =
          (1 / 8 : ℝ) * (ord.r₀ ^ (-(9 / 2 : ℝ))) := by
        rw [← Real.rpow_natCast ((4 * ord.r₀ ^ 3) ^ (-(1 / 4 : ℝ))) 6, ← Real.rpow_mul ha_pos.le]
        have hexp : -(1 / 4 : ℝ) * (6 : ℕ) = -(3 / 2 : ℝ) := by norm_num
        rw [hexp, Real.mul_rpow (by norm_num) (pow_pos hr₀_pos 3).le]
        have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hr : (ord.r₀ ^ (3 : ℕ)) ^ (-(3 / 2 : ℝ)) = ord.r₀ ^ (-(9 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ord.r₀ 3, ← Real.rpow_mul hr₀_pos.le]
          ring_nf
        rw [h4, hr]
      have h2 : (γ₁ ^ (1 / 4 : ℝ)) ^ (6 : ℕ) = γ₁ * (γ₁ ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (γ₁ ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hγ₁_pos.le]
        have hexp : (1 / 4 : ℝ) * (6 : ℕ) = 1 + 1 / 2 := by norm_num
        rw [hexp, Real.rpow_add hγ₁_pos, Real.rpow_one]
      rw [h1, h2]
    have hcoeff1 : γ₁⁻¹ * ord.r₀ ^ 3 * D₁ ^ 4 = 1 / 4 := by
      rw [hD1_4]
      field_simp [hγ₁_pos.ne', hr₀_pos.ne']
    have hcoeff2 : γ₁⁻¹ * ord.r₀ ^ 5 * D₁ ^ 6 = ε₁ := by
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      rw [hD1_6]
      dsimp only [ε₁]
      simp only [hrp]
      have hrpow_r0 : ord.r₀ ^ (5 : ℕ) * ord.r₀ ^ (-(9 / 2 : ℝ)) = ord.r₀ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ord.r₀ 5, ← Real.rpow_add hr₀_pos]
        norm_num
      calc γ₁⁻¹ * ord.r₀ ^ 5 * (1 / 8 * ord.r₀ ^ (-(9 / 2 : ℝ)) * (γ₁ * γ₁ ^ (1 / 2 : ℝ)))
          = 1 / 8 * (γ₁⁻¹ * γ₁) * (ord.r₀ ^ 5 * ord.r₀ ^ (-(9 / 2 : ℝ))) * γ₁ ^ (1 / 2 : ℝ) := by ring
        _ = 1 / 8 * 1 * (ord.r₀ ^ (1 / 2 : ℝ)) * γ₁ ^ (1 / 2 : ℝ) := by
            rw [inv_mul_cancel₀ hγ₁_pos.ne', hrpow_r0]
        _ = 1 / 8 * (ord.r₀ * γ₁) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow hr₀_pos.le hγ₁_pos.le]; ring
    dsimp only [s₁, rescaledFnOf]
    have hrp0 : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
    rw [htw0, div_one, hrp0, Real.rpow_neg_one, hr_Φ, hsc0, hsc1, hsc2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hD₁_pos.le, mul_pow]
    have h_re0 : γ₁⁻¹ * (2 * (γ₁ * (w 0).re)) = 2 * (w 0).re := by
      field_simp [hγ₁_pos.ne']
    have h_w1 : γ₁⁻¹ * (ord.r₀ ^ 3 * (D₁ ^ 4 * ‖w 1‖ ^ 4)) = (1 / 4 : ℝ) * ‖w 1‖ ^ 4 := by
      calc γ₁⁻¹ * (ord.r₀ ^ 3 * (D₁ ^ 4 * ‖w 1‖ ^ 4))
          = (γ₁⁻¹ * ord.r₀ ^ 3 * D₁ ^ 4) * ‖w 1‖ ^ 4 := by ring
        _ = (1 / 4 : ℝ) * ‖w 1‖ ^ 4 := by rw [hcoeff1]
    have h_w2 : γ₁⁻¹ * (ord.r₀ ^ 5 * (D₁ ^ 6 * ‖w 2‖ ^ 6)) = ε₁ * ‖w 2‖ ^ 6 := by
      calc γ₁⁻¹ * (ord.r₀ ^ 5 * (D₁ ^ 6 * ‖w 2‖ ^ 6))
          = (γ₁⁻¹ * ord.r₀ ^ 5 * D₁ ^ 6) * ‖w 2‖ ^ 6 := by ring
        _ = ε₁ * ‖w 2‖ ^ 6 := by rw [hcoeff2]
    rw [mul_add, mul_add, h_re0, h_w1, h_w2]
  -- Step 6: The field Lθ₁ for θ = ![0, 1, 0]
  let ε₁ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * γ₁) (1 / 2)
  let θ₁ : Cn 3 := Cn.mk ![0, 1, 0]
  let Lθ₁ : VField 3 := VField.ofCoeff fun k w =>
    if k = 0 then -(1 / 2 : ℂ) * w 1 * (conj (w 1)) ^ 2
    else if k = 1 then 1 else 0
  let s₁ : Cn 3 → ℝ := rescaledFnOf sys₁.Λ 4 γ₁ D₁ sys₁.rSys 0
  have hev_s1 : ∀ w ∈ polydiscR 3 2,
      s₁ w = 2 * (w 0).re + (1 / 4 : ℝ) * ‖w 1‖ ^ 4 + ε₁ * ‖w 2‖ ^ 6 :=
    fun w hw => step5 w hw
  have hLθ1_smooth : ContDiffOn ℝ ∞ Lθ₁ (polydiscR 3 (1 / 2)) := by
    rw [contDiffOn_piLp (𝕜 := ℝ) 2]
    intro k
    have hproj1 : ContDiffOn ℝ ∞ (fun w : Cn 3 => w 1) (polydiscR 3 (1 / 2)) :=
      ((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    have hconj1 : ContDiffOn ℝ ∞ (fun w : Cn 3 => conj (w 1)) (polydiscR 3 (1 / 2)) :=
      Complex.conjCLE.contDiff.contDiffOn.comp hproj1 (Set.mapsTo_univ _ _)
    fin_cases k
    · exact ((contDiffOn_const.mul hproj1).mul (hconj1.pow 2))
    · exact contDiffOn_const
    · exact contDiffOn_const
  have step6 :
      ContDiffOn ℝ ∞ Lθ₁ (polydiscR 3 (1 / 2)) ∧
      (∀ s : Fin 3, 1 ≤ s.val → ∀ w ∈ polydiscR 3 (1 / 2), Lθ₁.coeff s w = θ₁ s) ∧
      (∀ w ∈ polydiscR 3 (1 / 2), Lθ₁.apply (cplx s₁) w = 0) ∧
      (∀ (k : Fin 3) (α β : Fin 3 → ℕ), ∀ w ∈ polydiscR 3 (1 / 2),
        ‖wirt α β (Lθ₁.coeff k) w‖ ≤ 2) ∧
      Lθ₁.coeff 0 0 = 0 := by
    refine ⟨hLθ1_smooth, ?_, ?_, ?_, ?_⟩
    · intro s hs w _
      fin_cases s
      · simp at hs
      · rfl
      · rfl
    · intro w hw
      have hw2 : w ∈ polydiscR 3 2 := polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hw
      have hev : cplx s₁ =ᶠ[𝓝 w] cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + (1 / 4 : ℝ) * ‖ζ 1‖ ^ 4 + ε₁ * ‖ζ 2‖ ^ 6) := by
        filter_upwards [(isOpen_polydiscR 2).mem_nhds hw2] with ζ hζ
        simp only [cplx, hev_s1 ζ hζ]
      rw [vfield_apply_congr Lθ₁ hev, VField.apply_def, Fin.sum_univ_three]
      rw [dz_modelR (1 / 4) ε₁ 0 w, dz_modelR (1 / 4) ε₁ 1 w, dz_modelR (1 / 4) ε₁ 2 w]
      simp [Lθ₁]
      ring
    · intro k α β w hw
      exact norm_wirt_Ltheta1_coeff_le k α β hw
    · simp [Lθ₁]
  -- Step 7: The list w_θ₁
  let L'₁ : Fin 3 → VField 3 := rescaledFieldOf sys₁.Λ 4 γ₁ D₁ sys₁.L
  let w_θ₁ : C84.Word 3 := [(1, false), (1, true), (1, false), (1, true)]
  have hddbar_s1 : ∀ w ∈ polydiscR 3 2,
      CVField.ddbar (cplx s₁) (CVField.ofHol Lθ₁) (CVField.ofBar Lθ₁) w = w 1 * conj (w 1) := by
    intro w hw
    have hcongr : ∀ ζ ∈ polydiscR 3 2,
        cplx s₁ ζ = cplx (fun z : Cn 3 => 2 * (z 0).re + (1 / 4 : ℝ) * ‖z 1‖ ^ 4 + ε₁ * ‖z 2‖ ^ 6) ζ :=
      fun ζ hζ => by simp only [cplx, hev_s1 ζ hζ]
    rw [ddbar_ofHol_ofBar_congr (isOpen_polydiscR 2) hcongr Lθ₁ Lθ₁ hw,
      CVField.ddbar_ofHol_ofBar, leviAt_modelR (1 / 4) ε₁ w (Lθ₁ w) (Lθ₁ w)]
    have hL1 : Lθ₁ w 1 = 1 := rfl
    have hL2 : Lθ₁ w 2 = 0 := rfl
    rw [hL1, hL2]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one,
      map_one, mul_zero, map_zero, add_zero]
    ring
  have happlyBar_s1 : ∀ w ∈ polydiscR 3 2,
      Lθ₁.applyBar (fun y => CVField.ddbar (cplx s₁) (CVField.ofHol Lθ₁) (CVField.ofBar Lθ₁) y) w = w 1 := by
    intro w hw
    have hev : (fun y => CVField.ddbar (cplx s₁) (CVField.ofHol Lθ₁) (CVField.ofBar Lθ₁) y) =ᶠ[𝓝 w]
        fun y : Cn 3 => y 1 * conj (y 1) := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds hw] with y hy
      exact hddbar_s1 y hy
    rw [vfield_applyBar_congr Lθ₁ hev, VField.applyBar_def, Fin.sum_univ_three]
    have hproj1 : DifferentiableAt ℝ (fun y : Cn 3 => y 1) w :=
      ((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    have hconj1 : DifferentiableAt ℝ (fun y : Cn 3 => conj (y 1)) w :=
      Complex.conjCLE.differentiableAt.comp w hproj1
    have h0 : dzbar 0 (fun y : Cn 3 => y 1 * conj (y 1)) w = 0 := by
      rw [dzbar_mul hproj1 hconj1 0, dzbar_coord, dzbar_conj_coord]; simp
    have h1 : dzbar 1 (fun y : Cn 3 => y 1 * conj (y 1)) w = w 1 := by
      rw [dzbar_mul hproj1 hconj1 1, dzbar_coord, dzbar_conj_coord]; simp
    have h2 : dzbar 2 (fun y : Cn 3 => y 1 * conj (y 1)) w = 0 := by
      rw [dzbar_mul hproj1 hconj1 2, dzbar_coord, dzbar_conj_coord]; simp
    rw [h0, h1, h2]
    have hL1 : Lθ₁ w 1 = 1 := rfl
    have hL2 : Lθ₁ w 2 = 0 := rfl
    rw [hL1, hL2]
    simp
  have heval_w1_zero : C84.evalListDdbar (cplx s₁) (C84.Word.realize (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁) 0 = 1 := by
    have hreal : C84.Word.realize (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ =
        [CVField.ofHol Lθ₁, CVField.ofBar Lθ₁, CVField.ofHol Lθ₁, CVField.ofBar Lθ₁] := by
      simp [w_θ₁, sharpFieldOf]
    rw [hreal, C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp), C84.evalListDdbar_pair,
      CVField.apply_ofHol, CVField.apply_ofBar]
    have hev : Lθ₁.applyBar (fun y => CVField.ddbar (cplx s₁) (CVField.ofHol Lθ₁) (CVField.ofBar Lθ₁) y) =ᶠ[𝓝 (0 : Cn 3)]
        fun y : Cn 3 => y 1 := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with y hy
      exact happlyBar_s1 y hy
    rw [vfield_apply_congr Lθ₁ hev, VField.apply_def, Fin.sum_univ_three]
    rw [dz_coord, dz_coord, dz_coord]
    have hL1 : Lθ₁ 0 1 = 1 := rfl
    have hL2 : Lθ₁ 0 2 = 0 := rfl
    rw [hL1, hL2]
    simp
  have step7 :
      2 ≤ w_θ₁.length ∧
      w_θ₁.IsRangeWord (0 + 1) 1 ∧
      w_θ₁.IsOrdered ∧
      (1 ≤ w_θ₁.countIdx ⟨1, by omega⟩ ∧
        (∑ μ : Fin 3, if 0 + 1 ≤ μ.val ∧ μ.val ≤ 1 then
          (w_θ₁.countIdx μ : ℝ) / (sys₁.Λ ++ [4]).getD μ.val 0 else 0) = 1) ∧
      (1 : ℝ) ≤ ‖C84.evalListDdbar (cplx s₁) (C84.Word.realize (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁) 0‖ := by
    refine ⟨by simp [w_θ₁], ⟨by simp [w_θ₁], fun x hx => ?_⟩, ?_, ⟨by simp [w_θ₁, C84.Word.countIdx], ?_⟩, ?_⟩
    · simp only [w_θ₁, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    · simp [w_θ₁, C84.Word.IsOrdered]
    · rw [Fin.sum_univ_three]
      simp [w_θ₁, C84.Word.countIdx, hsys1_Λ]
    · rw [heval_w1_zero, norm_one]
  -- Step 8: Coordinates and st₁ at level 1
  let vIdx1 : Fin 3 := ⟨1, by omega⟩
  have hG1_eq : ∀ A : Matrix {i : Fin 3 // vIdx1 ≤ i} {i : Fin 3 // vIdx1 ≤ i} ℂ,
      A = 1 → tailLinear vIdx1 A ∘ coordShear vIdx1 (2 : ℂ) (0 : Cn 3 → ℂ) = diagLinear ![1, 2, 1] := by
    intro A hA
    subst hA
    funext z
    ext j
    fin_cases j <;> simp [coordShear, diagLinear, vIdx1]
  have hGInv1_eq : coordShearInv vIdx1 (2 : ℂ) (0 : Cn 3 → ℂ) ∘ tailLinear vIdx1 (1 : Matrix _ _ ℂ) =
      diagLinear ![1, (2 : ℂ)⁻¹, 1] := by
    funext z
    ext j
    fin_cases j <;> simp [coordShearInv, diagLinear, vIdx1]
  have hsNext_eq1 : ∀ w ∈ polydiscR 3 2,
      auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false w = (w 1).re := by
    intro w hw
    have hreal : C84.Word.realize (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁.tail =
        [CVField.ofBar Lθ₁, CVField.ofHol Lθ₁, CVField.ofBar Lθ₁] := by
      simp [w_θ₁, sharpFieldOf]
    dsimp only [auxFnNextOf]
    rw [hreal, C84.evalListDdbar_cons_of_two_le _ _ (by simp), C84.evalListDdbar_pair,
      CVField.apply_ofBar, happlyBar_s1 w hw]
    rfl
  let γ₁_H : ℝ := (S_pt.delta (H₁.Λ ++ [H₁.candLam ⟨i₀₁.val + 1, hi_succ₁⟩])) ^ (S_pt.T ^ (3 - 1))
  have hD1_H : H₁.DReal γ₁_H = D₁ := hD1_eq
  have hs1_eq_H : rescaledFnOf H₁.Λ (H₁.candLam i₀₁) γ₁_H (H₁.DReal γ₁_H) H₁.rSys 0 = s₁ := by
    dsimp only [s₁]
    rw [hlam1_eq, hD1_H]
    rfl
  let st₁ : thm73Setting S_pt (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR :=
    { hR₀ := ⟨by norm_num, le_rfl⟩
      hR := ⟨by norm_num, le_rfl⟩
      hv_le := by change 1 ≤ 3 - S.q; rw [hS_q_eq]; omega
      hψ_closed := sys₁.mapsTo_closed
      c_Pi := (ord.ops.K_mu 0).c_Pi
      hc_Pi := ⟨(ord.ops.K_mu 0).c_Pi_pos, (ord.ops.K_mu 0).c_Pi_le_one⟩
      hPi_ge := sys₁.record_ge
      c_piv := (ord.ops.K_mu 0).c_piv
      hc_piv_pos := (ord.ops.K_mu 0).c_piv_pos
      hpiv := sys₁.pivots_ge
      lam_next := 4
      lam_succ := lam_succ₁
      hΛ_ext_mem := by rw [← hlam1_eq]; exact hcross₁.2.2.1
      hΛ_prime_mem := hcross₁.2.2.2.1
      hlam_ge_prev := by rw [← hlam1_eq]; exact hcross₁.2.2.2.2.1
      hlam_ge_two := by norm_num
      hlam_le_T0v := by rw [← hlam1_eq]; exact hcross₁.2.2.2.2.2.2.1
      hlam_lt_succ := by rw [← hlam1_eq]; exact hcross₁.2.2.2.2.2.2.2.1
      hlam_succ_le_T := hcross₁.2.2.2.2.2.2.2.2.1
      Dγ := D₁
      hDγ_lower := by
        have h := hP65₁.Dγ_bounds
        dsimp only at h
        rw [hD1_H, hlam1_eq] at h
        exact h.1
      hDγ_upper := by
        have h := hP65₁.Dγ_bounds
        dsimp only at h
        rw [hD1_H] at h
        exact h.2.1
      K' := (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose
      hK'_mono := (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.1.1
      hK'0 := (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.1.2
      hS1_s := fun i hi α β w hw => by
        have hb := hP65₁.bound_s i hi α β w hw
        dsimp only at hb
        rwa [hlam1_eq, hD1_H] at hb
      hS1_b := fun j k hj1 hjlt => by omega
      hS2_P1 := by
        refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
        · change s₁ 0 = 0
          have hz0 := hev_s1 0 (zero_mem_polydiscR (by norm_num))
          simpa using hz0
        · change dz 0 (cplx s₁) 0 = 1
          have hev : cplx s₁ =ᶠ[𝓝 (0 : Cn 3)]
              cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + (1 / 4 : ℝ) * ‖ζ 1‖ ^ 4 + ε₁ * ‖ζ 2‖ ^ 6) := by
            filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with ζ hζ
            simp only [cplx, hev_s1 ζ hζ]
          rw [dz_congr_of_eventuallyEq hev 0]
          simpa using dz_modelR (1 / 4) ε₁ 0 0
        · intro α hα1 _ hα0
          change wirt α 0 (cplx s₁) 0 = 0
          have hev : cplx s₁ =ᶠ[𝓝 (0 : Cn 3)]
              cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + (1 / 4 : ℝ) * ‖ζ 1‖ ^ 4 + ε₁ * ‖ζ 2‖ ^ 6) := by
            filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with ζ hζ
            simp only [cplx, hev_s1 ζ hζ]
          rw [wirt_congr_of_eventuallyEq α 0 hev, wirt_modelR_zero (1 / 4) ε₁ α 0]
          have ha0 : α 0 = 0 := hα0 0 le_rfl
          have hne1 : unitMidx (0 : Fin 3) ≠ α := fun h => by
            have := congrFun h 0; simp [unitMidx] at this; omega
          have hne2 : unitMidx (0 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 0; simp [unitMidx] at this
          have hne3 : 2 • unitMidx (1 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 1; simp [unitMidx] at this
          have hne4 : 3 • unitMidx (2 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 2; simp [unitMidx] at this
          simp only [hne1, hne2, hne3, hne4, false_and, and_false, ↓reduceIte, mul_zero, add_zero, zero_mul]
      hS2_P2 := fun j hj1 hj0 => by omega
      hS3 := fun i hi1 hilt => by omega
      hS4_levi := fun k hk1 hk0 => by omega
      hS4_det := by
        simp only [leviSubmatrix_det_zero, norm_one]
        exact inv_le_one_of_one_le₀ (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.1.2
      hS5_tang := fun i k hi1 hilt => by omega
      hS5_orth := fun i j hj1 hj0 => by omega
      hS6_amp := fun k hk1 hklt => by omega
      hS6_xii := fun k hk1 hklt => by omega
      hS8_s := fun i hi α β => by
        have hj := hP65₁.jet_6_28 i hi α β
        dsimp only at hj
        rwa [hlam1_eq, hD1_H] at hj
      hS8_b := fun j k hj1 hjlt => by omega
      hS10 := by
        have hpsc := res₁.s10_psc
        rw [hres1_r] at hpsc
        change LeviPscOn (rescaledFnOf H₁.Λ (H₁.candLam i₀₁) γ₁_H (H₁.DReal γ₁_H) H₁.rSys 0) (unitPolydisc 3) at hpsc
        rw [hs1_eq_H] at hpsc
        exact hpsc
      c72 := 1
      hc72_pos := zero_lt_one
      ρ₀ := 1 / 4
      hρ₀ := ⟨by norm_num, by norm_num⟩
      U_θ := polydiscR 3 (1 / 2)
      hU_θ_open := isOpen_polydiscR (1 / 2)
      hU_θ_sub := polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hρ₀_sub_U_θ := fun _ hz j => lt_of_le_of_lt (hz j) (by norm_num)
      K'' := fun _ => 2
      hK''_pos := fun _ => by norm_num
      θ := θ₁
      hθ_head := fun j hj => by
        obtain rfl : j = 0 := Fin.ext (by omega)
        rfl
      hθ_norm := by
        simp [θ₁, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      Lθ := Lθ₁
      hLθ_smooth := step6.1
      hLθ_tail := step6.2.1
      hLθ_tang := fun i hi w hw => by
        rcases hi with hi0 | ⟨hi1, hilt⟩
        · obtain rfl : i = 0 := Fin.ext hi0
          exact step6.2.2.1 w hw
        · omega
      hLθ_orth := fun j hj1 hj0 => by omega
      hLθ_bound := step6.2.2.2.1
      hLθ_a0 := step6.2.2.2.2
      hLθ_head_zero := fun _ k hk => by
        obtain rfl : k = 0 := Fin.ext (by omega)
        rw [step6.2.2.2.2, norm_zero]
        exact mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg (S_pt.delta_pos _).le (pow_nonneg (S_pt.delta_pos _).le _)) _)
      w_θ := w_θ₁
      hw_θ_len := step7.1
      hw_θ_range := step7.2.1
      hw_θ_ord := step7.2.2.1
      hw_θ_wt := step7.2.2.2.1
      hw_θ_amp := step7.2.2.2.2
      A := 1
      AInv := 1
      hA_mul_inv := by simp
      hAInv_mul := by simp
      hA_col := fun s => by
        rcases s with ⟨s, hs⟩
        fin_cases s
        · simp at hs
        · simp [θ₁]
        · simp [θ₁]
      hA_entry := fun i j => by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      hAInv_entry := fun i j => by
        have h1 : ‖(1 : Matrix _ _ ℂ) i j‖ ≤ 1 := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        have hsq : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
        have hfact : (((3 - 1).factorial : ℝ) * Real.sqrt ((3 : ℕ) : ℝ)) = 2 * Real.sqrt 3 := by norm_num
        linarith
      hA_det := by
        simp only [Matrix.det_one, norm_one]
        rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
        rw [Real.le_sqrt zero_le_one (by norm_num)]
        norm_num
      h_l2_lam := fun h => by simp [w_θ₁] at h
      c_l2 := 1
      hc_l2_pos := zero_lt_one
      h_lgt2_lam := fun _ => by norm_num
      useIm_θ := false
      h_lgt2_piv := fun _ => by
        have hev : cplx (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false) =ᶠ[𝓝 (0 : Cn 3)]
            cplx (fun w : Cn 3 => (w 1).re) := by
          filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with w hw
          simp only [cplx, hsNext_eq1 w hw]
        change (1 : ℝ) / 2 ≤ ‖Lθ₁.apply (cplx (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false)) 0‖
        rw [vfield_apply_congr Lθ₁ hev, VField.apply_def, Fin.sum_univ_three]
        rw [dz_re_coord, dz_re_coord, dz_re_coord]
        have hL1 : Lθ₁ 0 1 = 1 := rfl
        have hL2 : Lθ₁ 0 2 = 0 := rfl
        rw [hL1, hL2]
        simp
      chiDiag := 2
      hchiDiag_ne := by norm_num
      c_chi := 2
      hc_chi_pos := by norm_num
      hchiDiag_ge := by norm_num
      chiShear := 0
      hchiShear_poly := isHolPolyFn_zero
      hchiShear_zero := rfl
      hchiShear_strict := fun _ _ _ => rfl
      hchiShear_deg := fun ν _ => by
        rw [show (0 : Cn 3 → ℂ) = fun z => (0 : ℂ) * (1 : Cn 3 → ℂ) z from by funext z; simp,
          wirt_const_mul]
        simp
      h_l2_norm := fun h => by simp [w_θ₁] at h
      h_lgt2_norm := fun _ => by
        have heq_G : ∀ w ∈ polydiscR 3 (1 / 2),
            (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false ∘
              (tailLinear vIdx1 1 ∘ coordShear vIdx1 (2 : ℂ) 0)) w = 2 * (w 1).re := by
          intro w hw
          rw [Function.comp_apply, hG1_eq 1 rfl]
          have hGw : diagLinear ![1, 2, 1] w ∈ polydiscR 3 2 := by
            intro j
            fin_cases j <;> simp [diagLinear] <;> linarith [hw 0, hw 1, hw 2]
          rw [hsNext_eq1 _ hGw]
          simp [diagLinear]
        have hev : cplx (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false ∘
              (tailLinear vIdx1 1 ∘ coordShear vIdx1 (2 : ℂ) 0)) =ᶠ[𝓝 (0 : Cn 3)]
            cplx (fun w : Cn 3 => 2 * (w 1).re) := by
          filter_upwards [(isOpen_polydiscR (1 / 2)).mem_nhds (zero_mem_polydiscR (by norm_num))] with w hw
          simp only [cplx, heq_G w hw]
        have heq_wirt : ∀ α : Fin 3 → ℕ,
            wirt α 0 (cplx (fun w : Cn 3 => 2 * (w 1).re)) 0 =
              2 * wirt α 0 (cplx fun w : Cn 3 => (w 1).re) 0 := fun α => by
          have h : cplx (fun w : Cn 3 => 2 * (w 1).re) = fun w => (2 : ℂ) * cplx (fun y : Cn 3 => (y 1).re) w := by
            funext w; simp [cplx]
          rw [h, wirt_const_mul]
        constructor
        · change dz 1 (cplx (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false ∘
              (tailLinear vIdx1 1 ∘ coordShear vIdx1 (2 : ℂ) 0))) 0 = 1
          rw [dz_congr_of_eventuallyEq hev 1]
          have h : cplx (fun w : Cn 3 => 2 * (w 1).re) = fun w => (2 : ℂ) * cplx (fun y : Cn 3 => (y 1).re) w := by
            funext w; simp [cplx]
          have hd_re : DifferentiableAt ℝ (cplx fun y : Cn 3 => (y 1).re) 0 :=
            Complex.ofRealCLM.differentiableAt.comp 0
              (Complex.reCLM.differentiableAt.comp 0
                ((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
          rw [h, dz_const_mul' (2 : ℂ) hd_re 1, dz_re_coord]
          simp
        · intro α hα1 _ hα0
          change wirt α 0 (cplx (auxFnNextOf s₁ (sharpFieldOf 1 L'₁ Lθ₁) w_θ₁ false ∘
              (tailLinear vIdx1 1 ∘ coordShear vIdx1 (2 : ℂ) 0))) 0 = 0
          rw [wirt_congr_of_eventuallyEq α 0 hev, heq_wirt α]
          have ha1 : α 1 = 0 := hα0 1 le_rfl
          have hmul : cplx (fun w : Cn 3 => (w 1).re) =
              fun w => (1 / 2 : ℂ) * Poly.toFn (Poly.zmono (unitMidx (1 : Fin 3)) 0 +
                Poly.zmono (0 : Fin 3 → ℕ) (unitMidx (1 : Fin 3))) w := by
            funext w
            have hre : ((w 1).re : ℂ) = (1 / 2 : ℂ) * (w 1 + conj (w 1)) := by
              rw [Complex.add_conj]; push_cast; ring
            have hm1 : Poly.toFn (Poly.zmono (unitMidx (1 : Fin 3)) 0) w = w 1 := by
              change Poly.zeval (Poly.zmono (unitMidx 1) 0) (fun j => w j) = w 1
              simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
            have hm2 : Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) (unitMidx (1 : Fin 3))) w = conj (w 1) := by
              change Poly.zeval (Poly.zmono 0 (unitMidx 1)) (fun j => w j) = conj (w 1)
              simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
            change ((w 1).re : ℂ) = (1 / 2 : ℂ) * Poly.zeval (_ + _) (fun j => w j)
            rw [Poly.zeval_add]; exact hre ▸ congrArg (fun x => (1 / 2 : ℂ) * x) (congrArg₂ (· + ·) hm1 hm2).symm
          rw [hmul, wirt_const_mul]
          dsimp only
          have c1 : Poly.zcoeff (Poly.zmono (unitMidx (1 : Fin 3)) 0) α 0 = 0 := by
            rw [Poly.zcoeff_zmono]
            split_ifs with h
            · exfalso; have := congrFun h.1 1; simp [unitMidx] at this; omega
            · rfl
          have c2 : Poly.zcoeff (Poly.zmono (0 : Fin 3 → ℕ) (unitMidx (1 : Fin 3))) α 0 = 0 := by
            rw [Poly.zcoeff_zmono]
            split_ifs with h
            · exfalso; have := congrFun h.2 1; simp [unitMidx] at this
            · rfl
          rw [Poly.wirt_toFn_zero, Poly.zcoeff_add, c1, c2]
          simp
      C_Gchi := 12
      hC_Gchi_ge := by norm_num
      hG_CTnorm := by
        dsimp only
        rw [show (⟨1, _⟩ : Fin 3) = vIdx1 from rfl, hG1_eq 1 rfl]
        change CTnorm S.T (closedPolydiscR 3 2) (diagLinear ![1, 2, 1]) ≤ 12 / (3 : ℝ)
        have hct := CTnorm_diagLinear_le S.T ![1, 2, 1]
        have hmax : (2 : ℝ) * max ‖(1 : ℂ)‖ (max ‖(2 : ℂ)‖ ‖(1 : ℂ)‖) = 12 / (3 : ℝ) := by
          norm_num
        exact hct.trans_eq hmax
      C_GInv := 2
      hC_GInv_pos := by norm_num
      hGInv_CTnorm := by
        dsimp only
        rw [show (⟨1, _⟩ : Fin 3) = vIdx1 from rfl, hGInv1_eq]
        change CTnorm S.T (closedPolydiscR 3 2) (diagLinear ![1, (2 : ℂ)⁻¹, 1]) ≤ 2
        have hct := CTnorm_diagLinear_le S.T ![1, (2 : ℂ)⁻¹, 1]
        have hmax : (2 : ℝ) * max ‖(1 : ℂ)‖ (max ‖(2 : ℂ)⁻¹‖ ‖(1 : ℂ)‖) = 2 := by
          norm_num
        exact hct.trans_eq hmax
      ρ₃ := 1 / 48
      hρ₃_pos := by norm_num
      hρ₃_le := by norm_num
      hρ₃_levi_old := fun k hk1 hk0 => by omega
      hρ₃_levi_l2 := fun h => by simp [w_θ₁] at h
      hρ₃_det_lgt2 := fun _ z _ => by
        dsimp only
        simp only [leviSubmatrix_det_zero, norm_one]
        have hinv : ((W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose 0)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose_spec.1.2
        calc (2 : ℝ)⁻¹ * ((W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose 0)⁻¹
            ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ ≤ 1 := by norm_num
      hρ₃_det_l2 := fun h => by simp [w_θ₁] at h }
  have step8 :
      ∃ st₁ : thm73Setting S_pt (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR,
        st₁.c72 ≤ 1 ∧
        st₁.θ = Cn.mk ![0, 1, 0] ∧
        st₁.w_θ = [(1, false), (1, true), (1, false), (1, true)] ∧
        st₁.useIm_θ = false ∧
        st₁.lam_next = 4 ∧
        st₁.γ = γ₁ ∧
        st₁.Dγ = D₁ ∧
        st₁.ell = 4 ∧
        st₁.pPlus = 0 ∧
        st₁.κ = ((1 / 48 : ℝ) / 2) ^ S.T ∧
        (∀ m, st₁.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose m) ∧
        (∀ m, st₁.K'' m ≤ 2) ∧
        1 ≤ st₁.c72 ∧ 1 ≤ st₁.c_l2 ∧ st₁.C_Gchi ≤ 12 ∧ st₁.C_GInv ≤ 2 ∧
        (1 / 48 : ℝ) ≤ st₁.ρ₃ ∧ 2 ≤ st₁.c_chi ∧
        (∀ w ∈ polydiscR 3 (1 / 2), st₁.sNext w = (w 1).re) ∧
        (∀ z : Cn 3, st₁.G z = Cn.mk ![z 0, 2 * z 1, z 2]) ∧
        (∀ w ∈ polydiscR 3 2,
          rescaledFnOf sys₁.Λ 4 st₁.γ st₁.Dγ sys₁.rSys 0 w =
            2 * (w 0).re + (1 / 4 : ℝ) * ‖w 1‖ ^ 4 +
              ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ) (1 / 2)) * ‖w 2‖ ^ 6) := by
    refine ⟨st₁, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
      fun _ => le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, fun w hw => hev_s1 w hw⟩
    · change w_θ₁.length = 4; simp [w_θ₁]
    · change (if w_θ₁.length = 2 then 0 + 1 else 0) = 0; simp [w_θ₁]
    · intro w hw
      exact hsNext_eq1 w (polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hw)
    · intro z
      change (tailLinear vIdx1 1 ∘ coordShear vIdx1 (2 : ℂ) 0) z = _
      rw [hG1_eq 1 rfl]
      ext j
      fin_cases j <;> simp [diagLinear]
  exact step8

private theorem sepRun_step9
    (S : standing 3)
    (hST : S.T = 22)
    (ord : constantOrder S)
    (hord_step : ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
      {p v : ℕ} {sys : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)) p v},
      1 ≤ v → v ≤ 2 →
      ∀ (st : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)).B p v 2 2 sys.toApproxBoundarySystemOnR),
        (∀ m, st.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu (v - 1))).choose m) →
        (∀ m, st.K'' m ≤ 2) →
        1 ≤ st.c72 →
        1 ≤ st.c_l2 →
        st.C_Gchi ≤ 12 →
        st.C_GInv ≤ 2 →
        (1 / 48 : ℝ) ≤ st.ρ₃ →
        2 ≤ st.c_chi →
        st.κ = ((1 / 48 : ℝ) / 2) ^ S.T →
        ∃ sys_next : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu v) st.pPlus (v + 1),
          sys_next.toApproxSystemData = st.newSysData ∧
          sys_next.Λ = st.Λ_ext ∧
          sys_next.ψ = st.ψNext ∧
          sys_next.Pi = st.PiNext)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₁ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0) 0 1)
    (hsys1_Λ : sys₁.Λ = [1])
    (st₁ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR)
    (hst1_lam : st₁.lam_next = 4)
    (hst1_pPlus : st₁.pPlus = 0)
    (hst1_κ : st₁.κ = ((1 / 48 : ℝ) / 2) ^ S.T)
    (hst1_K' : ∀ m, st₁.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu 0)).choose m)
    (hst1_K'' : ∀ m, st₁.K'' m ≤ 2)
    (hst1_c72_1 : 1 ≤ st₁.c72)
    (hst1_cl2 : 1 ≤ st₁.c_l2)
    (hst1_CG : st₁.C_Gchi ≤ 12)
    (hst1_CGInv : st₁.C_GInv ≤ 2)
    (hst1_ρ3 : (1 / 48 : ℝ) ≤ st₁.ρ₃)
    (hst1_chi : 2 ≤ st₁.c_chi)
    (hst1_sNext : ∀ w ∈ polydiscR 3 (1 / 2), st₁.sNext w = (w 1).re)
    (hst1_G : ∀ z : Cn 3, st₁.G z = Cn.mk ![z 0, 2 * z 1, z 2])
    (hev_s1 : ∀ w ∈ polydiscR 3 2,
      rescaledFnOf sys₁.Λ 4 st₁.γ st₁.Dγ sys₁.rSys 0 w =
        2 * (w 0).re + (1 / 4 : ℝ) * ‖w 1‖ ^ 4 +
          ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ) (1 / 2)) * ‖w 2‖ ^ 6) :
    let S_pt := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    ∃ sys₂ : Tracked 2 S_pt (ord.ops.K_mu 1) 0 2,
      sys₂.toApproxSystemData = st₁.newSysData ∧
      sys₂.ψ = st₁.ψNext ∧
      sys₂.Pi = st₁.PiNext ∧
      sys₂.Λ = [1, 4] ∧
      let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
      (∀ z ∈ polydiscR 3 2,
        sys₂.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + b₂ * ‖z 2‖ ^ 6 ∧
        sys₂.rSys 1 z = 2 * (z 1).re) := by
  intro S_pt
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hγ₁_pos : 0 < st₁.γ := st₁.γ_pos
  let ε₁ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ) (1 / 2)
  -- Step 9: New system at level 2
  have step9 :
      ∃ sys₂ : Tracked 2 S_pt (ord.ops.K_mu 1) 0 2,
        sys₂.toApproxSystemData = st₁.newSysData ∧
        sys₂.ψ = st₁.ψNext ∧
        sys₂.Pi = st₁.PiNext ∧
        sys₂.Λ = [1, 4] ∧
        let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
        (∀ z ∈ polydiscR 3 2,
          sys₂.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + b₂ * ‖z 2‖ ^ 6 ∧
          sys₂.rSys 1 z = 2 * (z 1).re) := by
    have hstep := hord_step hδ₀ (by omega : (1 : ℕ) ≤ 1) (by omega : (1 : ℕ) ≤ 2) st₁
      hst1_K' hst1_K'' hst1_c72_1 hst1_cl2 hst1_CG hst1_CGInv hst1_ρ3 hst1_chi hst1_κ
    rw [hst1_pPlus] at hstep
    obtain ⟨sys₂, hsys2_data, hsys2_Λ, hsys2_ψ, hsys2_Pi⟩ := hstep
    have hΛ₂ : sys₂.Λ = [1, 4] := by
      rw [hsys2_Λ]; dsimp [thm73Setting.Λ_ext]; rw [hsys1_Λ, hst1_lam]; rfl
    refine ⟨sys₂, hsys2_data, hsys2_ψ, hsys2_Pi, hΛ₂, fun z hz => ?_⟩
    have hκ₁_pos : 0 < st₁.κ := st₁.κ_pos
    have hκ₁_bd : st₁.κ < 1 / 4096 := by
      rw [hst1_κ, hST]
      have hpow_le : ((1 / 48 : ℝ) / 2) ^ 22 ≤ ((1 / 48 : ℝ) / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      have h2 : ((1 / 48 : ℝ) / 2) ^ 2 < 1 / 4096 := by norm_num
      exact hpow_le.trans_lt h2
    have htw0 : st₁.tildeWeight 0 = 1 := by
      change tildeWeightOf sys₁.Λ st₁.lam_next 0 = 1
      rw [hsys1_Λ]; simp [tildeWeightOf]
    have htw1 : st₁.tildeWeight 1 = 4 := by
      rw [st₁.tildeWeight_of_ge (by decide), hst1_lam]
    have htw2 : st₁.tildeWeight 2 = 4 := by
      rw [st₁.tildeWeight_of_ge (by decide), hst1_lam]
    have hGDK0 : st₁.G (st₁.DeltaKappa z) 0 = ((st₁.κ : ℝ) : ℂ) * z 0 := by
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      rw [hst1_G]
      simp only [Cn.mk_apply, Matrix.cons_val_zero, thm73Setting.DeltaKappa,
        thm73Setting.deltaKappaScale]
      rw [htw0, div_one, hrp, Real.rpow_one]
    have hGDK1 : st₁.G (st₁.DeltaKappa z) 1 =
        2 * ((Real.rpow st₁.κ (1 / 4 : ℝ) : ℝ) : ℂ) * z 1 := by
      rw [hst1_G]
      simp only [Cn.mk_apply, Matrix.cons_val_one, thm73Setting.DeltaKappa,
        thm73Setting.deltaKappaScale]
      rw [htw1]
      norm_num; ring
    have hGDK2 : st₁.G (st₁.DeltaKappa z) 2 =
        ((Real.rpow st₁.κ (1 / 4 : ℝ) : ℝ) : ℂ) * z 2 := by
      rw [hst1_G]
      simp only [Cn.mk_apply, Matrix.cons_val_two, thm73Setting.DeltaKappa,
        thm73Setting.deltaKappaScale]
      rw [htw2]
      norm_num
    have hGDK_in : st₁.G (st₁.DeltaKappa z) ∈ polydiscR 3 (1 / 2) := by
      have hkr4_pos : 0 < Real.rpow st₁.κ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hκ₁_pos _
      have hkr4 : Real.rpow st₁.κ (1 / 4 : ℝ) < (1 / 8 : ℝ) := by
        have hlt : Real.rpow st₁.κ (1 / 4 : ℝ) < Real.rpow (1 / 4096 : ℝ) (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow hκ₁_pos.le hκ₁_bd (by norm_num)
        have h4096 : Real.rpow (1 / 4096 : ℝ) (1 / 4 : ℝ) = 1 / 8 := by
          have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
          rw [hrp, show (1 / 4096 : ℝ) = (1 / 8 : ℝ) ^ (4 : ℕ) from by norm_num,
            ← Real.rpow_natCast (1 / 8 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h4096 ▸ hlt
      intro j
      fin_cases j
      · change ‖st₁.G (st₁.DeltaKappa z) 0‖ < 1 / 2
        rw [hGDK0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ₁_pos.le]
        calc st₁.κ * ‖z 0‖ < (1 / 4096 : ℝ) * 2 :=
              mul_lt_mul' hκ₁_bd.le (hz 0) (norm_nonneg _) (by norm_num)
          _ < 1 / 2 := by norm_num
      · change ‖st₁.G (st₁.DeltaKappa z) 1‖ < 1 / 2
        rw [hGDK1, mul_assoc, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hkr4_pos.le]
        calc (2 : ℝ) * (Real.rpow st₁.κ (1 / 4 : ℝ) * ‖z 1‖)
            ≤ 2 * ((1 / 8 : ℝ) * ‖z 1‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkr4.le (norm_nonneg _)) (by norm_num)
          _ < 2 * ((1 / 8 : ℝ) * 2) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hz 1) (by norm_num)) (by norm_num)
          _ = 1 / 2 := by norm_num
      · change ‖st₁.G (st₁.DeltaKappa z) 2‖ < 1 / 2
        rw [hGDK2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hkr4_pos.le]
        calc Real.rpow st₁.κ (1 / 4 : ℝ) * ‖z 2‖
            ≤ (1 / 8 : ℝ) * ‖z 2‖ := mul_le_mul_of_nonneg_right hkr4.le (norm_nonneg _)
          _ < (1 / 8 : ℝ) * 2 := mul_lt_mul_of_pos_left (hz 2) (by norm_num)
          _ < 1 / 2 := by norm_num
    have hGDK_in2 : st₁.G (st₁.DeltaKappa z) ∈ polydiscR 3 2 :=
      polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hGDK_in
    have hr0_eq : sys₂.rSys 0 z = st₁.rHat 0 z := by rw [hsys2_data]; rfl
    have hr1_eq : sys₂.rSys 1 z = st₁.rHat 1 z := by rw [hsys2_data]; rfl
    constructor
    · rw [hr0_eq]
      dsimp only [thm73Setting.rHat, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull]
      rw [htw0, div_one, ite_eq_right_iff.mpr fun h => by simp at h]
      have hrp0 : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      rw [hrp0, Real.rpow_neg_one]
      change st₁.κ⁻¹ * (st₁.s 0 (st₁.G (st₁.DeltaKappa z))) = _
      have hs0 : st₁.s 0 (st₁.G (st₁.DeltaKappa z)) =
          2 * (st₁.G (st₁.DeltaKappa z) 0).re + (1 / 4 : ℝ) * ‖st₁.G (st₁.DeltaKappa z) 1‖ ^ 4 +
            ε₁ * ‖st₁.G (st₁.DeltaKappa z) 2‖ ^ 6 := by
        dsimp only [thm73Setting.s]
        rw [hst1_lam]
        exact hev_s1 _ hGDK_in2
      rw [hs0, hGDK0, hGDK1, hGDK2]
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      have hkr_pos := Real.rpow_pos_of_pos hκ₁_pos (1 / 4 : ℝ)
      have hpow4 : (st₁.κ ^ (1 / 4 : ℝ)) ^ 4 = st₁.κ := by
        rw [← Real.rpow_natCast (st₁.κ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hκ₁_pos.le]
        norm_num
      have hpow6 : (st₁.κ ^ (1 / 4 : ℝ)) ^ 6 = st₁.κ * (st₁.κ ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (st₁.κ ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hκ₁_pos.le]
        have hexp : (1 / 4 : ℝ) * (6 : ℕ) = 1 + 1 / 2 := by norm_num
        rw [hexp, Real.rpow_add hκ₁_pos, Real.rpow_one]
      simp only [hrp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hkr_pos.le, mul_pow]
      rw [hpow4, hpow6]
      have hb2_eq : st₁.κ⁻¹ * (ε₁ * (st₁.κ * (st₁.κ ^ (1 / 2 : ℝ)))) =
          (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2) := by
        dsimp only [ε₁]
        simp only [hrp]
        calc st₁.κ⁻¹ * (1 / 8 * (ord.r₀ * st₁.γ) ^ (1 / 2 : ℝ) * (st₁.κ * st₁.κ ^ (1 / 2 : ℝ)))
            = 1 / 8 * (st₁.κ⁻¹ * st₁.κ) * ((ord.r₀ * st₁.γ) ^ (1 / 2 : ℝ) * st₁.κ ^ (1 / 2 : ℝ)) := by ring
          _ = 1 / 8 * 1 * (ord.r₀ * st₁.γ * st₁.κ) ^ (1 / 2 : ℝ) := by
              rw [inv_mul_cancel₀ hκ₁_pos.ne', Real.mul_rpow (mul_pos hr₀_pos hγ₁_pos).le hκ₁_pos.le]
          _ = 1 / 8 * (ord.r₀ * st₁.γ * st₁.κ) ^ (1 / 2 : ℝ) := by ring
      have h_t0 : st₁.κ⁻¹ * (2 * (st₁.κ * (z 0).re)) = 2 * (z 0).re := by field_simp [hκ₁_pos.ne']
      have h_t1 : st₁.κ⁻¹ * (1 / 4 * (2 ^ 4 * st₁.κ * ‖z 1‖ ^ 4)) = 4 * ‖z 1‖ ^ 4 := by
        field_simp [hκ₁_pos.ne']; ring
      rw [mul_add, mul_add, h_t0, h_t1, show st₁.κ⁻¹ * (ε₁ * (st₁.κ * (st₁.κ ^ (1 / 2 : ℝ)) * ‖z 2‖ ^ 6)) =
        (st₁.κ⁻¹ * (ε₁ * (st₁.κ * (st₁.κ ^ (1 / 2 : ℝ))))) * ‖z 2‖ ^ 6 from by ring, hb2_eq]
      rfl
    · rw [hr1_eq]
      dsimp only [thm73Setting.rHat, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull]
      simp only [Fin.val_one, ↓reduceIte, Function.comp_apply, htw1]
      change st₁.κ ^ (-(1 / 4 : ℝ)) * st₁.sNext (st₁.G (st₁.DeltaKappa z)) = _
      rw [hst1_sNext _ hGDK_in, hGDK1]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, add_zero, sub_zero, zero_mul]
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      simp only [hrp]
      have hcancel : st₁.κ ^ (-(1 / 4 : ℝ)) * (2 * st₁.κ ^ (1 / 4 : ℝ) * (z 1).re) = 2 * (z 1).re := by
        calc st₁.κ ^ (-(1 / 4 : ℝ)) * (2 * st₁.κ ^ (1 / 4 : ℝ) * (z 1).re)
            = 2 * (st₁.κ ^ (-(1 / 4 : ℝ)) * st₁.κ ^ (1 / 4 : ℝ)) * (z 1).re := by ring
          _ = 2 * 1 * (z 1).re := by
              rw [← Real.rpow_add hκ₁_pos, neg_add_cancel, Real.rpow_zero]
          _ = 2 * (z 1).re := by ring
      exact hcancel
  exact step9

private theorem sep_two_le_sub (S : standing 3) (hS_q : S.q = 1) : 2 ≤ 3 - S.q := by
  rw [hS_q]

private theorem dzbar_const_mul' {n : ℕ} (c : ℂ) {f : Cn n → ℂ} {ζ : Cn n}
    (hf : DifferentiableAt ℝ f ζ) (j : Fin n) :
    dzbar j (fun z => c * f z) ζ = c * dzbar j f ζ := by
  have hc : DifferentiableAt ℝ (fun _ : Cn n => c) ζ := differentiableAt_const _
  rw [dzbar_mul hc hf j]
  have hdc : dzbar j (fun _ : Cn n => c) ζ = 0 := by simp [dzbar, dzbarDir]
  rw [hdc, zero_mul, zero_add]

private theorem dzbar_pow_two' {n : ℕ} {f : Cn n → ℂ} {ζ : Cn n}
    (hf : DifferentiableAt ℝ f ζ) (j : Fin n) :
    dzbar j (fun z => (f z) ^ 2) ζ = 2 * f ζ * dzbar j f ζ := by
  have heq : (fun z : Cn n => (f z) ^ 2) = fun z => f z * f z := by funext z; ring
  rw [heq, dzbar_mul hf hf j]; ring

private theorem dz_and_pj_two_re3 (T : ℕ) (k : Fin 3) :
    dz k (cplx (fun w : Cn 3 => 2 * (w k).re)) 0 = 1 ∧
      SatisfiesPJ T k (fun w : Cn 3 => 2 * (w k).re) := by
  have heq_wirt : ∀ α : Fin 3 → ℕ,
      wirt α 0 (cplx (fun w : Cn 3 => 2 * (w k).re)) 0 =
        2 * wirt α 0 (cplx fun w : Cn 3 => (w k).re) 0 := fun α => by
    have h : cplx (fun w : Cn 3 => 2 * (w k).re) = fun w => (2 : ℂ) * cplx (fun y : Cn 3 => (y k).re) w := by
      funext w; simp [cplx]
    rw [h, wirt_const_mul]
  constructor
  · have h : cplx (fun w : Cn 3 => 2 * (w k).re) = fun w => (2 : ℂ) * cplx (fun y : Cn 3 => (y k).re) w := by
      funext w; simp [cplx]
    have hd_re : DifferentiableAt ℝ (cplx fun y : Cn 3 => (y k).re) 0 :=
      (Complex.ofRealCLM.differentiableAt.comp 0
        (Complex.reCLM.differentiableAt.comp 0
          ((EuclideanSpace.proj k : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt))
    rw [h, dz_const_mul' (2 : ℂ) hd_re k, dz_re_coord]
    simp
  · intro α _ _ hα0
    rw [heq_wirt]
    have hmul : (cplx fun w : Cn 3 => (w k).re) =
        fun w => (1 / 2 : ℂ) * Poly.toFn (Poly.zmono (unitMidx k) 0 + Poly.zmono 0 (unitMidx k)) w := by
      funext w
      have hre : ((w k).re : ℂ) = (1 / 2 : ℂ) * (w k + conj (w k)) := by
        rw [Complex.add_conj]; push_cast; ring
      have hm1 : Poly.toFn (Poly.zmono (unitMidx k) (0 : Fin 3 → ℕ)) w = w k := by
        change Poly.zeval (Poly.zmono (unitMidx k) 0) (fun j => w j) = w k
        fin_cases k <;> simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
      have hm2 : Poly.toFn (Poly.zmono (0 : Fin 3 → ℕ) (unitMidx k)) w = conj (w k) := by
        change Poly.zeval (Poly.zmono 0 (unitMidx k)) (fun j => w j) = conj (w k)
        fin_cases k <;> simp [Poly.zeval_mono, Fin.prod_univ_three, unitMidx]
      change ((w k).re : ℂ) = (1 / 2 : ℂ) * Poly.zeval (_ + _) (fun j => w j)
      rw [Poly.zeval_add]; exact hre ▸ congrArg (fun x => (1 / 2 : ℂ) * x) (congrArg₂ (· + ·) hm1 hm2).symm
    rw [hmul, wirt_const_mul]
    dsimp only
    have hak : α k = 0 := hα0 k le_rfl
    have c1 : Poly.zcoeff (Poly.zmono (unitMidx k) 0) α 0 = 0 := by
      rw [Poly.zcoeff_zmono]
      split_ifs with h
      · exfalso; have := congrFun h.1 k; simp [unitMidx] at this; omega
      · rfl
    have c2 : Poly.zcoeff (Poly.zmono (0 : Fin 3 → ℕ) (unitMidx k)) α 0 = 0 := by
      rw [Poly.zcoeff_zmono]
      split_ifs with h
      · exfalso; have := congrFun h.2 k; simp [unitMidx] at this
      · rfl
    rw [Poly.wirt_toFn_zero, Poly.zcoeff_add, c1, c2]
    simp

private theorem sepRun_step10_11
    (S : standing 3)
    (hS_q_eq : S.q = 1)
    (hST : S.T = 22)
    (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₁ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0) 0 1)
    (st₁ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR)
    (sys₂ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1) 0 2)
    (hsys2_Λ : sys₂.Λ = [1, 4])
    (hsys2_r0 : ∀ z ∈ polydiscR 3 2,
      sys₂.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 +
        ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)) * ‖z 2‖ ^ 6) :
    let S_pt : StandingData 3 := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    let H₂ : Sec5Standing S_pt (ord.ops.K_mu 1).B 0 2 := sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)
    ∃ (i₀₂ : Fin H₂.candCount) (hi_succ₂ : i₀₂.val + 1 < H₂.candCount),
      IsProp53Crossing H₂ i₀₂ hi_succ₂ ∧
      H₂.candLam i₀₂ = 6 ∧
      H₂.DReal ((S_pt.delta (H₂.Λ ++ [H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩])) ^ (S_pt.T ^ (3 - 1))) =
        Real.rpow (36 * ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2))) (-(1 / 6 : ℝ)) *
          Real.rpow ((S_pt.delta (H₂.Λ ++ [H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩])) ^ (S_pt.T ^ (3 - 1))) (1 / 6) := by
  intro S_pt H₂
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hδ₀_lt1 : δ₀ < 1 := ord.lt_one_of_mem hδ₀
  let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
  have hb2_pos : 0 < b₂ := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos hr₀_pos st₁.γ_pos) st₁.κ_pos) _)
  let p₆ : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (3 • unitMidx 2, 3 • unitMidx 2)
  have hr1_2_eq : (H₂.r1 : Cn 3 → ℝ) = sys₂.rSys 0 := rfl
  have hΛ2_eq : H₂.Λ = [1, 4] := hsys2_Λ
  have hev2 : cplx H₂.r1 =ᶠ[𝓝 0]
      cplx (fun z : Cn 3 => 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + b₂ * ‖z 2‖ ^ 6) := by
    filter_upwards [(isOpen_polydiscR (2 : ℝ)).mem_nhds (zero_mem_polydiscR (by norm_num))] with z hz
    simp only [cplx, hr1_2_eq, hsys2_r0 z hz]; rfl
  have hjet2 (α β : Fin 3 → ℕ) :=
    (wirt_congr_of_eventuallyEq α β hev2).trans (wirt_modelR_zero 4 b₂ α β)
  have hp6_hw : headWt [1, 4] (p₆.1 + p₆.2) = 0 := by
    simp [p₆, headWt, Fin.sum_univ_three, unitMidx]
  have hp6_ta : tailAbs ([1, 4] : _root_.List ℝ).length (p₆.1 + p₆.2) = 6 := by
    simp [p₆, tailAbs, Fin.sum_univ_three, unitMidx]
  have hp6_pw : pairWeight [1, 4] p₆.1 p₆.2 = 6 := by
    rw [pairWeight, hp6_hw, hp6_ta]; norm_num
  have hp6_jet : jetCoeff H₂.r1 p₆.1 p₆.2 = ((36 * b₂ : ℝ) : ℂ) := by
    change wirt p₆.1 p₆.2 (cplx H₂.r1) 0 = _
    rw [hjet2]
    have hn1 : ¬ (unitMidx (0 : Fin 3) = p₆.1 ∧ (0 : Fin 3 → ℕ) = p₆.2) := fun h => by
      have := congrFun h.1 0; simp [p₆, unitMidx] at this
    have hn2 : ¬ ((0 : Fin 3 → ℕ) = p₆.1 ∧ unitMidx (0 : Fin 3) = p₆.2) := fun h => by
      have := congrFun h.2 0; simp [p₆, unitMidx] at this
    have hn3 : ¬ (2 • unitMidx (1 : Fin 3) = p₆.1 ∧ 2 • unitMidx (1 : Fin 3) = p₆.2) := fun h => by
      have := congrFun h.1 1; simp [p₆, unitMidx] at this
    simp only [hn1, hn2, hn3, ↓reduceIte]
    simp [p₆, midxFact, Fin.prod_univ_three, unitMidx]
    ring
  have hPset2 : PsetT 3 S.T H₂.Λ H₂.r1 = {p₆} := by
    ext p
    rw [mem_PsetT_iff, hΛ2_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hhw, _, hj⟩
      change wirt p.1 p.2 (cplx H₂.r1) 0 ≠ 0 at hj
      rw [hjet2] at hj
      by_cases h1 : unitMidx (0 : Fin 3) = p.1 ∧ (0 : Fin 3 → ℕ) = p.2
      · exfalso
        have hhw1 : headWt [1, 4] (p.1 + p.2) = 1 := by
          rw [← h1.1, ← h1.2]; simp [headWt, Fin.sum_univ_three, unitMidx]
        linarith
      · by_cases h2 : (0 : Fin 3 → ℕ) = p.1 ∧ unitMidx (0 : Fin 3) = p.2
        · exfalso
          have hhw2 : headWt [1, 4] (p.1 + p.2) = 1 := by
            rw [← h2.1, ← h2.2]; simp [headWt, Fin.sum_univ_three, unitMidx]
          linarith
        · by_cases h3 : 2 • unitMidx (1 : Fin 3) = p.1 ∧ 2 • unitMidx (1 : Fin 3) = p.2
          · exfalso
            have hhw3 : headWt [1, 4] (p.1 + p.2) = 1 := by
              rw [← h3.1, ← h3.2]
              simp [headWt, Fin.sum_univ_three, unitMidx]
              norm_num
            linarith
          · by_cases h4 : 3 • unitMidx (2 : Fin 3) = p.1 ∧ 3 • unitMidx (2 : Fin 3) = p.2
            · exact Prod.ext h4.1.symm h4.2.symm
            · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, mul_zero, zero_mul,
                ne_eq, not_true_eq_false] at hj
    · rintro rfl
      refine ⟨?_, by linarith, by rw [hp6_ta]; omega, ?_⟩
      · rw [hST]; simp [p₆, midxAbs, unitMidx, Fin.sum_univ_three]
      · rw [hp6_jet]; norm_cast; exact mul_ne_zero (by norm_num) hb2_pos.ne'
  have hF6 : FsetT 3 S.T H₂.Λ H₂.r1 6 = {p₆} := by
    ext p
    rw [mem_FsetT_iff, hPset2, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, by rw [hΛ2_eq, hp6_pw]⟩
  have step10 :
      ∀ {ε : ℝ}, 0 < ε →
        envelopeT S.T H₂.Λ H₂.r1 ε = tauT S.T H₂.Λ H₂.r1 6 ε ∧
        ∀ lam : ℝ, lam ≠ 6 → tauT S.T H₂.Λ H₂.r1 lam ε = ⊤ := by
    intro ε hε
    have htau6 : tauT S.T H₂.Λ H₂.r1 6 ε = ENNReal.ofReal (thetaPair H₂.Λ H₂.r1 ε p₆.1 p₆.2) := by
      rw [tauT_eq_iInf_thetaPair _ _ _ _ hε, hF6]
      simp
    have henv : envelopeT S.T H₂.Λ H₂.r1 ε = ENNReal.ofReal (thetaPair H₂.Λ H₂.r1 ε p₆.1 p₆.2) := by
      rw [envelopeT, hPset2]
      simp
    refine ⟨henv.trans htau6.symm, fun lam hlam => ?_⟩
    have hF_empty : FsetT 3 S.T H₂.Λ H₂.r1 lam = ∅ := by
      ext p; simp only [mem_FsetT_iff, hPset2, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hpw⟩
      rw [hΛ2_eq, hp6_pw] at hpw
      exact hlam hpw.symm
    have hamp_top : ampT S.T H₂.Λ H₂.r1 lam = ⊤ :=
      (ampT_eq_top_iff S.T H₂.Λ H₂.r1 lam).mpr hF_empty
    have hrpow_ne : ENNReal.ofReal (Real.rpow ε (1 / lam)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'
    unfold tauT; rw [hamp_top, ENNReal.top_mul hrpow_ne]
  have hK1_mem : ord.ops.K_mu 1 ∈ ord.toConstantOrderUpToStage6.frakK :=
    ord.ops.K_mu_mem_frakK S (by rw [hS_q_eq]; omega)
  have hδ₆₂ : S_pt.δ₀ ≤ H₂.deltaSix :=
    hδ₀.2.trans (ord.hδ₀_le_deltaSix_frakK (ord.ops.K_mu 1) hK1_mem)
  have hin₂ := (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.2 rfl sys₂
    (sep_two_le_sub S hS_q_eq) hδ₆₂
  obtain ⟨i₀, hi_succ, hcross⟩ := hin₂.1
  have hmem_6 : (6 : ℝ) ∈ candidates S.T H₂.Λ := by
    refine (mem_candidates_iff_of_mem_GammaPrime H₂.cl_i_mem).mpr ⟨?_, ?_, ?_⟩
    · simpa using natCast_mem_Eset H₂.Λ (by norm_num : 1 ≤ 6)
    · rw [hΛ2_eq]; simp [tildeLam]; norm_num
    · rw [hST]; norm_num
  obtain ⟨k6, hk6_lt, hk6_eq⟩ := _root_.List.mem_iff_getElem.mp hmem_6
  let j6 : Fin H₂.candCount := ⟨k6, hk6_lt⟩
  have hj6_lam : H₂.candLam j6 = 6 := hk6_eq
  have hT2 : 2 ≤ S.T := by rw [hST]; norm_num
  have h1_cnt : 1 ≤ H₂.candCount := one_le_candidateCount hT2 H₂.cl_i_mem
  have hlast_T : H₂.candLam ⟨H₂.candCount - 1, Nat.sub_lt h1_cnt Nat.one_pos⟩ = (S.T : ℝ) :=
    candidateLam_last_eq_T hT2 H₂.cl_i_mem
  have hj6_ne_last : j6.val ≠ H₂.candCount - 1 := fun h => by
    have hidx : j6 = ⟨H₂.candCount - 1, Nat.sub_lt h1_cnt Nat.one_pos⟩ := Fin.ext h
    have h6T : (6 : ℝ) = (S.T : ℝ) := by rw [← hj6_lam, hidx, hlast_T]
    rw [hST] at h6T
    norm_num at h6T
  have hj6_succ : j6.val + 1 < H₂.candCount := by omega
  have hmin_is_j6 : ∀ (k : Fin H₂.candCount) (j : Fin H₂.candCount),
      j ∈ H₂.candMinSet k → j = j6 := by
    intro k j hj
    have hk_pos : 0 < H₂.candScale k := candidateScale_pos S_pt.δ₀_pos H₂.Λ k
    have hj_eq : envelopeT S.T H₂.Λ H₂.r1 (H₂.candScale k) =
        tauT S.T H₂.Λ H₂.r1 (H₂.candLam j) (H₂.candScale k) :=
      (mem_candidateMinSet_iff (n := 3) (q := S_pt.q) (T := S.T) (δ₀ := S_pt.δ₀)
        (Λ := H₂.Λ) (r₁ := H₂.r1) (i := k) (j := j)).mp hj
    have hlam_eq : H₂.candLam j = 6 := by
      by_contra hne
      have htop := (step10 hk_pos).2 (H₂.candLam j) hne
      have htau6 : tauT S.T H₂.Λ H₂.r1 6 (H₂.candScale k) =
          ENNReal.ofReal (thetaPair H₂.Λ H₂.r1 (H₂.candScale k) p₆.1 p₆.2) := by
        rw [tauT_eq_iInf_thetaPair _ _ _ _ hk_pos, hF6]; simp
      have hlt_top : envelopeT S.T H₂.Λ H₂.r1 (H₂.candScale k) < ⊤ := by
        rw [(step10 hk_pos).1, htau6]; exact ENNReal.ofReal_lt_top
      exact hlt_top.ne (hj_eq.trans htop)
    exact candidateLam_injective S.T H₂.Λ (by change H₂.candLam j = H₂.candLam j6; rw [hlam_eq, hj6_lam])
  have hi0_le_j6 : i₀ ≤ j6 := hcross.2.1 j6 hj6_succ fun j hj => by
    rw [hmin_is_j6 _ j hj]
    exact Nat.lt_succ_self _
  have hδ₅₁ : S_pt.δ₀ ≤ H₂.deltaFiveOne := hδ₆₂.trans (deltaSix_le_deltaFiveOne 3 S.q S.T _)
  obtain ⟨j_wit, hj_wit⟩ := ((candidatesFacts H₂ hδ₅₁).2.2.1 ⟨i₀.val + 1, hi_succ⟩).1
  have hj_wit_lt := hcross.1 j_wit hj_wit
  rw [hmin_is_j6 _ j_wit hj_wit] at hj_wit_lt
  have hi0_eq_j6 : i₀ = j6 := le_antisymm hi0_le_j6 (Fin.le_def.mpr (by omega))
  have hlam_i0 : H₂.candLam i₀ = 6 := by rw [hi0_eq_j6, hj6_lam]
  refine ⟨i₀, hi_succ, hcross, hlam_i0, ?_⟩
  let lam_succ := H₂.candLam ⟨i₀.val + 1, hi_succ⟩
  let γ₂ := (S_pt.delta (H₂.Λ ++ [lam_succ])) ^ (S_pt.T ^ (3 - 1))
  have hγ₂_pos : 0 < γ₂ := pow_pos (S_pt.delta_pos _) _
  have htheta6 : thetaPair H₂.Λ H₂.r1 γ₂ p₆.1 p₆.2 =
      Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6) := by
    rw [thetaPair_eq_pairWeight, hΛ2_eq, hp6_pw, hp6_ta, hp6_jet]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) hb2_pos.le), mul_comm]
    norm_num
  have hD_eq : H₂.D γ₂ =
      ENNReal.ofReal (Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)) := by
    change envelopeT S.T H₂.Λ H₂.r1 γ₂ = _
    rw [(step10 hγ₂_pos).1, tauT_eq_iInf_thetaPair _ _ _ _ hγ₂_pos, hF6]
    simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
    rw [htheta6]
  have hnn : 0 ≤ Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6) :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) hb2_pos.le) _)
      (Real.rpow_nonneg hγ₂_pos.le _)
  change (H₂.D γ₂).toReal = _
  rw [hD_eq, ENNReal.toReal_ofReal hnn]

private theorem sepRun_step12_15
    (S : standing 3)
    (hS_q_eq : S.q = 1)
    (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₁ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0) 0 1)
    (st₁ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR)
    (sys₂ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1) 0 2)
    (hsys2_Λ : sys₂.Λ = [1, 4])
    (hsys2_r : ∀ z ∈ polydiscR 3 2,
      sys₂.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 +
        ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)) * ‖z 2‖ ^ 6 ∧
      sys₂.rSys 1 z = 2 * (z 1).re)
    (i₀₂ : Fin (sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).candCount)
    (hi_succ₂ : i₀₂.val + 1 < (sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).candCount)
    (hcross₂ : IsProp53Crossing (sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)) i₀₂ hi_succ₂)
    (hlam2_eq : (sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).candLam i₀₂ = 6)
    (hD2_eq :
      (sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).DReal
        (((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).delta
          ((sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).Λ ++
            [(sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).candLam ⟨i₀₂.val + 1, hi_succ₂⟩])) ^
          ((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).T ^ (3 - 1))) =
        Real.rpow (36 * ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2))) (-(1 / 6 : ℝ)) *
          Real.rpow (((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).delta
            ((sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).Λ ++
              [(sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)).candLam ⟨i₀₂.val + 1, hi_succ₂⟩])) ^
            ((ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier).T ^ (3 - 1))) (1 / 6)) :
    let S_pt : StandingData 3 := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    let H₂ := sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)
    let lam_succ₂ := H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩
    let γ₂ : ℝ := (S_pt.delta (sys₂.Λ ++ [lam_succ₂])) ^ (S_pt.T ^ (3 - 1))
    let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
    let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
    ∃ st₂ : thm73Setting S_pt (ord.ops.K_mu 1).B 0 2 2 2 sys₂.toApproxBoundarySystemOnR,
      st₂.c72 ≤ 1 ∧
      st₂.θ = Cn.mk ![0, 0, 1] ∧
      st₂.w_θ = [(2, false), (2, false), (2, true), (2, true), (2, false), (2, true)] ∧
      st₂.useIm_θ = false ∧
      st₂.lam_next = 6 ∧
      st₂.γ = γ₂ ∧
      st₂.Dγ = D₂ ∧
      st₂.ell = 6 ∧
      st₂.pPlus = 0 ∧
      st₂.κ = ((1 / 48 : ℝ) / 2) ^ S.T ∧
      (∀ m, st₂.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose m) ∧
      (∀ m, st₂.K'' m ≤ 2) ∧
      1 ≤ st₂.c72 ∧ 1 ≤ st₂.c_l2 ∧ st₂.C_Gchi ≤ 12 ∧ st₂.C_GInv ≤ 2 ∧
      (1 / 48 : ℝ) ≤ st₂.ρ₃ ∧ 2 ≤ st₂.c_chi ∧
      (∀ w ∈ polydiscR 3 (1 / 2), st₂.sNext w = (w 2).re) ∧
      (∀ z : Cn 3, st₂.G z = Cn.mk ![z 0, z 1, 2 * z 2]) ∧
      (∀ w ∈ polydiscR 3 2,
        rescaledFnOf sys₂.Λ 6 st₂.γ st₂.Dγ sys₂.rSys 0 w =
          2 * (w 0).re + 4 * ‖w 1‖ ^ 4 + (1 / 36 : ℝ) * ‖w 2‖ ^ 6 ∧
        rescaledFnOf sys₂.Λ 6 st₂.γ st₂.Dγ sys₂.rSys 1 w = 2 * (w 1).re) := by
  intro S_pt H₂
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hδ₀_lt1 : δ₀ < 1 := ord.lt_one_of_mem hδ₀
  let lam_succ₂ := H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩
  let γ₂ : ℝ := (S_pt.delta (sys₂.Λ ++ [lam_succ₂])) ^ (S_pt.T ^ (3 - 1))
  let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
  let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
  have hb2_pos : 0 < b₂ := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos hr₀_pos st₁.γ_pos) st₁.κ_pos) _)
  have hK1_mem : ord.ops.K_mu 1 ∈ ord.toConstantOrderUpToStage6.frakK :=
    ord.ops.K_mu_mem_frakK S (by rw [hS_q_eq]; omega)
  have hδ₆₂ : S_pt.δ₀ ≤ H₂.deltaSix :=
    hδ₀.2.trans (ord.hδ₀_le_deltaSix_frakK (ord.ops.K_mu 1) hK1_mem)
  have hin₂ := (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.2 rfl sys₂
    (sep_two_le_sub S hS_q_eq) hδ₆₂
  obtain ⟨hP65₂, _, _, res₂, hres2_r, _, _, _⟩ := hin₂.2 i₀₂ hi_succ₂ hcross₂
  have hδ'_pos₂ : 0 < S_pt.delta (sys₂.Λ ++ [lam_succ₂]) := S_pt.delta_pos _
  have hδ'_le₂ : S_pt.delta (sys₂.Λ ++ [lam_succ₂]) ≤ δ₀ :=
    deltaScale_le_self S_pt.one_le_T hδ₀.1.le hδ₀_lt1.le _
  have hγ₂_pos : 0 < γ₂ := pow_pos hδ'_pos₂ _
  have hγ₂_lt1 : γ₂ < 1 :=
    ((pow_le_of_le_one hδ'_pos₂.le (hδ'_le₂.trans hδ₀_lt1.le)
      (pow_ne_zero _ (Nat.ne_of_gt S_pt.one_le_T))).trans hδ'_le₂).trans_lt hδ₀_lt1
  have hD₂_pos : 0 < D₂ := mul_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hb2_pos) _)
    (Real.rpow_pos_of_pos hγ₂_pos _)
  have hD₂_le1 : D₂ ≤ 1 := by
    have h := hP65₂.Dγ_bounds
    dsimp only at h
    rw [hD2_eq] at h
    exact h.2.1.trans h.2.2
  have step12 :
      let s₁' : Cn 3 → ℝ := rescaledFnOf sys₂.Λ 6 γ₂ D₂ sys₂.rSys 0
      let s₂' : Cn 3 → ℝ := rescaledFnOf sys₂.Λ 6 γ₂ D₂ sys₂.rSys 1
      ∀ w ∈ polydiscR 3 2,
        s₁' w = 2 * (w 0).re + 4 * ‖w 1‖ ^ 4 + (1 / 36 : ℝ) * ‖w 2‖ ^ 6 ∧
        s₂' w = 2 * (w 1).re := by
    intro s₁' s₂' w hw
    have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
    have hγ₂_4_pos : 0 < Real.rpow γ₂ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hγ₂_pos _
    have hγ₂_4_le1 : Real.rpow γ₂ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one hγ₂_pos.le hγ₂_lt1.le (by norm_num)
    have hsc0 : phiMapOf sys₂.Λ γ₂ D₂ w 0 = (γ₂ : ℂ) * w 0 := by
      simp [phiMapOf, phiScaleOf, hsys2_Λ, Real.rpow_one]
    have hsc1 : phiMapOf sys₂.Λ γ₂ D₂ w 1 = (Real.rpow γ₂ (1 / 4 : ℝ) : ℂ) * w 1 := by
      simp [phiMapOf, phiScaleOf, hsys2_Λ]
    have hsc2 : phiMapOf sys₂.Λ γ₂ D₂ w 2 = (D₂ : ℂ) * w 2 := by
      simp [phiMapOf, phiScaleOf, hsys2_Λ]
    have hΦw : phiMapOf sys₂.Λ γ₂ D₂ w ∈ polydiscR 3 2 := by
      intro j
      fin_cases j
      · change ‖phiMapOf sys₂.Λ γ₂ D₂ w 0‖ < 2
        rw [hsc0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ₂_pos.le]
        calc γ₂ * ‖w 0‖ ≤ 1 * ‖w 0‖ := mul_le_mul_of_nonneg_right hγ₂_lt1.le (norm_nonneg _)
          _ = ‖w 0‖ := one_mul _
          _ < 2 := hw 0
      · change ‖phiMapOf sys₂.Λ γ₂ D₂ w 1‖ < 2
        rw [hsc1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ₂_4_pos.le]
        calc Real.rpow γ₂ (1 / 4 : ℝ) * ‖w 1‖
            ≤ 1 * ‖w 1‖ := mul_le_mul_of_nonneg_right hγ₂_4_le1 (norm_nonneg _)
          _ = ‖w 1‖ := one_mul _
          _ < 2 := hw 1
      · change ‖phiMapOf sys₂.Λ γ₂ D₂ w 2‖ < 2
        rw [hsc2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD₂_pos.le]
        calc D₂ * ‖w 2‖ ≤ 1 * ‖w 2‖ := mul_le_mul_of_nonneg_right hD₂_le1 (norm_nonneg _)
          _ = ‖w 2‖ := one_mul _
          _ < 2 := hw 2
    have hr0_Φ := (hsys2_r _ hΦw).1
    have hr1_Φ := (hsys2_r _ hΦw).2
    have htw0 : tildeWeightOf sys₂.Λ 6 (0 : Fin 3) = 1 := by rw [hsys2_Λ]; simp [tildeWeightOf]
    have htw1 : tildeWeightOf sys₂.Λ 6 (1 : Fin 3) = 4 := by rw [hsys2_Λ]; simp [tildeWeightOf]
    have hγ₂_4_pos' : 0 < γ₂ ^ (1 / 4 : ℝ) := hγ₂_4_pos
    have hγ_pow4 : (γ₂ ^ (1 / 4 : ℝ)) ^ 4 = γ₂ := by
      rw [← Real.rpow_natCast (γ₂ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hγ₂_pos.le]
      norm_num
    have hD2_6 : D₂ ^ 6 = (36 * b₂)⁻¹ * γ₂ := by
      dsimp only [D₂]
      rw [mul_pow]
      simp only [hrp]
      have h1 : ((36 * b₂) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = (36 * b₂)⁻¹ := by
        rw [← Real.rpow_natCast ((36 * b₂) ^ (-(1 / 6 : ℝ))) 6,
          ← Real.rpow_mul (mul_pos (by norm_num) hb2_pos).le]
        norm_num
        rw [Real.rpow_neg_one]
        ring
      have h2 : (γ₂ ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = γ₂ := by
        rw [← Real.rpow_natCast (γ₂ ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hγ₂_pos.le]
        norm_num
      rw [h1, h2]
    constructor
    · dsimp only [s₁', rescaledFnOf]
      rw [htw0, div_one, hrp, Real.rpow_neg_one, hr0_Φ, hsc0, hsc1, hsc2]
      simp only [hrp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ₂_4_pos'.le,
        Real.norm_of_nonneg hD₂_pos.le, mul_pow]
      rw [hγ_pow4, hD2_6]
      have h_re0 : γ₂⁻¹ * (2 * (γ₂ * (w 0).re)) = 2 * (w 0).re := by
        field_simp [hγ₂_pos.ne']
      have h_w1 : γ₂⁻¹ * (4 * (γ₂ * ‖w 1‖ ^ 4)) = 4 * ‖w 1‖ ^ 4 := by
        field_simp [hγ₂_pos.ne']
      have h_w2 : γ₂⁻¹ * (1 / 8 * (ord.r₀ * st₁.γ * st₁.κ) ^ (1 / 2 : ℝ) *
          ((36 * b₂)⁻¹ * γ₂ * ‖w 2‖ ^ 6)) = (1 / 36 : ℝ) * ‖w 2‖ ^ 6 := by
        change γ₂⁻¹ * (b₂ * ((36 * b₂)⁻¹ * γ₂ * ‖w 2‖ ^ 6)) = (1 / 36 : ℝ) * ‖w 2‖ ^ 6
        field_simp [hγ₂_pos.ne', hb2_pos.ne']
      rw [mul_add, mul_add, h_re0, h_w1, h_w2]
    · dsimp only [s₂', rescaledFnOf]
      rw [htw1, hr1_Φ, hsc1]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [hrp]
      calc γ₂ ^ (-(1 / 4 : ℝ)) * (2 * (γ₂ ^ (1 / 4 : ℝ) * (w 1).re))
          = 2 * (γ₂ ^ (-(1 / 4 : ℝ)) * γ₂ ^ (1 / 4 : ℝ)) * (w 1).re := by ring
        _ = 2 * 1 * (w 1).re := by rw [← Real.rpow_add hγ₂_pos, neg_add_cancel, Real.rpow_zero]
        _ = 2 * (w 1).re := by ring
  let θ₂ : Cn 3 := Cn.mk ![0, 0, 1]
  let Lθ₂ : VField 3 := VField.ofCoeff fun k w =>
    if k = 0 then -(1 / 12 : ℂ) * (w 2) ^ 2 * (conj (w 2)) ^ 3
    else if k = 1 then 0 else 1
  let s₁' : Cn 3 → ℝ := rescaledFnOf sys₂.Λ 6 γ₂ D₂ sys₂.rSys 0
  let s₂' : Cn 3 → ℝ := rescaledFnOf sys₂.Λ 6 γ₂ D₂ sys₂.rSys 1
  let L'₂ : Fin 3 → VField 3 := rescaledFieldOf sys₂.Λ 6 γ₂ D₂ sys₂.L
  have hev_s1' : ∀ w ∈ polydiscR 3 2,
      s₁' w = 2 * (w 0).re + 4 * ‖w 1‖ ^ 4 + (1 / 36 : ℝ) * ‖w 2‖ ^ 6 :=
    fun w hw => (step12 w hw).1
  have hev_s2' : ∀ w ∈ polydiscR 3 2, s₂' w = 2 * (w 1).re :=
    fun w hw => (step12 w hw).2
  have hLθ2_smooth : ContDiffOn ℝ ∞ Lθ₂ (polydiscR 3 (1 / 2)) := by
    rw [contDiffOn_piLp (𝕜 := ℝ) 2]
    intro k
    have hproj2 : ContDiffOn ℝ ∞ (fun w : Cn 3 => w 2) (polydiscR 3 (1 / 2)) :=
      ((EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    have hconj2 : ContDiffOn ℝ ∞ (fun w : Cn 3 => conj (w 2)) (polydiscR 3 (1 / 2)) :=
      Complex.conjCLE.contDiff.contDiffOn.comp hproj2 (Set.mapsTo_univ _ _)
    fin_cases k
    · exact ((contDiffOn_const.mul (hproj2.pow 2)).mul (hconj2.pow 3))
    · exact contDiffOn_const
    · exact contDiffOn_const
  have step13 :
      ContDiffOn ℝ ∞ Lθ₂ (polydiscR 3 (1 / 2)) ∧
      (∀ s : Fin 3, 2 ≤ s.val → ∀ w ∈ polydiscR 3 (1 / 2), Lθ₂.coeff s w = θ₂ s) ∧
      (∀ w ∈ polydiscR 3 (1 / 2),
        Lθ₂.apply (cplx s₁') w = 0 ∧ Lθ₂.apply (cplx s₂') w = 0) ∧
      (∀ (k : Fin 3) (α β : Fin 3 → ℕ), ∀ w ∈ polydiscR 3 (1 / 2),
        ‖wirt α β (Lθ₂.coeff k) w‖ ≤ 2) ∧
      Lθ₂.coeff 0 0 = 0 := by
    refine ⟨hLθ2_smooth, ?_, ?_, ?_, ?_⟩
    · intro s hs w _
      obtain rfl : s = 2 := Fin.ext (by omega)
      rfl
    · intro w hw
      have hw2 : w ∈ polydiscR 3 2 := polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hw
      have hL1 : Lθ₂ w 1 = 0 := rfl
      have hL2 : Lθ₂ w 2 = 1 := rfl
      constructor
      · have hev : cplx s₁' =ᶠ[𝓝 w]
            cplx (fun z : Cn 3 => 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (1 / 36 : ℝ) * ‖z 2‖ ^ 6) := by
          filter_upwards [(isOpen_polydiscR 2).mem_nhds hw2] with z hz
          simp only [cplx, hev_s1' z hz]
        rw [vfield_apply_congr Lθ₂ hev, VField.apply_def, Fin.sum_univ_three]
        rw [dz_modelR 4 (1 / 36) 0 w, dz_modelR 4 (1 / 36) 1 w, dz_modelR 4 (1 / 36) 2 w]
        rw [hL1, hL2]
        have hL0 : Lθ₂ w 0 = -(1 / 12 : ℂ) * (w 2) ^ 2 * (conj (w 2)) ^ 3 := rfl
        rw [hL0]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, zero_mul, add_zero, one_mul]
        push_cast; ring
      · have hev : cplx s₂' =ᶠ[𝓝 w] cplx (fun z : Cn 3 => 2 * (z 1).re) := by
          filter_upwards [(isOpen_polydiscR 2).mem_nhds hw2] with z hz
          simp only [cplx, hev_s2' z hz]
        have h2re : cplx (fun z : Cn 3 => 2 * (z 1).re) =
            fun z => (2 : ℂ) * cplx (fun y : Cn 3 => (y 1).re) z := by
          funext z; simp [cplx]
        have hd_re : DifferentiableAt ℝ (cplx fun y : Cn 3 => (y 1).re) w :=
          (Complex.ofRealCLM.differentiableAt.comp w
            (Complex.reCLM.differentiableAt.comp w
              ((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt))
        rw [vfield_apply_congr Lθ₂ hev, h2re, VField.apply_def, Fin.sum_univ_three,
          dz_const_mul' (2 : ℂ) hd_re 0, dz_const_mul' (2 : ℂ) hd_re 1, dz_const_mul' (2 : ℂ) hd_re 2,
          dz_re_coord 0 1 w, dz_re_coord 1 1 w, dz_re_coord 2 1 w, hL1, hL2]
        simp
    · intro k α β w hw
      have heq_fn : (fun (k' : Fin 3) (z : Cn 3) =>
          if k' = 0 then -(1 / 12 : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 3 else if k' = 1 then 0 else 1) =
          (fun (k' : Fin 3) (z : Cn 3) =>
          if k' = 0 then -(1 / 12 : ℂ) * (z 2) ^ 2 * (conj (z 2)) ^ 3 else if k' = 2 then 1 else 0) := by
        funext k' z; fin_cases k' <;> rfl
      change ‖wirt α β (VField.coeff (VField.ofCoeff _) k) w‖ ≤ 2
      rw [heq_fn]
      exact norm_wirt_Ltheta2_coeff_le k α β hw
    · change (if (0 : Fin 3) = 0 then -(1 / 12 : ℂ) * ((0 : Cn 3) 2) ^ 2 * (conj ((0 : Cn 3) 2)) ^ 3
        else if (0 : Fin 3) = 1 then 0 else 1) = 0
      simp
  let w_θ₂ : C84.Word 3 := [(2, false), (2, false), (2, true), (2, true), (2, false), (2, true)]
  have hddbar_s1' : ∀ w ∈ polydiscR 3 2,
      CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) w =
        (1 / 4 : ℂ) * (w 2) ^ 2 * (conj (w 2)) ^ 2 := by
    intro w hw
    have hcongr : ∀ ζ ∈ polydiscR 3 2,
        cplx s₁' ζ = cplx (fun z : Cn 3 => 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (1 / 36 : ℝ) * ‖z 2‖ ^ 6) ζ :=
      fun ζ hζ => by simp only [cplx, hev_s1' ζ hζ]
    rw [ddbar_ofHol_ofBar_congr (isOpen_polydiscR 2) hcongr Lθ₂ Lθ₂ hw,
      CVField.ddbar_ofHol_ofBar, leviAt_modelR 4 (1 / 36) w (Lθ₂ w) (Lθ₂ w)]
    have hL1 : Lθ₂ w 1 = 0 := rfl
    have hL2 : Lθ₂ w 2 = 1 := rfl
    rw [hL1, hL2]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one,
      map_one, mul_zero, map_zero, zero_add]
    ring
  have happlyBar1_s1' : ∀ w ∈ polydiscR 3 2,
      Lθ₂.applyBar (fun y => CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) y) w =
        (1 / 2 : ℂ) * (w 2) ^ 2 * conj (w 2) := by
    intro w hw
    have hev : (fun y => CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) y) =ᶠ[𝓝 w]
        fun y : Cn 3 => (1 / 4 : ℂ) * (y 2) ^ 2 * (conj (y 2)) ^ 2 := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds hw] with y hy
      exact hddbar_s1' y hy
    rw [vfield_applyBar_congr Lθ₂ hev, VField.applyBar_def, Fin.sum_univ_three]
    have hproj2 : DifferentiableAt ℝ (fun y : Cn 3 => y 2) w :=
      ((EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    have hconj2 : DifferentiableAt ℝ (fun y : Cn 3 => conj (y 2)) w :=
      Complex.conjCLE.differentiableAt.comp w hproj2
    have hprod2a : DifferentiableAt ℝ (fun y : Cn 3 => (1 / 4 : ℂ) * (y 2) ^ 2) w :=
      (differentiableAt_const _).mul (hproj2.pow 2)
    have hprod2b : DifferentiableAt ℝ (fun y : Cn 3 => (conj (y 2)) ^ 2) w := hconj2.pow 2
    have hdzbar_mul : ∀ j : Fin 3,
        dzbar j (fun y : Cn 3 => (1 / 4 : ℂ) * (y 2) ^ 2 * (conj (y 2)) ^ 2) w =
          if j = 2 then (1 / 2 : ℂ) * (w 2) ^ 2 * conj (w 2) else 0 := fun j => by
      rw [dzbar_mul hprod2a hprod2b j, dzbar_const_mul' (1 / 4 : ℂ) (show DifferentiableAt ℝ (fun y : Cn 3 => (y 2) ^ 2) w from hproj2.pow 2) j,
        dzbar_pow_two' hproj2 j, dzbar_coord, dzbar_pow_two' hconj2 j, dzbar_conj_coord]
      fin_cases j <;> (simp; try ring)
    rw [hdzbar_mul 0, hdzbar_mul 1, hdzbar_mul 2]
    have hL1 : Lθ₂ w 1 = 0 := rfl
    have hL2 : Lθ₂ w 2 = 1 := rfl
    rw [hL1, hL2]
    simp
  have happlyBar2_s1' : ∀ w ∈ polydiscR 3 2,
      Lθ₂.applyBar (fun y => Lθ₂.applyBar (fun x =>
          CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) x) y) w =
        (1 / 2 : ℂ) * (w 2) ^ 2 := by
    intro w hw
    have hev : (fun y => Lθ₂.applyBar (fun x =>
          CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) x) y) =ᶠ[𝓝 w]
        fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2 * conj (y 2) := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds hw] with y hy
      exact happlyBar1_s1' y hy
    rw [vfield_applyBar_congr Lθ₂ hev, VField.applyBar_def, Fin.sum_univ_three]
    have hproj2 : DifferentiableAt ℝ (fun y : Cn 3 => y 2) w :=
      ((EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    have hconj2 : DifferentiableAt ℝ (fun y : Cn 3 => conj (y 2)) w :=
      Complex.conjCLE.differentiableAt.comp w hproj2
    have hprod2a : DifferentiableAt ℝ (fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2) w :=
      (differentiableAt_const _).mul (hproj2.pow 2)
    have hdzbar_mul : ∀ j : Fin 3,
        dzbar j (fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2 * conj (y 2)) w =
          if j = 2 then (1 / 2 : ℂ) * (w 2) ^ 2 else 0 := fun j => by
      rw [dzbar_mul hprod2a hconj2 j, dzbar_const_mul' (1 / 2 : ℂ) (show DifferentiableAt ℝ (fun y : Cn 3 => (y 2) ^ 2) w from hproj2.pow 2) j,
        dzbar_pow_two' hproj2 j, dzbar_coord, dzbar_conj_coord]
      fin_cases j <;> simp
    rw [hdzbar_mul 0, hdzbar_mul 1, hdzbar_mul 2]
    have hL1 : Lθ₂ w 1 = 0 := rfl
    have hL2 : Lθ₂ w 2 = 1 := rfl
    rw [hL1, hL2]
    simp
  have happlyHol1_s1' : ∀ w ∈ polydiscR 3 2,
      Lθ₂.apply (fun y => Lθ₂.applyBar (fun z => Lθ₂.applyBar (fun x =>
          CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) x) z) y) w = w 2 := by
    intro w hw
    have hev : (fun y => Lθ₂.applyBar (fun z => Lθ₂.applyBar (fun x =>
          CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) x) z) y) =ᶠ[𝓝 w]
        fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2 := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds hw] with y hy
      exact happlyBar2_s1' y hy
    rw [vfield_apply_congr Lθ₂ hev, VField.apply_def, Fin.sum_univ_three]
    have hproj2 : DifferentiableAt ℝ (fun y : Cn 3 => y 2) w :=
      ((EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    have h0 : dz 0 (fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2) w = 0 := by
      rw [dz_const_mul' (1 / 2 : ℂ) (show DifferentiableAt ℝ (fun y : Cn 3 => (y 2) ^ 2) w from hproj2.pow 2) 0, dz_pow_two' hproj2 0, dz_coord]; simp
    have h1 : dz 1 (fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2) w = 0 := by
      rw [dz_const_mul' (1 / 2 : ℂ) (show DifferentiableAt ℝ (fun y : Cn 3 => (y 2) ^ 2) w from hproj2.pow 2) 1, dz_pow_two' hproj2 1, dz_coord]; simp
    have h2 : dz 2 (fun y : Cn 3 => (1 / 2 : ℂ) * (y 2) ^ 2) w = w 2 := by
      rw [dz_const_mul' (1 / 2 : ℂ) (show DifferentiableAt ℝ (fun y : Cn 3 => (y 2) ^ 2) w from hproj2.pow 2) 2, dz_pow_two' hproj2 2, dz_coord]; simp
    rw [h0, h1, h2]
    have hL1 : Lθ₂ w 1 = 0 := rfl
    have hL2 : Lθ₂ w 2 = 1 := rfl
    rw [hL1, hL2]
    simp
  have hsNext_eq2 : ∀ w ∈ polydiscR 3 2,
      auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false w = (w 2).re := by
    intro w hw
    dsimp only [auxFnNextOf, C84.realPartChoice]
    have hreal : C84.Word.realize (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂.tail =
        [CVField.ofHol Lθ₂, CVField.ofBar Lθ₂, CVField.ofBar Lθ₂, CVField.ofHol Lθ₂, CVField.ofBar Lθ₂] := by
      simp [w_θ₂, sharpFieldOf]
    rw [hreal, C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_pair, CVField.apply_ofHol, CVField.apply_ofBar, CVField.apply_ofBar,
      happlyHol1_s1' w hw]
    simp
  have heval_w2_zero : C84.evalListDdbar (cplx s₁') (C84.Word.realize (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂) 0 = 1 := by
    have hreal : C84.Word.realize (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ =
        [CVField.ofHol Lθ₂, CVField.ofHol Lθ₂, CVField.ofBar Lθ₂, CVField.ofBar Lθ₂,
          CVField.ofHol Lθ₂, CVField.ofBar Lθ₂] := by
      simp [w_θ₂, sharpFieldOf]
    rw [hreal, C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_cons_of_two_le _ _ (by simp),
      C84.evalListDdbar_pair, CVField.apply_ofHol, CVField.apply_ofHol,
      CVField.apply_ofBar, CVField.apply_ofBar]
    have hev : (fun y => Lθ₂.apply (fun z => Lθ₂.applyBar (fun u => Lθ₂.applyBar (fun x =>
          CVField.ddbar (cplx s₁') (CVField.ofHol Lθ₂) (CVField.ofBar Lθ₂) x) u) z) y) =ᶠ[𝓝 (0 : Cn 3)]
        fun y : Cn 3 => y 2 := by
      filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with y hy
      exact happlyHol1_s1' y hy
    rw [vfield_apply_congr Lθ₂ hev, VField.apply_def, Fin.sum_univ_three,
      dz_coord, dz_coord, dz_coord]
    have hL1 : Lθ₂ 0 1 = 0 := rfl
    have hL2 : Lθ₂ 0 2 = 1 := rfl
    rw [hL1, hL2]
    simp
  have step14 :
      2 ≤ w_θ₂.length ∧
      w_θ₂.IsRangeWord (0 + 1) 2 ∧
      w_θ₂.IsOrdered ∧
      (1 ≤ w_θ₂.countIdx ⟨2, by omega⟩ ∧
        (∑ μ : Fin 3, if 0 + 1 ≤ μ.val ∧ μ.val ≤ 2 then
          (w_θ₂.countIdx μ : ℝ) / (sys₂.Λ ++ [6]).getD μ.val 0 else 0) = 1) ∧
      (1 : ℝ) ≤ ‖C84.evalListDdbar (cplx s₁') (C84.Word.realize (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂) 0‖ := by
    refine ⟨by simp [w_θ₂], ⟨by simp [w_θ₂], fun x hx => ?_⟩, ?_, ⟨by simp [w_θ₂, C84.Word.countIdx], ?_⟩, ?_⟩
    · simp only [w_θ₂, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [w_θ₂, C84.Word.IsOrdered]
    · rw [Fin.sum_univ_three]
      simp [w_θ₂, C84.Word.countIdx, hsys2_Λ]
    · rw [heval_w2_zero, norm_one]
  let vIdx2 : Fin 3 := ⟨2, by omega⟩
  have hG2_eq : ∀ A : Matrix {i : Fin 3 // vIdx2 ≤ i} {i : Fin 3 // vIdx2 ≤ i} ℂ,
      A = 1 → tailLinear vIdx2 A ∘ coordShear vIdx2 (2 : ℂ) (0 : Cn 3 → ℂ) = diagLinear ![1, 1, 2] := by
    intro A hA
    subst hA
    funext z
    ext j
    fin_cases j <;> simp [coordShear, diagLinear, vIdx2]
  have hGInv2_eq :
      coordShearInv vIdx2 (2 : ℂ) (0 : Cn 3 → ℂ) ∘
        tailLinear vIdx2 (1 : Matrix {i : Fin 3 // vIdx2 ≤ i} {i : Fin 3 // vIdx2 ≤ i} ℂ) =
      diagLinear ![1, 1, (2 : ℂ)⁻¹] := by
    funext z
    ext j
    fin_cases j <;> simp [coordShearInv, diagLinear, vIdx2]
  let γ₂_H : ℝ := (S_pt.delta (H₂.Λ ++ [H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩])) ^ (S_pt.T ^ (3 - 1))
  have hD2_H : H₂.DReal γ₂_H = D₂ := hD2_eq
  have hs1_eq_H : rescaledFnOf H₂.Λ (H₂.candLam i₀₂) γ₂_H (H₂.DReal γ₂_H) H₂.rSys 0 = s₁' := by
    dsimp only [s₁']
    rw [hlam2_eq, hD2_H]
    rfl
  let st₂ : thm73Setting S_pt (ord.ops.K_mu 1).B 0 2 2 2 sys₂.toApproxBoundarySystemOnR :=
    { hR₀ := ⟨by norm_num, le_rfl⟩
      hR := ⟨by norm_num, le_rfl⟩
      hv_le := sep_two_le_sub S hS_q_eq
      hψ_closed := sys₂.mapsTo_closed
      c_Pi := (ord.ops.K_mu 1).c_Pi
      hc_Pi := ⟨(ord.ops.K_mu 1).c_Pi_pos, (ord.ops.K_mu 1).c_Pi_le_one⟩
      hPi_ge := sys₂.record_ge
      c_piv := (ord.ops.K_mu 1).c_piv
      hc_piv_pos := (ord.ops.K_mu 1).c_piv_pos
      hpiv := sys₂.pivots_ge
      lam_next := 6
      lam_succ := lam_succ₂
      hΛ_ext_mem := by rw [← hlam2_eq]; exact hcross₂.2.2.1
      hΛ_prime_mem := hcross₂.2.2.2.1
      hlam_ge_prev := by rw [← hlam2_eq]; exact hcross₂.2.2.2.2.1
      hlam_ge_two := by norm_num
      hlam_le_T0v := by rw [← hlam2_eq]; exact hcross₂.2.2.2.2.2.2.1
      hlam_lt_succ := by rw [← hlam2_eq]; exact hcross₂.2.2.2.2.2.2.2.1
      hlam_succ_le_T := hcross₂.2.2.2.2.2.2.2.2.1
      Dγ := D₂
      hDγ_lower := by
        have h := hP65₂.Dγ_bounds
        dsimp only at h
        rw [hD2_H, hlam2_eq] at h
        exact h.1
      hDγ_upper := by
        have h := hP65₂.Dγ_bounds
        dsimp only at h
        rw [hD2_H] at h
        exact h.2.1
      K' := (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose
      hK'_mono := (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.1.1
      hK'0 := (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.1.2
      hS1_s := fun i hi α β w hw => by
        have hb := hP65₂.bound_s i hi α β w hw
        dsimp only at hb
        rwa [hlam2_eq, hD2_H] at hb
      hS1_b := fun j k hj1 hjlt α β w hw => by
        have hb := hP65₂.bound_b j k hj1 hjlt α β w hw
        dsimp only at hb
        rwa [hlam2_eq, hD2_H] at hb
      hS2_P1 := by
        refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
        · change s₁' 0 = 0
          have hz0 := hev_s1' 0 (zero_mem_polydiscR (by norm_num))
          simpa using hz0
        · change dz 0 (cplx s₁') 0 = 1
          have hev : cplx s₁' =ᶠ[𝓝 (0 : Cn 3)]
              cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + 4 * ‖ζ 1‖ ^ 4 + (1 / 36 : ℝ) * ‖ζ 2‖ ^ 6) := by
            filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with ζ hζ
            simp only [cplx, hev_s1' ζ hζ]
          rw [dz_congr_of_eventuallyEq hev 0]
          simpa using dz_modelR 4 (1 / 36) 0 0
        · intro α hα1 _ hα0
          change wirt α 0 (cplx s₁') 0 = 0
          have hev : cplx s₁' =ᶠ[𝓝 (0 : Cn 3)]
              cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + 4 * ‖ζ 1‖ ^ 4 + (1 / 36 : ℝ) * ‖ζ 2‖ ^ 6) := by
            filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with ζ hζ
            simp only [cplx, hev_s1' ζ hζ]
          rw [wirt_congr_of_eventuallyEq α 0 hev, wirt_modelR_zero 4 (1 / 36) α 0]
          have ha0 : α 0 = 0 := hα0 0 le_rfl
          have hne1 : unitMidx (0 : Fin 3) ≠ α := fun h => by
            have := congrFun h 0; simp [unitMidx] at this; omega
          have hne2 : unitMidx (0 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 0; simp [unitMidx] at this
          have hne3 : 2 • unitMidx (1 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 1; simp [unitMidx] at this
          have hne4 : 3 • unitMidx (2 : Fin 3) ≠ (0 : Fin 3 → ℕ) := fun h => by
            have := congrFun h 2; simp [unitMidx] at this
          simp only [hne1, hne2, hne3, hne4, false_and, and_false, ↓reduceIte, mul_zero, add_zero, zero_mul]
      hS2_P2 := fun j hj1 hj0 => by omega
      hS3 := fun i hi1 hilt => by
        obtain rfl : i = 1 := Fin.ext (by omega)
        have hev : cplx (rescaledFnOf sys₂.Λ 6
              ((S_pt.delta (sys₂.Λ ++ [lam_succ₂])) ^ (S_pt.T ^ (3 - 1))) D₂ sys₂.rSys 1) =ᶠ[𝓝 (0 : Cn 3)]
            cplx (fun w : Cn 3 => 2 * (w 1).re) := by
          filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with w hw
          exact congrArg Complex.ofReal (hev_s2' w hw)
        have hdp := dz_and_pj_two_re3 S.T 1
        refine ⟨?_, ?_⟩
        · rw [dz_congr_of_eventuallyEq hev 1]
          exact hdp.1
        · intro α hα1 hαT hα0
          rw [wirt_congr_of_eventuallyEq α 0 hev]
          exact hdp.2 α hα1 hαT hα0
      hS4_levi := fun k hk1 hk0 => by omega
      hS4_det := by
        simp only [leviSubmatrix_det_zero, norm_one]
        exact inv_le_one_of_one_le₀ (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.1.2
      hS5_tang := fun i k hi1 hilt hk hki w hw => by
        have ht := hP65₂.cl_ix_tang i k hi1 hilt hk hki w hw
        rwa [hlam2_eq, hD2_H] at ht
      hS5_orth := fun i j hj1 hj0 => by omega
      hS6_amp := fun k hk1 hklt => by
        have ha := (hP65₂.cl_xi_delta k hk1 hklt).1
        dsimp only at ha
        rwa [hlam2_eq, hD2_H] at ha
      hS6_xii := fun k hk1 hklt w hw => by
        have hx := hP65₂.cl_xii k hk1 hklt w hw
        rwa [hlam2_eq, hD2_H] at hx
      hS8_s := fun i hi α β => by
        have hj := hP65₂.jet_6_28 i hi α β
        dsimp only at hj
        rwa [hlam2_eq, hD2_H] at hj
      hS8_b := fun j k hj1 hjlt α β => by
        have hj := hP65₂.jet_6_29 j k hj1 hjlt α β
        dsimp only at hj
        rwa [hlam2_eq, hD2_H] at hj
      hS10 := by
        have hpsc := res₂.s10_psc
        rw [hres2_r] at hpsc
        change LeviPscOn (rescaledFnOf H₂.Λ (H₂.candLam i₀₂) γ₂_H (H₂.DReal γ₂_H) H₂.rSys 0) (unitPolydisc 3) at hpsc
        rw [hs1_eq_H] at hpsc
        exact hpsc
      c72 := 1
      hc72_pos := zero_lt_one
      ρ₀ := 1 / 4
      hρ₀ := ⟨by norm_num, by norm_num⟩
      U_θ := polydiscR 3 (1 / 2)
      hU_θ_open := isOpen_polydiscR (1 / 2)
      hU_θ_sub := polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hρ₀_sub_U_θ := fun _ hz j => lt_of_le_of_lt (hz j) (by norm_num)
      K'' := fun _ => 2
      hK''_pos := fun _ => by norm_num
      θ := θ₂
      hθ_head := fun j hj => by
        fin_cases j
        · rfl
        · rfl
        · simp at hj
      hθ_norm := by
        simp [θ₂, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      Lθ := Lθ₂
      hLθ_smooth := step13.1
      hLθ_tail := step13.2.1
      hLθ_tang := fun i hi w hw => by
        rcases hi with hi0 | ⟨hi1, hilt⟩
        · obtain rfl : i = 0 := Fin.ext hi0
          exact (step13.2.2.1 w hw).1
        · obtain rfl : i = 1 := Fin.ext (by omega)
          exact (step13.2.2.1 w hw).2
      hLθ_orth := fun j hj1 hj0 => by omega
      hLθ_bound := step13.2.2.2.1
      hLθ_a0 := step13.2.2.2.2
      hLθ_head_zero := fun _ k hk => by
        have hk0 : Lθ₂.coeff k 0 = 0 := by
          fin_cases k
          · exact step13.2.2.2.2
          · rfl
          · simp at hk
        rw [hk0, norm_zero]
        exact mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg (S_pt.delta_pos _).le (pow_nonneg (S_pt.delta_pos _).le _)) _)
      w_θ := w_θ₂
      hw_θ_len := step14.1
      hw_θ_range := step14.2.1
      hw_θ_ord := step14.2.2.1
      hw_θ_wt := step14.2.2.2.1
      hw_θ_amp := step14.2.2.2.2
      A := 1
      AInv := 1
      hA_mul_inv := by simp
      hAInv_mul := by simp
      hA_col := fun s => by
        rcases s with ⟨s, hs⟩
        fin_cases s
        · simp at hs
        · simp at hs
        · simp [θ₂]
      hA_entry := fun i j => by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      hAInv_entry := fun i j => by
        have h1 : ‖(1 : Matrix _ _ ℂ) i j‖ ≤ 1 := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        have hsq : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
        have hfact : (((3 - 1).factorial : ℝ) * Real.sqrt ((3 : ℕ) : ℝ)) = 2 * Real.sqrt 3 := by norm_num
        linarith
      hA_det := by
        simp only [Matrix.det_one, norm_one]
        rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
        rw [Real.le_sqrt zero_le_one (by norm_num)]
        norm_num
      h_l2_lam := fun h => by simp [w_θ₂] at h
      c_l2 := 1
      hc_l2_pos := zero_lt_one
      h_lgt2_lam := fun _ => by norm_num
      useIm_θ := false
      h_lgt2_piv := fun _ => by
        have hev : cplx (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false) =ᶠ[𝓝 (0 : Cn 3)]
            cplx (fun w : Cn 3 => (w 2).re) := by
          filter_upwards [(isOpen_polydiscR 2).mem_nhds (zero_mem_polydiscR (by norm_num))] with w hw
          simp only [cplx, hsNext_eq2 w hw]
        change (1 : ℝ) / 2 ≤ ‖Lθ₂.apply (cplx (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false)) 0‖
        rw [vfield_apply_congr Lθ₂ hev, VField.apply_def, Fin.sum_univ_three]
        rw [dz_re_coord, dz_re_coord, dz_re_coord]
        have hL1 : Lθ₂ 0 1 = 0 := rfl
        have hL2 : Lθ₂ 0 2 = 1 := rfl
        rw [hL1, hL2]
        simp
      chiDiag := 2
      hchiDiag_ne := by norm_num
      c_chi := 2
      hc_chi_pos := by norm_num
      hchiDiag_ge := by norm_num
      chiShear := 0
      hchiShear_poly := isHolPolyFn_zero
      hchiShear_zero := rfl
      hchiShear_strict := fun _ _ _ => rfl
      hchiShear_deg := fun ν _ => by
        rw [show (0 : Cn 3 → ℂ) = fun z => (0 : ℂ) * (1 : Cn 3 → ℂ) z from by funext z; simp,
          wirt_const_mul]
        simp
      h_l2_norm := fun h => by simp [w_θ₂] at h
      h_lgt2_norm := fun _ => by
        have heq_G : ∀ w ∈ polydiscR 3 (1 / 2),
            (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false ∘
              (tailLinear vIdx2 1 ∘ coordShear vIdx2 (2 : ℂ) 0)) w = 2 * (w 2).re := by
          intro w hw
          rw [Function.comp_apply, hG2_eq 1 rfl]
          have hGw : diagLinear ![1, 1, 2] w ∈ polydiscR 3 2 := by
            intro j
            fin_cases j <;> simp [diagLinear] <;> linarith [hw 0, hw 1, hw 2]
          rw [hsNext_eq2 _ hGw]
          simp [diagLinear]
        have hev : cplx (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false ∘
              (tailLinear vIdx2 1 ∘ coordShear vIdx2 (2 : ℂ) 0)) =ᶠ[𝓝 (0 : Cn 3)]
            cplx (fun w : Cn 3 => 2 * (w 2).re) := by
          filter_upwards [(isOpen_polydiscR (1 / 2)).mem_nhds (zero_mem_polydiscR (by norm_num))] with w hw
          simp only [cplx, heq_G w hw]
        have hdp := dz_and_pj_two_re3 S.T 2
        constructor
        · change dz 2 (cplx (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false ∘
              (tailLinear vIdx2 1 ∘ coordShear vIdx2 (2 : ℂ) 0))) 0 = 1
          rw [dz_congr_of_eventuallyEq hev 2]
          exact hdp.1
        · intro α hα1 hαT hα0
          change wirt α 0 (cplx (auxFnNextOf s₁' (sharpFieldOf 2 L'₂ Lθ₂) w_θ₂ false ∘
              (tailLinear vIdx2 1 ∘ coordShear vIdx2 (2 : ℂ) 0))) 0 = 0
          rw [wirt_congr_of_eventuallyEq α 0 hev]
          exact hdp.2 α hα1 hαT hα0
      C_Gchi := 12
      hC_Gchi_ge := by norm_num
      hG_CTnorm := by
        dsimp only
        rw [show (⟨2, _⟩ : Fin 3) = vIdx2 from rfl, hG2_eq 1 rfl]
        change CTnorm S.T (closedPolydiscR 3 2) (diagLinear ![1, 1, 2]) ≤ 12 / (3 : ℝ)
        have hct := CTnorm_diagLinear_le S.T ![1, 1, 2]
        have hmax : (2 : ℝ) * max ‖(1 : ℂ)‖ (max ‖(1 : ℂ)‖ ‖(2 : ℂ)‖) = 12 / (3 : ℝ) := by
          norm_num
        exact hct.trans_eq hmax
      C_GInv := 2
      hC_GInv_pos := by norm_num
      hGInv_CTnorm := by
        dsimp only
        rw [show (⟨2, _⟩ : Fin 3) = vIdx2 from rfl, hGInv2_eq]
        change CTnorm S.T (closedPolydiscR 3 2) (diagLinear ![1, 1, (2 : ℂ)⁻¹]) ≤ 2
        have hct := CTnorm_diagLinear_le S.T ![1, 1, (2 : ℂ)⁻¹]
        have hmax : (2 : ℝ) * max ‖(1 : ℂ)‖ (max ‖(1 : ℂ)‖ ‖(2 : ℂ)⁻¹‖) = 2 := by
          norm_num
        exact hct.trans_eq hmax
      ρ₃ := 1 / 48
      hρ₃_pos := by norm_num
      hρ₃_le := by norm_num
      hρ₃_levi_old := fun k hk1 hk0 => by omega
      hρ₃_levi_l2 := fun h => by simp [w_θ₂] at h
      hρ₃_det_lgt2 := fun _ z _ => by
        dsimp only
        simp only [leviSubmatrix_det_zero, norm_one]
        have hinv : ((W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose 0)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose_spec.1.2
        calc (2 : ℝ)⁻¹ * ((W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose 0)⁻¹
            ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ ≤ 1 := by norm_num
      hρ₃_det_l2 := fun h => by simp [w_θ₂] at h }
  refine ⟨st₂, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
    fun _ => le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_,
    fun w hw => step12 w hw⟩
  · change w_θ₂.length = 6; simp [w_θ₂]
  · change (if w_θ₂.length = 2 then 0 + 1 else 0) = 0; simp [w_θ₂]
  · intro w hw
    exact hsNext_eq2 w (polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hw)
  · intro z
    change (tailLinear vIdx2 1 ∘ coordShear vIdx2 (2 : ℂ) 0) z = _
    rw [hG2_eq 1 rfl]
    ext j
    fin_cases j <;> simp [diagLinear]

private theorem sepRun_step16
    (S : standing 3)
    (hST : S.T = 22)
    (ord : constantOrder S)
    (hord_step : ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
      {p v : ℕ} {sys : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)) p v},
      1 ≤ v → v ≤ 2 →
      ∀ (st : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu (v - 1)).B p v 2 2 sys.toApproxBoundarySystemOnR),
        (∀ m, st.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu (v - 1))).choose m) →
        (∀ m, st.K'' m ≤ 2) →
        1 ≤ st.c72 →
        1 ≤ st.c_l2 →
        st.C_Gchi ≤ 12 →
        st.C_GInv ≤ 2 →
        (1 / 48 : ℝ) ≤ st.ρ₃ →
        2 ≤ st.c_chi →
        st.κ = ((1 / 48 : ℝ) / 2) ^ S.T →
        ∃ sys_next : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu v) st.pPlus (v + 1),
          sys_next.toApproxSystemData = st.newSysData ∧
          sys_next.Λ = st.Λ_ext ∧
          sys_next.ψ = st.ψNext ∧
          sys_next.Pi = st.PiNext)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₂ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1) 0 2)
    (hsys2_Λ : sys₂.Λ = [1, 4])
    (st₂ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1).B 0 2 2 2 sys₂.toApproxBoundarySystemOnR)
    (hst2_lam : st₂.lam_next = 6)
    (hst2_pPlus : st₂.pPlus = 0)
    (hst2_κ : st₂.κ = ((1 / 48 : ℝ) / 2) ^ S.T)
    (hst2_K' : ∀ m, st₂.K' m ≤ (W7b.inClass 3 S.T (ord.ops.K_mu 1)).choose m)
    (hst2_K'' : ∀ m, st₂.K'' m ≤ 2)
    (hst2_c72_1 : 1 ≤ st₂.c72)
    (hst2_cl2 : 1 ≤ st₂.c_l2)
    (hst2_CG : st₂.C_Gchi ≤ 12)
    (hst2_CGInv : st₂.C_GInv ≤ 2)
    (hst2_ρ3 : (1 / 48 : ℝ) ≤ st₂.ρ₃)
    (hst2_chi : 2 ≤ st₂.c_chi)
    (hst2_sNext : ∀ w ∈ polydiscR 3 (1 / 2), st₂.sNext w = (w 2).re)
    (hst2_G : ∀ z : Cn 3, st₂.G z = Cn.mk ![z 0, z 1, 2 * z 2])
    (hev_s2_pair : ∀ w ∈ polydiscR 3 2,
      rescaledFnOf sys₂.Λ 6 st₂.γ st₂.Dγ sys₂.rSys 0 w =
        2 * (w 0).re + 4 * ‖w 1‖ ^ 4 + (1 / 36 : ℝ) * ‖w 2‖ ^ 6 ∧
      rescaledFnOf sys₂.Λ 6 st₂.γ st₂.Dγ sys₂.rSys 1 w = 2 * (w 1).re) :
    let S_pt := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
    ∃ sys₃ : Tracked 2 S_pt (ord.ops.K_mu 2) 0 3,
      sys₃.toApproxSystemData = st₂.newSysData ∧
      sys₃.ψ = st₂.ψNext ∧
      sys₃.Pi = st₂.PiNext ∧
      sys₃.Λ = [1, 4, 6] ∧
      (∀ z ∈ polydiscR 3 2,
        sys₃.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (16 / 9 : ℝ) * ‖z 2‖ ^ 6 ∧
        sys₃.rSys 1 z = 2 * (z 1).re ∧
        sys₃.rSys 2 z = 2 * (z 2).re) := by
  intro S_pt
  have hstep := hord_step hδ₀ (by omega : (1 : ℕ) ≤ 2) (by omega : (2 : ℕ) ≤ 2) st₂
    hst2_K' hst2_K'' hst2_c72_1 hst2_cl2 hst2_CG hst2_CGInv hst2_ρ3 hst2_chi hst2_κ
  rw [hst2_pPlus] at hstep
  obtain ⟨sys₃, hsys3_data, hsys3_Λ, hsys3_ψ, hsys3_Pi⟩ := hstep
  have hΛ₃ : sys₃.Λ = [1, 4, 6] := by
    rw [hsys3_Λ]; dsimp [thm73Setting.Λ_ext]; rw [hsys2_Λ, hst2_lam]; rfl
  refine ⟨sys₃, hsys3_data, hsys3_ψ, hsys3_Pi, hΛ₃, fun z hz => ?_⟩
  have hκ₂_pos : 0 < st₂.κ := st₂.κ_pos
  have hκ₂_bd : st₂.κ < (1 / 8 : ℝ) ^ 6 := by
    rw [hst2_κ, hST]
    have hpow_le : ((1 / 48 : ℝ) / 2) ^ 22 ≤ ((1 / 48 : ℝ) / 2) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : ((1 / 48 : ℝ) / 2) ^ 3 < (1 / 8 : ℝ) ^ 6 := by norm_num
    exact hpow_le.trans_lt h3
  have htw0 : st₂.tildeWeight 0 = 1 := by
    change tildeWeightOf sys₂.Λ st₂.lam_next 0 = 1
    rw [hsys2_Λ]; simp [tildeWeightOf]
  have htw1 : st₂.tildeWeight 1 = 4 := by
    change tildeWeightOf sys₂.Λ st₂.lam_next 1 = 4
    rw [hsys2_Λ]; simp [tildeWeightOf]
  have htw2 : st₂.tildeWeight 2 = 6 := by
    rw [st₂.tildeWeight_of_ge (by decide), hst2_lam]
  have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  have hGDK0 : st₂.G (st₂.DeltaKappa z) 0 = ((st₂.κ : ℝ) : ℂ) * z 0 := by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_zero, thm73Setting.DeltaKappa,
      thm73Setting.deltaKappaScale]
    rw [htw0, div_one, hrp, Real.rpow_one]
  have hGDK1 : st₂.G (st₂.DeltaKappa z) 1 =
      ((Real.rpow st₂.κ (1 / 4 : ℝ) : ℝ) : ℂ) * z 1 := by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_one, thm73Setting.DeltaKappa,
      thm73Setting.deltaKappaScale]
    rw [htw1]
    norm_num
  have hGDK2 : st₂.G (st₂.DeltaKappa z) 2 =
      2 * ((Real.rpow st₂.κ (1 / 6 : ℝ) : ℝ) : ℂ) * z 2 := by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_two, thm73Setting.DeltaKappa,
      thm73Setting.deltaKappaScale]
    rw [htw2]
    norm_num; ring
  have hkr4_pos : 0 < Real.rpow st₂.κ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hκ₂_pos _
  have hkr6_pos : 0 < Real.rpow st₂.κ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hκ₂_pos _
  have hkr4 : Real.rpow st₂.κ (1 / 4 : ℝ) < 1 / 8 := by
    have hlt : Real.rpow st₂.κ (1 / 4 : ℝ) < Real.rpow ((1 / 8 : ℝ) ^ 4) (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow hκ₂_pos.le (hκ₂_bd.trans (by norm_num)) (by norm_num)
    have h8 : Real.rpow ((1 / 8 : ℝ) ^ 4) (1 / 4 : ℝ) = 1 / 8 := by
      rw [hrp, ← Real.rpow_natCast (1 / 8 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h8 ▸ hlt
  have hkr6 : Real.rpow st₂.κ (1 / 6 : ℝ) < 1 / 8 := by
    have hlt : Real.rpow st₂.κ (1 / 6 : ℝ) < Real.rpow ((1 / 8 : ℝ) ^ 6) (1 / 6 : ℝ) :=
      Real.rpow_lt_rpow hκ₂_pos.le hκ₂_bd (by norm_num)
    have h8 : Real.rpow ((1 / 8 : ℝ) ^ 6) (1 / 6 : ℝ) = 1 / 8 := by
      rw [hrp, ← Real.rpow_natCast (1 / 8 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h8 ▸ hlt
  have hGDK_in : st₂.G (st₂.DeltaKappa z) ∈ polydiscR 3 (1 / 2) := by
    intro j
    fin_cases j
    · change ‖st₂.G (st₂.DeltaKappa z) 0‖ < 1 / 2
      rw [hGDK0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ₂_pos.le]
      calc st₂.κ * ‖z 0‖ < (1 / 8 : ℝ) ^ 6 * 2 :=
            mul_lt_mul' hκ₂_bd.le (hz 0) (norm_nonneg _) (by norm_num)
        _ < 1 / 2 := by norm_num
    · change ‖st₂.G (st₂.DeltaKappa z) 1‖ < 1 / 2
      rw [hGDK1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hkr4_pos.le]
      calc Real.rpow st₂.κ (1 / 4 : ℝ) * ‖z 1‖
          ≤ (1 / 8 : ℝ) * ‖z 1‖ := mul_le_mul_of_nonneg_right hkr4.le (norm_nonneg _)
        _ < (1 / 8 : ℝ) * 2 := mul_lt_mul_of_pos_left (hz 1) (by norm_num)
        _ < 1 / 2 := by norm_num
    · change ‖st₂.G (st₂.DeltaKappa z) 2‖ < 1 / 2
      rw [hGDK2, mul_assoc, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hkr6_pos.le]
      calc (2 : ℝ) * (Real.rpow st₂.κ (1 / 6 : ℝ) * ‖z 2‖)
          ≤ 2 * ((1 / 8 : ℝ) * ‖z 2‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkr6.le (norm_nonneg _)) (by norm_num)
        _ < 2 * ((1 / 8 : ℝ) * 2) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hz 2) (by norm_num)) (by norm_num)
        _ = 1 / 2 := by norm_num
  have hGDK_in2 : st₂.G (st₂.DeltaKappa z) ∈ polydiscR 3 2 :=
    polydiscR_mono (by norm_num : (1 / 2 : ℝ) ≤ 2) hGDK_in
  have hr0_eq : sys₃.rSys 0 z = st₂.rHat 0 z := by rw [hsys3_data]; rfl
  have hr1_eq : sys₃.rSys 1 z = st₂.rHat 1 z := by rw [hsys3_data]; rfl
  have hr2_eq : sys₃.rSys 2 z = st₂.rHat 2 z := by rw [hsys3_data]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hr0_eq]
    dsimp only [thm73Setting.rHat, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull]
    rw [htw0, div_one, ite_eq_right_iff.mpr fun h => by simp at h]
    rw [hrp, Real.rpow_neg_one]
    change st₂.κ⁻¹ * (st₂.s 0 (st₂.G (st₂.DeltaKappa z))) = _
    have hs0 : st₂.s 0 (st₂.G (st₂.DeltaKappa z)) =
        2 * (st₂.G (st₂.DeltaKappa z) 0).re + 4 * ‖st₂.G (st₂.DeltaKappa z) 1‖ ^ 4 +
          (1 / 36 : ℝ) * ‖st₂.G (st₂.DeltaKappa z) 2‖ ^ 6 := by
      dsimp only [thm73Setting.s]
      rw [hst2_lam]
      exact (hev_s2_pair _ hGDK_in2).1
    rw [hs0, hGDK0, hGDK1, hGDK2]
    have hkr4_pos' : 0 < st₂.κ ^ (1 / 4 : ℝ) := hkr4_pos
    have hkr6_pos' : 0 < st₂.κ ^ (1 / 6 : ℝ) := hkr6_pos
    have hpow4 : (st₂.κ ^ (1 / 4 : ℝ)) ^ 4 = st₂.κ := by
      rw [← Real.rpow_natCast (st₂.κ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hκ₂_pos.le]
      norm_num
    have hpow6 : (st₂.κ ^ (1 / 6 : ℝ)) ^ 6 = st₂.κ := by
      rw [← Real.rpow_natCast (st₂.κ ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hκ₂_pos.le]
      norm_num
    simp only [hrp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hkr4_pos'.le,
      Real.norm_of_nonneg hkr6_pos'.le, mul_pow]
    rw [hpow4, hpow6]
    have h_t0 : st₂.κ⁻¹ * (2 * (st₂.κ * (z 0).re)) = 2 * (z 0).re := by field_simp [hκ₂_pos.ne']
    have h_t1 : st₂.κ⁻¹ * (4 * (st₂.κ * ‖z 1‖ ^ 4)) = 4 * ‖z 1‖ ^ 4 := by field_simp [hκ₂_pos.ne']
    have h_t2 : st₂.κ⁻¹ * (1 / 36 * (2 ^ 6 * st₂.κ * ‖z 2‖ ^ 6)) = (16 / 9 : ℝ) * ‖z 2‖ ^ 6 := by
      field_simp [hκ₂_pos.ne']; ring
    rw [mul_add, mul_add, h_t0, h_t1, h_t2]
  · rw [hr1_eq]
    dsimp only [thm73Setting.rHat, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull]
    simp only [Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte, Function.comp_apply, htw1]
    change Real.rpow st₂.κ (-(1 / 4 : ℝ)) * st₂.s 1 (st₂.G (st₂.DeltaKappa z)) = _
    have hs1 : st₂.s 1 (st₂.G (st₂.DeltaKappa z)) = 2 * (st₂.G (st₂.DeltaKappa z) 1).re := by
      dsimp only [thm73Setting.s]
      rw [hst2_lam]
      exact (hev_s2_pair _ hGDK_in2).2
    rw [hs1, hGDK1]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hrp]
    calc st₂.κ ^ (-(1 / 4 : ℝ)) * (2 * (st₂.κ ^ (1 / 4 : ℝ) * (z 1).re))
        = 2 * (st₂.κ ^ (-(1 / 4 : ℝ)) * st₂.κ ^ (1 / 4 : ℝ)) * (z 1).re := by ring
      _ = 2 * 1 * (z 1).re := by
          rw [← Real.rpow_add hκ₂_pos, neg_add_cancel, Real.rpow_zero]
      _ = 2 * (z 1).re := by ring
  · rw [hr2_eq]
    dsimp only [thm73Setting.rHat, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull]
    simp only [Fin.val_two, ↓reduceIte, Function.comp_apply, htw2]
    change Real.rpow st₂.κ (-(1 / 6 : ℝ)) * st₂.sNext (st₂.G (st₂.DeltaKappa z)) = _
    rw [hst2_sNext _ hGDK_in, hGDK2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, add_zero, sub_zero, zero_mul, hrp]
    calc st₂.κ ^ (-(1 / 6 : ℝ)) * (2 * st₂.κ ^ (1 / 6 : ℝ) * (z 2).re)
        = 2 * (st₂.κ ^ (-(1 / 6 : ℝ)) * st₂.κ ^ (1 / 6 : ℝ)) * (z 2).re := by ring
      _ = 2 * 1 * (z 2).re := by
          rw [← Real.rpow_add hκ₂_pos, neg_add_cancel, Real.rpow_zero]
      _ = 2 * (z 2).re := by ring

private theorem sepRun_step17
    (S : standing 3)
    (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (sys₁ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0) 0 1)
    (hsys1_Λ : sys₁.Λ = [1])
    (hsys1_ψ : sys₁.ψ = fun ζ : Cn 3 => (ord.r₀ : ℂ) • ζ)
    (hsys1_Pi : sys₁.Pi = ord.r₀)
    (st₁ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR)
    (hst1_lam : st₁.lam_next = 4)
    (hst1_G : ∀ z : Cn 3, st₁.G z = Cn.mk ![z 0, 2 * z 1, z 2])
    (sys₂ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1) 0 2)
    (hsys2_ψ : sys₂.ψ = st₁.ψNext)
    (hsys2_Pi : sys₂.Pi = st₁.PiNext)
    (hsys2_Λ : sys₂.Λ = [1, 4])
    (st₂ : thm73Setting (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 1).B 0 2 2 2 sys₂.toApproxBoundarySystemOnR)
    (hst2_lam : st₂.lam_next = 6)
    (hst2_G : ∀ z : Cn 3, st₂.G z = Cn.mk ![z 0, z 1, 2 * z 2])
    (sys₃ : Tracked 2 (ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier) (ord.ops.K_mu 2) 0 3)
    (hsys3_ψ : sys₃.ψ = st₂.ψNext)
    (hsys3_Pi : sys₃.Pi = st₂.PiNext)
    (hst1_Dγ_eq : st₁.Dγ = Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow st₁.γ (1 / 4))
    (hst2_Dγ_eq : st₂.Dγ = Real.rpow (36 * ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2))) (-(1 / 6 : ℝ)) *
      Real.rpow st₂.γ (1 / 6)) :
    let r₀ : ℝ := ord.r₀
    let κ₁ : ℝ := st₁.κ
    let κ₂ : ℝ := st₂.κ
    let γ₁' : ℝ := st₁.γ
    let γ₂' : ℝ := st₂.γ
    let b₂' : ℝ := (1 / 8 : ℝ) * Real.rpow (r₀ * γ₁' * κ₁) (1 / 2)
    let D₁' : ℝ := Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁' (1 / 4)
    let D₂' : ℝ := Real.rpow (36 * b₂') (-(1 / 6 : ℝ)) * Real.rpow γ₂' (1 / 6)
    let m₁ : ℝ := r₀ * κ₁ * κ₂ * γ₁' * γ₂'
    let m₂ : ℝ := 2 * r₀ * D₁' * Real.rpow κ₁ (1 / 4) * Real.rpow (γ₂' * κ₂) (1 / 4)
    let m₃ : ℝ := 2 * r₀ * D₁' * D₂' * Real.rpow κ₁ (1 / 4) * Real.rpow κ₂ (1 / 6)
    κ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    κ₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
    m₁ ≤ γ₁' * γ₂' ∧
    (∀ z : Cn 3,
      sys₃.ψ z 0 = (m₁ : ℂ) * z 0 ∧
      sys₃.ψ z 1 = (m₂ : ℂ) * z 1 ∧
      sys₃.ψ z 2 = (m₃ : ℂ) * z 2) ∧
    sys₃.Pi = m₁ := by
  intro r₀ κ₁ κ₂ γ₁' γ₂' b₂' D₁' D₂' m₁ m₂ m₃
  have hr₀_pos : 0 < r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hr₀_le1 : r₀ ≤ 1 := ord.toConstantOrderUpToStage6.toStage3Data.r₀_le_one
  have hκ₁_mem : κ₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨st₁.κ_pos, st₁.κ_lt_one.le⟩
  have hκ₂_mem : κ₂ ∈ Set.Ioc (0 : ℝ) 1 := ⟨st₂.κ_pos, st₂.κ_lt_one.le⟩
  have hγ₁_pos : 0 < γ₁' := st₁.γ_pos
  have hγ₂_pos : 0 < γ₂' := st₂.γ_pos
  have hm1_le : m₁ ≤ γ₁' * γ₂' := (sepRun_alg ⟨hr₀_pos, hr₀_le1⟩ hκ₁_mem hκ₂_mem hγ₁_pos hγ₂_pos).1
  have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  have htw1_0 : st₁.tildeWeight 0 = 1 := by
    change tildeWeightOf sys₁.Λ st₁.lam_next 0 = 1
    rw [hsys1_Λ]; simp [tildeWeightOf]
  have htw1_1 : st₁.tildeWeight 1 = 4 := by
    rw [st₁.tildeWeight_of_ge (by decide), hst1_lam]
  have htw1_2 : st₁.tildeWeight 2 = 4 := by
    rw [st₁.tildeWeight_of_ge (by decide), hst1_lam]
  have htw2_0 : st₂.tildeWeight 0 = 1 := by
    change tildeWeightOf sys₂.Λ st₂.lam_next 0 = 1
    rw [hsys2_Λ]; simp [tildeWeightOf]
  have htw2_1 : st₂.tildeWeight 1 = 4 := by
    change tildeWeightOf sys₂.Λ st₂.lam_next 1 = 4
    rw [hsys2_Λ]; simp [tildeWeightOf]
  have htw2_2 : st₂.tildeWeight 2 = 6 := by
    rw [st₂.tildeWeight_of_ge (by decide), hst2_lam]
  have hGDK1_0 : ∀ w : Cn 3, st₁.G (st₁.DeltaKappa w) 0 = (κ₁ : ℂ) * w 0 := fun w => by
    rw [hst1_G]
    simp only [Cn.mk_apply, Matrix.cons_val_zero, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw1_0, div_one, hrp, Real.rpow_one]
  have hGDK1_1 : ∀ w : Cn 3, st₁.G (st₁.DeltaKappa w) 1 = 2 * ((Real.rpow κ₁ (1 / 4 : ℝ) : ℝ) : ℂ) * w 1 := fun w => by
    rw [hst1_G]
    simp only [Cn.mk_apply, Matrix.cons_val_one, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw1_1]; norm_num; ring
  have hGDK1_2 : ∀ w : Cn 3, st₁.G (st₁.DeltaKappa w) 2 = ((Real.rpow κ₁ (1 / 4 : ℝ) : ℝ) : ℂ) * w 2 := fun w => by
    rw [hst1_G]
    simp only [Cn.mk_apply, Matrix.cons_val_two, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw1_2]; dsimp only [κ₁]; norm_num
  have hGDK2_0 : ∀ z : Cn 3, st₂.G (st₂.DeltaKappa z) 0 = (κ₂ : ℂ) * z 0 := fun z => by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_zero, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw2_0, div_one, hrp, Real.rpow_one]
  have hGDK2_1 : ∀ z : Cn 3, st₂.G (st₂.DeltaKappa z) 1 = ((Real.rpow κ₂ (1 / 4 : ℝ) : ℝ) : ℂ) * z 1 := fun z => by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_one, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw2_1]; dsimp only [κ₂]; norm_num
  have hGDK2_2 : ∀ z : Cn 3, st₂.G (st₂.DeltaKappa z) 2 = 2 * ((Real.rpow κ₂ (1 / 6 : ℝ) : ℝ) : ℂ) * z 2 := fun z => by
    rw [hst2_G]
    simp only [Cn.mk_apply, Matrix.cons_val_two, thm73Setting.DeltaKappa, thm73Setting.deltaKappaScale]
    rw [htw2_2]; norm_num; ring
  have hE1_0 : ∀ w : Cn 3, st₁.E w 0 = (γ₁' : ℂ) * ((κ₁ : ℂ) * w 0) := fun w => by
    change phiMapOf sys₁.Λ st₁.γ st₁.Dγ (st₁.G (st₁.DeltaKappa w)) 0 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK1_0]
    simp [phiScaleOf, hsys1_Λ, Real.rpow_one]
    exact Or.inl rfl
  have hE1_1 : ∀ w : Cn 3, st₁.E w 1 = (st₁.Dγ : ℂ) * (2 * ((Real.rpow κ₁ (1 / 4 : ℝ) : ℝ) : ℂ) * w 1) := fun w => by
    change phiMapOf sys₁.Λ st₁.γ st₁.Dγ (st₁.G (st₁.DeltaKappa w)) 1 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK1_1]
    simp [phiScaleOf, hsys1_Λ]
  have hE1_2 : ∀ w : Cn 3, st₁.E w 2 = (st₁.Dγ : ℂ) * (((Real.rpow κ₁ (1 / 4 : ℝ) : ℝ) : ℂ) * w 2) := fun w => by
    change phiMapOf sys₁.Λ st₁.γ st₁.Dγ (st₁.G (st₁.DeltaKappa w)) 2 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK1_2]
    simp [phiScaleOf, hsys1_Λ]
  have hE2_0 : ∀ z : Cn 3, st₂.E z 0 = (γ₂' : ℂ) * ((κ₂ : ℂ) * z 0) := fun z => by
    change phiMapOf sys₂.Λ st₂.γ st₂.Dγ (st₂.G (st₂.DeltaKappa z)) 0 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK2_0]
    simp [phiScaleOf, hsys2_Λ, Real.rpow_one]
    exact Or.inl rfl
  have hE2_1 : ∀ z : Cn 3, st₂.E z 1 = ((Real.rpow (γ₂' * κ₂) (1 / 4 : ℝ) : ℝ) : ℂ) * z 1 := fun z => by
    change phiMapOf sys₂.Λ st₂.γ st₂.Dγ (st₂.G (st₂.DeltaKappa z)) 1 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK2_1]
    simp [phiScaleOf, hsys2_Λ]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    dsimp only [γ₂', κ₂]
    rw [← one_div]
    exact (Real.mul_rpow hγ₂_pos.le st₂.κ_pos.le).symm
  have hE2_2 : ∀ z : Cn 3, st₂.E z 2 = (st₂.Dγ : ℂ) * (2 * ((Real.rpow κ₂ (1 / 6 : ℝ) : ℝ) : ℂ) * z 2) := fun z => by
    change phiMapOf sys₂.Λ st₂.γ st₂.Dγ (st₂.G (st₂.DeltaKappa z)) 2 = _
    dsimp only [phiMapOf, Cn.mk_apply]
    rw [hGDK2_2]
    simp [phiScaleOf, hsys2_Λ]
  refine ⟨hκ₁_mem, hκ₂_mem, hm1_le, fun z => ?_, ?_⟩
  · have hcomp : ∀ k : Fin 3, sys₃.ψ z k = (r₀ : ℂ) * st₁.E (st₂.E z) k := fun k => by
      rw [hsys3_ψ, thm73Setting.ψNext, Function.comp_apply, hsys2_ψ, thm73Setting.ψNext,
        Function.comp_apply, hsys1_ψ]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp 0, hE1_0, hE2_0]
      dsimp only [m₁]
      push_cast; ring
    · rw [hcomp 1, hE1_1, hE2_1]
      have hD1 : st₁.Dγ = D₁' := hst1_Dγ_eq
      rw [hD1]
      dsimp only [m₂]
      push_cast; ring
    · rw [hcomp 2, hE1_2, hE2_2]
      have hD1 : st₁.Dγ = D₁' := hst1_Dγ_eq
      have hD2 : st₂.Dγ = D₂' := hst2_Dγ_eq
      rw [hD1, hD2]
      dsimp only [m₃]
      push_cast; ring
  · rw [hsys3_Pi]
    change sys₂.Pi * st₂.γ * st₂.κ = m₁
    rw [hsys2_Pi]
    change (sys₁.Pi * st₁.γ * st₁.κ) * st₂.γ * st₂.κ = m₁
    rw [hsys1_Pi]
    dsimp only [m₁]
    ring

end Helpers

/-- [c87:aux:W7b-sep-run] Explicit execution of the initial-system construction and two steps of Theorem 7.3 at `0 ∈ bΩ ⊆ ℂ³` on the separable model `r(ζ) = 2 Re ζ₁ + |ζ₂|⁴ + |ζ₃|⁶`, producing `Λ₃ = (1, 4, 6)`, diagonal `ψ₃`, and `r₁^{(3)}(z) = 2 Re z₁ + 4|z₂|⁴ + (16/9)|z₃|⁶`. -/
theorem sepRun (β : ℝ → ℝ) :
    ContDiff ℝ ∞ β →
    (∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1) →
    (∀ t : ℝ, t ≤ 1 → β t = 0) →
    (∀ t : ℝ, 2 ≤ t → β t = 1) →
    let r : Cn 3 → ℝ := fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6
    let χ₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, β u
    let ϱ : Cn 3 → ℝ := fun ζ => r ζ + χ₀ (‖ζ‖ ^ 2)
    let Ω : Set (Cn 3) := {ζ : Cn 3 | ϱ ζ < 0}
    let B : Set (Cn 3) := Metric.ball (0 : Cn 3) 1
    (∃ (S : standing 3) (ord : constantOrder S),
      S.q = 1 ∧
      S.Ω = Ω ∧
      S.U₀ ⊆ B ∧
      S.r = r ∧
      S.z₀ = 0 ∧
      ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star),
        δ₀ < 4 / 81 →
        let S_pt : StandingData 3 := ord.standingAt hδ₀ S.z₀ ord.z₀_mem_V S.z₀_mem_frontier
        ∃ (sys₁ : Tracked 2 S_pt (ord.ops.K_mu 0) 0 1)
          (sys₂ : Tracked 2 S_pt (ord.ops.K_mu 1) 0 2)
          (sys₃ : Tracked 2 S_pt (ord.ops.K_mu 2) 0 3)
          (st₁ : thm73Setting S_pt (ord.ops.K_mu 0).B 0 1 2 2 sys₁.toApproxBoundarySystemOnR)
          (st₂ : thm73Setting S_pt (ord.ops.K_mu 1).B 0 2 2 2 sys₂.toApproxBoundarySystemOnR),
          st₁.c72 ≤ 1 ∧
          st₂.c72 ≤ 1 ∧
          st₁.θ = Cn.mk ![0, 1, 0] ∧
          st₁.w_θ = [(1, false), (1, true), (1, false), (1, true)] ∧
          st₁.useIm_θ = false ∧
          st₂.θ = Cn.mk ![0, 0, 1] ∧
          st₂.w_θ = [(2, false), (2, false), (2, true), (2, true), (2, false), (2, true)] ∧
          st₂.useIm_θ = false ∧
          sys₁.Λ = [1] ∧
          sys₁.ψ = (fun ζ : Cn 3 => (ord.r₀ : ℂ) • ζ) ∧
          sys₁.Pi = ord.r₀ ∧
          sys₂.toApproxSystemData = st₁.newSysData ∧
          sys₂.ψ = st₁.ψNext ∧
          sys₂.Pi = st₁.PiNext ∧
          sys₃.toApproxSystemData = st₂.newSysData ∧
          sys₃.ψ = st₂.ψNext ∧
          sys₃.Pi = st₂.PiNext ∧
          (sys₂.Λ = [1, 4] ∧
            sys₃.Λ = [1, 4, 6] ∧
            2 < st₁.ell ∧
            2 < st₂.ell ∧
            st₁.pPlus = 0 ∧
            st₂.pPlus = 0) ∧
          (let r₀ : ℝ := ord.r₀
           let κ₁ : ℝ := st₁.κ
           let κ₂ : ℝ := st₂.κ
           let γ₁ : ℝ := st₁.γ
           let γ₂ : ℝ := st₂.γ
           let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (r₀ * γ₁ * κ₁) (1 / 2)
           let D₁ : ℝ := Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
           let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
           let m₁ : ℝ := r₀ * κ₁ * κ₂ * γ₁ * γ₂
           let m₂ : ℝ := 2 * r₀ * D₁ * Real.rpow κ₁ (1 / 4) * Real.rpow (γ₂ * κ₂) (1 / 4)
           let m₃ : ℝ := 2 * r₀ * D₁ * D₂ * Real.rpow κ₁ (1 / 4) * Real.rpow κ₂ (1 / 6)
           κ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
           κ₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
           m₁ ≤ γ₁ * γ₂ ∧
           (∀ z : Cn 3,
             sys₃.ψ z 0 = (m₁ : ℂ) * z 0 ∧
             sys₃.ψ z 1 = (m₂ : ℂ) * z 1 ∧
             sys₃.ψ z 2 = (m₃ : ℂ) * z 2) ∧
           sys₃.Pi = m₁ ∧
           (∀ z ∈ polydiscR 3 2,
             sys₃.rSys 0 z = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (16 / 9 : ℝ) * ‖z 2‖ ^ 6 ∧
             sys₃.rSys 1 z = 2 * (z 1).re ∧
             sys₃.rSys 2 z = 2 * (z 2).re ∧
             sys₃.rSys 0 z = sys₃.Pi⁻¹ * r (sys₃.ψ z)))) ∧
    (∀ {r₀ κ₁ κ₂ γ₁ γ₂ : ℝ},
      r₀ ∈ Set.Ioc (0 : ℝ) 1 →
      κ₁ ∈ Set.Ioc (0 : ℝ) 1 →
      κ₂ ∈ Set.Ioc (0 : ℝ) 1 →
      0 < γ₁ →
      0 < γ₂ →
      let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (r₀ * γ₁ * κ₁) (1 / 2)
      let D₁ : ℝ := Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
      let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
      let m₁ : ℝ := r₀ * κ₁ * κ₂ * γ₁ * γ₂
      let m₂ : ℝ := 2 * r₀ * D₁ * Real.rpow κ₁ (1 / 4) * Real.rpow (γ₂ * κ₂) (1 / 4)
      let m₃ : ℝ := 2 * r₀ * D₁ * D₂ * Real.rpow κ₁ (1 / 4) * Real.rpow κ₂ (1 / 6)
      let ψ₃ : Cn 3 → Cn 3 := fun z => Cn.mk ![(m₁ : ℂ) * z 0, (m₂ : ℂ) * z 1, (m₃ : ℂ) * z 2]
      m₁ ≤ γ₁ * γ₂ ∧
      ∀ z : Cn 3, m₁⁻¹ * r (ψ₃ z) = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (16 / 9 : ℝ) * ‖z 2‖ ^ 6) := by
  intro hβ_cd hβ_01 hβ_le1 hβ_ge2 r χ₀ ϱ Ω B
  have h_alg :
      ∀ {r₀ κ₁ κ₂ γ₁ γ₂ : ℝ},
        r₀ ∈ Set.Ioc (0 : ℝ) 1 →
        κ₁ ∈ Set.Ioc (0 : ℝ) 1 →
        κ₂ ∈ Set.Ioc (0 : ℝ) 1 →
        0 < γ₁ →
        0 < γ₂ →
        let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (r₀ * γ₁ * κ₁) (1 / 2)
        let D₁ : ℝ := Real.rpow (4 * r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
        let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
        let m₁ : ℝ := r₀ * κ₁ * κ₂ * γ₁ * γ₂
        let m₂ : ℝ := 2 * r₀ * D₁ * Real.rpow κ₁ (1 / 4) * Real.rpow (γ₂ * κ₂) (1 / 4)
        let m₃ : ℝ := 2 * r₀ * D₁ * D₂ * Real.rpow κ₁ (1 / 4) * Real.rpow κ₂ (1 / 6)
        let ψ₃ : Cn 3 → Cn 3 := fun z => Cn.mk ![(m₁ : ℂ) * z 0, (m₂ : ℂ) * z 1, (m₃ : ℂ) * z 2]
        m₁ ≤ γ₁ * γ₂ ∧
        ∀ z : Cn 3, m₁⁻¹ * r (ψ₃ z) = 2 * (z 0).re + 4 * ‖z 1‖ ^ 4 + (16 / 9 : ℝ) * ‖z 2‖ ^ 6 :=
    fun hr₀ hκ₁ hκ₂ hγ₁ hγ₂ => sepRun_alg hr₀ hκ₁ hκ₂ hγ₁ hγ₂
  refine ⟨?_, h_alg⟩
  let S : standing 3 := sepStanding β hβ_cd hβ_01 hβ_le1 hβ_ge2
  obtain ⟨ord, hord_shear, hord_step⟩ := sepConstantOrder S rfl rfl rfl rfl
  refine ⟨S, ord, rfl, rfl, Set.Subset.rfl, rfl, rfl, ?_⟩
  intro δ₀ hδ₀ hδ₀_481 S_pt
  have hST : S.T = 22 := ((sepModel β hβ_cd hβ_01 hβ_le1 hβ_ge2).2.2.2.2.2 S rfl rfl (Or.inr rfl)).2.1
  have hS_r_eq : S.r = r := rfl
  have hS_z0_eq : S.z₀ = 0 := rfl
  have hS_q_eq : S.q = 1 := rfl
  have hr₀_pos : 0 < ord.r₀ := ord.toConstantOrderUpToStage6.toStage3Data.r₀_pos
  have hr₀_le_one : ord.r₀ ≤ 1 := ord.toConstantOrderUpToStage6.toStage3Data.r₀_le_one
  have hδ₀_lt1 : δ₀ < 1 := ord.lt_one_of_mem hδ₀
  -- Steps 1-4: Initial system and level 1 crossing at λ₂ = 4
  rcases sepRun_step1_4 S hS_r_eq hS_z0_eq hS_q_eq hST ord hord_shear hδ₀ hδ₀_481 with
    ⟨sys₁, hsys1_Λ, hsys1_ψ, hsys1_Pi, hsys1_r1, i₀₁, hi_succ₁, hcross₁, hlam1_eq, hD1_eq⟩
  let H₁ : Sec5Standing S_pt (ord.ops.K_mu 0).B 0 1 := sys₁.toSec5Standing (sep_one_le_sub S hS_q_eq)
  let lam_succ₁ := H₁.candLam ⟨i₀₁.val + 1, hi_succ₁⟩
  let γ₁ : ℝ := (S_pt.delta (sys₁.Λ ++ [lam_succ₁])) ^ (S_pt.T ^ (3 - 1))
  let D₁ : ℝ := Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow γ₁ (1 / 4)
  -- Steps 5-8: Dilation, Lθ₁, w_θ₁, and st₁ at level 1
  rcases sepRun_step5_8 S hS_q_eq ord hδ₀ sys₁ hsys1_Λ hsys1_r1 i₀₁ hi_succ₁ hcross₁ hlam1_eq hD1_eq with
    ⟨st₁, hst1_c72, hst1_θ, hst1_w, hst1_im, hst1_lam, hst1_γ, hst1_Dγ,
     hst1_ell, hst1_pPlus, hst1_κ, hst1_K', hst1_K'', hst1_c72_1, hst1_cl2, hst1_CG, hst1_CGInv,
     hst1_ρ3, hst1_chi, hst1_sNext, hst1_G, hev_s1⟩
  -- Step 9: New system at level 2
  rcases sepRun_step9 S hST ord hord_step hδ₀ sys₁ hsys1_Λ st₁
      hst1_lam hst1_pPlus hst1_κ hst1_K' hst1_K'' hst1_c72_1 hst1_cl2 hst1_CG hst1_CGInv
      hst1_ρ3 hst1_chi hst1_sNext hst1_G hev_s1 with
    ⟨sys₂, hsys2_data, hsys2_ψ, hsys2_Pi, hsys2_Λ, hsys2_r⟩
  let H₂ : Sec5Standing S_pt (ord.ops.K_mu 1).B 0 2 := sys₂.toSec5Standing (sep_two_le_sub S hS_q_eq)
  -- Steps 10-11: Level v = 2 envelope and selection of λ₃ = 6
  rcases sepRun_step10_11 S hS_q_eq hST ord hδ₀ sys₁ st₁ sys₂ hsys2_Λ (fun z hz => (hsys2_r z hz).1) with
    ⟨i₀₂, hi_succ₂, hcross₂, hlam2_eq, hD2_eq⟩
  let lam_succ₂ := H₂.candLam ⟨i₀₂.val + 1, hi_succ₂⟩
  let γ₂ : ℝ := (S_pt.delta (sys₂.Λ ++ [lam_succ₂])) ^ (S_pt.T ^ (3 - 1))
  let b₂ : ℝ := (1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2)
  let D₂ : ℝ := Real.rpow (36 * b₂) (-(1 / 6 : ℝ)) * Real.rpow γ₂ (1 / 6)
  -- Steps 12-15: Dilation, Lθ₂, w_θ₂, and st₂ at level 2
  rcases sepRun_step12_15 S hS_q_eq ord hδ₀ sys₁ st₁ sys₂ hsys2_Λ hsys2_r
      i₀₂ hi_succ₂ hcross₂ hlam2_eq hD2_eq with
    ⟨st₂, hst2_c72, hst2_θ, hst2_w, hst2_im, hst2_lam, hst2_γ, hst2_Dγ,
     hst2_ell, hst2_pPlus, hst2_κ, hst2_K', hst2_K'', hst2_c72_1, hst2_cl2, hst2_CG, hst2_CGInv,
     hst2_ρ3, hst2_chi, hst2_sNext, hst2_G, hev_s2_pair⟩
  -- Step 16: New system at level 3
  rcases sepRun_step16 S hST ord hord_step hδ₀ sys₂ hsys2_Λ st₂
      hst2_lam hst2_pPlus hst2_κ hst2_K' hst2_K'' hst2_c72_1 hst2_cl2 hst2_CG hst2_CGInv
      hst2_ρ3 hst2_chi hst2_sNext hst2_G hev_s2_pair with
    ⟨sys₃, hsys3_data, hsys3_ψ, hsys3_Pi, hsys3_Λ, hsys3_r⟩
  -- Step 17: The map ψ₃ and Π₃
  have hst1_Dγ_eq : st₁.Dγ = Real.rpow (4 * ord.r₀ ^ 3) (-(1 / 4 : ℝ)) * Real.rpow st₁.γ (1 / 4) := by
    rw [hst1_Dγ, hst1_γ]
  have hst2_Dγ_eq : st₂.Dγ = Real.rpow (36 * ((1 / 8 : ℝ) * Real.rpow (ord.r₀ * st₁.γ * st₁.κ) (1 / 2))) (-(1 / 6 : ℝ)) *
      Real.rpow st₂.γ (1 / 6) := by
    rw [hst2_Dγ, hst2_γ, hst1_γ]
  have step17 := sepRun_step17 S ord hδ₀ sys₁ hsys1_Λ hsys1_ψ hsys1_Pi st₁ hst1_lam hst1_G
    sys₂ hsys2_ψ hsys2_Pi hsys2_Λ st₂ hst2_lam hst2_G sys₃ hsys3_ψ hsys3_Pi hst1_Dγ_eq hst2_Dγ_eq
  -- Step 18: Final check of r₁^{(3)} = Π₃⁻¹ r ∘ ψ₃
  have step18 :
      ∀ z ∈ polydiscR 3 2, sys₃.rSys 0 z = sys₃.Pi⁻¹ * r (sys₃.ψ z) :=
    fun z hz => sys₃.r1_eq_Pi_inv hz
  exact ⟨sys₁, sys₂, sys₃, st₁, st₂,
    hst1_c72, hst2_c72, hst1_θ, hst1_w, hst1_im, hst2_θ, hst2_w, hst2_im,
    hsys1_Λ, hsys1_ψ, hsys1_Pi,
    hsys2_data, hsys2_ψ, hsys2_Pi,
    hsys3_data, hsys3_ψ, hsys3_Pi,
    ⟨hsys2_Λ, hsys3_Λ, by omega, by omega, hst1_pPlus, hst2_pPlus⟩,
    step17.1, step17.2.1, step17.2.2.1, step17.2.2.2.1, step17.2.2.2.2,
    fun z hz => ⟨(hsys3_r z hz).1, (hsys3_r z hz).2.1, (hsys3_r z hz).2.2, step18 z hz⟩⟩

end Catlin.C87.W7b
