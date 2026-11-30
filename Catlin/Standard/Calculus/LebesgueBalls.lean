import Mathlib
import Catlin.Core.Basic
import CConvexGromov.Foundations.RealStructure

/-!
# Catlin.Standard.Calculus.LebesgueBalls

Elementary Lebesgue measure formulas for balls, monotonicity, finite/countable disjoint union
additivity, the canonical real linear isometric equivalence `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}`, and ball-packing
cardinality bounds in finite-dimensional real inner product spaces `E` and in `Cn n = ℂⁿ`.

Supports `Catlin.Cited.lebesgueBalls` and downstream Chapter W8 Whitney-type covering nets
(`Catlin.C87.W8.separatedNet`).

Note on `MeasureSpace (Cn n)`: importing `CConvexGromov.Foundations.RealStructure` aligns the
`InnerProductSpace ℝ (Cn n)` instance (and hence `MeasureSpace (Cn n)` / `MeasureTheory.volume`)
definitionally with `Catlin.C87.Setting`, `Catlin.C87.W8.Setting`, and `CConvexGromov`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Catlin

namespace Catlin.Standard.Calculus.LebesgueBalls

/-! ## 1. Unit ball volume constants `ω_d` and `ω_{2n}` -/

/-- Volume `ω_d = √π^d / Γ(d / 2 + 1)` of the Euclidean unit ball in `ℝ^d`. -/
noncomputable def euclidUnitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Volume `ω_{2n} = π^n / n!` of the Euclidean unit ball in `ℂⁿ ≅ ℝ^{2n}`. -/
noncomputable def cnUnitBallVol (n : ℕ) : ℝ :=
  Real.pi ^ n / (n.factorial : ℝ)

@[simp] theorem euclidUnitBallVol_zero : euclidUnitBallVol 0 = 1 := by
  simp [euclidUnitBallVol]

@[simp] theorem cnUnitBallVol_zero : cnUnitBallVol 0 = 1 := by
  simp [cnUnitBallVol]

theorem euclidUnitBallVol_two_mul (n : ℕ) : euclidUnitBallVol (2 * n) = cnUnitBallVol n := by
  unfold euclidUnitBallVol cnUnitBallVol
  rw [pow_mul, Real.sq_sqrt Real.pi_nonneg]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have h : 2 * (n : ℝ) / 2 + 1 = (n : ℝ) + 1 := by ring
  rw [h, Real.Gamma_nat_eq_factorial]

theorem cnUnitBallVol_pos (n : ℕ) : 0 < cnUnitBallVol n := by
  unfold cnUnitBallVol
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact div_pos (pow_pos Real.pi_pos n) hfac

theorem euclidUnitBallVol_pos (d : ℕ) : 0 < euclidUnitBallVol d := by
  unfold euclidUnitBallVol
  have hnum : 0 < Real.sqrt Real.pi ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
  have hden : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := by
    apply Real.Gamma_pos_of_pos
    positivity
  exact div_pos hnum hden

/-! ## 2. Canonical identification `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}` -/

/-- Canonical real linear isometric equivalence `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}` sending `z` to
`(Re z₀, Im z₀, …, Re z_{n-1}, Im z_{n-1})`. -/
noncomputable def cnRealEquiv (n : ℕ) : Cn n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun z := WithLp.toLp 2 fun k : Fin (2 * n) =>
    if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
    else (z ⟨k.val / 2, by omega⟩).im
  invFun x := Cn.mk fun j : Fin n =>
    ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩
  map_add' z₁ z₂ := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then ((z₁ + z₂) ⟨k.val / 2, by omega⟩).re
      else ((z₁ + z₂) ⟨k.val / 2, by omega⟩).im) =
      (if k.val % 2 = 0 then (z₁ ⟨k.val / 2, by omega⟩).re
        else (z₁ ⟨k.val / 2, by omega⟩).im) +
      (if k.val % 2 = 0 then (z₂ ⟨k.val / 2, by omega⟩).re
        else (z₂ ⟨k.val / 2, by omega⟩).im)
    split_ifs <;> simp [PiLp.add_apply]
  map_smul' c z := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then ((c • z) ⟨k.val / 2, by omega⟩).re
      else ((c • z) ⟨k.val / 2, by omega⟩).im) =
      c * (if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
        else (z ⟨k.val / 2, by omega⟩).im)
    split_ifs <;> simp [PiLp.smul_apply]
  left_inv z := by
    apply Cn.ext
    intro j
    have h0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    have h1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    apply Complex.ext
    · change (if (2 * j.val) % 2 = 0 then (z ⟨(2 * j.val) / 2, by omega⟩).re
        else (z ⟨(2 * j.val) / 2, by omega⟩).im) = (z j).re
      split_ifs with hc
      · exact congrArg (fun idx => (z idx).re) h0
      · exfalso; omega
    · change (if (2 * j.val + 1) % 2 = 0 then (z ⟨(2 * j.val + 1) / 2, by omega⟩).re
        else (z ⟨(2 * j.val + 1) / 2, by omega⟩).im) = (z j).im
      split_ifs with hc
      · exfalso; omega
      · exact congrArg (fun idx => (z idx).im) h1
  right_inv x := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then x ⟨2 * (k.val / 2), by omega⟩
      else x ⟨2 * (k.val / 2) + 1, by omega⟩) = x k
    split_ifs with hk
    · exact congrArg x (Fin.ext (by dsimp only; omega))
    · exact congrArg x (Fin.ext (by dsimp only; omega))
  norm_map' z := by
    have hsq : ‖WithLp.toLp 2 (fun k : Fin (2 * n) =>
        if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
        else (z ⟨k.val / 2, by omega⟩).im)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun ⟨j, b⟩ => ⟨2 * j.val + b.val, by omega⟩
          invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨j, b⟩ => by
            ext <;> dsimp only <;> omega
          right_inv := fun k => by
            ext; dsimp only; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two]
      have h0 : ((e (j, 0)).val % 2 = 0) := by
        dsimp [e]; omega
      have h1 : ¬ ((e (j, 1)).val % 2 = 0) := by
        dsimp [e]; omega
      have hj0 : (⟨(e (j, 0)).val / 2, by omega⟩ : Fin n) = j := by
        ext; dsimp [e]; omega
      have hj1 : (⟨(e (j, 1)).val / 2, by omega⟩ : Fin n) = j := by
        ext; dsimp [e]; omega
      simp only [h0, ↓reduceIte, h1, hj0, hj1]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1

theorem measurePreserving_cnRealEquiv (n : ℕ) :
    MeasurePreserving (cnRealEquiv n) MeasureTheory.volume MeasureTheory.volume :=
  (cnRealEquiv n).measurePreserving

theorem cnRealEquiv_preimage_ball (n : ℕ) (x : Cn n) (ρ : ℝ) :
    cnRealEquiv n ⁻¹' Metric.ball (cnRealEquiv n x) ρ = Metric.ball x ρ := by
  simp [(cnRealEquiv n).preimage_ball]

theorem cnRealEquiv_image_ball (n : ℕ) (x : Cn n) (ρ : ℝ) :
    cnRealEquiv n '' Metric.ball x ρ = Metric.ball (cnRealEquiv n x) ρ := by
  rw [← cnRealEquiv_preimage_ball n x ρ, Set.image_preimage_eq _ (cnRealEquiv n).surjective]

@[simp] theorem finrank_real_cn (n : ℕ) : Module.finrank ℝ (Cn n) = 2 * n :=
  (cnRealEquiv n).toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin)

/-! ## 3. Lebesgue measure of balls in finite-dimensional real inner product spaces -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem volume_unitBall_subsingleton [Subsingleton E] (x : E) :
    MeasureTheory.volume (Metric.ball x 1) = 1 := by
  have hball : Metric.ball x 1 = Set.univ := by
    ext y
    simp [Subsingleton.elim y x]
  have h0 : (0 : E) ∈ _root_.parallelepiped (stdOrthonormalBasis ℝ E) := by
    simp only [_root_.parallelepiped]
    exact ⟨0, by simp⟩
  have hpar : _root_.parallelepiped (stdOrthonormalBasis ℝ E) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    rwa [Subsingleton.elim y 0]
  rw [hball, ← hpar, (stdOrthonormalBasis ℝ E).volume_parallelepiped]

theorem volume_unitBall_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasureTheory.volume (Metric.ball (0 : E) 1) =
      ENNReal.ofReal (euclidUnitBallVol (Module.finrank ℝ E)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [volume_unitBall_subsingleton (0 : E), Module.finrank_zero_of_subsingleton,
      euclidUnitBallVol_zero, ENNReal.ofReal_one]
  · rw [InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow, one_mul]
    rfl

theorem volumeReal_unitBall_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasureTheory.volume.real (Metric.ball (0 : E) 1) =
      euclidUnitBallVol (Module.finrank ℝ E) := by
  rw [Measure.real, volume_unitBall_eq E, ENNReal.toReal_ofReal (euclidUnitBallVol_pos _).le]

theorem volume_ball_of_pos (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) := by
  rw [Measure.addHaar_ball_of_pos MeasureTheory.volume x hρ, volume_unitBall_eq E,
    ← ENNReal.ofReal_mul (pow_nonneg hρ.le _), mul_comm]

theorem volume_ball_of_nonneg [Nontrivial E] (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) := by
  rcases hρ.eq_or_lt with rfl | hpos
  · have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
    simp [Metric.ball_zero, zero_pow hd]
  · exact volume_ball_of_pos x hpos

theorem volume_closedBall_of_pos (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hcb : Metric.closedBall x ρ = Metric.ball x ρ := by
      ext y
      simp [Subsingleton.elim y x, hρ, hρ.le]
    rw [hcb, volume_ball_of_pos x hρ]
  · rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_of_pos x hρ]

theorem volume_closedBall_of_nonneg [Nontrivial E] (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_of_nonneg x hρ]

theorem volumeReal_ball_of_pos (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) =
      euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E := by
  rw [Measure.real, volume_ball_of_pos x hρ,
    ENNReal.toReal_ofReal (mul_nonneg (euclidUnitBallVol_pos _).le (pow_nonneg hρ.le _))]

theorem volumeReal_ball_of_nonneg [Nontrivial E] (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) =
      euclidUnitBallVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E := by
  rw [Measure.real, volume_ball_of_nonneg x hρ,
    ENNReal.toReal_ofReal (mul_nonneg (euclidUnitBallVol_pos _).le (pow_nonneg hρ _))]

theorem volume_ball_pos (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < MeasureTheory.volume (Metric.ball x ρ) :=
  Metric.measure_ball_pos MeasureTheory.volume x hρ

theorem volume_ball_lt_top (x : E) (ρ : ℝ) :
    MeasureTheory.volume (Metric.ball x ρ) < ⊤ :=
  MeasureTheory.measure_ball_lt_top

theorem volume_ball_eq_of_dim_even {k : ℕ} (hk : Module.finrank ℝ E = 2 * k)
    (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (cnUnitBallVol k * ρ ^ (2 * k)) := by
  rw [volume_ball_of_pos x hρ, hk, euclidUnitBallVol_two_mul]

theorem volume_ball_eq_of_dim_even_nonneg {k : ℕ} (hk : Module.finrank ℝ E = 2 * k)
    (hk_pos : 1 ≤ k) (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (cnUnitBallVol k * ρ ^ (2 * k)) := by
  have hd_pos : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd_pos
  rw [volume_ball_of_nonneg x hρ, hk, euclidUnitBallVol_two_mul]

end InnerProduct

/-! ## 4. Specializations to `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) and `ℂⁿ` (`Cn n`) -/

section EuclideanAndCn

theorem euclidUnitBallVol_eq_toReal (d : ℕ) :
    euclidUnitBallVol d =
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    (volumeReal_unitBall_eq (EuclideanSpace ℝ (Fin d))).symm

theorem cnUnitBallVol_eq_toReal (n : ℕ) :
    cnUnitBallVol n = MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) := by
  rw [← euclidUnitBallVol_two_mul, ← finrank_real_cn n]
  exact (volumeReal_unitBall_eq (Cn n)).symm

theorem euclid_volume_ball_of_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (euclidUnitBallVol d * ρ ^ d) := by
  simpa [finrank_euclideanSpace_fin] using volume_ball_of_pos x hρ

theorem euclid_volume_ball_of_nonneg {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (euclidUnitBallVol d * ρ ^ d) := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) hfin
  simpa [finrank_euclideanSpace_fin] using volume_ball_of_nonneg x hρ

theorem euclid_volume_closedBall_of_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (euclidUnitBallVol d * ρ ^ d) := by
  simpa [finrank_euclideanSpace_fin] using volume_closedBall_of_pos x hρ

theorem euclid_volumeReal_ball_of_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = euclidUnitBallVol d * ρ ^ d := by
  simpa [finrank_euclideanSpace_fin] using volumeReal_ball_of_pos x hρ

theorem cn_volume_ball_of_pos {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (cnUnitBallVol n * ρ ^ (2 * n)) :=
  volume_ball_eq_of_dim_even (finrank_real_cn n) x hρ

theorem cn_volume_ball_of_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (cnUnitBallVol n * ρ ^ (2 * n)) :=
  volume_ball_eq_of_dim_even_nonneg (finrank_real_cn n) hn x hρ

theorem cn_volume_closedBall_of_pos {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (cnUnitBallVol n * ρ ^ (2 * n)) := by
  rw [volume_closedBall_of_pos x hρ, finrank_real_cn, euclidUnitBallVol_two_mul]

theorem cn_volume_closedBall_of_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (cnUnitBallVol n * ρ ^ (2 * n)) := by
  have : Nontrivial (Cn n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_real_cn]; omega)
  rw [volume_closedBall_of_nonneg x hρ, finrank_real_cn, euclidUnitBallVol_two_mul]

theorem cn_volumeReal_ball_of_pos {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = cnUnitBallVol n * ρ ^ (2 * n) := by
  rw [volumeReal_ball_of_pos x hρ, finrank_real_cn, euclidUnitBallVol_two_mul]

theorem cn_volumeReal_ball_of_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = cnUnitBallVol n * ρ ^ (2 * n) := by
  have : Nontrivial (Cn n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_real_cn]; omega)
  rw [volumeReal_ball_of_nonneg x hρ, finrank_real_cn, euclidUnitBallVol_two_mul]

theorem cn_volume_ball_pos {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < MeasureTheory.volume (Metric.ball x ρ) :=
  volume_ball_pos x hρ

theorem cn_volume_ball_lt_top {n : ℕ} (x : Cn n) (ρ : ℝ) :
    MeasureTheory.volume (Metric.ball x ρ) < ⊤ :=
  volume_ball_lt_top x ρ

end EuclideanAndCn

/-! ## 5. Monotonicity and disjoint-union additivity -/

section MeasureProps

theorem measure_mono_subset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hAB : A ⊆ B) :
    μ A ≤ μ B :=
  measure_mono hAB

theorem measure_union_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hdisj : Disjoint A B) (_hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ (A ∪ B) = μ A + μ B :=
  measure_union hdisj hB

theorem measure_biUnion_finset_disjoint {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) :=
  measure_biUnion_finset hdisj hf

theorem measure_iUnion_countable_disjoint {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) (f : ι → Set α)
    (hdisj : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i, f i) = ∑' i, μ (f i) :=
  measure_iUnion hdisj hf

end MeasureProps

/-! ## 6. Ball-disjointness and packing bounds for separated nets -/

section Packing

theorem disjoint_ball_half_of_le_dist {α : Type*} [PseudoMetricSpace α]
    {σ : ℝ} {x y : α} (hxy : σ ≤ dist x y) :
    Disjoint (Metric.ball x (σ / 2)) (Metric.ball y (σ / 2)) := by
  refine Set.disjoint_left.mpr fun z hzx hzy => ?_
  rw [Metric.mem_ball] at hzx hzy
  linarith [dist_triangle_left x y z]

theorem disjoint_ball_half_of_le_norm {E : Type*} [SeminormedAddCommGroup E]
    {σ : ℝ} {x y : E} (hxy : σ ≤ ‖x - y‖) :
    Disjoint (Metric.ball x (σ / 2)) (Metric.ball y (σ / 2)) :=
  disjoint_ball_half_of_le_dist (by simpa [dist_eq_norm] using hxy)

theorem ball_half_subset_ball_of_dist_lt {α : Type*} [PseudoMetricSpace α]
    {x z : α} {R σ : ℝ} (hxz : dist x z < R) :
    Metric.ball x (σ / 2) ⊆ Metric.ball z (R + σ / 2) := by
  intro w hw
  rw [Metric.mem_ball] at hw ⊢
  linarith [dist_triangle w x z]

theorem ball_half_subset_ball_of_dist_le {α : Type*} [PseudoMetricSpace α]
    {x z : α} {R σ : ℝ} (hxz : dist x z ≤ R) :
    Metric.ball x (σ / 2) ⊆ Metric.ball z (R + σ / 2) := by
  intro w hw
  rw [Metric.mem_ball] at hw ⊢
  linarith [dist_triangle w x z]

theorem ball_half_subset_ball_of_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    {x z : E} {R σ : ℝ} (hxz : ‖z - x‖ < R) :
    Metric.ball x (σ / 2) ⊆ Metric.ball z (R + σ / 2) :=
  ball_half_subset_ball_of_dist_lt (by simpa [dist_eq_norm, norm_sub_rev] using hxz)

theorem card_mul_pow_le_of_disjoint_balls_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (a : ι → E) (z : E) {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) r)
    (hsub : ∀ i ∈ s, Metric.ball (a i) r ⊆ Metric.ball z τ) :
    (s.card : ℝ) * r ^ Module.finrank ℝ E ≤ τ ^ Module.finrank ℝ E := by
  let ω := euclidUnitBallVol (Module.finrank ℝ E)
  have hω : 0 < ω := euclidUnitBallVol_pos _
  have hsum :
      (∑ i ∈ s, MeasureTheory.volume (Metric.ball (a i) r)) ≤
        MeasureTheory.volume (Metric.ball z τ) := by
    rw [← measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have hball : ∀ i : ι, MeasureTheory.volume (Metric.ball (a i) r) =
      ENNReal.ofReal (ω * r ^ Module.finrank ℝ E) :=
    fun i => volume_ball_of_pos (a i) hr
  simp_rw [hball, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [volume_ball_of_pos z hτ] at hsum
  have hnonneg_τ : 0 ≤ ω * τ ^ Module.finrank ℝ E := mul_nonneg hω.le (pow_nonneg hτ.le _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hnonneg_τ] at hsum
  have hmul : ω * ((s.card : ℝ) * r ^ Module.finrank ℝ E) ≤ ω * τ ^ Module.finrank ℝ E := by
    linarith
  exact le_of_mul_le_mul_left hmul hω

theorem card_le_div_pow_of_disjoint_balls_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (a : ι → E) (z : E) {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) r)
    (hsub : ∀ i ∈ s, Metric.ball (a i) r ⊆ Metric.ball z τ) :
    (s.card : ℝ) ≤ (τ / r) ^ Module.finrank ℝ E := by
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact card_mul_pow_le_of_disjoint_balls_subset s a z hr hτ hdisj hsub

theorem cn_card_mul_pow_le_of_disjoint_balls_subset
    {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Cn n) (z : Cn n) {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) r)
    (hsub : ∀ i ∈ s, Metric.ball (a i) r ⊆ Metric.ball z τ) :
    (s.card : ℝ) * r ^ (2 * n) ≤ τ ^ (2 * n) := by
  simpa [finrank_real_cn] using
    card_mul_pow_le_of_disjoint_balls_subset s a z hr hτ hdisj hsub

theorem cn_card_le_div_pow_of_disjoint_balls_subset
    {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Cn n) (z : Cn n) {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) r)
    (hsub : ∀ i ∈ s, Metric.ball (a i) r ⊆ Metric.ball z τ) :
    (s.card : ℝ) ≤ (τ / r) ^ (2 * n) := by
  simpa [finrank_real_cn] using
    card_le_div_pow_of_disjoint_balls_subset s a z hr hτ hdisj hsub

theorem card_le_of_separated_subset_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (a : ι → E) (z : E) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖a i - a j‖)
    (hball : ∀ i ∈ s, ‖z - a i‖ < R) :
    (s.card : ℝ) ≤ ((2 * R + σ) / σ) ^ Module.finrank ℝ E := by
  have hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) (σ / 2) := by
    intro i hi j hj hij
    exact disjoint_ball_half_of_le_norm (hsep i hi j hj hij)
  have hsub : ∀ i ∈ s, Metric.ball (a i) (σ / 2) ⊆ Metric.ball z (R + σ / 2) :=
    fun i hi => ball_half_subset_ball_of_norm_sub_lt (hball i hi)
  have hcard := card_le_div_pow_of_disjoint_balls_subset s a z (half_pos hσ)
    (by linarith) hdisj hsub
  have hratio : (R + σ / 2) / (σ / 2) = (2 * R + σ) / σ := by
    field_simp [hσ.ne']
  simpa [hratio] using hcard

theorem cn_card_le_of_separated_subset_ball
    {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Cn n) (z : Cn n) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖a i - a j‖)
    (hball : ∀ i ∈ s, ‖z - a i‖ < R) :
    (s.card : ℝ) ≤ ((2 * R + σ) / σ) ^ (2 * n) := by
  simpa [finrank_real_cn] using
    card_le_of_separated_subset_ball s a z hR hσ hsep hball

end Packing

end Catlin.Standard.Calculus.LebesgueBalls
