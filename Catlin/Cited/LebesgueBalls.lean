import Catlin.Standard.Calculus.LebesgueBalls

/-!
# Lebesgue measure of balls

Proves the foundational leaf `Catlin.Cited.lebesgueBalls` from
`Catlin.Standard.Calculus.LebesgueBalls` (backed by Mathlib's `InnerProductSpace.volume_ball`,
`Measure.addHaar_ball_of_pos`, `Measure.addHaar_closedBall_eq_addHaar_ball`, `measure_mono`,
`measure_biUnion_finset`, and `measure_iUnion`), with zero `sorry` and zero custom axioms:
* On `ℂⁿ ≅ ℝ^{2n}` (`Cn n`), `volume (Metric.ball x ρ) = ENNReal.ofReal (ω_{2n} * ρ ^ (2 * n))`
  with `ω_{2n} = π ^ n / n! > 0` (`lebesgueBalls_cnUnitVol n`), for all `ρ > 0` (and all `ρ ≥ 0`
  when `1 ≤ n`).
* Lebesgue measure is monotone (`measure_mono`) and additive on finite and countable pairwise
  disjoint families of measurable sets (`measure_biUnion_finset` / `measure_iUnion`).

Also exports explicit `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}` measure-preserving identification, `ℝ^d` and general
finite-dimensional real `InnerProductSpace` variants, `Measure.real` / closed-ball corollaries, and
ball-packing cardinality bounds tailored to `Catlin.C87.W8.separatedNet`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Catlin
open Catlin.Standard.Calculus

namespace Catlin.Cited

/-- Explicit `2n`-dimensional unit-ball volume `ω_{2n} = π ^ n / n!` on `Cn n = ℂⁿ ≅ ℝ^{2n}`. -/
noncomputable abbrev lebesgueBalls_cnUnitVol (n : ℕ) : ℝ :=
  LebesgueBalls.cnUnitBallVol n

/-- Explicit `d`-dimensional Euclidean unit-ball volume `ω_d = √π ^ d / Γ(d / 2 + 1)` on `ℝ^d`. -/
noncomputable abbrev lebesgueBalls_euclidUnitVol (d : ℕ) : ℝ :=
  LebesgueBalls.euclidUnitBallVol d

/-- [found:lebesgue-balls] Lebesgue measure of balls on `ℂⁿ ≅ ℝ^{2n}`:
1. `0 < ω_{2n}` where `ω_{2n} = lebesgueBalls_cnUnitVol n = π ^ n / n!`;
2. `MeasureTheory.volume (Metric.ball x ρ) = ENNReal.ofReal (ω_{2n} * ρ ^ (2 * n))` for every
   `x : Cn n` and `ρ > 0`;
3. Lebesgue measure is monotone (`A ⊆ B → volume A ≤ volume B`);
4. Lebesgue measure is additive on binary disjoint measurable sets;
5. Lebesgue measure is additive on finite disjoint unions of measurable sets;
6. Lebesgue measure is countably additive on pairwise disjoint families of measurable sets. -/
theorem lebesgueBalls (n : ℕ) :
    0 < lebesgueBalls_cnUnitVol n ∧
    (∀ (x : Cn n) {ρ : ℝ}, 0 < ρ →
      MeasureTheory.volume (Metric.ball x ρ) =
        ENNReal.ofReal (lebesgueBalls_cnUnitVol n * ρ ^ (2 * n))) ∧
    (∀ {A B : Set (Cn n)}, A ⊆ B →
      MeasureTheory.volume A ≤ MeasureTheory.volume B) ∧
    (∀ {A B : Set (Cn n)}, Disjoint A B → MeasurableSet A → MeasurableSet B →
      MeasureTheory.volume (A ∪ B) = MeasureTheory.volume A + MeasureTheory.volume B) ∧
    (∀ {ι : Type} (s : Finset ι) (f : ι → Set (Cn n)),
      (∀ i ∈ s, MeasurableSet (f i)) →
      (s : Set ι).PairwiseDisjoint f →
      MeasureTheory.volume (⋃ i ∈ s, f i) = ∑ i ∈ s, MeasureTheory.volume (f i)) ∧
    (∀ {ι : Type} [Countable ι] (f : ι → Set (Cn n)),
      (∀ i, MeasurableSet (f i)) →
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      MeasureTheory.volume (⋃ i, f i) = ∑' i, MeasureTheory.volume (f i)) :=
  ⟨LebesgueBalls.cnUnitBallVol_pos n,
   fun x _ hρ => LebesgueBalls.cn_volume_ball_of_pos x hρ,
   fun hAB => measure_mono hAB,
   fun hdisj _hA hB => measure_union hdisj hB,
   fun s f hf hdisj => LebesgueBalls.measure_biUnion_finset_disjoint MeasureTheory.volume s f hdisj hf,
   fun f hf hdisj => LebesgueBalls.measure_iUnion_countable_disjoint MeasureTheory.volume f hdisj hf⟩

/-! ### Unit ball volume properties and existential packaging -/

theorem lebesgueBalls_cnUnitVol_pos (n : ℕ) : 0 < lebesgueBalls_cnUnitVol n :=
  LebesgueBalls.cnUnitBallVol_pos n

theorem lebesgueBalls_cnUnitVol_eq (n : ℕ) :
    lebesgueBalls_cnUnitVol n = Real.pi ^ n / (n.factorial : ℝ) :=
  rfl

theorem lebesgueBalls_cnUnitVol_eq_toReal (n : ℕ) :
    lebesgueBalls_cnUnitVol n = MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) :=
  LebesgueBalls.cnUnitBallVol_eq_toReal n

theorem lebesgueBalls_euclidUnitVol_pos (d : ℕ) : 0 < lebesgueBalls_euclidUnitVol d :=
  LebesgueBalls.euclidUnitBallVol_pos d

theorem lebesgueBalls_euclidUnitVol_two_mul (n : ℕ) :
    lebesgueBalls_euclidUnitVol (2 * n) = lebesgueBalls_cnUnitVol n :=
  LebesgueBalls.euclidUnitBallVol_two_mul n

theorem lebesgueBalls_euclidUnitVol_eq_toReal (d : ℕ) :
    lebesgueBalls_euclidUnitVol d =
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  LebesgueBalls.euclidUnitBallVol_eq_toReal d

/-- Existential-constant packaging of `Catlin.Cited.lebesgueBalls` on `Cn n`. -/
theorem lebesgueBalls_exists (n : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧
      ∀ (x : Cn n) {ρ : ℝ}, 0 < ρ →
        MeasureTheory.volume (Metric.ball x ρ) = ENNReal.ofReal (ω * ρ ^ (2 * n)) :=
  ⟨lebesgueBalls_cnUnitVol n, lebesgueBalls_cnUnitVol_pos n,
    fun x _ hρ => (lebesgueBalls n).2.1 x hρ⟩

/-! ### Ball, closed-ball, and `Measure.real` formulas on `Cn n` -/

theorem lebesgueBalls_ball {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_cnUnitVol n * ρ ^ (2 * n)) :=
  LebesgueBalls.cn_volume_ball_of_pos x hρ

theorem lebesgueBalls_ball_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_cnUnitVol n * ρ ^ (2 * n)) :=
  LebesgueBalls.cn_volume_ball_of_nonneg hn x hρ

theorem lebesgueBalls_closedBall {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (lebesgueBalls_cnUnitVol n * ρ ^ (2 * n)) :=
  LebesgueBalls.cn_volume_closedBall_of_pos x hρ

theorem lebesgueBalls_closedBall_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (lebesgueBalls_cnUnitVol n * ρ ^ (2 * n)) :=
  LebesgueBalls.cn_volume_closedBall_of_nonneg hn x hρ

theorem lebesgueBalls_ball_real {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = lebesgueBalls_cnUnitVol n * ρ ^ (2 * n) :=
  LebesgueBalls.cn_volumeReal_ball_of_pos x hρ

theorem lebesgueBalls_ball_real_nonneg {n : ℕ} (hn : 1 ≤ n) (x : Cn n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = lebesgueBalls_cnUnitVol n * ρ ^ (2 * n) :=
  LebesgueBalls.cn_volumeReal_ball_of_nonneg hn x hρ

theorem lebesgueBalls_ball_pos {n : ℕ} (x : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < MeasureTheory.volume (Metric.ball x ρ) :=
  LebesgueBalls.cn_volume_ball_pos x hρ

theorem lebesgueBalls_ball_lt_top {n : ℕ} (x : Cn n) (ρ : ℝ) :
    MeasureTheory.volume (Metric.ball x ρ) < ⊤ :=
  LebesgueBalls.cn_volume_ball_lt_top x ρ

/-! ### `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}`, Euclidean `ℝ^d`, and general inner product space variants -/

/-- Canonical real linear isometric equivalence `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}`. -/
noncomputable def lebesgueBalls_cnRealEquiv (n : ℕ) :
    Cn n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LebesgueBalls.cnRealEquiv n

theorem lebesgueBalls_measurePreserving_cnRealEquiv (n : ℕ) :
    MeasurePreserving (lebesgueBalls_cnRealEquiv n) MeasureTheory.volume MeasureTheory.volume :=
  LebesgueBalls.measurePreserving_cnRealEquiv n

theorem lebesgueBalls_euclid_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol d * ρ ^ d) :=
  LebesgueBalls.euclid_volume_ball_of_pos x hρ

theorem lebesgueBalls_euclid_ball_nonneg {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol d * ρ ^ d) :=
  LebesgueBalls.euclid_volume_ball_of_nonneg hd x hρ

theorem lebesgueBalls_euclid_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol d * ρ ^ d) :=
  LebesgueBalls.euclid_volume_closedBall_of_pos x hρ

theorem lebesgueBalls_euclid_ball_real {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) = lebesgueBalls_euclidUnitVol d * ρ ^ d :=
  LebesgueBalls.euclid_volumeReal_ball_of_pos x hρ

theorem lebesgueBalls_innerProduct_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) :=
  LebesgueBalls.volume_ball_of_pos x hρ

theorem lebesgueBalls_innerProduct_ball_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) :=
  LebesgueBalls.volume_ball_of_nonneg x hρ

theorem lebesgueBalls_innerProduct_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (lebesgueBalls_euclidUnitVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E) :=
  LebesgueBalls.volume_closedBall_of_pos x hρ

theorem lebesgueBalls_innerProduct_ball_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (Metric.ball x ρ) =
      lebesgueBalls_euclidUnitVol (Module.finrank ℝ E) * ρ ^ Module.finrank ℝ E :=
  LebesgueBalls.volumeReal_ball_of_pos x hρ

/-! ### Universe-polymorphic monotonicity and disjoint-union additivity -/

theorem lebesgueBalls_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hAB : A ⊆ B) :
    μ A ≤ μ B :=
  LebesgueBalls.measure_mono_subset μ hAB

theorem lebesgueBalls_union_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hdisj : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ (A ∪ B) = μ A + μ B :=
  LebesgueBalls.measure_union_disjoint μ hdisj hA hB

theorem lebesgueBalls_biUnion_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) :=
  LebesgueBalls.measure_biUnion_finset_disjoint μ s f hdisj hf

theorem lebesgueBalls_iUnion {α ι : Type*} [MeasurableSpace α] [Countable ι] (μ : Measure α)
    (f : ι → Set α)
    (hdisj : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i, f i) = ∑' i, μ (f i) :=
  LebesgueBalls.measure_iUnion_countable_disjoint μ f hdisj hf

/-! ### Ball-packing and separated-net overlap bounds for `c87:aux:W8-cover` -/

theorem lebesgueBalls_card_le_of_disjoint_balls_subset
    {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Cn n) (z : Cn n) {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) r)
    (hsub : ∀ i ∈ s, Metric.ball (a i) r ⊆ Metric.ball z τ) :
    (s.card : ℝ) ≤ (τ / r) ^ (2 * n) :=
  LebesgueBalls.cn_card_le_div_pow_of_disjoint_balls_subset s a z hr hτ hdisj hsub

theorem lebesgueBalls_separated_card_le
    {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Cn n) (z : Cn n) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖a i - a j‖)
    (hball : ∀ i ∈ s, ‖z - a i‖ < R) :
    (s.card : ℝ) ≤ ((2 * R + σ) / σ) ^ (2 * n) :=
  LebesgueBalls.cn_card_le_of_separated_subset_ball s a z hR hσ hsep hball

theorem lebesgueBalls_innerProduct_separated_card_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (a : ι → E) (z : E) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖a i - a j‖)
    (hball : ∀ i ∈ s, ‖z - a i‖ < R) :
    (s.card : ℝ) ≤ ((2 * R + σ) / σ) ^ Module.finrank ℝ E :=
  LebesgueBalls.card_le_of_separated_subset_ball s a z hR hσ hsep hball

end Catlin.Cited
