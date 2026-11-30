import Mathlib
import Catlin.Core.All
import Catlin.Standard.Calculus.CompactBounded
import CConvexGromov.Cited.HormanderExhaustion
import CConvexGromov.Foundations.API.Psh

/-!
# Catlin.Standard.DbarTheory.Hormander.PseudoconvexExhaustion

Smooth bounded pseudoconvex exhaustion of an arbitrary (possibly unbounded) pseudoconvex open
set `Ω ⊆ ℂⁿ` (`Catlin.IsPseudoconvex Ω`):

* `isPseudoconvex_sublevel`: bounded open pseudoconvex sublevel sets `{z ∈ Ω | p z < m}` via
  composition with `t ↦ (m - t)⁻¹`.
* `exists_smooth_pseudoconvex_exhaustion`: constructs nested bounded smooth pseudoconvex open
  sets `U ν` with `closure (U ν) ⊆ U (ν + 1) ∩ Ω` and `⋃ ν, U ν = Ω` from
  `CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion` (target of
  `pf-p10-hormander-exhaustion`).
* `exists_subset_exhaustion_of_isCompact`: every compact subset `K ⊆ Ω` lies in some `U ν`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.PseudoconvexExhaustion

/-- `t ↦ (m - t)⁻¹` is convex on `(-∞, m)`. -/
private lemma convexOn_inv_sub (m : ℝ) :
    ConvexOn ℝ (Set.Iio m) (fun t => (m - t)⁻¹) := by
  refine ⟨convex_Iio m, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Set.mem_Iio] at hx hy
  simp only [smul_eq_mul]
  let X : ℝ := m - x
  let Y : ℝ := m - y
  have hX : 0 < X := sub_pos.mpr hx
  have hY : 0 < Y := sub_pos.mpr hy
  have hcomb : m - (a * x + b * y) = a * X + b * Y := by
    calc m - (a * x + b * y) = (a + b) * m - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * X + b * Y := by dsimp [X, Y]; ring
  have hXY_pos : 0 < a * X + b * Y := by
    have : 0 < a ∨ 0 < b := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · right; linarith
      · left; exact ha'
    rcases this with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hX) (mul_nonneg hb hY.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hX.le) (mul_pos hb' hY)
  rw [hcomb, inv_le_iff_one_le_mul₀ hXY_pos]
  have h_diff : (a * X + b * Y) * (a * X⁻¹ + b * Y⁻¹) - 1 =
      a * b * (X - Y) ^ 2 / (X * Y) := by
    have h_alg : (a * X + b * Y) * (a * Y + b * X) - (a + b) ^ 2 * (X * Y) =
        a * b * (X - Y) ^ 2 := by ring
    rw [hab, one_pow, one_mul] at h_alg
    field_simp [hX.ne', hY.ne']
    linarith
  have h_nonneg : 0 ≤ a * b * (X - Y) ^ 2 / (X * Y) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hX hY).le
  linarith

/-- Helper: any compact subset of a monotone open exhaustion lies in a single stage. -/
private lemma subset_exhaustion_of_isCompact_aux {n : ℕ} {Ω : Set (Cn n)}
    {U : ℕ → Set (Cn n)} (hU_open : ∀ ν, IsOpen (U ν))
    (hU_mono : Monotone U) (hU_union : (⋃ ν, U ν) = Ω)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ ν : ℕ, K ⊆ U ν := by
  have hcov : K ⊆ ⋃ ν : ℕ, U ν := hU_union ▸ hK_sub
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hcov
  refine ⟨t.sup id, fun x hx => ?_⟩
  obtain ⟨ν, hνt, hxν⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact hU_mono (Finset.le_sup (f := id) hνt) hxν

/-- Sublevel sets `{z ∈ Ω | p z < m}` of a continuous plurisubharmonic exhaustion function `p`
on an open set `Ω ⊆ ℂⁿ` are open, bounded, and pseudoconvex. -/
theorem isPseudoconvex_sublevel {n : ℕ} {Ω : Set (Cn n)} {p : Cn n → ℝ}
    (hΩ : IsOpen Ω) (hp_psh : CConvexGromov.IsContinuousPSH Ω p)
    (hp_comp : ∀ c : ℝ, IsCompact {z | z ∈ Ω ∧ p z ≤ c}) (m : ℝ) :
    IsOpen {z | z ∈ Ω ∧ p z < m} ∧
    Bornology.IsBounded {z | z ∈ Ω ∧ p z < m} ∧
    CConvexGromov.IsPseudoconvex {z | z ∈ Ω ∧ p z < m} := by
  let D : Set (Cn n) := {z | z ∈ Ω ∧ p z < m}
  have hD_open : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h1 : Ω ∈ 𝓝 z := hΩ.mem_nhds hz.1
    have h2 : {y | p y < m} ∈ 𝓝 z :=
      (hp_psh.1.continuousAt (hΩ.mem_nhds hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)
    exact Filter.inter_mem h1 h2
  have hD_bdd : Bornology.IsBounded D :=
    (hp_comp m).isBounded.subset fun _ hz => ⟨hz.1, hz.2.le⟩
  have hD_psh : CConvexGromov.IsContinuousPSH D (fun z => (m - p z)⁻¹) := by
    refine (hp_psh.mono (fun _ hz => hz.1)).convex_mono_comp
      (convex_Iio m) (fun _ hz => hz.2) ?_ (convexOn_inv_sub m) ?_
    · exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht => (sub_pos.mpr ht).ne'
    · intro x _ y hy hxy
      exact inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hxy m)
  refine ⟨hD_open, hD_bdd, hD_open, fun z => (m - p z)⁻¹, hD_psh, fun c => ?_⟩
  by_cases hc : c ≤ 0
  · have h_empty : {z | z ∈ D ∧ (m - p z)⁻¹ ≤ c} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le, D]
      intro hz
      have hpos : 0 < (m - p z)⁻¹ := inv_pos.mpr (sub_pos.mpr hz.2)
      exact hc.trans_lt hpos
    rw [h_empty]
    exact isCompact_empty
  · push Not at hc
    have h_eq : {z | z ∈ D ∧ (m - p z)⁻¹ ≤ c} = {z | z ∈ Ω ∧ p z ≤ m - c⁻¹} := by
      ext z
      simp only [Set.mem_ofPred_eq, D]
      constructor
      · rintro ⟨⟨hzΩ, hzm⟩, hle⟩
        have hpos : 0 < m - p z := sub_pos.mpr hzm
        have h1 : c⁻¹ ≤ m - p z := (inv_le_comm₀ hpos hc).mp hle
        exact ⟨hzΩ, by linarith⟩
      · rintro ⟨hzΩ, hle⟩
        have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
        have hzm : p z < m := by linarith
        have hpos : 0 < m - p z := sub_pos.mpr hzm
        refine ⟨⟨hzΩ, hzm⟩, ?_⟩
        exact (inv_le_comm₀ hpos hc).mpr (by linarith)
    rw [h_eq]
    exact hp_comp (m - c⁻¹)

/-- Every (possibly unbounded) pseudoconvex open set `Ω ⊆ ℂⁿ` admits an exhaustion by bounded
smooth pseudoconvex open sets `U ν` with `closure (U ν) ⊆ U (ν + 1) ∩ Ω` and `⋃ ν, U ν = Ω`. -/
theorem exists_smooth_pseudoconvex_exhaustion {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω) :
    ∃ U : ℕ → Set (Cn n),
      (∀ ν, Bornology.IsBounded (U ν)) ∧
      (∀ ν, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ Ω) ∧
      (∀ ν, CConvexGromov.IsPseudoconvex (U ν) ∧ CConvexGromov.HasSmoothBoundary (U ν)) ∧
      (⋃ ν, U ν) = Ω := by
  classical
  rcases hΩ with ⟨hΩ_open, p, hp_psh, hp_comp⟩
  let D : ℕ → Set (Cn n) := fun m => {z | z ∈ Ω ∧ p z < (m : ℝ)}
  have hD : ∀ m : ℕ,
      IsOpen (D m) ∧ Bornology.IsBounded (D m) ∧ CConvexGromov.IsPseudoconvex (D m) :=
    fun m => isPseudoconvex_sublevel hΩ_open hp_psh hp_comp (m : ℝ)
  have hW_exists : ∀ m : ℕ, ∃ W : ℕ → Set (Cn n),
      (∀ k, closure (W k) ⊆ W (k + 1) ∧ closure (W k) ⊆ D m) ∧
      (∀ k, CConvexGromov.IsPseudoconvex (W k) ∧ CConvexGromov.HasSmoothBoundary (W k)) ∧
      (⋃ k, W k) = D m :=
    fun m => CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion (D m) (hD m).2.1 (hD m).2.2
  let W : ℕ → ℕ → Set (Cn n) := fun m => Classical.choose (hW_exists m)
  have hW_sub : ∀ m k, closure (W m k) ⊆ W m (k + 1) ∧ closure (W m k) ⊆ D m :=
    fun m => (Classical.choose_spec (hW_exists m)).1
  have hW_pc : ∀ m k,
      CConvexGromov.IsPseudoconvex (W m k) ∧ CConvexGromov.HasSmoothBoundary (W m k) :=
    fun m => (Classical.choose_spec (hW_exists m)).2.1
  have hW_union : ∀ m, (⋃ k, W m k) = D m :=
    fun m => (Classical.choose_spec (hW_exists m)).2.2
  have hW_mono : ∀ m, Monotone (W m) := fun m =>
    monotone_nat_of_le_succ fun k => subset_closure.trans (hW_sub m k).1
  have hstep : ∀ (ν : ℕ) (S : Set (Cn n)),
      Bornology.IsBounded S → closure S ⊆ D ν →
      ∃ S' : Set (Cn n),
        Bornology.IsBounded S' ∧
        closure S' ⊆ D (ν + 1) ∧
        CConvexGromov.IsPseudoconvex S' ∧
        CConvexGromov.HasSmoothBoundary S' ∧
        closure S ⊆ S' ∧
        {z | z ∈ Ω ∧ p z ≤ (ν : ℝ)} ⊆ S' := by
    intro ν S hS_bdd hS_cl
    let K : Set (Cn n) := closure S ∪ {z | z ∈ Ω ∧ p z ≤ (ν : ℝ)}
    have hK_comp : IsCompact K :=
      (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hS_bdd).union
        (hp_comp (ν : ℝ))
    have hK_sub : K ⊆ D (ν + 1) := by
      intro z hz
      rcases hz with hz_cl | ⟨hzΩ, hzp⟩
      · obtain ⟨hzΩ, hzp⟩ := hS_cl hz_cl
        exact ⟨hzΩ, lt_trans hzp (by exact_mod_cast Nat.lt_succ_self ν)⟩
      · exact ⟨hzΩ, lt_of_le_of_lt hzp (by exact_mod_cast Nat.lt_succ_self ν)⟩
    obtain ⟨k, hk⟩ := subset_exhaustion_of_isCompact_aux
      (fun k => (hW_pc (ν + 1) k).1.1) (hW_mono (ν + 1)) (hW_union (ν + 1)) hK_comp hK_sub
    exact ⟨W (ν + 1) k,
      (hD (ν + 1)).2.1.subset (subset_closure.trans (hW_sub (ν + 1) k).2),
      (hW_sub (ν + 1) k).2,
      (hW_pc (ν + 1) k).1,
      (hW_pc (ν + 1) k).2,
      Set.subset_union_left.trans hk,
      Set.subset_union_right.trans hk⟩
  let build : ∀ ν : ℕ, {S : Set (Cn n) //
      Bornology.IsBounded S ∧ closure S ⊆ D ν ∧
      CConvexGromov.IsPseudoconvex S ∧ CConvexGromov.HasSmoothBoundary S} :=
    Nat.rec
      ⟨W 0 0,
        (hD 0).2.1.subset (subset_closure.trans (hW_sub 0 0).2),
        (hW_sub 0 0).2,
        (hW_pc 0 0).1,
        (hW_pc 0 0).2⟩
      fun ν prev =>
        ⟨Classical.choose (hstep ν prev.1 prev.2.1 prev.2.2.1),
          (Classical.choose_spec (hstep ν prev.1 prev.2.1 prev.2.2.1)).1,
          (Classical.choose_spec (hstep ν prev.1 prev.2.1 prev.2.2.1)).2.1,
          (Classical.choose_spec (hstep ν prev.1 prev.2.1 prev.2.2.1)).2.2.1,
          (Classical.choose_spec (hstep ν prev.1 prev.2.1 prev.2.2.1)).2.2.2.1⟩
  let U : ℕ → Set (Cn n) := fun ν => (build ν).1
  refine ⟨U, fun ν => (build ν).2.1, fun ν => ⟨?_, ?_⟩,
    fun ν => ⟨(build ν).2.2.2.1, (build ν).2.2.2.2⟩, ?_⟩
  · exact (Classical.choose_spec (hstep ν (build ν).1 (build ν).2.1 (build ν).2.2.1)).2.2.2.2.1
  · exact fun _ hz => ((build ν).2.2.1 hz).1
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν⟩
      exact ((build ν).2.2.1 (subset_closure hν)).1
    · intro hzΩ
      obtain ⟨ν, hν⟩ := exists_nat_ge (p z)
      exact ⟨ν + 1,
        (Classical.choose_spec (hstep ν (build ν).1 (build ν).2.1 (build ν).2.2.1)).2.2.2.2.2
          ⟨hzΩ, hν⟩⟩

/-- Any compact subset `K ⊆ Ω` of an increasing open exhaustion `U ν ↑ Ω` is contained in some
`U ν`. -/
theorem exists_subset_exhaustion_of_isCompact {n : ℕ} {Ω : Set (Cn n)}
    {U : ℕ → Set (Cn n)} (hU_open : ∀ ν, IsOpen (U ν))
    (hU_mono : Monotone U) (hU_union : (⋃ ν, U ν) = Ω)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ ν : ℕ, K ⊆ U ν :=
  subset_exhaustion_of_isCompact_aux hU_open hU_mono hU_union hK hK_sub

end Catlin.Standard.DbarTheory.Hormander.PseudoconvexExhaustion
