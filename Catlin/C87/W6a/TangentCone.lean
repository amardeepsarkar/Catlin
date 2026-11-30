import Catlin.C87.W6a.Setting

/-!
# Catlin.C87.W6a.TangentCone

Whitney tangent cone `C_0 X` at `0 ∈ ℂⁿ` of a set germ `X` at `0` (blueprint definition
`c87:def:W6-tangent-cone`; Catlin 1987 (3.3), p. 141, with erratum `c87:err:W6-33`).

* `tangentConeSeq X`: limits of `c_ν • z_ν` along sequences `z_ν ∈ X \ {0}` with `z_ν → 0`.
* `tangentConeSet X`: limits of `c_ν • z_ν` along sequences `z_ν ∈ X` with `z_ν → 0`. Equals
  `tangentConeSeq X` whenever `0 ∈ closure (X \ {0})` (in particular for every analytic germ of
  dimension `≥ 1`), equals `{0}` on `{0}` (matching Catlin (3.2) and `found:tangent-cone` at
  dimension `0`), and equals `∅` on `∅` (matching `(G1)` of `c87:def:W6-good-set`).
* `Catlin.C87.W6.tangentCone`: quotient lift of `tangentConeSet` to `SetGerm0 n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- Punctured sequential tangent cone: limits `w = lim (c_ν • z_ν)` along `z_ν ∈ X \ {0}` with
`z_ν → 0`. -/
def tangentConeSeq {n : ℕ} (X : Set (Cn n)) : Set (Cn n) :=
  {w : Cn n | ∃ (z : ℕ → Cn n) (c : ℕ → ℂ),
    (∀ ν, z ν ∈ X ∧ z ν ≠ 0) ∧
    Filter.Tendsto z Filter.atTop (𝓝 (0 : Cn n)) ∧
    Filter.Tendsto (fun ν => c ν • z ν) Filter.atTop (𝓝 w)}

/-- Sequential tangent cone of `X ⊆ ℂⁿ` at `0`: limits `w = lim (c_ν • z_ν)` along `z_ν ∈ X`
with `z_ν → 0`. Agrees with `tangentConeSeq X` for all `w ≠ 0` and whenever `0 ∈ closure (X \ {0})`,
while also satisfying `0 ∈ tangentConeSet {0}` (`tangentConeSet {0} = {0}`). -/
def tangentConeSet {n : ℕ} (X : Set (Cn n)) : Set (Cn n) :=
  {w : Cn n | ∃ (z : ℕ → Cn n) (c : ℕ → ℂ),
    (∀ ν, z ν ∈ X) ∧
    Filter.Tendsto z Filter.atTop (𝓝 (0 : Cn n)) ∧
    Filter.Tendsto (fun ν => c ν • z ν) Filter.atTop (𝓝 w)}

private noncomputable def extractStrictMono {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ m ≥ N, P m) : ℕ → ℕ
  | 0 => Classical.choose (h 0)
  | k + 1 => Classical.choose (h (extractStrictMono h k + 1))

private theorem extractStrictMono_spec {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ m ≥ N, P m) :
    StrictMono (extractStrictMono h) ∧ ∀ k, P (extractStrictMono h k) := by
  refine ⟨strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · have hspec := Classical.choose_spec (h (extractStrictMono h k + 1))
    exact Nat.lt_of_succ_le hspec.1
  · cases k with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ k => exact (Classical.choose_spec (h (extractStrictMono h k + 1))).2

theorem tangentConeSet_eq_union_seq {n : ℕ} (X : Set (Cn n)) :
    tangentConeSet X = {w : Cn n | w = 0 ∧ (0 : Cn n) ∈ closure X} ∪ tangentConeSeq X := by
  ext w
  constructor
  · rintro ⟨z, c, hzX, hz0, hcw⟩
    by_cases hfreq : ∀ N : ℕ, ∃ m ≥ N, z m ≠ 0
    · right
      let φ := extractStrictMono hfreq
      obtain ⟨hφ_mono, hφ_ne⟩ := extractStrictMono_spec hfreq
      exact ⟨z ∘ φ, c ∘ φ, fun k => ⟨hzX (φ k), hφ_ne k⟩,
        hz0.comp hφ_mono.tendsto_atTop, hcw.comp hφ_mono.tendsto_atTop⟩
    · left
      obtain ⟨N, hN⟩ := Classical.not_forall.mp hfreq
      have hall0 : ∀ m ≥ N, z m = 0 := by
        intro m hm
        by_contra hne
        exact hN ⟨m, hm, hne⟩
      have h0cl : (0 : Cn n) ∈ closure X :=
        subset_closure (hall0 N le_rfl ▸ hzX N)
      have hcz0 : Filter.Tendsto (fun ν => c ν • z ν) Filter.atTop (𝓝 (0 : Cn n)) := by
        refine tendsto_const_nhds.congr' ?_
        exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by simp [hall0 m hm]⟩
      exact ⟨tendsto_nhds_unique hcw hcz0, h0cl⟩
  · rintro (⟨rfl, h0cl⟩ | ⟨z, c, hzX, hz0, hcw⟩)
    · obtain ⟨z, hzX, hz0⟩ := mem_closure_iff_seq_limit.mp h0cl
      exact ⟨z, fun _ => 0, hzX, hz0, by simp only [zero_smul]; exact tendsto_const_nhds⟩
    · exact ⟨z, c, fun ν => (hzX ν).1, hz0, hcw⟩

theorem mem_tangentConeSet_ne_zero_iff {n : ℕ} {X : Set (Cn n)} {w : Cn n} (hw : w ≠ 0) :
    w ∈ tangentConeSet X ↔ w ∈ tangentConeSeq X := by
  rw [tangentConeSet_eq_union_seq]
  simp [hw]

theorem tangentConeSet_congr_of_eventuallyEq {n : ℕ} {X₁ X₂ : Set (Cn n)}
    (h : X₁ =ᶠ[𝓝 (0 : Cn n)] X₂) : tangentConeSet X₁ = tangentConeSet X₂ := by
  have hiff_ev : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ X₁ ↔ z ∈ X₂ :=
    h.mono fun _ hz => Eq.to_iff hz
  ext w
  constructor
  · rintro ⟨z, c, hzX₁, hz0, hcw⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz0.eventually hiff_ev)
    exact ⟨fun k => z (k + N), fun k => c (k + N),
      fun k => (hN (k + N) (Nat.le_add_left N k)).mp (hzX₁ (k + N)),
      (Filter.tendsto_add_atTop_iff_nat N).mpr hz0,
      (Filter.tendsto_add_atTop_iff_nat N).mpr hcw⟩
  · rintro ⟨z, c, hzX₂, hz0, hcw⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz0.eventually hiff_ev)
    exact ⟨fun k => z (k + N), fun k => c (k + N),
      fun k => (hN (k + N) (Nat.le_add_left N k)).mpr (hzX₂ (k + N)),
      (Filter.tendsto_add_atTop_iff_nat N).mpr hz0,
      (Filter.tendsto_add_atTop_iff_nat N).mpr hcw⟩

/-- [c87:def:W6-tangent-cone] Whitney tangent cone `C_0 X ⊆ ℂⁿ` of a set germ `X` at `0 ∈ ℂⁿ`
(Catlin 1987 (3.3), p. 141): the set of limits `w = lim (λ_ν • z_ν)` along sequences `z_ν` in a
representative of `X` with `z_ν → 0` and scalars `λ_ν ∈ ℂ`. -/
def tangentCone {n : ℕ} (X : SetGerm0 n) : Set (Cn n) :=
  Quotient.liftOn' X tangentConeSet fun _ _ h => tangentConeSet_congr_of_eventuallyEq h

section API

variable {n : ℕ}

@[simp] theorem tangentCone_ofSet (X : Set (Cn n)) :
    tangentCone (SetGerm.ofSet X) = tangentConeSet X := rfl

@[simp] theorem tangentCone_bot : tangentCone (⊥ : SetGerm0 n) = ∅ := by
  change tangentConeSet (∅ : Set (Cn n)) = ∅
  ext w
  simp [tangentConeSet]

@[simp] theorem tangentCone_singleton_zero :
    tangentCone (SetGerm.ofSet {(0 : Cn n)}) = {(0 : Cn n)} := by
  ext w
  simp only [tangentCone_ofSet, tangentConeSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, c, hz, _, hcw⟩
    have hcz : (fun ν => c ν • z ν) = fun _ => 0 := by
      funext ν; simp [hz ν]
    rw [hcz] at hcw
    exact tendsto_nhds_unique hcw tendsto_const_nhds
  · rintro rfl
    exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, tendsto_const_nhds,
      by simp only [zero_smul]; exact tendsto_const_nhds⟩

theorem zero_mem_tangentCone_of_memBase {X : SetGerm0 n} (h : X.MemBase) :
    (0 : Cn n) ∈ tangentCone X := by
  induction X using Quotient.inductionOn' with
  | h S =>
    exact ⟨fun _ => 0, fun _ => 0, fun _ => h, tendsto_const_nhds,
      by simp only [zero_smul]; exact tendsto_const_nhds⟩

/-- Complex scaling invariance `λ • C_0 X ⊆ C_0 X` (`c87:aux:W6-cone` (a)). -/
theorem smul_mem_tangentCone {X : SetGerm0 n} (a : ℂ) {w : Cn n} (hw : w ∈ tangentCone X) :
    a • w ∈ tangentCone X := by
  induction X using Quotient.inductionOn' with
  | h S =>
    obtain ⟨z, c, hz, hz0, hcw⟩ := hw
    refine ⟨z, fun ν => a * c ν, hz, hz0, ?_⟩
    have hsmul : (fun ν => (a * c ν) • z ν) = fun ν => a • (c ν • z ν) := by
      funext ν; rw [mul_smul]
    rw [hsmul]
    exact hcw.const_smul a

theorem tangentCone_mono {X₁ X₂ : SetGerm0 n} (h : X₁ ≤ X₂) :
    tangentCone X₁ ⊆ tangentCone X₂ := by
  induction X₁ using Quotient.inductionOn' with
  | h S₁ =>
    induction X₂ using Quotient.inductionOn' with
    | h S₂ =>
      rintro w ⟨z, c, hz₁, hz0, hcw⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz0.eventually h)
      exact ⟨fun k => z (k + N), fun k => c (k + N),
        fun k => hN (k + N) (Nat.le_add_left N k) (hz₁ (k + N)),
        (Filter.tendsto_add_atTop_iff_nat N).mpr hz0,
        (Filter.tendsto_add_atTop_iff_nat N).mpr hcw⟩

/-- Union distributivity `C_0(X₁ ∪ X₂) = C_0 X₁ ∪ C_0 X₂` (`c87:aux:W6-cone` (a)). -/
@[simp] theorem tangentCone_sup (X₁ X₂ : SetGerm0 n) :
    tangentCone (X₁ ⊔ X₂) = tangentCone X₁ ∪ tangentCone X₂ := by
  apply Set.Subset.antisymm
  · induction X₁ using Quotient.inductionOn' with
    | h S₁ =>
      induction X₂ using Quotient.inductionOn' with
      | h S₂ =>
        rintro w ⟨z, c, hzU, hz0, hcw⟩
        by_cases hfreq₁ : ∀ N : ℕ, ∃ m ≥ N, z m ∈ S₁
        · left
          let φ := extractStrictMono hfreq₁
          obtain ⟨hφ_mono, hφ_S₁⟩ := extractStrictMono_spec hfreq₁
          exact ⟨z ∘ φ, c ∘ φ, hφ_S₁,
            hz0.comp hφ_mono.tendsto_atTop, hcw.comp hφ_mono.tendsto_atTop⟩
        · right
          obtain ⟨N, hN⟩ := Classical.not_forall.mp hfreq₁
          have hall₂ : ∀ m ≥ N, z m ∈ S₂ := by
            intro m hm
            rcases hzU m with hm1 | hm2
            · exact False.elim (hN ⟨m, hm, hm1⟩)
            · exact hm2
          exact ⟨fun k => z (k + N), fun k => c (k + N),
            fun k => hall₂ (k + N) (Nat.le_add_left N k),
            (Filter.tendsto_add_atTop_iff_nat N).mpr hz0,
            (Filter.tendsto_add_atTop_iff_nat N).mpr hcw⟩
  · exact Set.union_subset (tangentCone_mono le_sup_left) (tangentCone_mono le_sup_right)

/-- Subspace intersection inclusion `C_0(X ∩ L) ⊆ C_0 X ∩ L` (`c87:aux:W6-cone` (a)). -/
theorem tangentCone_inf_submodule_subset (X : SetGerm0 n) (L : Submodule ℂ (Cn n)) :
    tangentCone (X ⊓ SetGerm.ofSet (L : Set (Cn n))) ⊆ tangentCone X ∩ (L : Set (Cn n)) := by
  refine Set.subset_inter (tangentCone_mono inf_le_left) ?_
  refine (tangentCone_mono inf_le_right).trans ?_
  rintro w ⟨z, c, hzL, _, hcw⟩
  exact L.closed_of_finiteDimensional.mem_of_tendsto hcw
    (Filter.Eventually.of_forall fun ν => L.smul_mem (c ν) (hzL ν))

/-- The tangent cone of any complex linear subspace `S ≤ ℂⁿ` is `S` itself. -/
@[simp] theorem tangentCone_submodule (S : Submodule ℂ (Cn n)) :
    tangentCone (SetGerm.ofSet (S : Set (Cn n))) = (S : Set (Cn n)) := by
  apply Set.Subset.antisymm
  · rintro w ⟨z, c, hzS, _, hcw⟩
    exact S.closed_of_finiteDimensional.mem_of_tendsto hcw
      (Filter.Eventually.of_forall fun ν => S.smul_mem (c ν) (hzS ν))
  · intro w hw
    refine ⟨fun ν => (((ν + 1 : ℕ) : ℂ)⁻¹) • w, fun ν => ((ν + 1 : ℕ) : ℂ),
      fun ν => S.smul_mem _ hw, ?_, ?_⟩
    · have hinv : Filter.Tendsto (fun ν : ℕ => (((ν + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ( Filter.tendsto_add_atTop_nat 1 ))
      have hinvC : Filter.Tendsto (fun ν : ℕ => (((ν + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (𝓝 (0 : ℂ)) := by
        have hc := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hinv
        refine hc.congr fun ν => ?_
        simp [Function.comp]
      simpa using hinvC.smul_const w
    · have hcancel : (fun ν : ℕ => ((ν + 1 : ℕ) : ℂ) • ((((ν + 1 : ℕ) : ℂ)⁻¹) • w)) =
          fun _ => w := by
        funext ν
        have hne : ((ν + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ν)
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [hcancel]
      exact tendsto_const_nhds

end API

end Catlin.C87.W6
