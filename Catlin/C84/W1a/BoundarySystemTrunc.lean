import Mathlib
import Catlin.C84.W1a.BoundarySystem

set_option autoImplicit false

open Catlin

namespace Catlin.C84.BoundarySystem

private theorem cStar_eq_of_subset {n : ℕ} (D : BoundaryData n) {U U' : Set (Cn n)} {z : Cn n}
    (p μ : ℕ) (hU' : IsOpen U') (hz : z ∈ U') (hU'U : U' ⊆ U) :
    D.cStar U' p μ z = D.cStar U p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hμ, and_self, ↓reduceDIte]
    congr 1
    ext t
    constructor
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      exact ⟨w, g.monoAmbient hU'U, hord, hadm, hsec, hne, ht⟩
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      refine ⟨w, ⟨g.nhd ∩ U', g.field, g.isOpen_nhd.inter hU', ⟨g.mem_nhd, hz⟩,
        Set.inter_subset_right, g.smooth_field.mono Set.inter_subset_left⟩,
        hord, hadm, BoundaryData.SatisfiesTOn.mono hsec Set.inter_subset_left, hne, ht⟩
  · simp only [BoundaryData.cStarENNReal, hμ, ↓reduceDIte]

/-- [c84:aux:W1-prefix] For `p + 1 ≤ μ ≤ v`, the prefix `ℬ_μ` of a boundary system `ℬ_v` at `z`
on `U` is a boundary system of codimension `n - μ` at `z` on `U` and on every open `U' ⊆ U`
containing `z`. -/
theorem trunc {n : ℕ} {U : Set (Cn n)} {z : Cn n} {p v μ : ℕ}
    (B : BoundarySystem n U z p v) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) :
    B.toBoundaryData.IsSystemAt U z p μ ∧
      ∀ U' : Set (Cn n), IsOpen U' → z ∈ U' → U' ⊆ U →
        B.toBoundaryData.IsSystemAt U' z p μ := by
  have step1 : B.toBoundaryData.IsSystemAt U z p μ := by
    refine ⟨{
      toBoundaryData := B.toBoundaryData
      hn := B.hn
      hpv := hpμ
      hvn := le_trans hμv B.hvn
      hz₀ := B.hz₀
      r1_def := B.r1_def
      r1_zero := B.r1_zero
      rank_eq := B.rank_eq
      rk_smooth := fun k hk1 hkμ => B.rk_smooth k hk1 (lt_of_lt_of_le hkμ hμv)
      Lj_smooth := fun j hj1 hjμ => B.Lj_smooth j hj1 (lt_of_lt_of_le hjμ hμv)
      ck_pos := fun k hk1 hkμ => B.ck_pos k hk1 (lt_of_lt_of_le hkμ hμv)
      bs1_tang := B.bs1_tang
      bs1_inv := B.bs1_inv
      bs2_a := fun k hk1 hkμ => B.bs2_a k hk1 (lt_of_lt_of_le hkμ hμv)
      bs2_b := fun k hk1 hkμ => B.bs2_b k hk1 (lt_of_lt_of_le hkμ hμv)
      bs2_c := fun k hk1 hkμ => B.bs2_c k hk1 (lt_of_lt_of_le hkμ hμv)
      bs2_d := fun k hk1 hkμ => B.bs2_d k hk1 (lt_of_lt_of_le hkμ hμv)
      bs2_e := fun k hk1 hkμ => B.bs2_e k hk1 (lt_of_lt_of_le hkμ hμv)
    }, rfl⟩
  have step2 : ∀ U' : Set (Cn n), IsOpen U' → z ∈ U' → U' ⊆ U →
      B.toBoundaryData.IsSystemAt U' z p μ := by
    intro U' hU' hzU' hU'U
    rcases step1 with ⟨Bμ, hBμ⟩
    refine ⟨{
      toBoundaryData := Bμ.toBoundaryData
      hn := Bμ.hn
      hpv := Bμ.hpv
      hvn := Bμ.hvn
      hz₀ := hzU'
      r1_def := Bμ.r1_def.mono hU' hU'U
      r1_zero := Bμ.r1_zero
      rank_eq := Bμ.rank_eq
      rk_smooth := fun k hk1 hkμ => (Bμ.rk_smooth k hk1 hkμ).mono hU'U
      Lj_smooth := fun j hj1 hjμ => (Bμ.Lj_smooth j hj1 hjμ).mono hU'U
      ck_pos := Bμ.ck_pos
      bs1_tang := fun j hj1 hjp w hw => Bμ.bs1_tang j hj1 hjp w (hU'U hw)
      bs1_inv := Bμ.bs1_inv
      bs2_a := fun k hk1 hkμ => (Bμ.bs2_a k hk1 hkμ).mono hU'U
      bs2_b := Bμ.bs2_b
      bs2_c := fun k hk1 hkμ => by
        rw [cStar_eq_of_subset Bμ.toBoundaryData p k.val hU' hzU' hU'U]
        exact Bμ.bs2_c k hk1 hkμ
      bs2_d := fun k hk1 hkμ w hw => Bμ.bs2_d k hk1 hkμ w (hU'U hw)
      bs2_e := Bμ.bs2_e
    }, hBμ⟩
  exact ⟨step1, step2⟩

end Catlin.C84.BoundarySystem
