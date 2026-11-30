import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.Multitype
import Catlin.C84.W4a.MasterInduction

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:thm:2.2] Catlin 1984, Theorem 2.2 (p. 538, with the `(v + 1)`-th entry): for any boundary
system `B` of rank `p` and codimension `n - v` (`p + 1 ≤ v ≤ n`) for `r_1` at `z₀ ∈ U` with `r_1`
Levi pseudoconvex near `z₀`, `(a)` `𝒞^v(B) = ℳ^v(z₀)`, `(b)` if `v < n` then
`m_{v+1}(z₀) = c*_{v+1}(B; z₀)`, and in particular if `B` is maximal then `ℳ(z₀) = 𝒞(B)`. -/
theorem thm22 {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v)
    (hpsc : LeviPscNear U B.r1 z₀) :
    commutatorMultitypeV B = multitypePrefix v B.r1 z₀ ∧
    (∀ hv : v < n, multitype B.r1 z₀ ⟨v, hv⟩ = B.toBoundaryData.cStar U p v z₀) ∧
    (B.IsMaximal → (multitype B.r1 z₀).toTuple = commutatorMultitype B) := by
  -- Step 1: `(2.2a)_v` and `(2.2b)_v` hold at level `v ≥ p + 1` by Theorem `masterInduction`.
  have step1 : commutatorMultitypeV B = multitypePrefix v B.r1 z₀ :=
    (W4.masterInduction p v).thm22a B.hpv le_rfl U z₀ B hpsc
  have step2 : ∀ hv : v < n, multitype B.r1 z₀ ⟨v, hv⟩ = B.toBoundaryData.cStar U p v z₀ :=
    fun hv => (W4.masterInduction p v).thm22b B.hpv le_rfl hv U z₀ B hpsc
  -- Step 3: On the prefix `i < v`, `ℳ(z₀)_i = 𝒞(ℬ_v)_i` follows from Step 1.
  have step3 : ∀ i : Fin n, i.val < v →
      (multitype B.r1 z₀).toTuple.get i = (commutatorMultitype B).get i := by
    intro i hi
    have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) step1
    rw [commutatorMultitypeV_get, multitypePrefix,
      Weight.prefixTuple_get_of_lt _ ⟨i.val, hi⟩ i.isLt] at hget
    exact hget.symm
  -- Step 4: If `B` is maximal, then `ℳ(z₀) = 𝒞(B)`.
  have step4 : B.IsMaximal → (multitype B.r1 z₀).toTuple = commutatorMultitype B := by
    intro hmax
    apply WeightTuple.ext
    intro i
    by_cases hvn : v = n
    · -- Case `v = n`: `ℳ = ℳ^n = 𝒞^n`.
      exact step3 i (hvn ▸ i.isLt)
    · -- Case `v ≤ n - 1` (`v < n`) and `c*_{v+1} = ⊤`:
      have hv : v < n := lt_of_le_of_ne B.hvn hvn
      have hcstar : B.toBoundaryData.cStar U p v z₀ = ⊤ := hmax.resolve_left hvn
      have hm_v : multitype B.r1 z₀ ⟨v, hv⟩ = ⊤ := (step2 hv).trans hcstar
      by_cases hi : i.val < v
      · exact step3 i hi
      · have hle : (⟨v, hv⟩ : Fin n) ≤ i := Nat.le_of_not_lt hi
        have hm_i_ge : (⊤ : WithTop ℝ) ≤ multitype B.r1 z₀ i :=
          hm_v ▸ (multitype B.r1 z₀).mono hle
        have hm_i : multitype B.r1 z₀ i = ⊤ := eq_top_iff.mpr hm_i_ge
        have hc_i : commutatorEntry B i.val = ⊤ :=
          commutatorEntry_of_ge B (Nat.le_of_not_lt hi)
        change multitype B.r1 z₀ i = commutatorEntry B i.val
        rw [hm_i, hc_i]
  exact ⟨step1, step2, step4⟩

end Catlin.C84
