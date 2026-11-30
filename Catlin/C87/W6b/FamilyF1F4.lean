import Catlin.C87.W6a.Dq
import Catlin.C83.W9a.NormalizedFamily
import Catlin.C87.W6b.Prop32

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W6

/-- [c87:aux:W6-family-F1F4] For every `0 < η < D_q(z₀)` with respect to a smooth local defining function `r` on `Vr ∋ z₀ ∈ bΩ`, there is a normalized family of `q`-dimensional manifolds approaching `z₀` with order of contact `≥ η` in the sense of W9 (`(F1)`–`(F4)`). -/
theorem familyF1F4 {n q : ℕ} {Ω Vr : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hz₀ : z₀ ∈ frontier Ω) (hz₀_Vr : z₀ ∈ Vr) (hr : IsDefiningOn Ω Vr r)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : ENNReal.ofReal η < Catlin.C87.Dq r z₀ q) :
    ∃ (S_idx : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ C₁ : ℝ),
      Catlin.C83.W9.NormalizedFamily z₀ Vr r q S_idx g C₀ c₀ C₁ η := by
  let hset : W6.setting n q Ω Vr z₀ r :=
    { hq_pos := hq_pos
      hq_le := hq_le
      mem_nhd := hz₀_Vr
      mem_frontier := hz₀
      isDefiningOn := hr }
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfam, ha, _, _, hc, _⟩ :=
    Catlin.C87.prop32 hset hη_pos hη_lt
  exact Catlin.C83.W9.ExistsNormalizedFamily.ofC87 hfam ha hc hη_pos

end Catlin.C87.W6
