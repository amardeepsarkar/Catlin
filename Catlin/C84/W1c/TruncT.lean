import Mathlib
import Catlin.C84.W1b.Prop32
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W1c.TruncIdentities

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:aux:W1-trunc-T] Under `(T_v)`, `v ≤ n - 1`, and `Λ ∈ Γ_{n,v+1}`, for any
`L ∈ 𝒯_{v+1}(ℬ_v)_0`, its truncation `L̃` lies in `ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)`, satisfies the
identities of `𝒯_{v+1}(B̃_v)` on `ℂⁿ`, and has `L̃(0) = L(0) ∈ span{∂_{z_k} : λ_k = λ_{v+1}}`. -/
theorem truncT {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) {g : GermConvention n U 0}
    (hg : B.toBoundaryData.IsSectionT U p v B.hn 0 g) :
    let Ltilde : VField n := truncStepField Λ v g.field
    Ltilde ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
    (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn Set.univ Ltilde ∧
    Ltilde 0 = g.field 0 ∧
    g.field 0 ∈ Submodule.span ℂ
      {ξ : Cn n | ∃ k : Fin n, Λ k = Λ ⟨v, hv⟩ ∧ ξ = VField.coord k 0} := by
  intro Ltilde
  -- Step 1: L̃ ∈ ℋ^{vf}(1/λ_{v+1}) is (1,0) and satisfies the 𝒯_{v+1}(B̃_v) identities on ℂⁿ
  have step1 : Ltilde ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
      (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn Set.univ Ltilde := by
    obtain ⟨_, _, _, _, _, _, _, _, hSat⟩ := truncIdentities hT
    exact ⟨truncStepField_mem_HclassVF10 Λ hv g.field, hSat hv g hg⟩
  -- Step 2: Values of a_k and ã_k at 0 for λ_k < λ_{v+1} vs λ_k = λ_{v+1}; origin equality and span
  have step2 : Ltilde 0 = g.field 0 ∧
      g.field 0 ∈ Submodule.span ℂ
        {ξ : Cn n | ∃ k : Fin n, Λ k = Λ ⟨v, hv⟩ ∧ ξ = VField.coord k 0} := by
    have hcoeff : ∀ k : Fin n,
        g.field.coeff k ∈ Aclass Λ.recip (Λ.recip k - Λ.recip ⟨v, hv⟩) :=
      (prop32 Λ B hv hT.hypWv g hg).1
    obtain ⟨_, _, _, _, _, hpi0, hpi_ne, _⟩ := (pi.calculus hT.isFinite).1
    have hLtilde_apply : ∀ k : Fin n,
        Ltilde 0 k = piFn Λ.recip (Λ.recip k - Λ.recip ⟨v, hv⟩) (g.field.coeff k) 0 := by
      intro k
      simp only [Ltilde, truncStepField, hv, ↓reduceDIte, piVF10, VField.ofCoeff_apply]
    have hvanish_of_lt : ∀ {k : Fin n}, Λ k < Λ ⟨v, hv⟩ →
        g.field 0 k = 0 ∧ Ltilde 0 k = 0 := by
      intro k hlt
      have hpos : 0 < Λ.recip k - Λ.recip ⟨v, hv⟩ :=
        (hT.recip_sub_step_pos_iff hv k).mpr hlt
      have ha0 : g.field 0 k = 0 :=
        Aclass.eval_zero_eq_zero hpos (hcoeff k)
      have hta0 : Ltilde 0 k = 0 := by
        rw [hLtilde_apply k]
        exact hpi_ne (g.field.coeff k) (ne_of_gt hpos)
      exact ⟨ha0, hta0⟩
    have heq_of_eq : ∀ {k : Fin n}, Λ k = Λ ⟨v, hv⟩ → Ltilde 0 k = g.field 0 k := by
      intro k heq
      have hsub : Λ.recip k - Λ.recip ⟨v, hv⟩ = 0 := by
        simp [Weight.recip_apply, heq]
      rw [hLtilde_apply k, hsub]
      simp [piFn, hpi0 (g.field.coeff k), Poly.toFn, Poly.zeval, VField.coeff]
    refine ⟨Cn.ext fun k => ?_, ?_⟩
    · rcases lt_or_eq_of_le (hT.le_step_of_inGammaNV hv hNV k) with hlt | heq
      · obtain ⟨ha0, hta0⟩ := hvanish_of_lt hlt
        rw [hta0, ha0]
      · exact heq_of_eq heq
    · rw [Cn.eq_sum_smul_e (g.field 0)]
      refine Submodule.sum_mem _ fun k _ => ?_
      rcases lt_or_eq_of_le (hT.le_step_of_inGammaNV hv hNV k) with hlt | heq
      · rw [(hvanish_of_lt hlt).1, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, heq, rfl⟩)
  exact ⟨step1.1, step1.2, step2.1, step2.2⟩

end Catlin.C84
