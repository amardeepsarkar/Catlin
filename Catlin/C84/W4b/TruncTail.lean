import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.Truncation
import Catlin.C84.W1b.Prop32
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.Lem41
import Catlin.C84.W1c.TruncT
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.External

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-trunc-tail] For `ℬ_v ∈ 𝒜_{p, n-v}(Λ)` with `𝒞^v(ℬ_v) = Λ^v` and any smooth `(1,0)`
field `Y` on an open `V ∋ 0` satisfying `𝒯_{v+1}(ℬ_v)` on `V`, the truncation
`Ỹ = π_{1/λ_{v+1}}^{\mathrm{vf}}(Y)` lies in `ℋ^{\mathrm{vf},(1,0)}(1/λ_{v+1}; Λ)`, is the
`C^∞_{\mathrm{loc}}(ℂⁿ)` limit of `t^{1/λ_{v+1}} Λ_t^* Y`, satisfies `𝒯_{v+1}(ℬ̃_v)` on `ℂⁿ`, and
has `Ỹ(0) = Y(0)`. -/
theorem truncTail {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    {U : Set (Cn n)} (B : BoundarySystem n U 0 p v)
    (hB : B ∈ AclassSystem U p v Λ)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {V : Set (Cn n)} (hV : IsOpen V) (h0V : (0 : Cn n) ∈ V)
    {Y : VField n} (hY_sm : ContDiffOn ℝ ∞ Y V)
    (hY_T : B.toBoundaryData.SatisfiesTOn p v B.hn V Y) :
    let Ytilde : VField n := piVF10 Λ.recip (Λ.recip ⟨v, hv⟩) Y
    (Ytilde ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
      ∀ k : Fin n,
        TendstoCinftyLocZeroPlus
          (fun t =>
            ((Real.rpow t (Λ.recip ⟨v, hv⟩) : ℝ) •
              VField.pullback (weightDilation Λ.recip t) Y).coeff k)
          (Ytilde.coeff k)) ∧
    (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn Set.univ Ytilde ∧
    Ytilde 0 = Y 0 := by
  intro Ytilde
  let _ := hC
  let g : GermConvention n U 0 :=
    { nhd := U ∩ V
      field := Y
      isOpen_nhd := B.isOpen_ambient.inter hV
      mem_nhd := ⟨B.hz₀, h0V⟩
      nhd_subset := Set.inter_subset_left
      smooth_field := hY_sm.mono Set.inter_subset_right }
  have hg : B.toBoundaryData.IsSectionT U p v B.hn 0 g :=
    hY_T.mono Set.inter_subset_right
  have hT : HypT Λ B :=
    HypT.of_three_le_of_mem_aclassSystem hstd.1 (by simpa using hstd.2.2) hB
  -- Step 1: Y ∈ 𝒱^{1,0}(1/λ_{v+1}; Λ) by Proposition 3.2, giving (a) via Lemma 4.1.
  have step1 :
      Ytilde ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
        ∀ k : Fin n,
          TendstoCinftyLocZeroPlus
            (fun t =>
              ((Real.rpow t (Λ.recip ⟨v, hv⟩) : ℝ) •
                VField.pullback (weightDilation Λ.recip t) Y).coeff k)
            (Ytilde.coeff k) := by
    have hY_V : Y ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) :=
      (prop32 Λ B hv hT.hypWv g hg).2
    obtain ⟨_, hHtilde, _, hconv, _⟩ := (lem41 hstd.1).2 (Λ.recip ⟨v, hv⟩) hY_V
    refine ⟨hHtilde, fun k => ?_⟩
    refine ⟨fun R hR => ?_, fun R hR m ε hε => ?_⟩
    · obtain ⟨tR, htR_pos, _, htR⟩ := (hconv k R hR).1
      exact ⟨tR, htR_pos, htR⟩
    · obtain ⟨t₀, ht0_pos, _, ht0⟩ := (hconv k R hR).2 m ε hε
      exact ⟨t₀, ht0_pos, fun t ht z hz => ht0 t ht m le_rfl z hz⟩
  -- Step 2: Ỹ satisfies 𝒯_{v+1}(ℬ̃_v) on ℂⁿ and Ỹ(0) = Y(0), giving (b) and (c).
  have step2 :
      (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn Set.univ Ytilde ∧
        Ytilde 0 = Y 0 := by
    have ht := truncT hT hv hgamma hg
    have hstep_eq : truncStepField Λ v g.field = Ytilde := by
      simp [truncStepField, hv, g, Ytilde]
    rw [hstep_eq] at ht
    exact ⟨ht.2.1, ht.2.2.1⟩
  exact ⟨step1, step2.1, step2.2⟩

end Catlin.C84.W4
