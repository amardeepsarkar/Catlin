import Mathlib
import Catlin.C84.W1a.BoundarySystemFrames
import Catlin.C84.W1c.HomogUnique
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.TruncT

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem hclassVF10_sub {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {X Y : VField n}
    (hX : X ∈ HclassVF10 μ w) (hY : Y ∈ HclassVF10 μ w) :
    X - Y ∈ HclassVF10 μ w := by
  intro k
  obtain ⟨P, hP, hP_eq⟩ := hX k
  obtain ⟨Q, hQ, hQ_eq⟩ := hY k
  refine ⟨P + (-1 : ℂ) • Q, Hclass.add hP (Hclass.smul (-1 : ℂ) hQ), ?_⟩
  funext z
  have hsub : (X - Y).coeff k z = X.coeff k z - Y.coeff k z := by
    simp [VField.coeff]
  rw [hsub, hP_eq, hQ_eq]
  simp [Poly.toFn, Poly.zeval]
  ring

private theorem satisfiesTOn_sub {n : ℕ} {D : BoundaryData n} {p μ : ℕ} {hn : 0 < n}
    {S : Set (Cn n)} {X Y : VField n}
    (hX : D.SatisfiesTOn p μ hn S X) (hY : D.SatisfiesTOn p μ hn S Y) :
    D.SatisfiesTOn p μ hn S (X - Y) := by
  have hmem : ∀ w ∈ S, (X - Y) w ∈ D.pointwiseT p μ w := fun w hw =>
    (D.pointwiseT p μ w).sub_mem
      (BoundaryData.mem_pointwiseT_of_satisfiesTOn hn hX hw)
      (BoundaryData.mem_pointwiseT_of_satisfiesTOn hn hY hw)
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
    exact (hmem w hw).1 hn
  · rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
    exact (hmem w hw).2.1 hn j hj1 hjp
  · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
    exact (hmem w hw).2.2 k hk1 hkμ

/-- [c84:aux:W1-homog-lift] Under `(T_v)`, `v ≤ n - 1`, `Λ ∈ Γ_{n,v+1}`, and assuming `B̃_v` is a
boundary system at `0` on `ℂⁿ`, every `(1,0)` field `L' ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)`
satisfying the identities of `𝒯_{v+1}(B̃_v)` near `0` lifts to some `L ∈ 𝒯_{v+1}(ℬ_v)_0` with
`L̃ = L'`. -/
theorem homogLift {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1))
    (hSys : (truncation Λ B.toBoundaryData).IsSystemAt Set.univ 0 p v)
    {L' : VField n} (hL'_hom : L' ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩))
    {V : Set (Cn n)} (hV_open : IsOpen V) (h0V : (0 : Cn n) ∈ V)
    (hL'_T : (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn V L') :
    ∃ g : GermConvention n U 0,
      B.toBoundaryData.IsSectionT U p v B.hn 0 g ∧
      truncStepField Λ v g.field = L' := by
  -- Step 1: Equal dimensions n - v of T_{v+1,0}(ℬ_v) and T_{v+1,0}(B̃_v), and surjectivity of evaluation at 0 on 𝒯_{v+1}(ℬ_v)_0
  have step1 :
      Module.finrank ℂ (B.toBoundaryData.pointwiseT p v 0) = n - v ∧
      Module.finrank ℂ ((truncation Λ B.toBoundaryData).pointwiseT p v 0) = n - v ∧
      (∀ ξ ∈ B.toBoundaryData.pointwiseT p v 0,
        ∃ g : GermConvention n U 0,
          B.toBoundaryData.IsSectionT U p v B.hn 0 g ∧ g.field 0 = ξ) := by
    obtain ⟨U₁, hU₁_open, h0_U₁, hU₁_sub, _, hB_dim, hB_fr, _⟩ := BoundarySystem.frames B
    obtain ⟨Btilde, hBtilde⟩ := hSys
    obtain ⟨U₂, _, h0_U₂, _, _, hBt_dim, _, _⟩ := BoundarySystem.frames Btilde
    have hdimB : Module.finrank ℂ (B.toBoundaryData.pointwiseT p v 0) = n - v :=
      (hB_dim v B.hpv le_rfl 0 h0_U₁).2
    have hdimBt : Module.finrank ℂ ((truncation Λ B.toBoundaryData).pointwiseT p v 0) = n - v := by
      rw [← hBtilde]
      exact (hBt_dim v Btilde.hpv le_rfl 0 h0_U₂).2
    refine ⟨hdimB, hdimBt, fun ξ hξ => ?_⟩
    obtain ⟨_, _, _, _, hlift⟩ := hB_fr v B.hpv le_rfl hv
    obtain ⟨Z, hZ_sm, hZ_sat, hZ0⟩ := hlift 0 h0_U₁ ξ hξ
    exact ⟨⟨U₁, Z, hU₁_open, h0_U₁, hU₁_sub, hZ_sm⟩, hZ_sat, hZ0⟩
  -- Step 2: Inclusion T_{v+1,0}(ℬ_v) ≤ T_{v+1,0}(B̃_v) via Lemma 4.8 (truncT), hence equality by finrank
  have step2 :
      B.toBoundaryData.pointwiseT p v 0 =
        (truncation Λ B.toBoundaryData).pointwiseT p v 0 := by
    have hle : B.toBoundaryData.pointwiseT p v 0 ≤
        (truncation Λ B.toBoundaryData).pointwiseT p v 0 := by
      intro ξ hξ
      obtain ⟨g, hg, hg0⟩ := step1.2.2 ξ hξ
      obtain ⟨_, hLt_T, hLt_0, _⟩ := truncT hT hv hNV hg
      have hmem := BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hLt_T (Set.mem_univ (0 : Cn n))
      rwa [hLt_0, hg0] at hmem
    exact Submodule.eq_of_le_of_finrank_eq hle (step1.1.trans step1.2.1.symm)
  -- Step 3: L'(0) ∈ T_{v+1,0}(B̃_v) = T_{v+1,0}(ℬ_v), so choose g ∈ 𝒯_{v+1}(ℬ_v)_0 with g.field 0 = L' 0
  have step3 :
      ∃ g : GermConvention n U 0,
        B.toBoundaryData.IsSectionT U p v B.hn 0 g ∧ g.field 0 = L' 0 := by
    have hL'0 : L' 0 ∈ B.toBoundaryData.pointwiseT p v 0 := by
      rw [step2]
      exact BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hL'_T h0V
    exact step1.2.2 (L' 0) hL'0
  -- Step 4: D := L̃ - L' lies in ℋ^{vf}(1/λ_{v+1}), satisfies 𝒯_{v+1}(B̃_v) on V, and vanishes at 0; hence D = 0
  obtain ⟨g, hg, hg0⟩ := step3
  have step4 : truncStepField Λ v g.field = L' := by
    obtain ⟨hLt_hom, hLt_T, hLt_0, _⟩ := truncT hT hv hNV hg
    let D : VField n := truncStepField Λ v g.field - L'
    have hD_hom : D ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) :=
      hclassVF10_sub hLt_hom hL'_hom
    have hD_T : (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn V D :=
      satisfiesTOn_sub (hLt_T.mono (Set.subset_univ V)) hL'_T
    have hD0 : D 0 = 0 := by
      show truncStepField Λ v g.field 0 - L' 0 = 0
      rw [hLt_0, hg0, sub_self]
    have hD_eq : D = 0 :=
      homogUnique hT hv hNV hD_hom hV_open h0V hD_T hD0
    exact sub_eq_zero.mp hD_eq
  exact ⟨g, hg, step4⟩

end Catlin.C84
