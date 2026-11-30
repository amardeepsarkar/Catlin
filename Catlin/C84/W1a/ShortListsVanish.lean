import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.BoundarySystemFrames
import Catlin.C84.W1a.BracketEqLevi

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

private theorem satisfiesTOn_of_le {n : ℕ} {D : BoundaryData n} {p μ' μ : ℕ} {hn : 0 < n}
    {S : Set (Cn n)} {X : VField n} (h : D.SatisfiesTOn p μ hn S X) (hle : μ' ≤ μ) :
    D.SatisfiesTOn p μ' hn S X :=
  ⟨h.1, h.2.1, fun k hk1 hk2 => h.2.2 k hk1 (Nat.lt_of_lt_of_le hk2 hle)⟩

private theorem smoothOn_of_hol_or_bar {n : ℕ} {W : Set (Cn n)} {X : VField n}
    (hX : ContDiffOn ℝ ∞ X W) {L : CVField n}
    (hL : L = CVField.ofHol X ∨ L = CVField.ofBar X) : L.SmoothOn W := by
  rcases hL with rfl | rfl
  · exact ⟨hX, contDiffOn_const⟩
  · exact ⟨contDiffOn_const, hX⟩

private theorem isPure_of_hol_or_bar {n : ℕ} {X : VField n} {L : CVField n}
    (hL : L = CVField.ofHol X ∨ L = CVField.ofBar X) : L.IsPure := by
  rcases hL with rfl | rfl
  · exact CVField.isPure_ofHol X
  · exact CVField.isPure_ofBar X

private theorem apply_eq_zero_of_hol_or_bar {n : ℕ} {W : Set (Cn n)} {f : Cn n → ℂ}
    {X : VField n} (hXf : ∀ w ∈ W, X.apply f w = 0) {L : CVField n}
    (hL : L = CVField.ofHol X ∨ L = CVField.ofBar X) (hHol : L.IsHol) :
    ∀ w ∈ W, L.apply f w = 0 := by
  intro w hw
  rcases hL with rfl | rfl
  · rw [CVField.apply_ofHol]
    exact hXf w hw
  · have hX0 : X = 0 := hHol
    subst hX0
    simp [CVField.apply_ofBar, VField.applyBar_def]

private theorem ddbar_ofBar_ofBar {n : ℕ} (f : Cn n → ℂ) (X Y : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofBar X) (CVField.ofBar Y) z = 0 := by
  simp [CVField.ddbar, leviAt_def]

/-- [c84:aux:W1-short-lists] Near `z₀`, at every boundary point `z` of Levi rank `p`, all brackets
`∂r₁([A, B])(z)` of sections of `𝒯_{p+2}(ℬ_{p+1})` (and all length-two lists in `L_{≥ p+2}`,
`𝒯_{≥ p+2}`, and their conjugates) vanish. -/
theorem shortListsVanish {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) :
    ∃ U₁ : Set (Cn n), IsOpen U₁ ∧ z₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      ∀ z ∈ U₁, B.r1 z = 0 → leviRank B.r1 z = p →
        (∀ gX gY : GermConvention n U z,
          B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gX →
          B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gY →
          ∀ L₁ L₂ : CVField n,
            (L₁ = CVField.ofHol gX.field ∨ L₁ = CVField.ofBar gX.field) →
            (L₂ = CVField.ofHol gY.field ∨ L₂ = CVField.ofBar gY.field) →
            CVField.d (cplx B.r1) (L₁.bracket L₂) z = 0) ∧
        (∀ L₁ L₂ : CVField n,
          ((∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
              (L₁ = CVField.ofHol (B.L k) ∨ L₁ = CVField.ofBar (B.L k))) ∨
            (∃ (μ : ℕ) (g : GermConvention n U z), p + 1 ≤ μ ∧ μ ≤ v ∧ μ < n ∧
              B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
              (L₁ = CVField.ofHol g.field ∨ L₁ = CVField.ofBar g.field))) →
          ((∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
              (L₂ = CVField.ofHol (B.L k) ∨ L₂ = CVField.ofBar (B.L k))) ∨
            (∃ (μ : ℕ) (g : GermConvention n U z), p + 1 ≤ μ ∧ μ ≤ v ∧ μ < n ∧
              B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
              (L₂ = CVField.ofHol g.field ∨ L₂ = CVField.ofBar g.field))) →
          evalListD (cplx B.r1) [L₁, L₂] z = 0) := by
  rcases B.frames with ⟨U₁, hU₁_open, hz₀_U₁, hU₁_sub, _, _, _, hnull⟩
  refine ⟨U₁, hU₁_open, hz₀_U₁, hU₁_sub, ?_⟩
  intro z hz hr1z hrank
  have hleviNull_eq : leviNull B.r1 z = B.toBoundaryData.pointwiseT p (p + 1) z :=
    (hnull z hz hr1z).2 hrank
  have step1 : ∀ (gX gY : GermConvention n U z),
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gX →
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gY →
      ∀ L₁ L₂ : CVField n,
        (L₁ = CVField.ofHol gX.field ∨ L₁ = CVField.ofBar gX.field) →
        (L₂ = CVField.ofHol gY.field ∨ L₂ = CVField.ofBar gY.field) →
        CVField.d (cplx B.r1) (L₁.bracket L₂) z = CVField.ddbar (cplx B.r1) L₁ L₂ z := by
    intro gX gY hgX hgY L₁ L₂ hL₁ hL₂
    let W : Set (Cn n) := gX.nhd ∩ gY.nhd
    have hW : IsOpen W := gX.isOpen_nhd.inter gY.isOpen_nhd
    have hzW : z ∈ W := ⟨gX.mem_nhd, gY.mem_nhd⟩
    have hWU : W ⊆ U := Set.inter_subset_left.trans gX.nhd_subset
    have hf : ContDiffOn ℝ ∞ (cplx B.r1) W := (B.r1_def.smooth.mono hWU).cplx
    exact (bracketEqLevi hW hf).1 L₁ L₂
      (smoothOn_of_hol_or_bar (gX.smooth_field.mono Set.inter_subset_left) hL₁)
      (smoothOn_of_hol_or_bar (gY.smooth_field.mono Set.inter_subset_right) hL₂)
      (isPure_of_hol_or_bar hL₁)
      (isPure_of_hol_or_bar hL₂)
      (apply_eq_zero_of_hol_or_bar (fun w hw => hgX.1 w hw.1) hL₁)
      (apply_eq_zero_of_hol_or_bar (fun w hw => hgY.1 w hw.2) hL₂)
      z hzW
  have step2 : ∀ X Y : VField n,
      CVField.ddbar (cplx B.r1) (CVField.ofHol X) (CVField.ofHol Y) z = 0 ∧
      CVField.ddbar (cplx B.r1) (CVField.ofBar X) (CVField.ofBar Y) z = 0 :=
    fun X Y => ⟨CVField.ddbar_ofHol_ofHol (cplx B.r1) X Y z,
      ddbar_ofBar_ofBar (cplx B.r1) X Y z⟩
  have step3 : ∀ (gX gY : GermConvention n U z),
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gX →
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gY →
      CVField.ddbar (cplx B.r1) (CVField.ofHol gX.field) (CVField.ofBar gY.field) z = 0 ∧
      CVField.ddbar (cplx B.r1) (CVField.ofBar gX.field) (CVField.ofHol gY.field) z = 0 := by
    have hHolBar : ∀ (g₁ g₂ : GermConvention n U z),
        B.toBoundaryData.IsSectionT U p (p + 1) B.hn z g₁ →
        B.toBoundaryData.IsSectionT U p (p + 1) B.hn z g₂ →
        CVField.ddbar (cplx B.r1) (CVField.ofHol g₁.field) (CVField.ofBar g₂.field) z = 0 := by
      intro g₁ g₂ hg₁ hg₂
      have hX_pt : g₁.field z ∈ B.toBoundaryData.pointwiseT p (p + 1) z :=
        BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hg₁ g₁.mem_nhd
      have hY_pt : g₂.field z ∈ B.toBoundaryData.pointwiseT p (p + 1) z :=
        BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hg₂ g₂.mem_nhd
      rw [← hleviNull_eq] at hX_pt hY_pt
      have hY_tan : g₂.field z ∈ holTangent B.r1 z := leviNull_le_holTangent B.r1 z hY_pt
      rw [CVField.ddbar_ofHol_ofBar]
      exact ((mem_leviNull_iff B.r1 z (g₁.field z)).mp hX_pt).2 (g₂.field z) hY_tan
    intro gX gY hgX hgY
    refine ⟨hHolBar gX gY hgX hgY, ?_⟩
    rw [CVField.ddbar_antisymm, hHolBar gY gX hgY hgX, neg_zero]
  have step4 : ∀ L : CVField n,
      ((∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
          (L = CVField.ofHol (B.L k) ∨ L = CVField.ofBar (B.L k))) ∨
        (∃ (μ : ℕ) (g : GermConvention n U z), p + 1 ≤ μ ∧ μ ≤ v ∧ μ < n ∧
          B.toBoundaryData.IsSectionT U p μ B.hn z g ∧
          (L = CVField.ofHol g.field ∨ L = CVField.ofBar g.field))) →
      ∃ g : GermConvention n U z,
        B.toBoundaryData.IsSectionT U p (p + 1) B.hn z g ∧
        (L = CVField.ofHol g.field ∨ L = CVField.ofBar g.field) := by
    rintro L (⟨k, hpk, hkv, hL⟩ | ⟨μ, g, hpμ, _, _, hg, hL⟩)
    · refine ⟨GermConvention.ofGlobal B.isOpen_ambient (hU₁_sub hz) (B.L k)
        (B.Lj_smooth k (by omega) hkv), ?_, hL⟩
      exact satisfiesTOn_of_le (B.bs2_a k hpk hkv) hpk
    · exact ⟨g, satisfiesTOn_of_le hg hpμ, hL⟩
  have hpart1 : ∀ gX gY : GermConvention n U z,
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gX →
      B.toBoundaryData.IsSectionT U p (p + 1) B.hn z gY →
      ∀ L₁ L₂ : CVField n,
        (L₁ = CVField.ofHol gX.field ∨ L₁ = CVField.ofBar gX.field) →
        (L₂ = CVField.ofHol gY.field ∨ L₂ = CVField.ofBar gY.field) →
        CVField.d (cplx B.r1) (L₁.bracket L₂) z = 0 := by
    intro gX gY hgX hgY L₁ L₂ hL₁ hL₂
    rw [step1 gX gY hgX hgY L₁ L₂ hL₁ hL₂]
    rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl
    · exact (step2 gX.field gY.field).1
    · exact (step3 gX gY hgX hgY).1
    · exact (step3 gX gY hgX hgY).2
    · exact (step2 gX.field gY.field).2
  refine ⟨hpart1, ?_⟩
  intro L₁ L₂ h₁ h₂
  rcases step4 L₁ h₁ with ⟨gX, hgX, hL₁⟩
  rcases step4 L₂ h₂ with ⟨gY, hgY, hL₂⟩
  rw [evalListD_pair]
  exact hpart1 gX gY hgX hgY L₁ L₂ hL₁ hL₂

end Catlin.C84
