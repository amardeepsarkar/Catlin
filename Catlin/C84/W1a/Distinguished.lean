import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.LeviForm

/-!
# Catlin.C84.W1a.Distinguished

Local biholomorphisms on `ℂⁿ` and the set `𝒟(r₁, z₀) ⊆ Γ_n` of distinguished weights
(blueprint `c84:def:distinguished-weight`, Catlin 1984 (1.3), p. 530).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- `Φ : V → V'` is a biholomorphism between open subsets `V, V' ⊆ ℂⁿ` with explicit holomorphic
inverse `Ψ : V' → V`. -/
structure IsBiholomorphismOn (V V' : Set (Cn n)) (Φ Ψ : Cn n → Cn n) : Prop where
  isOpen_source : IsOpen V
  isOpen_target : IsOpen V'
  holo_to : DifferentiableOn ℂ Φ V
  holo_inv : DifferentiableOn ℂ Ψ V'
  mapsTo_to : Set.MapsTo Φ V V'
  mapsTo_inv : Set.MapsTo Ψ V' V
  left_inv : ∀ z ∈ V, Ψ (Φ z) = z
  right_inv : ∀ w ∈ V', Φ (Ψ w) = w

namespace IsBiholomorphismOn

theorem symm {V V' : Set (Cn n)} {Φ Ψ : Cn n → Cn n} (h : IsBiholomorphismOn V V' Φ Ψ) :
    IsBiholomorphismOn V' V Ψ Φ :=
  ⟨h.isOpen_target, h.isOpen_source, h.holo_inv, h.holo_to,
    h.mapsTo_inv, h.mapsTo_to, h.right_inv, h.left_inv⟩

theorem refl {V : Set (Cn n)} (hV : IsOpen V) : IsBiholomorphismOn V V id id :=
  ⟨hV, hV, differentiableOn_id, differentiableOn_id,
    fun _ hz => hz, fun _ hz => hz, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Translation `z ↦ z − z₀` on `ℂⁿ` is a biholomorphism with inverse `w ↦ z₀ + w`. -/
theorem subTranslation (z₀ : Cn n) :
    IsBiholomorphismOn Set.univ Set.univ (fun z => z - z₀) (fun w => z₀ + w) where
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  holo_to := (differentiable_id.sub (differentiable_const z₀)).differentiableOn
  holo_inv := ((differentiable_const z₀).add differentiable_id).differentiableOn
  mapsTo_to := fun _ _ => Set.mem_univ _
  mapsTo_inv := fun _ _ => Set.mem_univ _
  left_inv := fun z _ => add_sub_cancel z₀ z
  right_inv := fun w _ => add_sub_cancel_left z₀ w

theorem zero_mem_target {V V' : Set (Cn n)} {Φ Ψ : Cn n → Cn n} {z₀ : Cn n}
    (h : IsBiholomorphismOn V V' Φ Ψ) (hz₀ : z₀ ∈ V) (hΦ0 : Φ z₀ = 0) :
    (0 : Cn n) ∈ V' :=
  hΦ0 ▸ h.mapsTo_to hz₀

theorem inv_zero_eq {V V' : Set (Cn n)} {Φ Ψ : Cn n → Cn n} {z₀ : Cn n}
    (h : IsBiholomorphismOn V V' Φ Ψ) (hz₀ : z₀ ∈ V) (hΦ0 : Φ z₀ = 0) :
    Ψ 0 = z₀ := by
  rw [← hΦ0, h.left_inv z₀ hz₀]

end IsBiholomorphismOn

/-- [c84:def:distinguished-weight] The set `𝒟(r₁, z₀) ⊆ Γ_n` of distinguished weights for `r₁` at
`z₀` (Catlin 1984 (1.3), p. 530): weights `Λ ∈ Γ_n` for which there exist open neighbourhoods
`V ∋ z₀`, `V' ∋ 0` and a biholomorphism `Φ : V → V'` (with inverse `Ψ : V' → V`) satisfying
`Φ z₀ = 0` and `cplx r₁ ∘ Ψ ∈ 𝒜(1; Λ)`. -/
def Distinguished (r₁ : Cn n → ℝ) (z₀ : Cn n) : Set (Weight n) :=
  {Λ | ∃ (V V' : Set (Cn n)) (Φ Ψ : Cn n → Cn n),
    IsBiholomorphismOn V V' Φ Ψ ∧ z₀ ∈ V ∧ Φ z₀ = 0 ∧
    (fun w => cplx r₁ (Ψ w)) ∈ Aclass Λ.recip 1}

theorem mem_Distinguished_iff {r₁ : Cn n → ℝ} {z₀ : Cn n} {Λ : Weight n} :
    Λ ∈ Distinguished r₁ z₀ ↔
      ∃ (V V' : Set (Cn n)) (Φ Ψ : Cn n → Cn n),
        IsBiholomorphismOn V V' Φ Ψ ∧ z₀ ∈ V ∧ Φ z₀ = 0 ∧
        (fun w => cplx r₁ (Ψ w)) ∈ Aclass Λ.recip 1 := Iff.rfl

/-- For any `r₁` smooth near `z₀` with `r₁ z₀ = 0`, the bottom weight `(1, …, 1)` is distinguished
(via the translation `z ↦ z − z₀`); in particular `𝒟(r₁, z₀)` is nonempty. -/
theorem bot_mem_Distinguished {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hsmooth : SmoothNear r₁ z₀) (hz₀ : r₁ z₀ = 0) :
    (⊥ : Weight n) ∈ Distinguished r₁ z₀ := by
  refine ⟨Set.univ, Set.univ, (fun z => z - z₀), (fun w => z₀ + w),
    IsBiholomorphismOn.subTranslation z₀, Set.mem_univ z₀, sub_self z₀, ?_⟩
  obtain ⟨U, hUopen, hz₀U, hrU⟩ := hsmooth
  have hshift_open : IsOpen ((fun w : Cn n => z₀ + w) ⁻¹' U) :=
    hUopen.preimage (continuous_const.add continuous_id)
  have h0_mem : (0 : Cn n) ∈ (fun w : Cn n => z₀ + w) ⁻¹' U := by
    simpa using hz₀U
  have hshift_smooth : ContDiffOn ℝ ∞ (fun w : Cn n => cplx r₁ (z₀ + w))
      ((fun w : Cn n => z₀ + w) ⁻¹' U) :=
    hrU.cplx.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw => hw
  refine ⟨⟨_, hshift_open, h0_mem, hshift_smooth⟩, fun α β hlt => ?_⟩
  have hrecip : (⊥ : Weight n).recip = fun _ => 1 := by
    funext i
    simp [Weight.recip]
  rw [hrecip] at hlt
  have hα0 : α = 0 := by
    funext i
    by_contra hne
    have h1 : (1 : ℝ) ≤ wt (fun _ : Fin n => (1 : ℝ)) α β := by
      calc (1 : ℝ) ≤ ((α i : ℝ) + (β i : ℝ)) * 1 := by
            have : 1 ≤ α i := Nat.pos_of_ne_zero hne
            have : (1 : ℝ) ≤ (α i : ℝ) := by exact_mod_cast this
            have : (0 : ℝ) ≤ (β i : ℝ) := Nat.cast_nonneg _
            linarith
        _ ≤ ∑ j : Fin n, ((α j : ℝ) + (β j : ℝ)) * 1 :=
            Finset.single_le_sum (f := fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * 1)
              (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
              (Finset.mem_univ i)
    linarith
  have hβ0 : β = 0 := by
    funext i
    by_contra hne
    have h1 : (1 : ℝ) ≤ wt (fun _ : Fin n => (1 : ℝ)) α β := by
      calc (1 : ℝ) ≤ ((α i : ℝ) + (β i : ℝ)) * 1 := by
            have : 1 ≤ β i := Nat.pos_of_ne_zero hne
            have : (1 : ℝ) ≤ (β i : ℝ) := by exact_mod_cast this
            have : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
            linarith
        _ ≤ ∑ j : Fin n, ((α j : ℝ) + (β j : ℝ)) * 1 :=
            Finset.single_le_sum (f := fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * 1)
              (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
              (Finset.mem_univ i)
    linarith
  subst hα0; subst hβ0
  simp [hz₀]

theorem Distinguished.nonempty {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hsmooth : SmoothNear r₁ z₀) (hz₀ : r₁ z₀ = 0) :
    (Distinguished r₁ z₀).Nonempty :=
  ⟨⊥, bot_mem_Distinguished hsmooth hz₀⟩

/-- `𝒟(r₁, z₀)` depends only on the `nhds z₀` germ of `r₁`. -/
theorem Distinguished.congr_of_eventuallyEq {r₁ r₂ : Cn n → ℝ} {z₀ : Cn n}
    (h : r₁ =ᶠ[nhds z₀] r₂) : Distinguished r₁ z₀ = Distinguished r₂ z₀ := by
  suffices hsub : ∀ {f g : Cn n → ℝ}, f =ᶠ[nhds z₀] g → Distinguished f z₀ ⊆ Distinguished g z₀ from
    Set.Subset.antisymm (hsub h) (hsub h.symm)
  intro f g hfg Λ ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hA⟩
  refine ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, ?_⟩
  have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target hz₀V hΦ0
  have hΨ0 : Ψ 0 = z₀ := hbi.inv_zero_eq hz₀V hΦ0
  have hcontΨ : ContinuousOn Ψ V' := hbi.holo_inv.continuousOn
  have hcontAt : ContinuousAt Ψ 0 := hcontΨ.continuousAt (hbi.isOpen_target.mem_nhds h0V')
  have hev : (fun w => cplx f (Ψ w)) =ᶠ[nhds 0] (fun w => cplx g (Ψ w)) := by
    have htend : Filter.Tendsto Ψ (nhds 0) (nhds z₀) := hΨ0 ▸ hcontAt
    exact (htend.eventually hfg).mono fun w hw => congrArg (fun t : ℝ => (t : ℂ)) hw
  have hg_smooth : SmoothNear (fun w => cplx g (Ψ w)) 0 := by
    obtain ⟨U₁, hU₁open, h0U₁, hfU₁⟩ := hA.1
    obtain ⟨U₂, hU₂_sub, hU₂open, h0U₂⟩ := mem_nhds_iff.mp hev
    refine ⟨U₁ ∩ U₂, hU₁open.inter hU₂open, ⟨h0U₁, h0U₂⟩, ?_⟩
    exact (hfU₁.mono Set.inter_subset_left).congr fun w hw => (hU₂_sub hw.2).symm
  exact Aclass.congr_of_eventuallyEq hev hg_smooth hA

end Catlin.C84
