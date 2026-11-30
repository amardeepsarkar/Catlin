import Catlin.C87.W6a.SliceContact
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.CurveGerm

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin

namespace Catlin.C87.W6

private theorem smoothNear_holo_cn {n : ℕ} {β : ℂ → Cn n} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hβ : DifferentiableOn ℂ β U) :
    SmoothNear β 0 :=
  ⟨U, hU, h0, (hβ.contDiffOn hU).restrict_scalars ℝ⟩

private theorem smoothNear_comp_holo_cn {n : ℕ} {f : Cn n → ℂ} {β : ℂ → Cn n} {U : Set ℂ}
    (hf : SmoothNear f 0) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hβ : DifferentiableOn ℂ β U) (hβ0 : β 0 = 0) :
    SmoothNear (f ∘ β) 0 := by
  obtain ⟨V, hV, h0V, hfV⟩ := hf
  have hβs : ContDiffOn ℝ ∞ β U := (hβ.contDiffOn hU).restrict_scalars ℝ
  refine ⟨U ∩ β ⁻¹' V, hβs.continuousOn.isOpen_inter_preimage hU hV,
    ⟨h0, show β 0 ∈ V by rw [hβ0]; exact h0V⟩, ?_⟩
  exact hfV.comp (hβs.mono Set.inter_subset_left) fun x hx => hx.2

private theorem ord_pullback_factor {n : ℕ} {f : Cn n → ℂ} {β γ : ℂ → Cn n}
    {δ : ℝ} {ψ : ℂ → ℂ} {d : ℕ}
    (hfβ : SmoothNear (f ∘ β) 0) (hβ : SmoothNear β 0)
    (hδ : 0 < δ) (hψ_diff : DifferentiableOn ℂ ψ (disc δ)) (hψ0 : ψ 0 = 0)
    (hd : 1 ≤ d) (hψ_ord : ord ψ = (d : ℕ∞)) (hγ_eq : γ =ᶠ[𝓝 (0 : ℂ)] β ∘ ψ) :
    ord (f ∘ γ) = (d : ℕ∞) * ord (f ∘ β) ∧ ord γ = (d : ℕ∞) * ord β := by
  have hordD := ordProps.2.2.2.2.1 ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hψ_diff⟩
    hψ0 hd hψ_ord
  have hfγ_eq : f ∘ γ =ᶠ[𝓝 (0 : ℂ)] (f ∘ β) ∘ ψ :=
    hγ_eq.mono fun ζ hζ => congrArg f hζ
  refine ⟨?_, ?_⟩
  · rw [ord_congr_complex hfγ_eq]
    exact hordD.1 hfβ
  · rw [ord_congr_cn hγ_eq]
    exact hordD.2 hβ

private theorem enat_coe_mul_of_pos {d : ℕ} (hd : 1 ≤ d) (a : ℕ∞) :
    (((d : ℕ∞) * a : ℕ∞) : ℝ≥0∞) = (d : ℝ≥0∞) * (a : ℝ≥0∞) := by
  have hd0 : (d : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd0' : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases a with
  | top =>
    rw [ENat.mul_top hd0]
    simp [ENNReal.mul_top hd0']
  | coe k =>
    norm_cast

private theorem branchContactRatio_eq_of_ord_mul {n : ℕ} {f : Cn n → ℂ} {β γ : ℂ → Cn n}
    {d : ℕ} (hd : 1 ≤ d)
    (h1 : ord (f ∘ γ) = (d : ℕ∞) * ord (f ∘ β))
    (h2 : ord γ = (d : ℕ∞) * ord β) :
    branchContactRatio f γ = branchContactRatio f β := by
  unfold branchContactRatio
  rw [h1, h2, enat_coe_mul_of_pos hd, enat_coe_mul_of_pos hd]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  exact ENNReal.mul_div_mul_left _ _ hd0 hd_top

/-- [c87:aux:W6-reparam] Invariance of the contact ratio `ord(f ∘ γ) / ord(γ)` across branch parametrizations of an irreducible one-dimensional analytic germ. -/
theorem reparam {n : ℕ} {C : SetGerm0 n}
    (hC_irred : C.IsIrreducibleAnalyticGerm)
    (hC_dim : C.dimWithBot = (1 : WithBot ℕ))
    {γ₁ γ₂ : ℂ → Cn n} (hγ₁ : IsBranchParam C γ₁) (hγ₂ : IsBranchParam C γ₂)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    branchContactRatio f γ₁ = branchContactRatio f γ₂ := by
  obtain ⟨_, β, _, hβ_diff, hβ0, _, _, _, hfactor⟩ :=
    Catlin.Cited.curveGerm_of_irreducible hC_irred hC_dim
  have hstep1 :
      (∃ (δ₁ : ℝ) (ψ₁ : ℂ → ℂ) (d₁ : ℕ),
        0 < δ₁ ∧ DifferentiableOn ℂ ψ₁ (disc δ₁) ∧ ψ₁ 0 = 0 ∧
        ¬ (ψ₁ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ 1 ≤ d₁ ∧ ord ψ₁ = (d₁ : ℕ∞) ∧
        γ₁ =ᶠ[𝓝 (0 : ℂ)] β ∘ ψ₁) ∧
      (∃ (δ₂ : ℝ) (ψ₂ : ℂ → ℂ) (d₂ : ℕ),
        0 < δ₂ ∧ DifferentiableOn ℂ ψ₂ (disc δ₂) ∧ ψ₂ 0 = 0 ∧
        ¬ (ψ₂ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ 1 ≤ d₂ ∧ ord ψ₂ = (d₂ : ℕ∞) ∧
        γ₂ =ᶠ[𝓝 (0 : ℂ)] β ∘ ψ₂) := by
    obtain ⟨δ₁, ψ₁, d₁, hδ₁, hψ₁_diff, hψ₁0, hψ₁_nc, hd₁, hψ₁_ord, _, _, hγ₁_eq⟩ := hfactor hγ₁
    obtain ⟨δ₂, ψ₂, d₂, hδ₂, hψ₂_diff, hψ₂0, hψ₂_nc, hd₂, hψ₂_ord, _, _, hγ₂_eq⟩ := hfactor hγ₂
    exact ⟨⟨δ₁, ψ₁, d₁, hδ₁, hψ₁_diff, hψ₁0, hψ₁_nc, hd₁, hψ₁_ord, hγ₁_eq⟩,
      ⟨δ₂, ψ₂, d₂, hδ₂, hψ₂_diff, hψ₂0, hψ₂_nc, hd₂, hψ₂_ord, hγ₂_eq⟩⟩
  obtain ⟨⟨δ₁, ψ₁, d₁, hδ₁, hψ₁_diff, hψ₁0, _, hd₁, hψ₁_ord, hγ₁_eq⟩,
          ⟨δ₂, ψ₂, d₂, hδ₂, hψ₂_diff, hψ₂0, _, hd₂, hψ₂_ord, hγ₂_eq⟩⟩ := hstep1
  have hβ_smooth : SmoothNear β 0 :=
    smoothNear_holo_cn (isOpen_disc 1) (zero_mem_disc.mpr zero_lt_one) hβ_diff
  have hfβ_smooth : SmoothNear (f ∘ β) 0 :=
    smoothNear_comp_holo_cn hf (isOpen_disc 1) (zero_mem_disc.mpr zero_lt_one) hβ_diff hβ0
  have hstep2 :
      (ord (f ∘ γ₁) = (d₁ : ℕ∞) * ord (f ∘ β) ∧ ord γ₁ = (d₁ : ℕ∞) * ord β) ∧
      (ord (f ∘ γ₂) = (d₂ : ℕ∞) * ord (f ∘ β) ∧ ord γ₂ = (d₂ : ℕ∞) * ord β) :=
    ⟨ord_pullback_factor hfβ_smooth hβ_smooth hδ₁ hψ₁_diff hψ₁0 hd₁ hψ₁_ord hγ₁_eq,
     ord_pullback_factor hfβ_smooth hβ_smooth hδ₂ hψ₂_diff hψ₂0 hd₂ hψ₂_ord hγ₂_eq⟩
  have hstep3 :
      branchContactRatio f γ₁ = branchContactRatio f β ∧
      branchContactRatio f γ₂ = branchContactRatio f β :=
    ⟨branchContactRatio_eq_of_ord_mul hd₁ hstep2.1.1 hstep2.1.2,
     branchContactRatio_eq_of_ord_mul hd₂ hstep2.2.1 hstep2.2.2⟩
  exact hstep3.1.trans hstep3.2.symm

end Catlin.C87.W6
