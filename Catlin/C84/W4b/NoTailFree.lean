import Mathlib
import Catlin.C84.W1a.Distinguished
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.Adm
import Catlin.C84.W4b.RaiseWeight

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-no-tail-free] If `m_{v+1}(z₀) < ∞` and `g = r_1 ∘ χ⁻¹ ∈ 𝒜(1; Λ)` for
`Λ = (m_1, …, m_v, m_{v+1}, …, m_{v+1})`, then no `Ψ ∈ 𝒦(Λ)` makes `π_1(g) ∘ Ψ` tail-free. -/
theorem noTailFree {n v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < n)
    {U : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hr₁ : IsLocalDefining U r₁) (hz₀ : z₀ ∈ U) (hr₁0 : r₁ z₀ = 0)
    (hm_fin : multitype r₁ z₀ ⟨v, hv2⟩ < ⊤) :
    let M : Weight n := multitype r₁ z₀
    let Λ : Weight n :=
      extendWeight n (prefixWeight v M)
        (toRealTuple_mem_adm_prefixWeight M hv2 (ne_of_lt hm_fin))
    ∀ {V V' : Set (Cn n)} {χ φ : Cn n → Cn n},
      IsBiholomorphismOn V V' χ φ →
      z₀ ∈ V →
      χ z₀ = 0 →
      (fun w => cplx r₁ (φ w)) ∈ Aclass Λ.recip 1 →
      ¬ ∃ Ψ ∈ Kmaps Λ.recip,
        IsTailFree v (piFn Λ.recip 1 (fun w => cplx r₁ (φ w)) ∘ Ψ) := by
  intro M Λ V V' χ φ hbi hz₀V hχ0 hg
  rintro ⟨Ψ, hΨ, htf⟩
  let π : Weight v := prefixWeight v M
  let μ : ℝ := M.toRealTuple ⟨v, hv2⟩
  have hμ : μ ∈ adm π := toRealTuple_mem_adm_prefixWeight M hv2 (ne_of_lt hm_fin)
  -- Step 1: π := ℳ^v(z₀) ∈ Γ_v is finite and μ := m_{v+1} ∈ adm(π).
  have step1 : π.IsFinite ∧ μ ∈ adm π :=
    ⟨isFinite_of_mem_adm hμ, hμ⟩
  let μ' : ℝ := succ π μ
  have hμ' : μ' ∈ adm π := succ_mem_adm step1.1 μ
  let Λ' : Weight n := extendWeight n π hμ'
  -- Step 2: By raiseWeight and lt_succ, g ∘ Ψ ∈ 𝒜(1; Λ') with μ' = succ_π(m_{v+1}) > m_{v+1}.
  have step2 : ((fun w => cplx r₁ (φ w)) ∘ Ψ) ∈ Aclass Λ'.recip 1 ∧ μ < μ' :=
    ⟨raiseWeight hv1 hv2 π step1.1 hμ hg hΨ htf, lt_succ step1.1 μ⟩
  -- Step 3: Local inverse Ψ⁻¹ composed with χ makes Λ' distinguished, hence Λ' ≤ ℳ(z₀).
  have step3 : Λ' ∈ Distinguished r₁ z₀ ∧ Λ' ≤ M := by
    have hΛfin : Λ.IsFinite := extendWeight_isFinite π hμ
    have hΛpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hΛfin
    have hΨ0 : Ψ 0 = 0 := Kmaps.map_zero hΛpos hΨ
    have hΨ_diff : Differentiable ℂ Ψ := Kmaps.differentiable hΨ
    have hΨ_det : (holJacMatrix Ψ 0).det ≠ 0 := Kmaps.det_holJacMatrix_ne_zero hΨ
    have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target hz₀V hχ0
    let U_Ψ : Set (Cn n) := Ψ ⁻¹' V'
    have hU_Ψ_open : IsOpen U_Ψ := hbi.isOpen_target.preimage hΨ_diff.continuous
    have h0_U_Ψ : (0 : Cn n) ∈ U_Ψ := by
      show Ψ 0 ∈ V'
      rwa [hΨ0]
    obtain ⟨W₀, W₁, Ψ_inv, hW₀_open, h0W₀, hW₀_sub, hW₁_open, hΨ0_W₁, _,
      _, _, hΨ_inv_holo, hMapsΨ, hMapsΨ_inv, hLeftΨ, hRightΨ, _⟩ :=
      holomorphic_inverse_function_on hU_Ψ_open h0_U_Ψ hΨ_diff.differentiableOn hΨ_det
    have h0W₁ : (0 : Cn n) ∈ W₁ := hΨ0 ▸ hΨ0_W₁
    have hΨ_inv0 : Ψ_inv 0 = 0 := by
      have h := hLeftΨ 0 h0W₀
      rwa [hΨ0] at h
    let V₁ : Set (Cn n) := V ∩ χ ⁻¹' W₁
    have hbi' : IsBiholomorphismOn V₁ W₀ (Ψ_inv ∘ χ) (φ ∘ Ψ) := {
      isOpen_source := hbi.holo_to.continuousOn.isOpen_inter_preimage hbi.isOpen_source hW₁_open
      isOpen_target := hW₀_open
      holo_to := hΨ_inv_holo.comp (hbi.holo_to.mono Set.inter_subset_left) fun _ hz => hz.2
      holo_inv := hbi.holo_inv.comp hΨ_diff.differentiableOn fun _ hu => hW₀_sub hu
      mapsTo_to := fun _ hz => hMapsΨ_inv hz.2
      mapsTo_inv := fun u hu => ⟨hbi.mapsTo_inv (hW₀_sub hu), by
        show χ (φ (Ψ u)) ∈ W₁
        rw [hbi.right_inv (Ψ u) (hW₀_sub hu)]
        exact hMapsΨ hu⟩
      left_inv := fun z hz => by
        show φ (Ψ (Ψ_inv (χ z))) = z
        rw [hRightΨ (χ z) hz.2, hbi.left_inv z hz.1]
      right_inv := fun u hu => by
        show Ψ_inv (χ (φ (Ψ u))) = u
        rw [hbi.right_inv (Ψ u) (hW₀_sub hu), hLeftΨ u hu]
    }
    have hz₀V₁ : z₀ ∈ V₁ := ⟨hz₀V, by
      show χ z₀ ∈ W₁
      rwa [hχ0]⟩
    have hcomp0 : (Ψ_inv ∘ χ) z₀ = 0 := by
      show Ψ_inv (χ z₀) = 0
      rw [hχ0, hΨ_inv0]
    have hΛ'_dist : Λ' ∈ Distinguished r₁ z₀ :=
      ⟨V₁, W₀, Ψ_inv ∘ χ, φ ∘ Ψ, hbi', hz₀V₁, hcomp0, step2.1⟩
    have hsmooth : SmoothNear r₁ z₀ := ⟨U, hr₁.isOpen, hz₀, hr₁.smooth⟩
    have hD : (Distinguished r₁ z₀).Nonempty := Distinguished.nonempty hsmooth hr₁0
    obtain ⟨M₀, hLUB, -⟩ := multitypeExists hD
    exact ⟨hΛ'_dist, le_multitype ⟨M₀, hLUB⟩ hΛ'_dist⟩
  -- Step 4: Lexicographically ℳ(z₀) < Λ' (equal first v entries, m_{v+1} < μ'), contradiction.
  have step4 : M < Λ' := by
    refine lt_extendWeight_of_prefixWeight_eq hμ' hv2 rfl ?_
    rw [← M.coe_toRealTuple_of_ne_top (ne_of_lt hm_fin)]
    exact WithTop.coe_lt_coe.mpr step2.2
  exact not_lt_of_ge step3.2 step4

end Catlin.C84.W4
