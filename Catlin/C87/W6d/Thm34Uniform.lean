import Catlin.C87.W6b.NormalizedFamily
import Catlin.C87.W6c.TNotation
import Catlin.C87.W6d.Thm34

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W6

/-- [c87:aux:W6-thm34-uniform] Uniform ball form `sup_{B^q(0, σ)} |r ∘ g| ≥ c_{3.4} σ^{T_0}` of Theorem 3.4 for manifolds centered in `V ⊆ U_0` with `σ ∈ (0, 1]`. -/
theorem thm34Uniform {n q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ z₀ r)
    (hlevi : IsLeviPseudoconvexNear r z₀)
    (hDq : Catlin.C87.Dq r z₀ q < ⊤)
    {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1) :
    let T₀ : ℕ := (TNotation.ofDq r z₀ q).T₀
    ∃ (ρ_V c_34 : ℝ),
      0 < ρ_V ∧ 0 < c_34 ∧
      let V : Set (Cn n) := Metric.ball z₀ ρ_V
      V ⊆ U₀ ∧
      ∀ ζ ∈ V, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ∀ g : Cn q → Cn n,
        DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
        Set.MapsTo g (Metric.ball (0 : Cn q) σ) U₀ →
        g 0 = ζ →
        (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C) →
        (∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖Catlin.C87.holJacMinor g 0 i‖) →
        ENNReal.ofReal (c_34 * σ ^ T₀) ≤
          ⨆ x ∈ Metric.ball (0 : Cn q) σ, ENNReal.ofReal |r (g x)| := by
  intro T₀
  -- Step 1: Canonical slack `ε₀ = T₀ - 2T' ∈ (0, 1]` with `2T' + ε₀ = T₀`
  let tn : TNotation n q := TNotation.ofDq r z₀ q
  have hstep1 : 0 < tn.ε₀ ∧ tn.ε₀ ≤ 1 ∧ 2 * tn.T' + tn.ε₀ = (T₀ : ℝ) :=
    ⟨tn.ε₀_pos, tn.ε₀_le_one, tn.two_mul_T'_add_ε₀⟩
  -- Step 2: Apply Theorem 3.4 at `(ε, C₀, c₀) := (ε₀, C, c₀)`
  have hstep2 := Catlin.C87.thm34 hset hlevi hDq hstep1.1 hC hc₀.1
  rcases hstep2 with ⟨c_star, σ_star, U_star, hc_star, hσ_star, hU_star_open, hz₀_U_star,
    hU_star_sub, hbound, -⟩
  -- Step 3: Choose `ρ_V > 0` with `B(z₀, 2 ρ_V) ⊆ U_* ∩ U₀`, and set `σ₁` and `c_34 := c_* σ₁^{T₀}`
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp (hU_star_open.mem_nhds hz₀_U_star)
  let ρ_V : ℝ := ρ₀ / 2
  have hρ_V_pos : 0 < ρ_V := half_pos hρ₀_pos
  have hball_two_sub : Metric.ball z₀ (2 * ρ_V) ⊆ U_star ∩ U₀ := by
    have h2 : 2 * ρ_V = ρ₀ := by dsimp [ρ_V]; ring
    rw [h2]
    exact Set.subset_inter hρ₀_sub (hρ₀_sub.trans hU_star_sub)
  let σ₁ : ℝ := min σ_star (min (ρ_V / C) 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hσ₁_pos : 0 < σ₁ := lt_min hσ_star (lt_min (div_pos hρ_V_pos hC_pos) zero_lt_one)
  have hσ₁_le_star : σ₁ ≤ σ_star := min_le_left _ _
  have hσ₁_le_div : σ₁ ≤ ρ_V / C := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₁_le_one : σ₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let c_34 : ℝ := c_star * σ₁ ^ T₀
  have hc_34_pos : 0 < c_34 := mul_pos hc_star (pow_pos hσ₁_pos T₀)
  have hstep3 : Metric.ball z₀ ρ_V ⊆ U₀ :=
    (Metric.ball_subset_ball (by linarith)).trans (hball_two_sub.trans Set.inter_subset_right)
  refine ⟨ρ_V, c_34, hρ_V_pos, hc_34_pos, hstep3, ?_⟩
  intro ζ hζ σ hσ g hg_holo _ hg0 hg_fd hg_min
  -- Step 4: For `σ' := min σ σ₁`, `g` maps `B^q(0, σ')` into `B(z₀, 2 ρ_V) ⊆ U_*`
  let σ' : ℝ := min σ σ₁
  have hσ'_pos : 0 < σ' := lt_min hσ.1 hσ₁_pos
  have hσ'_le_σ : σ' ≤ σ := min_le_left _ _
  have hσ'_le_σ₁ : σ' ≤ σ₁ := min_le_right _ _
  have hball_sub : Metric.ball (0 : Cn q) σ' ⊆ Metric.ball (0 : Cn q) σ :=
    Metric.ball_subset_ball hσ'_le_σ
  have hg'_holo : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ') :=
    hg_holo.mono hball_sub
  have hg'_fd : ∀ x ∈ Metric.ball (0 : Cn q) σ', ‖fderiv ℂ g x‖ ≤ C :=
    fun x hx => hg_fd x (hball_sub hx)
  have hstep4 : Set.MapsTo g (Metric.ball (0 : Cn q) σ') U_star := by
    intro x hx
    have hx_norm : ‖x‖ < σ' := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ' := Metric.mem_ball_self hσ'_pos
    have hlip : ‖g x - ζ‖ ≤ C * ‖x‖ := by
      simpa [hg0] using norm_sub_le_of_fderiv_le_on_ball hg'_holo hg'_fd hx h0_mem
    have hCσ' : C * σ' ≤ ρ_V := by
      have hle : σ' ≤ ρ_V / C := hσ'_le_σ₁.trans hσ₁_le_div
      exact (mul_le_mul_of_nonneg_left hle hC_pos.le).trans_eq (mul_div_cancel₀ ρ_V hC_pos.ne')
    have hgx_ζ : ‖g x - ζ‖ < ρ_V :=
      hlip.trans_lt ((mul_lt_mul_of_pos_left hx_norm hC_pos).trans_le hCσ')
    have hζ_z₀ : ‖ζ - z₀‖ < ρ_V := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have hgx_z₀ : g x ∈ Metric.ball z₀ (2 * ρ_V) := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖g x - z₀‖ = ‖(g x - ζ) + (ζ - z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖g x - ζ‖ + ‖ζ - z₀‖ := norm_add_le _ _
        _ < ρ_V + ρ_V := add_lt_add hgx_ζ hζ_z₀
        _ = 2 * ρ_V := by ring
    exact (hball_two_sub hgx_z₀).1
  -- Step 5: Apply Step 2 on `B^q(0, σ')`
  have hstep5 : c_star * σ' ^ T₀ ≤ sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ') := by
    have hraw := hbound σ' ⟨hσ'_pos, hσ'_le_σ₁.trans hσ₁_le_star⟩ g hg'_holo hstep4 hg'_fd hg_min
    have hexp : (2 * ((Catlin.C87.Dq r z₀ q).toReal / 2) ^ (n - q) + tn.ε₀) = (T₀ : ℝ) :=
      hstep1.2.2
    rw [hexp, Real.rpow_natCast] at hraw
    exact hraw
  -- Step 6: Compare `c_34 σ^{T₀}` with `c_* (σ')^{T₀}` and lift to `ENNReal` supremum over `B^q(0, σ)`
  have hstep6 : c_34 * σ ^ T₀ ≤ c_star * σ' ^ T₀ := by
    by_cases hle : σ ≤ σ₁
    · have hσ'_eq : σ' = σ := min_eq_left hle
      have hpow : σ₁ ^ T₀ ≤ 1 := pow_le_one₀ hσ₁_pos.le hσ₁_le_one
      rw [hσ'_eq]
      calc c_34 * σ ^ T₀ = c_star * σ ^ T₀ * σ₁ ^ T₀ := by simp only [c_34]; ring
        _ ≤ c_star * σ ^ T₀ * 1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc_star.le (pow_nonneg hσ.1.le T₀))
        _ = c_star * σ ^ T₀ := mul_one _
    · have hσ'_eq : σ' = σ₁ := min_eq_right (le_of_not_ge hle)
      have hpow : σ ^ T₀ ≤ 1 := pow_le_one₀ hσ.1.le hσ.2
      rw [hσ'_eq]
      calc c_34 * σ ^ T₀ = c_star * σ₁ ^ T₀ * σ ^ T₀ := rfl
        _ ≤ c_star * σ₁ ^ T₀ * 1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc_star.le (pow_nonneg hσ₁_pos.le T₀))
        _ = c_star * σ₁ ^ T₀ := mul_one _
  have hreal_sup : c_34 * σ ^ T₀ ≤ sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ') :=
    hstep6.trans hstep5
  have henn_sub : ENNReal.ofReal (sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ')) ≤
      ⨆ x ∈ Metric.ball (0 : Cn q) σ', ENNReal.ofReal |r (g x)| := by
    set M := ⨆ x ∈ Metric.ball (0 : Cn q) σ', ENNReal.ofReal |r (g x)|
    by_cases htop : M = ⊤
    · rw [htop]; exact le_top
    · have hbd : sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ') ≤ M.toReal := by
        refine csSup_le ⟨|r (g 0)|, ⟨0, Metric.mem_ball_self hσ'_pos, rfl⟩⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
      exact (ENNReal.ofReal_le_ofReal hbd).trans_eq (ENNReal.ofReal_toReal htop)
  exact (ENNReal.ofReal_le_ofReal hreal_sup).trans
    (henn_sub.trans (iSup₂_le fun x hx => le_iSup_of_le x (le_iSup_of_le (hball_sub hx) le_rfl)))

end Catlin.C87.W6
