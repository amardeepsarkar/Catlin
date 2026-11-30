import Catlin.C87.W7bc.ConstantOrder

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-fresh-link] Every one-step extension link `(ℬ_μ, ℬ_{μ+1})` produced by Theorem 7.3 at package `K ∈ 𝔎` satisfies `(TW2)` (at every generation `g ≤ N_Γ` with `Θ_L = Θ_R = id` and `H = E`), `(TW3)`, `(TW4)`, and `Λ_d⁺ < Λ_μ^{\mathrm{next}}` for any top multitype extending `Λ_{μ+1}`. -/
theorem freshLink {n : ℕ} {S : standing n} (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω)
    {R₀ R : ℝ} {K : ConstPackage} {p p_next μ : ℕ}
    (sys : Tracked R₀ (ord.standingAt hδ₀ z₀' hzV hzf) K p μ)
    (sys_next : Tracked R (ord.standingAt hδ₀ z₀' hzV hzf) (ord.ops.F73 K) p_next (μ + 1))
    {E E_inv : Cn n → Cn n} {lam_next lam_prime γ κ : ℝ} :
    K ∈ ord.frakK →
    μ ≤ n - S.q →
    sys_next.Λ = sys.Λ ++ [lam_next] →
    sys_next.ψ = sys.ψ ∘ E →
    IsHolPolyMap E →
    IsHolPolyMap E_inv →
    Function.LeftInverse E_inv E →
    Function.RightInverse E_inv E →
    E 0 = 0 →
    κ ∈ Set.Icc (ord.ops.κ_fn K) 1 →
    (∀ j : Fin n, j.val < μ → ∀ z : Cn n,
      E z j = (Real.rpow (γ * κ) (listRecip n sys.Λ j) : ℂ) * z j) →
    (∀ (j : Fin n) (hj : μ ≤ j.val),
      DependsOnTailFrom ⟨μ, Nat.lt_of_le_of_lt hj j.isLt⟩ (fun z => E z j)) →
    CTnorm S.T (closedPolydiscR n 4) E ≤
      ord.ops.C_E_fn K * Real.rpow γ (1 / (S.T : ℝ)) →
    Set.MapsTo E (closedPolydiscR n 2) (polydiscR n (1 / 2)) →
    (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
      ∀ z ∈ polydiscR n R,
        sys_next.rSys i z = Real.rpow (γ * κ) (-(listRecip n sys.Λ i)) * sys.rSys i (E z)) →
    sys_next.Pi = sys.Pi * γ * κ →
    seqPlus S.T sys_next.Λ < sys.Λ ++ [lam_prime] →
    sys.Λ ++ [lam_prime] ∈ GammaT n S.q S.T →
    γ = ((ord.standingAt hδ₀ z₀' hzV hzf).delta (sys.Λ ++ [lam_prime])) ^ (S.T ^ (n - 1)) →
    (∀ g : ℕ, g ≤ S.NGammaVal →
      IsTowerLinkTW2 S.NGammaVal S.T g μ (ord.Ctow g) ord.C_E_star ord.κ_star sys.Λ
        sys.ψ sys_next.ψ E E E_inv _root_.id _root_.id _root_.id _root_.id γ κ) ∧
    IsTowerLinkTW3 R p μ sys.Λ sys.rSys sys_next.rSys sys.Pi sys_next.Pi E γ κ ∧
    IsTowerLinkTW4 (ord.standingAt hδ₀ z₀' hzV hzf) sys.Λ lam_next lam_prime γ ∧
    (∀ Λ_d : _root_.List ℝ, Λ_d ∈ GammaPrimeLen n S.q S.T S.d → sys_next.Λ <+: Λ_d →
      seqPlus S.T Λ_d < sys.Λ ++ [lam_prime]) := by
  intro hK _hμ hΛ_next hψ_next hE_poly hE_inv_poly hE_left hE_right hE_zero hκ
    hE_head hE_tail hE_norm hE_mapsTo hrSys_eq hPi_eq hseqPlus_lt hΛ'_mem hγ_eq
  -- Step 1: `H_μ(0) = E(0) = 0` and `H_μ = (Θ_L^(μ))⁻¹ ∘ E ∘ Θ_R^(μ+1)` with `Θ_L = Θ_R = id`.
  have step1 :
      E 0 = 0 ∧ (E : Cn n → Cn n) = _root_.id ∘ E ∘ _root_.id :=
    ⟨hE_zero, rfl⟩
  -- Step 2: `H_μ(P̄_2) = E(P̄_2) ⊆ P_{1/2} ⊆ P_{1/2 + g / (2 N_Γ + 2)}`.
  have step2 :
      ∀ g : ℕ, g ≤ S.NGammaVal →
        Set.MapsTo E (closedPolydiscR n 2) (polydiscR n (towerImgRadius S.NGammaVal g)) :=
    fun g _ z hz j => lt_of_lt_of_le (hE_mapsTo hz j) (half_le_towerImgRadius S.NGammaVal g)
  -- Step 3: `(TW2)(a)` norm and parameter bounds for `E`, `γ`, `κ`.
  have step3 :
      CTnorm S.T (closedPolydiscR n 4) E ≤ ord.C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      κ ∈ Set.Icc ord.κ_star 1 := by
    have hγ_pos : 0 < γ := by
      rw [hγ_eq]
      exact pow_pos ((ord.standingAt hδ₀ z₀' hzV hzf).delta_pos _) _
    have hγ_lt_one : γ < 1 := by
      rw [hγ_eq]
      exact pow_lt_one₀ ((ord.standingAt hδ₀ z₀' hzV hzf).delta_pos _).le
        ((ord.standingAt hδ₀ z₀' hzV hzf).delta_lt_one _)
        (Nat.ne_of_gt (Nat.one_le_pow _ _ S.one_le_T))
    refine ⟨hE_norm.trans (mul_le_mul_of_nonneg_right (ord.ops.le_C_E_star S hK)
      (Real.rpow_nonneg hγ_pos.le _)), ⟨hγ_pos, hγ_lt_one⟩,
      ⟨(ord.ops.κ_star_le S hK).trans hκ.1, hκ.2⟩⟩
  -- Step 4: `(TW2)(b)` polynomial automorphism, upper-triangular, and tail-translation for `id`.
  have step4 :
      IsHolPolyMap (_root_.id : Cn n → Cn n) ∧
      Function.LeftInverse (_root_.id : Cn n → Cn n) _root_.id ∧
      Function.RightInverse (_root_.id : Cn n → Cn n) _root_.id ∧
      IsUpperTriangularMap (_root_.id : Cn n → Cn n) ∧
      IsTailTranslationFrom μ (_root_.id : Cn n → Cn n) ∧
      IsTailTranslationFrom (μ + 1) (_root_.id : Cn n → Cn n) :=
    ⟨IsHolPolyMap.id, fun _ => rfl, fun _ => rfl, IsUpperTriangularMap.id,
      IsTailTranslationFrom.id μ, IsTailTranslationFrom.id (μ + 1)⟩
  -- Step 5: `(TW2)(c)` norm bounds for `id - id` on `P̄_{S_g}`.
  have step5 :
      ∀ g : ℕ, g ≤ S.NGammaVal →
        CTnorm S.T (closedPolydiscR n (towerSg S.NGammaVal g))
            ((_root_.id : Cn n → Cn n) - _root_.id) ≤ ord.Ctow g * γ ^ 2 ∧
        CTnorm S.T (closedPolydiscR n (towerSg S.NGammaVal g))
            ((_root_.id : Cn n → Cn n) - _root_.id) ≤ ord.Ctow g * γ ^ 3 := by
    intro g _
    have hid_sub : (_root_.id - _root_.id : Cn n → Cn n) = 0 := sub_self _root_.id
    have hCtow : 0 ≤ ord.Ctow g :=
      (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le
    rw [hid_sub, CTnorm_zero]
    exact ⟨mul_nonneg hCtow (sq_nonneg _), mul_nonneg hCtow (pow_nonneg step3.2.1.1.le 3)⟩
  -- Step 6: `(TW3)` function rescaling and record recurrence on `P_R`.
  have step6 :
      IsTowerLinkTW3 R p μ sys.Λ sys.rSys sys_next.rSys sys.Pi sys_next.Pi E γ κ :=
    ⟨hrSys_eq, hPi_eq⟩
  -- Step 7: `(TW4)` multitype and scale conditions, and `Λ_d⁺ < Λ_μ^next` for top extensions `Λ_d`.
  have step7 :
      IsTowerLinkTW4 (ord.standingAt hδ₀ z₀' hzV hzf) sys.Λ lam_next lam_prime γ ∧
      (∀ Λ_d : _root_.List ℝ, Λ_d ∈ GammaPrimeLen n S.q S.T S.d → sys_next.Λ <+: Λ_d →
        seqPlus S.T Λ_d < sys.Λ ++ [lam_prime]) := by
    have hlam_lt : lam_next < lam_prime := by
      have hlex : sys.Λ ++ [lam_next, (S.T : ℝ)] < sys.Λ ++ [lam_prime] := by
        simpa [seqPlus, hΛ_next, _root_.List.append_assoc] using hseqPlus_lt
      rw [Catlin.Cited.listLex_append_left_lt_iff] at hlex
      obtain ⟨k, hk, hk', _, hlt_k⟩ :=
        Catlin.Cited.listLex_exists_first_diff_of_lt_of_length_ge hlex (by simp)
      have hk0 : k = 0 := by simp at hk'; omega
      subst hk0
      simpa using hlt_k
    have hlam_le_T : lam_prime ≤ (S.T : ℝ) := by
      have hi_lt : sys.Λ.length < (sys.Λ ++ [lam_prime]).length := by simp
      have hget : (sys.Λ ++ [lam_prime])[sys.Λ.length]'hi_lt = lam_prime := by simp
      have hbounds := mem_GammaT_bounds S.two_le_T hΛ'_mem
      rcases Nat.eq_zero_or_pos sys.Λ.length with h0 | hpos
      · have hnil : sys.Λ = [] := _root_.List.eq_nil_of_length_eq_zero h0
        have h0' : 0 < (sys.Λ ++ [lam_prime]).length := by simp
        have h1 : lam_prime = 1 := by
          have := hbounds.2.1 h0'
          simpa [hnil] using this
        have h1T : (1 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.one_le_T
        linarith
      · rw [← hget]
        exact (hbounds.2.2.1 sys.Λ.length hi_lt hpos).2
    have htw4 : IsTowerLinkTW4 (ord.standingAt hδ₀ z₀' hzV hzf) sys.Λ lam_next lam_prime γ :=
      { mem_GammaT := hΛ'_mem
        lam_lt := hlam_lt
        lam_le_T := hlam_le_T
        γ_eq := hγ_eq }
    exact ⟨htw4, fun Λ_d _ hpre => htw4.seqPlus_lt_of_prefix (hΛ_next ▸ hpre)⟩
  refine ⟨fun g hg => ?_, step6, step7.1, step7.2⟩
  exact
    { ψ_comp := hψ_next
      H_fact := step1.2
      H_zero := step1.1
      H_mapsTo := step2 g hg
      E_poly := hE_poly
      E_inv_poly := hE_inv_poly
      E_leftInv := hE_left
      E_rightInv := hE_right
      E_zero := hE_zero
      E_head := hE_head
      E_tail := hE_tail
      E_norm := step3.1
      γ_mem := step3.2.1
      κ_mem := step3.2.2
      Θ_L_poly := step4.1
      Θ_L_inv_poly := step4.1
      Θ_L_leftInv := step4.2.1
      Θ_L_rightInv := step4.2.2.1
      Θ_R_poly := step4.1
      Θ_R_inv_poly := step4.1
      Θ_R_leftInv := step4.2.1
      Θ_R_rightInv := step4.2.2.1
      Θ_L_upper := step4.2.2.2.1
      Θ_R_upper := step4.2.2.2.1
      Θ_L_trans := step4.2.2.2.2.1
      Θ_R_trans := step4.2.2.2.2.2
      Θ_L_norm := (step5 g hg).1
      Θ_L_inv_norm := (step5 g hg).1
      Θ_R_norm := (step5 g hg).2
      Θ_R_inv_norm := (step5 g hg).2 }

end Catlin.C87.W7b
