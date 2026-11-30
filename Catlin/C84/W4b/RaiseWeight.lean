import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.Adm
import Catlin.C84.W4b.AdmProps
import Catlin.C84.W4b.KTaylor

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem isTailFreePoly_of_isTailFree_toFn {n v : ℕ} {p : Poly (Fin n)}
    (htf : IsTailFree v (Poly.toFn p)) : IsTailFreePoly v p := by
  intro α β hc
  rw [tailDeg_eq_zero_iff]
  intro s hs
  refine Poly.zcoeff_eq_zero_of_toFn_indep (fun z c => ?_) hc
  refine isTailFree_iff_congr.mp htf (z + c • Cn.e s) z fun i hi => ?_
  have his : i ≠ s := fun heq => by
    have : i.val = s.val := congrArg Fin.val heq
    omega
  simp [his]

private theorem wirt_zero_eq_zero_of_zcoeff_pi_eq_zero {n : ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {s : ℝ} {f : Cn n → ℂ} {α β : Fin n → ℕ}
    (hwt : wt ν α β = s) (hz : Poly.zcoeff (C84.pi ν s f) α β = 0) :
    wirt α β f 0 = 0 := by
  simp only [zcoeff_pi hν, hwt, ↓reduceIte] at hz
  have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (midxFact_pos α).ne')
      (Nat.cast_ne_zero.mpr (midxFact_pos β).ne')
  exact (div_eq_zero_iff.mp hz).resolve_right hfact_ne

/-- [c84:aux:W4-raise-weight] If `g ∈ 𝒜(1; Λ)` for `Λ = (π, μ, …, μ)` (`μ ∈ adm(π)`) and
`Ψ ∈ 𝒦(Λ)` makes `π_1(g) ∘ Ψ` tail-free at level `v`, then `g ∘ Ψ ∈ 𝒜(1; Λ')` for
`Λ' = (π, succ_π(μ), …, succ_π(μ))`. -/
theorem raiseWeight {n v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < n)
    (π : Weight v) (hfin : π.IsFinite)
    {μ : ℝ} (hμ : μ ∈ adm π) :
    let Λ : Weight n := extendWeight n π hμ
    let Λ' : Weight n := extendWeight n π (succ_mem_adm hfin μ)
    ∀ {g : Cn n → ℂ},
      g ∈ Aclass Λ.recip 1 →
      ∀ {Ψ : Cn n → Cn n},
        Ψ ∈ Kmaps Λ.recip →
        IsTailFree v (piFn Λ.recip 1 g ∘ Ψ) →
        (g ∘ Ψ) ∈ Aclass Λ'.recip 1 := by
  intro Λ Λ' g hg Ψ hΨ htf
  let h : Cn n → ℂ := g ∘ Ψ
  let μ' : ℝ := succ π μ
  have hμ' : μ' ∈ adm π := succ_mem_adm hfin μ
  have hvn : v ≤ n := hv2.le
  have hΛfin : Λ.IsFinite := extendWeight_isFinite π hμ
  have hΛpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hΛfin
  -- Step 1: Put h := g ∘ Ψ; KTaylor gives π_s(h) = π_s(g) ∘ Ψ, π_s(h) = 0 for s < 1, and tail-freeness of π_1(h).
  have step1 : SmoothNear h 0 ∧
      (∀ s : ℝ, piFn Λ.recip s h = piFn Λ.recip s g ∘ Ψ) ∧
      (∀ s : ℝ, s < 1 → C84.pi Λ.recip s h = 0) ∧
      IsTailFreePoly v (C84.pi Λ.recip 1 h) := by
    have hKT := KTaylor Λ hΛfin hΨ
    have hh_mem : h ∈ Aclass Λ.recip 1 := hKT.2.1 1 g hg
    have hcomm : ∀ s : ℝ, piFn Λ.recip s h = piFn Λ.recip s g ∘ Ψ := hKT.1 g hg.1
    have hvan : ∀ s : ℝ, s < 1 → C84.pi Λ.recip s h = 0 := by
      intro s hs
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_pi hΛpos, Poly.zcoeff_zero]
      by_cases hwt : wt Λ.recip α β = s
      · simp only [hwt, ↓reduceIte, hh_mem.2 α β (hwt.trans_lt hs), zero_div]
      · simp only [hwt, ↓reduceIte]
    have htf1 : IsTailFreePoly v (C84.pi Λ.recip 1 h) := by
      apply isTailFreePoly_of_isTailFree_toFn
      change IsTailFree v (piFn Λ.recip 1 h)
      rwa [hcomm 1]
    exact ⟨hh_mem.1, hcomm, hvan, htf1⟩
  -- Step 2: Decompose wt_Λ(α, β) = a + b / μ and wt_{Λ'}(α, β) = a + b / μ' into prefix weight a and tail degree b.
  have step2 : ∀ α β : Fin n → ℕ,
      let c : Fin v → ℕ := fun i =>
        α ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩ + β ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩
      let a : ℝ := ∑ i : Fin v, (c i : ℝ) * π.recip i
      let b : ℕ := tailDeg v α β
      wt Λ.recip α β = a + (b : ℝ) / μ ∧ wt Λ'.recip α β = a + (b : ℝ) / μ' := by
    intro α β
    dsimp only
    constructor
    · rw [wt_extendWeight_eq_add_tailDeg π hμ hvn α β, div_eq_mul_inv]
    · rw [wt_extendWeight_eq_add_tailDeg π hμ' hvn α β, div_eq_mul_inv]
  -- Step 3: Case wt_Λ(α, β) = a + b / μ < 1: the coefficient in π_{a + b / μ}(h) = 0 vanishes.
  have step3 : ∀ α β : Fin n → ℕ, wt Λ.recip α β < 1 → wirt α β h 0 = 0 := by
    intro α β hlt
    have hpi0 : C84.pi Λ.recip (wt Λ.recip α β) h = 0 := step1.2.2.1 _ hlt
    have hz : Poly.zcoeff (C84.pi Λ.recip (wt Λ.recip α β) h) α β = 0 := by
      rw [hpi0, Poly.zcoeff_zero]
    exact wirt_zero_eq_zero_of_zcoeff_pi_eq_zero hΛpos rfl hz
  -- Step 4: Case a + b / μ = 1 with a + b / μ' < 1: b ≥ 1, so tail-freeness of π_1(h) forces D^α D̄^β h(0) = 0.
  have step4 : ∀ α β : Fin n → ℕ,
      wt Λ'.recip α β < 1 → wt Λ.recip α β = 1 → wirt α β h 0 = 0 := by
    intro α β hlt' heq
    obtain ⟨hwt, hwt'⟩ := step2 α β
    have hb_ne : tailDeg v α β ≠ 0 := by
      intro hb0
      rw [hb0, Nat.cast_zero, zero_div, add_zero] at hwt hwt'
      linarith
    have hz : Poly.zcoeff (C84.pi Λ.recip 1 h) α β = 0 := by
      by_contra hne
      exact hb_ne (step1.2.2.2 α β hne)
    exact wirt_zero_eq_zero_of_zcoeff_pi_eq_zero hΛpos heq hz
  -- Step 5: Case a + b / μ > 1 with a + b / μ' < 1 cannot occur, as μ'' := b / (1 - a) ∈ adm(π) ∩ (μ, μ').
  have step5 : ∀ α β : Fin n → ℕ, wt Λ'.recip α β < 1 → ¬ (1 < wt Λ.recip α β) := by
    intro α β hlt' hgt
    let c : Fin v → ℕ := fun i =>
      α ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩ + β ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩
    let a : ℝ := ∑ i : Fin v, (c i : ℝ) * π.recip i
    let b : ℕ := tailDeg v α β
    have hwt : wt Λ.recip α β = a + (b : ℝ) / μ := (step2 α β).1
    have hwt' : wt Λ'.recip α β = a + (b : ℝ) / μ' := (step2 α β).2
    have hμ_pos : 0 < μ := pos_of_mem_adm hμ
    have hμ'_pos : 0 < μ' := pos_of_mem_adm hμ'
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h0 : (b : ℝ) = 0 := by exact_mod_cast hb0
      rw [h0, zero_div, add_zero] at hwt hwt'
      linarith
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb_ne
    have hb_nonneg : 0 ≤ (b : ℝ) / μ' := div_nonneg (Nat.cast_nonneg b) hμ'_pos.le
    have ha_lt : a < 1 := by linarith
    have h1a_pos : 0 < 1 - a := by linarith
    let μ'' : ℝ := (b : ℝ) / (1 - a)
    have hμ''_lt_μ' : μ'' < μ' := by
      have h1 : (b : ℝ) / μ' < 1 - a := by linarith
      have h2 : (b : ℝ) < (1 - a) * μ' := (div_lt_iff₀ hμ'_pos).mp h1
      exact (div_lt_iff₀ h1a_pos).mpr (by linarith)
    have hμ_lt_μ'' : μ < μ'' := by
      have h1 : 1 - a < (b : ℝ) / μ := by linarith
      have h2 : (1 - a) * μ < (b : ℝ) := (lt_div_iff₀ hμ_pos).mp h1
      exact (lt_div_iff₀ h1a_pos).mpr (by linarith)
    have hlast_le_μ : π.toRealTuple ⟨v - 1, by omega⟩ ≤ μ :=
      last_le_of_mem_adm (by omega) hμ
    have hlast_le_μ'' : π.toRealTuple ⟨v - 1, by omega⟩ ≤ μ'' :=
      hlast_le_μ.trans hμ_lt_μ''.le
    have hμ''_adm : μ'' ∈ adm π :=
      (admProps hv1 π hfin).2.2.2.2 c b hb1 ha_lt hlast_le_μ''
    have hμ'_le_μ'' : μ' ≤ μ'' :=
      ((admProps hv1 π hfin).2.2.2.1.2 μ hμ).2 ⟨hμ''_adm, hμ_lt_μ''⟩
    exact not_lt_of_ge hμ'_le_μ'' hμ''_lt_μ'
  refine ⟨step1.1, fun α β hlt' => ?_⟩
  rcases lt_trichotomy (wt Λ.recip α β) 1 with hlt | heq | hgt
  · exact step3 α β hlt
  · exact step4 α β hlt' heq
  · exact False.elim (step5 α β hlt' hgt)

end Catlin.C84.W4
