import Catlin.C87.W6a.SliceContact

/-!
# Catlin.C87.W6a.Dq

Catlin's `q`-type `D_q(z₀) ∈ [0, ∞]` (`ℝ≥0∞`) at a boundary point `z₀ ∈ ℂⁿ`
(blueprint definition `c87:def:Dq`; Catlin 1987, pp. 132–133 and (3.8)–(3.10)).

* `W6.sliceContactAt r z₀ V S`: `τ(V^q ∩ S, z₀) := τ(r₀, (V^q - z₀) ∩ S)` with `r₀(z) = r(z₀ + z)`.
* `W6.varietyContactAt q r z₀ V`: `τ(V^q, z₀) := gen.val._S τ(V^q ∩ S, z₀)`.
* `Catlin.C87.Dq r z₀ q`: `⨆ (V : SetGerm n z₀) (_ : V.IsVarietyGerm q), τ(V, z₀)` for `1 ≤ q ≤ n`,
  and `⊤` when `q = 0` or `q > n` (including `n = 0`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87

namespace W6

/-- Slice contact `τ(V^q ∩ S, z₀) := τ(r₀, (V^q - z₀) ∩ S) ∈ [0, ∞]` at `z₀ ∈ ℂⁿ`, where
`r₀(z) := r(z₀ + z)` (`c87:def:Dq`). -/
noncomputable def sliceContactAt {n q : ℕ} (r : Cn n → ℝ) (z₀ : Cn n)
    (V : SetGerm n z₀) (S : Gr (n + 1 - q) n) : ℝ≥0∞ :=
  sliceContact (cplx (shiftedDefining r z₀)) V.subBase S

/-- Generic variety contact `τ(V^q, z₀) := gen.val._S τ(V^q ∩ S, z₀) ∈ [0, ∞]` at `z₀ ∈ ℂⁿ`
(`c87:def:Dq`). -/
noncomputable def varietyContactAt {n : ℕ} (q : ℕ) (r : Cn n → ℝ) (z₀ : Cn n)
    (V : SetGerm n z₀) : ℝ≥0∞ :=
  varietyContact q (cplx (shiftedDefining r z₀)) V.subBase

end W6

/-- [c87:def:Dq] Catlin's `q`-type `D_q(z₀) ∈ [0, ∞]` (`ℝ≥0∞`) of a defining function `r` at
`z₀ ∈ ℂⁿ` (`1 ≤ q ≤ n`), defined as the supremum of `τ(V^q, z₀)` over germs `V^q` at `z₀` of
`q`-dimensional complex-analytic varieties (`⊤` when `q = 0` or `q > n`). -/
noncomputable def Dq {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℝ≥0∞ :=
  if 1 ≤ q ∧ q ≤ n then
    ⨆ (V : W6.SetGerm n z₀) (_ : V.IsVarietyGerm q), W6.varietyContactAt q r z₀ V
  else ⊤

section API

theorem Dq_of_lt_one {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) {q : ℕ} (hq : q < 1) :
    Dq r z₀ q = ⊤ := by
  have hn : ¬ (1 ≤ q ∧ q ≤ n) := fun h => by omega
  simp [Dq, hn]

theorem Dq_of_gt {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) {q : ℕ} (hq : n < q) :
    Dq r z₀ q = ⊤ := by
  have hn : ¬ (1 ≤ q ∧ q ≤ n) := fun h => by omega
  simp [Dq, hn]

@[simp] theorem Dq_dim_zero (r : Cn 0 → ℝ) (z₀ : Cn 0) (q : ℕ) :
    Dq r z₀ q = ⊤ := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact Dq_of_lt_one r z₀ Nat.one_pos
  · exact Dq_of_gt r z₀ hpos

/-- Translation reduction of `Dq r z₀ q` to germs `V₀` at `0 ∈ ℂⁿ` and `r₀(z) = r(z₀ + z)`. -/
theorem Dq_eq_iSup_zero {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (r : Cn n → ℝ) (z₀ : Cn n) :
    Dq r z₀ q =
      ⨆ (V₀ : W6.SetGerm0 n) (_ : V₀.IsVarietyGerm q),
        W6.varietyContact q (cplx (W6.shiftedDefining r z₀)) V₀ := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  simp only [Dq, hcond, W6.varietyContactAt]
  apply le_antisymm
  · refine iSup₂_le fun V hV => ?_
    exact le_iSup₂
      (f := fun (V₀ : W6.SetGerm0 n) (_ : V₀.IsVarietyGerm q) =>
        W6.varietyContact q (cplx (W6.shiftedDefining r z₀)) V₀)
      V.subBase ((W6.SetGerm.isVarietyGerm_subBase_iff V).mpr hV)
  · refine iSup₂_le fun V₀ hV₀ => ?_
    have hV : (W6.SetGerm.addBase z₀ V₀).IsVarietyGerm q := by
      rw [← W6.SetGerm.isVarietyGerm_subBase_iff, W6.SetGerm.subBase_addBase]
      exact hV₀
    have hle := le_iSup₂
      (f := fun (V : W6.SetGerm n z₀) (_ : V.IsVarietyGerm q) =>
        W6.varietyContact q (cplx (W6.shiftedDefining r z₀)) V.subBase)
      (W6.SetGerm.addBase z₀ V₀) hV
    simpa [W6.SetGerm.subBase_addBase] using hle

/-- `Dq` at `z₀` for `r` equals `Dq` at `0` for `r₀(z) := r(z₀ + z)`. -/
theorem Dq_eq_Dq_shiftedDefining {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    Dq r z₀ q = Dq (W6.shiftedDefining r z₀) 0 q := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · rw [Dq_eq_iSup_zero hcond.1 hcond.2, Dq_eq_iSup_zero hcond.1 hcond.2,
      W6.shiftedDefining_zero_base]
  · simp [Dq, hcond]

/-- `Dq r z₀ q` depends only on the germ of `r` at `z₀`. -/
theorem Dq_congr_of_eventuallyEq {n : ℕ} {r₁ r₂ : Cn n → ℝ} {z₀ : Cn n}
    (hr : r₁ =ᶠ[𝓝 z₀] r₂) (q : ℕ) :
    Dq r₁ z₀ q = Dq r₂ z₀ q := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · rw [Dq_eq_iSup_zero hcond.1 hcond.2, Dq_eq_iSup_zero hcond.1 hcond.2]
    have hc : Continuous (fun w : Cn n => z₀ + w) :=
      (continuous_const (y := z₀)).add continuous_id
    have ht : Filter.Tendsto (fun w : Cn n => z₀ + w) (𝓝 (0 : Cn n)) (𝓝 z₀) := by
      simpa using hc.continuousAt (x := (0 : Cn n)) |>.tendsto
    have hshift : cplx (W6.shiftedDefining r₁ z₀) =ᶠ[𝓝 (0 : Cn n)]
        cplx (W6.shiftedDefining r₂ z₀) :=
      (ht.eventually hr).mono fun w hw => by simp [cplx, W6.shiftedDefining, hw]
    exact iSup_congr fun V₀ => iSup_congr fun _ =>
      W6.varietyContact_congr_of_eventuallyEq q hshift V₀
  · simp [Dq, hcond]

theorem le_Dq_of_isVarietyGerm {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (r : Cn n → ℝ) (z₀ : Cn n) {V : W6.SetGerm n z₀} (hV : V.IsVarietyGerm q) :
    W6.varietyContactAt q r z₀ V ≤ Dq r z₀ q := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  simp only [Dq, hcond]
  exact le_iSup₂
    (f := fun (W : W6.SetGerm n z₀) (_ : W.IsVarietyGerm q) => W6.varietyContactAt q r z₀ W)
    V hV

/-- At `q = n` (`1 ≤ n`), `(ℂⁿ, 0)` is the unique `n`-dimensional variety germ at `0`, so
`D_n(z₀)` collapses to `τ(r₀, (ℂⁿ, 0))`. -/
theorem Dq_self_eq_varietyContact_top {n : ℕ} (hn : 1 ≤ n) (r : Cn n → ℝ) (z₀ : Cn n) :
    Dq r z₀ n = W6.varietyContact n (cplx (W6.shiftedDefining r z₀)) ⊤ := by
  rw [Dq_eq_iSup_zero hn le_rfl]
  simp only [W6.SetGerm.isVarietyGerm_self_iff_eq_top, iSup_iSup_eq_left]

end API

end Catlin.C87
