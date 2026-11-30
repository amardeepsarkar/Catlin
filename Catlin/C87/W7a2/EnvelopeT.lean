import Catlin.C87.W7a2.EnvelopePrinted

/-!
# Catlin.C87.W7a2.EnvelopeT

The degree-`T` truncated envelope repairing Catlin 1987, (5.2)–(5.5), p. 160
(blueprint definition `c87:def:envelope-T` and Erratum `c87:err:5.2-5.5`):

* `PsetT n T Λ r₁`: active pair set `P^{(T)}` of `(α, β) ∈ ℕⁿ × ℕⁿ` with `|α| + |β| ≤ T`,
  `a(α + β) < 1`, `b(α + β) ≥ 1`, and `c_{αβ} ≠ 0` (together with `PfinsetT n T Λ r₁`).
* `pairWeight Λ α β = b(α + β) / (1 - a(α + β))` (`λ(α, β)`).
* `thetaPair Λ r₁ ε α β = ε^{(1 - a)/b} ‖c_{αβ}‖^{-1/b}` (`θ_ε(α, β)`).
* `FsetT n T Λ r₁ lam = {p ∈ PsetT n T Λ r₁ | pairWeight Λ p.1 p.2 = lam}` (`F^{(T)}(λ)`).
* `ampT T Λ r₁ lam`: `A(λ) = min_{F^{(T)}(λ)} ‖c_{αβ}‖^{-1/b} ∈ (0, +∞]` (`ℝ≥0∞`, `min ∅ = ⊤`).
* `tauT T Λ r₁ lam ε = ampT T Λ r₁ lam * ENNReal.ofReal (ε^{1/λ})` (`τ^{(T)}(λ, ε)`).
* `envelopeT T Λ r₁ ε`: `D^{(T)}(ε) = min_{(α, β) ∈ P^{(T)}} θ_ε(α, β)` in `ℝ≥0∞` (`min ∅ = ⊤`),
  with real companion `envelopeTReal`.
* `LambdaSetT n T Λ r₁ = {pairWeight Λ α β : (α, β) ∈ P^{(T)}}` (`Λ^{(T)}`).
* Complete API: finiteness & cardinality `≤ (T + 1)^{2n}`, inclusion `Λ^{(T)} ⊆ Eset Λ`,
  attainment on `F^{(T)}(λ)` and `P^{(T)}`, exact agreement `tauT = tauPrinted` for `λ ≤ T`,
  grouping identity `D^{(T)}(ε) = min_{λ ∈ Λ^{(T)}} τ^{(T)}(λ, ε)`, and `Sec5Standing` wrappers.
-/

set_option autoImplicit false

open scoped ENNReal
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87

/-! ### 1. Definitions of `P^{(T)}`, `λ(α, β)`, `θ_ε(α, β)`, `F^{(T)}`, `A`, `τ^{(T)}`, `D^{(T)}`, `Λ^{(T)}` -/

/-- Active truncated pair set `P^{(T)}` of `(α, β) ∈ ℕⁿ × ℕⁿ` with `|α| + |β| ≤ T`,
`a(α + β) < 1`, `b(α + β) ≥ 1`, and `c_{αβ} ≠ 0` (`c87:def:envelope-T`). -/
def PsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {p : (Fin n → ℕ) × (Fin n → ℕ) |
    midxAbs p.1 + midxAbs p.2 ≤ T ∧
    headWt Λ (p.1 + p.2) < 1 ∧
    1 ≤ tailAbs Λ.length (p.1 + p.2) ∧
    jetCoeff r₁ p.1 p.2 ≠ 0}

/-- Explicit `Finset` realization of `PsetT n T Λ r₁` obtained by filtering `biMidxLe n T`. -/
noncomputable def PfinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  open Classical in
  (biMidxLe n T).filter fun p =>
    headWt Λ (p.1 + p.2) < 1 ∧
    1 ≤ tailAbs Λ.length (p.1 + p.2) ∧
    jetCoeff r₁ p.1 p.2 ≠ 0

/-- Candidate next weight `λ(α, β) := b(α + β) / (1 - a(α + β))` associated to `(α, β)`
(`c87:def:envelope-T`). -/
noncomputable def pairWeight {n : ℕ} (Λ : _root_.List ℝ) (α β : Fin n → ℕ) : ℝ :=
  (tailAbs Λ.length (α + β) : ℝ) / (1 - headWt Λ (α + β))

/-- Monomial threshold `θ_ε(α, β) := ε^{(1 - a)/b} |c_{αβ}|^{-1/b}` (`c87:def:envelope-T`). -/
noncomputable def thetaPair {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ)
    (α β : Fin n → ℕ) : ℝ :=
  Real.rpow ε ((1 - headWt Λ (α + β)) / (tailAbs Λ.length (α + β) : ℝ)) *
    Real.rpow ‖jetCoeff r₁ α β‖ (-(1 / (tailAbs Λ.length (α + β) : ℝ)))

/-- Weight slice `F^{(T)}(λ) := {(α, β) ∈ P^{(T)} : λ(α, β) = λ}` (`c87:def:envelope-T`). -/
def FsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {p ∈ PsetT n T Λ r₁ | pairWeight Λ p.1 p.2 = lam}

/-- Explicit `Finset` realization of `FsetT n T Λ r₁ lam`. -/
noncomputable def FfinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  open Classical in
  (PfinsetT n T Λ r₁).filter fun p => pairWeight Λ p.1 p.2 = lam

/-- Coefficient amplitude `A(λ) := min_{(α, β) ∈ F^{(T)}(λ)} |c_{αβ}|^{-1/b} ∈ (0, +∞]` in `ℝ≥0∞`
with `min ∅ = ⊤` (`c87:def:envelope-T`). -/
noncomputable def ampT {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  ⨅ p ∈ FsetT n T Λ r₁ lam,
    ENNReal.ofReal (Real.rpow ‖jetCoeff r₁ p.1 p.2‖ (-(1 / (tailAbs Λ.length (p.1 + p.2) : ℝ))))

/-- Truncated weight-level envelope `τ^{(T)}(λ, ε) := A(λ) · ε^{1/λ}` in `ℝ≥0∞`
(`c87:def:envelope-T`). -/
noncomputable def tauT {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam ε : ℝ) : ℝ≥0∞ :=
  ampT T Λ r₁ lam * ENNReal.ofReal (Real.rpow ε (1 / lam))

/-- [c87:def:envelope-T] The degree-`T` truncated envelope
`D^{(T)}(ε) := min_{(α, β) ∈ P^{(T)}} θ_ε(α, β)` in `ℝ≥0∞` with `min ∅ = ⊤`, repairing
Catlin 1987, (5.2)–(5.5), p. 160 (`c87:err:5.2-5.5`). -/
noncomputable def envelopeT {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ p ∈ PsetT n T Λ r₁, ENNReal.ofReal (thetaPair Λ r₁ ε p.1 p.2)

/-- Active weight set `Λ^{(T)} := {λ(α, β) : (α, β) ∈ P^{(T)}}` (`c87:def:envelope-T`). -/
def LambdaSetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) : Set ℝ :=
  (fun p : (Fin n → ℕ) × (Fin n → ℕ) => pairWeight Λ p.1 p.2) '' PsetT n T Λ r₁

/-- Explicit `Finset` realization of `LambdaSetT n T Λ r₁`. -/
noncomputable def LambdaFinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) : Finset ℝ :=
  open Classical in
  (PfinsetT n T Λ r₁).image fun p => pairWeight Λ p.1 p.2

/-- Real-valued projection `(A(λ)).toReal` (`0` when `F^{(T)}(λ) = ∅`). -/
noncomputable def ampTReal {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) : ℝ :=
  (ampT T Λ r₁ lam).toReal

/-- Real-valued projection `(τ^{(T)}(λ, ε)).toReal` (`0` when `τ^{(T)}(λ, ε) = ⊤`). -/
noncomputable def tauTReal {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam ε : ℝ) : ℝ :=
  (tauT T Λ r₁ lam ε).toReal

/-- Real-valued projection `(D^{(T)}(ε)).toReal` (`0` when `P^{(T)} = ∅`; agrees with `D^{(T)}(ε)`
whenever `P^{(T)}` is nonempty and `0 < ε`, e.g. under `c87:lem:5.1`). -/
noncomputable def envelopeTReal {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ) : ℝ :=
  (envelopeT T Λ r₁ ε).toReal

/-! ### 2. Finite-infimum helpers on `ℝ≥0∞` -/

section FinsetInfHelpers

private theorem biInf_insert_eq {α : Type*} [DecidableEq α] (a : α) (t : Finset α)
    (f : α → ℝ≥0∞) :
    (⨅ x ∈ ((insert a t : Finset α) : Set α), f x) = f a ⊓ (⨅ x ∈ (t : Set α), f x) := by
  apply le_antisymm
  · refine le_inf (iInf₂_le a (by simp)) ?_
    exact le_iInf₂ fun x hx => iInf₂_le x (by simp [hx])
  · refine le_iInf₂ fun x hx => ?_
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hxt
    · exact inf_le_left
    · exact inf_le_of_right_le (iInf₂_le x hxt)

private theorem exists_mem_finset_eq_biInf {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ≥0∞) :
    ∃ x ∈ s, (⨅ y ∈ (s : Set α), f y) = f x := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a t _ ih =>
    rw [biInf_insert_eq]
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hbeq⟩ := ih ht
      rw [hbeq]
      rcases le_total (f a) (f b) with hab | hba
      · exact ⟨a, by simp, inf_eq_left.mpr hab⟩
      · exact ⟨b, by simp [hb], inf_eq_right.mpr hba⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, by simp, by simp⟩

private theorem biInf_finset_mul_pos {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : 0 < c) :
    (⨅ y ∈ (s : Set α), f y) * c = ⨅ y ∈ (s : Set α), (f y * c) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [ENNReal.top_mul hc.ne']
  | @insert a t _ ih =>
    rw [biInf_insert_eq, biInf_insert_eq, ← ih]
    rcases le_total (f a) (⨅ y ∈ (t : Set α), f y) with hle | hge
    · rw [inf_eq_left.mpr hle, inf_eq_left.mpr (mul_le_mul_of_nonneg_right hle hc.le)]
    · rw [inf_eq_right.mpr hge, inf_eq_right.mpr (mul_le_mul_of_nonneg_right hge hc.le)]

private theorem biInf_congr_eq {α : Type*} {s : Set α} {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ s, f x = g x) :
    (⨅ x ∈ s, f x) = ⨅ x ∈ s, g x :=
  le_antisymm
    (le_iInf₂ fun x hx => (h x hx).symm ▸ iInf₂_le x hx)
    (le_iInf₂ fun x hx => (h x hx) ▸ iInf₂_le x hx)

end FinsetInfHelpers

/-! ### 3. Core API for `PsetT`, `pairWeight`, `thetaPair`, `FsetT`, `ampT`, `tauT`, `envelopeT` -/

section EnvelopeTAPI

@[simp] theorem mem_PsetT_iff {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ PsetT n T Λ r₁ ↔
      midxAbs p.1 + midxAbs p.2 ≤ T ∧
      headWt Λ (p.1 + p.2) < 1 ∧
      1 ≤ tailAbs Λ.length (p.1 + p.2) ∧
      jetCoeff r₁ p.1 p.2 ≠ 0 := Iff.rfl

@[simp] theorem mem_PfinsetT_iff {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ PfinsetT n T Λ r₁ ↔ p ∈ PsetT n T Λ r₁ := by
  simp [PfinsetT, PsetT, mem_biMidxLe]

@[simp] theorem coe_PfinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    ((PfinsetT n T Λ r₁ : Finset ((Fin n → ℕ) × (Fin n → ℕ))) :
      Set ((Fin n → ℕ) × (Fin n → ℕ))) = PsetT n T Λ r₁ := by
  ext p
  exact mem_PfinsetT_iff

@[simp] theorem mem_FsetT_iff {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam : ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ FsetT n T Λ r₁ lam ↔ p ∈ PsetT n T Λ r₁ ∧ pairWeight Λ p.1 p.2 = lam := Iff.rfl

@[simp] theorem mem_FfinsetT_iff {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam : ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ FfinsetT n T Λ r₁ lam ↔ p ∈ FsetT n T Λ r₁ lam := by
  simp [FfinsetT, FsetT]

@[simp] theorem coe_FfinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    ((FfinsetT n T Λ r₁ lam : Finset ((Fin n → ℕ) × (Fin n → ℕ))) :
      Set ((Fin n → ℕ) × (Fin n → ℕ))) = FsetT n T Λ r₁ lam := by
  ext p
  exact mem_FfinsetT_iff

@[simp] theorem mem_LambdaFinsetT_iff {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam : ℝ} :
    lam ∈ LambdaFinsetT n T Λ r₁ ↔ lam ∈ LambdaSetT n T Λ r₁ := by
  simp [LambdaFinsetT, LambdaSetT]

@[simp] theorem coe_LambdaFinsetT (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    ((LambdaFinsetT n T Λ r₁ : Finset ℝ) : Set ℝ) = LambdaSetT n T Λ r₁ := by
  ext lam
  exact mem_LambdaFinsetT_iff

/-- Exact equivalence `θ_ε(α, β) = ε^{1/λ(α,β)} |c_{αβ}|^{-1/b}` (`c87:def:envelope-T`), valid
unconditionally for all `Λ, r₁, ε, α, β`. -/
theorem thetaPair_eq_pairWeight {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ)
    (α β : Fin n → ℕ) :
    thetaPair Λ r₁ ε α β =
      Real.rpow ε (1 / pairWeight Λ α β) *
        Real.rpow ‖jetCoeff r₁ α β‖ (-(1 / (tailAbs Λ.length (α + β) : ℝ))) := by
  unfold thetaPair pairWeight
  rw [one_div_div]

theorem thetaPair_eq_printedTerm {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ)
    (α β : Fin n → ℕ) :
    thetaPair Λ r₁ ε α β = printedTerm Λ r₁ (pairWeight Λ α β) ε α β :=
  thetaPair_eq_pairWeight Λ r₁ ε α β

theorem pairWeight_pos_of_mem_PsetT {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ PsetT n T Λ r₁) :
    0 < pairWeight Λ p.1 p.2 := by
  unfold pairWeight
  have hb : (0 : ℝ) < (tailAbs Λ.length (p.1 + p.2) : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.2.2.1)
  exact div_pos hb (sub_pos.mpr hp.2.1)

theorem thetaPair_pos_of_mem_PsetT {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {ε : ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ PsetT n T Λ r₁) (hε : 0 < ε) :
    0 < thetaPair Λ r₁ ε p.1 p.2 := by
  rw [thetaPair_eq_printedTerm]
  exact printedTerm_pos hε hp.2.2.2

/-- `P^{(T)}` is finite for all `(n, T, Λ, r₁)` (`c87:aux:W7a-envelope-basic` (1)). -/
theorem PsetT_finite (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    (PsetT n T Λ r₁).Finite := by
  rw [← coe_PfinsetT]
  exact Finset.finite_toSet _

/-- `P^{(T)}` has at most `(T + 1)^{2n}` elements (`c87:aux:W7a-envelope-basic` (1)). -/
theorem card_PfinsetT_le (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    (PfinsetT n T Λ r₁).card ≤ (T + 1) ^ (2 * n) :=
  (Finset.card_filter_le _ _).trans (Catlin.Cited.card_biMidxLe_le n T)

theorem ncard_PsetT_le (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    (PsetT n T Λ r₁).ncard ≤ (T + 1) ^ (2 * n) := by
  rw [← coe_PfinsetT, Set.ncard_coe_finset]
  exact card_PfinsetT_le n T Λ r₁

theorem FsetT_finite (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    (FsetT n T Λ r₁ lam).Finite := by
  rw [← coe_FfinsetT]
  exact Finset.finite_toSet _

theorem LambdaSetT_finite (n T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) :
    (LambdaSetT n T Λ r₁).Finite := by
  rw [← coe_LambdaFinsetT]
  exact Finset.finite_toSet _

/-- Inclusion `Λ^{(T)} ⊆ Eset Λ` (`c87:aux:W7a-envelope-basic` (1)). -/
theorem LambdaSetT_subset_Eset {n : ℕ} (T : ℕ) {Λ : _root_.List ℝ} (r₁ : Cn n → ℝ)
    (hΛ : Λ ≠ []) (h0 : ∀ h : 0 < Λ.length, Λ[0]'h = 1)
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi) (hlen : Λ.length ≤ n) :
    LambdaSetT n T Λ r₁ ⊆ Eset Λ := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨_, hrep⟩ := isEsetRep_of_headWt_lt_one hΛ h0 hpos hlen hp.2.1 hp.2.2.1
  exact ⟨_, _, hrep⟩

/-- `0 < A(λ)` (`A(λ) ∈ (0, +∞]`) unconditionally for all `T, Λ, r₁, lam`. -/
theorem ampT_pos {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    0 < ampT T Λ r₁ lam := by
  classical
  by_cases hne : (FfinsetT n T Λ r₁ lam).Nonempty
  · unfold ampT
    rw [← coe_FfinsetT]
    obtain ⟨p, hp, heq⟩ := exists_mem_finset_eq_biInf (FfinsetT n T Λ r₁ lam) hne _
    rw [heq]
    have hp_mem : p ∈ PsetT n T Λ r₁ := (mem_FfinsetT_iff.mp hp).1
    exact ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp_mem.2.2.2) _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hemp : FsetT n T Λ r₁ lam = ∅ := by
      rw [← coe_FfinsetT, hne]
      simp
    have htop : ampT T Λ r₁ lam = ⊤ := by
      unfold ampT
      apply eq_top_iff.mpr
      refine le_iInf₂ fun p hp => ?_
      rw [hemp] at hp
      exact False.elim hp
    rw [htop]
    exact ENNReal.zero_lt_top

theorem ampT_eq_top_iff {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ) :
    ampT T Λ r₁ lam = ⊤ ↔ FsetT n T Λ r₁ lam = ∅ := by
  classical
  constructor
  · intro htop
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : ampT T Λ r₁ lam ≤
        ENNReal.ofReal
          (Real.rpow ‖jetCoeff r₁ p.1 p.2‖ (-(1 / (tailAbs Λ.length (p.1 + p.2) : ℝ)))) :=
      iInf₂_le p hp
    rw [htop, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  · intro hemp
    unfold ampT
    apply eq_top_iff.mpr
    refine le_iInf₂ fun p hp => ?_
    rw [hemp] at hp
    exact False.elim hp

/-- Attainment of `A(λ)` on `F^{(T)}(λ)` when `F^{(T)}(λ)` is nonempty (`c87:prop:5.3` Step 4). -/
theorem exists_mem_FsetT_eq_ampT {n : ℕ} {T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam : ℝ}
    (hne : (FsetT n T Λ r₁ lam).Nonempty) :
    ∃ p ∈ FsetT n T Λ r₁ lam,
      ampT T Λ r₁ lam =
        ENNReal.ofReal
          (Real.rpow ‖jetCoeff r₁ p.1 p.2‖ (-(1 / (tailAbs Λ.length (p.1 + p.2) : ℝ)))) := by
  classical
  have hfin_ne : (FfinsetT n T Λ r₁ lam).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, mem_FfinsetT_iff.mpr hp⟩
  obtain ⟨p, hp, heq⟩ := exists_mem_finset_eq_biInf (FfinsetT n T Λ r₁ lam) hfin_ne
    (fun q => ENNReal.ofReal
      (Real.rpow ‖jetCoeff r₁ q.1 q.2‖ (-(1 / (tailAbs Λ.length (q.1 + q.2) : ℝ)))))
  refine ⟨p, mem_FfinsetT_iff.mp hp, ?_⟩
  unfold ampT
  rw [← coe_FfinsetT]
  exact heq

/-- Infimum representation `τ^{(T)}(λ, ε) = min_{(α, β) ∈ F^{(T)}(λ)} θ_ε(α, β)` for `0 < ε`. -/
theorem tauT_eq_iInf_thetaPair {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    tauT T Λ r₁ lam ε =
      ⨅ p ∈ FsetT n T Λ r₁ lam, ENNReal.ofReal (thetaPair Λ r₁ ε p.1 p.2) := by
  classical
  have hc_pos : 0 < ENNReal.ofReal (Real.rpow ε (1 / lam)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)
  unfold tauT ampT
  rw [← coe_FfinsetT, biInf_finset_mul_pos (FfinsetT n T Λ r₁ lam) _ hc_pos, coe_FfinsetT]
  refine biInf_congr_eq fun p hp => ?_
  have hnn1 : 0 ≤ Real.rpow ‖jetCoeff r₁ p.1 p.2‖ (-(1 / (tailAbs Λ.length (p.1 + p.2) : ℝ))) :=
    Real.rpow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_mul hnn1, mul_comm, ← hp.2, ← thetaPair_eq_pairWeight]

/-- Exact agreement `F^{(T)}(λ) = {(α, β) ∈ F_{v+1}(λ) : c_{αβ} ≠ 0}` for `0 < λ ≤ T` when
`Λ ∈ GammaPrime n q T` (`c87:aux:W7a-envelope-basic` (2)). -/
theorem FsetT_eq_FsetPrinted_of_le_T {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (r₁ : Cn n → ℝ) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ (T : ℝ)) :
    FsetT n T Λ r₁ lam = {p ∈ FsetPrinted n Λ lam | jetCoeff r₁ p.1 p.2 ≠ 0} := by
  have hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi :=
    fun i hi => entry_pos_of_mem_GammaPrime hΛ i hi
  have hle_T : ∀ (i : ℕ) (hi : i < Λ.length), Λ[i]'hi ≤ (T : ℝ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hΛ.2.2.1 hi]
      by_cases hT0 : T = 0
      · subst hT0; simp at hlam_le; linarith
      · exact_mod_cast (Nat.pos_of_ne_zero hT0)
    · exact (hΛ.2.2.2.1 i hi hipos).2
  ext p
  constructor
  · rintro ⟨⟨_, ha_lt, hb_ge, hc_ne⟩, hpw⟩
    refine ⟨⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hb_ge, ?_⟩, hc_ne⟩
    have h1a_ne : 1 - headWt Λ (p.1 + p.2) ≠ 0 := (sub_pos.mpr ha_lt).ne'
    have hmul : (tailAbs Λ.length (p.1 + p.2) : ℝ) = lam * (1 - headWt Λ (p.1 + p.2)) := by
      unfold pairWeight at hpw
      exact (div_eq_iff h1a_ne).mp hpw
    rw [hmul, mul_div_cancel_left₀ _ hlam_pos.ne']
    ring
  · rintro ⟨hpF, hc_ne⟩
    have hdeg_real : ((midxAbs p.1 + midxAbs p.2 : ℕ) : ℝ) ≤ (T : ℝ) :=
      midxAbs_le_of_mem_FsetPrinted hpos hle_T hlam_pos hlam_le hpF
    have hdeg : midxAbs p.1 + midxAbs p.2 ≤ T := by exact_mod_cast hdeg_real
    have hb_ge : 1 ≤ tailAbs Λ.length (p.1 + p.2) := hpF.1
    have hb_pos : (0 : ℝ) < (tailAbs Λ.length (p.1 + p.2) : ℝ) := by exact_mod_cast hpF.1
    have hdiv_pos : 0 < (tailAbs Λ.length (p.1 + p.2) : ℝ) / lam := div_pos hb_pos hlam_pos
    have ha_lt : headWt Λ (p.1 + p.2) < 1 := by linarith [hpF.2]
    have hpw : pairWeight Λ p.1 p.2 = lam := by
      unfold pairWeight
      have h1a : 1 - headWt Λ (p.1 + p.2) = (tailAbs Λ.length (p.1 + p.2) : ℝ) / lam := by
        linarith [hpF.2]
      rw [h1a, div_div_cancel₀ hb_pos.ne']
    exact ⟨⟨hdeg, ha_lt, hb_ge, hc_ne⟩, hpw⟩

/-- Exact agreement `τ^{(T)}(λ, ε) = τ_{v+1}(λ, ε)` for `0 < λ ≤ T` and `0 < ε` when
`Λ ∈ GammaPrime n q T` (`c87:aux:W7a-envelope-basic` (2)). -/
theorem tauT_eq_tauPrinted_of_le_T {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (r₁ : Cn n → ℝ) {lam ε : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ (T : ℝ)) (hε : 0 < ε) :
    tauT T Λ r₁ lam ε = tauPrinted Λ r₁ lam ε := by
  rw [tauT_eq_iInf_thetaPair T Λ r₁ lam hε]
  unfold tauPrinted
  have hset := FsetT_eq_FsetPrinted_of_le_T hΛ r₁ hlam_pos hlam_le
  rw [← hset]
  refine biInf_congr_eq fun p hp => ?_
  rw [thetaPair_eq_printedTerm, hp.2]

/-- Grouping identity `D^{(T)}(ε) = min_{λ ∈ Λ^{(T)}} τ^{(T)}(λ, ε)` for `0 < ε`
(`c87:aux:W7a-envelope-basic` (4)). -/
theorem envelopeT_eq_iInf_LambdaSetT {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    envelopeT T Λ r₁ ε = ⨅ lam ∈ LambdaSetT n T Λ r₁, tauT T Λ r₁ lam ε := by
  apply le_antisymm
  · refine le_iInf₂ fun lam hlam => ?_
    rw [tauT_eq_iInf_thetaPair T Λ r₁ lam hε]
    refine le_iInf₂ fun p hp => ?_
    exact iInf₂_le p hp.1
  · refine le_iInf₂ fun p hp => ?_
    have hlam_mem : pairWeight Λ p.1 p.2 ∈ LambdaSetT n T Λ r₁ := ⟨p, hp, rfl⟩
    calc (⨅ lam ∈ LambdaSetT n T Λ r₁, tauT T Λ r₁ lam ε)
        ≤ tauT T Λ r₁ (pairWeight Λ p.1 p.2) ε := iInf₂_le _ hlam_mem
      _ ≤ ENNReal.ofReal (thetaPair Λ r₁ ε p.1 p.2) := by
          rw [tauT_eq_iInf_thetaPair T Λ r₁ _ hε]
          exact iInf₂_le p ⟨hp, rfl⟩

/-- Universal bound `D^{(T)}(ε) ≤ τ^{(T)}(λ, ε)` for every `λ : ℝ` and `0 < ε`. -/
theorem envelopeT_le_tauT {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    envelopeT T Λ r₁ ε ≤ tauT T Λ r₁ lam ε := by
  rw [tauT_eq_iInf_thetaPair T Λ r₁ lam hε]
  exact le_iInf₂ fun p hp => iInf₂_le p hp.1

theorem envelopeT_le_thetaPair_of_mem {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} (ε : ℝ)
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ PsetT n T Λ r₁) :
    envelopeT T Λ r₁ ε ≤ ENNReal.ofReal (thetaPair Λ r₁ ε p.1 p.2) :=
  iInf₂_le p hp

theorem envelopeT_eq_top_of_empty {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    (hemp : PsetT n T Λ r₁ = ∅) (ε : ℝ) :
    envelopeT T Λ r₁ ε = ⊤ := by
  unfold envelopeT
  apply eq_top_iff.mpr
  refine le_iInf₂ fun p hp => ?_
  rw [hemp] at hp
  exact False.elim hp

@[simp] theorem envelopeT_zero_fn {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (ε : ℝ) :
    envelopeT T Λ (0 : Cn n → ℝ) ε = ⊤ := by
  apply envelopeT_eq_top_of_empty
  ext p
  simp

/-- Attainment of `D^{(T)}(ε)` on the finite nonempty set `P^{(T)}` (`c87:lem:5.1` (2)). -/
theorem exists_mem_PsetT_eq_envelopeT {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    (hne : (PsetT n T Λ r₁).Nonempty) (ε : ℝ) :
    ∃ p ∈ PsetT n T Λ r₁,
      envelopeT T Λ r₁ ε = ENNReal.ofReal (thetaPair Λ r₁ ε p.1 p.2) := by
  classical
  have hfin_ne : (PfinsetT n T Λ r₁).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, mem_PfinsetT_iff.mpr hp⟩
  obtain ⟨p, hp, heq⟩ := exists_mem_finset_eq_biInf (PfinsetT n T Λ r₁) hfin_ne
    (fun q => ENNReal.ofReal (thetaPair Λ r₁ ε q.1 q.2))
  refine ⟨p, mem_PfinsetT_iff.mp hp, ?_⟩
  unfold envelopeT
  rw [← coe_PfinsetT]
  exact heq

theorem envelopeT_pos_of_pos {n T : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    0 < envelopeT T Λ r₁ ε := by
  by_cases hne : (PsetT n T Λ r₁).Nonempty
  · obtain ⟨p, hp, heq⟩ := exists_mem_PsetT_eq_envelopeT hne ε
    rw [heq]
    exact ENNReal.ofReal_pos.mpr (thetaPair_pos_of_mem_PsetT hp hε)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact (envelopeT_eq_top_of_empty hne ε) ▸ ENNReal.zero_lt_top

theorem envelopeT_lt_top_of_nonempty {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    (hne : (PsetT n T Λ r₁).Nonempty) (ε : ℝ) :
    envelopeT T Λ r₁ ε < ⊤ := by
  obtain ⟨p, _, heq⟩ := exists_mem_PsetT_eq_envelopeT hne ε
  rw [heq]
  exact ENNReal.ofReal_lt_top

theorem ofReal_envelopeTReal {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    (hne : (PsetT n T Λ r₁).Nonempty) (ε : ℝ) :
    ENNReal.ofReal (envelopeTReal T Λ r₁ ε) = envelopeT T Λ r₁ ε :=
  ENNReal.ofReal_toReal (envelopeT_lt_top_of_nonempty hne ε).ne

theorem envelopeTReal_pos {n T : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ}
    (hne : (PsetT n T Λ r₁).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    0 < envelopeTReal T Λ r₁ ε :=
  ENNReal.toReal_pos (envelopeT_pos_of_pos Λ r₁ hε).ne' (envelopeT_lt_top_of_nonempty hne ε).ne

theorem envelopeT_mono_eps {n : ℕ} (T : ℕ) (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    envelopeT T Λ r₁ ε₁ ≤ envelopeT T Λ r₁ ε₂ := by
  unfold envelopeT
  refine iInf₂_mono fun p hp => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [thetaPair_eq_pairWeight, thetaPair_eq_pairWeight]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.rpow_le_rpow hε₁ hε (one_div_nonneg.mpr (pairWeight_pos_of_mem_PsetT hp).le)

end EnvelopeTAPI

namespace Sec5Standing

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Active pair set `P^{(T)}` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
def Pset (H : Sec5Standing S B p v) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  PsetT n S.T H.Λ H.r1

/-- Weight slice `F^{(T)}(λ)` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
def Fset (H : Sec5Standing S B p v) (lam : ℝ) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  FsetT n S.T H.Λ H.r1 lam

/-- Coefficient amplitude `A(λ)` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
noncomputable def amp (H : Sec5Standing S B p v) (lam : ℝ) : ℝ≥0∞ :=
  ampT S.T H.Λ H.r1 lam

/-- Truncated weight envelope `τ^{(T)}(λ, ε)` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
noncomputable def tau (H : Sec5Standing S B p v) (lam ε : ℝ) : ℝ≥0∞ :=
  tauT S.T H.Λ H.r1 lam ε

/-- Truncated envelope `D^{(T)}(ε)` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
noncomputable def D (H : Sec5Standing S B p v) (ε : ℝ) : ℝ≥0∞ :=
  envelopeT S.T H.Λ H.r1 ε

/-- Real-valued truncated envelope `(D^{(T)}(ε)).toReal` for `H : Sec5Standing S B p v`. -/
noncomputable def DReal (H : Sec5Standing S B p v) (ε : ℝ) : ℝ :=
  envelopeTReal S.T H.Λ H.r1 ε

/-- Active weight set `Λ^{(T)}` for `H : Sec5Standing S B p v` (`c87:def:envelope-T`). -/
def LambdaSet (H : Sec5Standing S B p v) : Set ℝ :=
  LambdaSetT n S.T H.Λ H.r1

end Sec5Standing

end Catlin.C87
