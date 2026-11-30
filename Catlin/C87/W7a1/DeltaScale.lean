import Mathlib
import Catlin.C87.W7a1.GammaPrime

/-!
# Catlin.C87.W7a1.DeltaScale

The base exponent `ϖ = T^{2n}`, the upper-tail rank `m(Λ) = #{Λ' ∈ Γ(T) : Λ < Λ'}`, and the
double-exponential scale `δ(Λ) = δ₀^{ϖ^{m(Λ)}}` (blueprint definition `c87:def:delta-scale`,
Catlin 1987, (4.3)–(4.4), p. 157):

* `deltaExpBase T n = T ^ (2 * n)` (`ϖ := T^{2n}`).
* `deltaRank n q T Λ = {Λ' ∈ GammaT n q T | Λ < Λ'}.ncard` (`m(Λ)`), defined totally for all
  `Λ : List ℝ`.
* `deltaScale n q T δ₀ Λ = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ)` (`δ(Λ)`).
* Bridges to `(GammaT_finite n q T).toFinset` and `Catlin.Cited.ListLex` finite-chain lemmas
  (positivity, upper bound `≤ δ₀ < 1`, strict monotonicity in `Λ`, immediate-successor relation
  `δ(Λ) = δ(Λ')^ϖ`, and evaluation `δ(Λ_max) = δ₀` at upper bounds).
-/

set_option autoImplicit false

namespace Catlin.C87

/-- Double-exponential base `ϖ := T^{2n}` (`c87:def:delta-scale`, `β` in `c87:aux:W8-scales`). -/
def deltaExpBase (T n : ℕ) : ℕ :=
  T ^ (2 * n)

/-- Upper-tail count `m(Λ) := #{Λ' ∈ Γ(T) : Λ < Λ'}` (`c87:def:delta-scale`), defined totally for
every `Λ : List ℝ` via `Set.ncard`. -/
noncomputable def deltaRank (n q T : ℕ) (Λ : _root_.List ℝ) : ℕ :=
  {Λ' ∈ GammaT n q T | Λ < Λ'}.ncard

/-- [c87:def:delta-scale] The scale `δ(Λ) := δ₀^{(T^{2n})^{m(Λ)}}` for `Λ ∈ Γ(T)` with base scale
`δ₀` and `m(Λ) = #{Λ' ∈ Γ(T) : Λ < Λ'}` (Catlin 1987, (4.3)–(4.4), p. 157). -/
noncomputable def deltaScale (n q T : ℕ) (δ₀ : ℝ) (Λ : _root_.List ℝ) : ℝ :=
  δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ)

section API

theorem one_le_deltaExpBase {T : ℕ} (hT : 1 ≤ T) (n : ℕ) :
    1 ≤ deltaExpBase T n :=
  Nat.one_le_pow (2 * n) T hT

theorem one_lt_deltaExpBase {T n : ℕ} (hT : 2 ≤ T) (hn : 1 ≤ n) :
    1 < deltaExpBase T n := by
  have h2n : 1 ≤ 2 * n := by omega
  calc 1 < 2 ^ 1 := by decide
    _ ≤ T ^ 1 := Nat.pow_le_pow_left hT 1
    _ ≤ T ^ (2 * n) := Nat.pow_le_pow_right (by omega) h2n

theorem one_le_deltaExpBase_pow {T : ℕ} (hT : 1 ≤ T) (n m : ℕ) :
    1 ≤ deltaExpBase T n ^ m :=
  Nat.one_le_pow m (deltaExpBase T n) (one_le_deltaExpBase hT n)

/-- Bridge from `deltaRank` (`Set.ncard`) to `Finset.card` on `(GammaT_finite n q T).toFinset`,
connecting directly to `Catlin.Cited.finset_card_gt_*`. -/
theorem deltaRank_eq_finset_card (n q T : ℕ) (Λ : _root_.List ℝ) :
    deltaRank n q T Λ = ((GammaT_finite n q T).toFinset.filter (Λ < ·)).card := by
  let S := (GammaT_finite n q T).toFinset
  have heq : {Λ' ∈ GammaT n q T | Λ < Λ'} =
      ((S.filter (Λ < ·) : Finset (_root_.List ℝ)) : Set (_root_.List ℝ)) := by
    ext Λ'
    simp [S]
  rw [deltaRank, heq, Set.ncard_coe_finset]

theorem deltaRank_add_one_le_of_lt {n q T : ℕ} {Λ Λ' : _root_.List ℝ}
    (hΛ' : Λ' ∈ GammaT n q T) (hlt : Λ < Λ') :
    deltaRank n q T Λ' + 1 ≤ deltaRank n q T Λ := by
  rw [deltaRank_eq_finset_card n q T Λ', deltaRank_eq_finset_card n q T Λ]
  have h := Catlin.Cited.finset_card_gt_add_one_le (GammaT_finite n q T).toFinset
    ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hΛ') hlt
  convert h

theorem deltaRank_eq_add_one_of_succ {n q T : ℕ} {Λ Λ' : _root_.List ℝ}
    (hΛ' : Λ' ∈ GammaT n q T) (hlt : Λ < Λ')
    (hsucc : ∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) :
    deltaRank n q T Λ = deltaRank n q T Λ' + 1 := by
  rw [deltaRank_eq_finset_card n q T Λ, deltaRank_eq_finset_card n q T Λ']
  have h := Catlin.Cited.finset_card_gt_eq_add_one_of_succ (GammaT_finite n q T).toFinset
    ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hΛ') hlt
    (fun X hX => hsucc X ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mp hX))
  convert h

theorem deltaRank_eq_zero_of_max {n q T : ℕ} {Λ : _root_.List ℝ}
    (hmax : ∀ X ∈ GammaT n q T, X ≤ Λ) :
    deltaRank n q T Λ = 0 := by
  rw [deltaRank_eq_finset_card n q T Λ]
  have h := Catlin.Cited.finset_card_gt_eq_zero_of_max (m := Λ) (GammaT_finite n q T).toFinset
    (fun X hX => hmax X ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mp hX))
  convert h

@[simp] theorem deltaScale_zero_base {n q T : ℕ} (hT : 1 ≤ T) (Λ : _root_.List ℝ) :
    deltaScale n q T 0 Λ = 0 := by
  have hpos : deltaExpBase T n ^ deltaRank n q T Λ ≠ 0 := by
    have := one_le_deltaExpBase_pow hT n (deltaRank n q T Λ)
    omega
  exact zero_pow hpos

@[simp] theorem deltaScale_one_base (n q T : ℕ) (Λ : _root_.List ℝ) :
    deltaScale n q T 1 Λ = 1 :=
  one_pow _

theorem deltaScale_pos {n q T : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (Λ : _root_.List ℝ) :
    0 < deltaScale n q T δ₀ Λ :=
  pow_pos hδ₀ _

theorem deltaScale_nonneg {n q T : ℕ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (Λ : _root_.List ℝ) :
    0 ≤ deltaScale n q T δ₀ Λ :=
  pow_nonneg hδ₀ _

theorem deltaScale_le_self {n q T : ℕ} (hT : 1 ≤ T) {δ₀ : ℝ}
    (hδ₀_nn : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ 1) (Λ : _root_.List ℝ) :
    deltaScale n q T δ₀ Λ ≤ δ₀ := by
  have hexp : 1 ≤ deltaExpBase T n ^ deltaRank n q T Λ :=
    one_le_deltaExpBase_pow hT n (deltaRank n q T Λ)
  calc deltaScale n q T δ₀ Λ
      = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ) := rfl
    _ ≤ δ₀ ^ 1 := pow_le_pow_of_le_one hδ₀_nn hδ₀_le hexp
    _ = δ₀ := pow_one δ₀

theorem deltaScale_lt_one {n q T : ℕ} (hT : 1 ≤ T) {δ₀ : ℝ}
    (hδ₀_nn : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) (Λ : _root_.List ℝ) :
    deltaScale n q T δ₀ Λ < 1 :=
  lt_of_le_of_lt (deltaScale_le_self hT hδ₀_nn hδ₀_lt.le Λ) hδ₀_lt

theorem deltaScale_of_rank_zero {n q T : ℕ} (δ₀ : ℝ) {Λ : _root_.List ℝ}
    (hrank : deltaRank n q T Λ = 0) :
    deltaScale n q T δ₀ Λ = δ₀ := by
  simp [deltaScale, hrank]

theorem deltaScale_eq_self_of_max {n q T : ℕ} (δ₀ : ℝ) {Λ : _root_.List ℝ}
    (hmax : ∀ X ∈ GammaT n q T, X ≤ Λ) :
    deltaScale n q T δ₀ Λ = δ₀ :=
  deltaScale_of_rank_zero δ₀ (deltaRank_eq_zero_of_max hmax)

theorem deltaScale_mono_base {n q T : ℕ} {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂)
    (Λ : _root_.List ℝ) :
    deltaScale n q T δ₁ Λ ≤ deltaScale n q T δ₂ Λ :=
  pow_le_pow_left₀ h₁ h₁₂ _

/-- Catlin's inequality `δ(Λ) ≤ δ(Λ')^ϖ` when `Λ < Λ'` and `Λ' ∈ Γ(T)`
(`c87:aux:W7a-delta-properties` (2), first inequality). -/
theorem deltaScale_le_pow_of_lt {n q T : ℕ} (hT : 1 ≤ T) {δ₀ : ℝ}
    (hδ₀_nn : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ 1) {Λ Λ' : _root_.List ℝ}
    (hΛ' : Λ' ∈ GammaT n q T) (hlt : Λ < Λ') :
    deltaScale n q T δ₀ Λ ≤ deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
  have hrank : deltaRank n q T Λ' + 1 ≤ deltaRank n q T Λ :=
    deltaRank_add_one_le_of_lt hΛ' hlt
  have hbase : 1 ≤ deltaExpBase T n := one_le_deltaExpBase hT n
  have hexp : deltaExpBase T n ^ (deltaRank n q T Λ' + 1) ≤
      deltaExpBase T n ^ deltaRank n q T Λ :=
    Nat.pow_le_pow_right hbase hrank
  calc deltaScale n q T δ₀ Λ
      = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ) := rfl
    _ ≤ δ₀ ^ (deltaExpBase T n ^ (deltaRank n q T Λ' + 1)) :=
        pow_le_pow_of_le_one hδ₀_nn hδ₀_le hexp
    _ = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ' * deltaExpBase T n) := by
        rw [pow_succ]
    _ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
        rw [pow_mul]; rfl

/-- Strict monotonicity `δ(Λ) < δ(Λ')` when `Λ < Λ'` and `Λ' ∈ Γ(T)` for `2 ≤ T`, `1 ≤ n`,
and `0 < δ₀ < 1` (`c87:aux:W7a-delta-properties` (2), second inequality). -/
theorem deltaScale_lt_of_lt {n q T : ℕ} (hT : 2 ≤ T) (hn : 1 ≤ n) {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Λ Λ' : _root_.List ℝ}
    (hΛ' : Λ' ∈ GammaT n q T) (hlt : Λ < Λ') :
    deltaScale n q T δ₀ Λ < deltaScale n q T δ₀ Λ' := by
  have hle := deltaScale_le_pow_of_lt (by omega) hδ₀_pos.le hδ₀_lt.le hΛ' hlt
  have hd_pos : 0 < deltaScale n q T δ₀ Λ' := deltaScale_pos hδ₀_pos Λ'
  have hd_lt : deltaScale n q T δ₀ Λ' < 1 :=
    deltaScale_lt_one (by omega) hδ₀_pos.le hδ₀_lt Λ'
  have h1lt : 1 < deltaExpBase T n := one_lt_deltaExpBase hT hn
  have hpow_lt : deltaScale n q T δ₀ Λ' ^ deltaExpBase T n < deltaScale n q T δ₀ Λ' :=
    calc deltaScale n q T δ₀ Λ' ^ deltaExpBase T n
        < deltaScale n q T δ₀ Λ' ^ 1 := pow_lt_pow_right_of_lt_one₀ hd_pos hd_lt h1lt
      _ = deltaScale n q T δ₀ Λ' := pow_one _
  exact lt_of_le_of_lt hle hpow_lt

/-- Catlin (4.4): if `Λ' ∈ Γ(T)` is the immediate successor of `Λ`, then
`δ(Λ) = δ(Λ')^ϖ` (`c87:aux:W7a-delta-properties` (3)). -/
theorem deltaScale_eq_pow_of_succ {n q T : ℕ} (δ₀ : ℝ) {Λ Λ' : _root_.List ℝ}
    (hΛ' : Λ' ∈ GammaT n q T) (hlt : Λ < Λ')
    (hsucc : ∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) :
    deltaScale n q T δ₀ Λ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
  rw [deltaScale, deltaRank_eq_add_one_of_succ hΛ' hlt hsucc, pow_succ, pow_mul]
  rfl

end API

end Catlin.C87
