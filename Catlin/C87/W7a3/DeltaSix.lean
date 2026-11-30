import Catlin.C87.W7a2.DeltaFiveOne
import Catlin.C87.W7a3.EpsSixTwo

/-!
# Catlin.C87.W7a3.DeltaSix

The combined §5–§6 smallness threshold `δ_6(n, q, T, 𝔅)` (blueprint definition `c87:def:delta6`,
Catlin 1987, §6, Prop. 6.4):

* `deltaSix n q T B`: minimum of `B.deltaFiveOne n q T`,
  `epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0) (B.derivBoundMax n 2) ^ 2`,
  and `epsSixTwo n T (B.mScale n T) B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0) (B.derivBoundMax n 2)`.
* Positivity `0 < deltaSix n q T B` (`1 ≤ n, 1 ≤ q, 1 ≤ T`), upper bound `≤ 1 / 2 < 1` (`1 ≤ T`),
  threshold consequences for `Lem51`/`Prop53`, `Prop63` (`δ₀^{1/2} ≤ ε_{6.2}(…, 1, …)`), and
  `Prop64` (`δ₀ ≤ ε_{6.2}(…, m_T, …)`), finite-order jet congruence `deltaSix_congr`
  (`c87:aux:W7a-dag`), and `BoundDatum.Dominates` antimonotonicity.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:def:delta6] The combined §5–§6 smallness threshold `δ_6(n, q, T, 𝔅) > 0`, defined as
`min(δ_{5.1}, ε_{6.2}(n, T, 1, c_viii, max(C_x, B^*_2), C_0, B^*_2)²,
ε_{6.2}(n, T, m_T, c_viii, max(C_x, B^*_2), C_0, B^*_2))` (Catlin 1987, §6, Prop. 6.4). -/
noncomputable def deltaSix (n q T : ℕ) (B : BoundDatum) : ℝ :=
  min (B.deltaFiveOne n q T)
    (min (epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2) ^ 2)
         (epsSixTwo n T (B.mScale n T) B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2)))

section DeltaSixAPI

theorem deltaSix_le_deltaFiveOne (n q T : ℕ) (B : BoundDatum) :
    deltaSix n q T B ≤ B.deltaFiveOne n q T :=
  min_le_left _ _

theorem deltaSix_le_epsSixTwo_one_sq (n q T : ℕ) (B : BoundDatum) :
    deltaSix n q T B ≤
      epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
        (B.derivBoundMax n 2) ^ 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem deltaSix_le_epsSixTwo_mScale (n q T : ℕ) (B : BoundDatum) :
    deltaSix n q T B ≤
      epsSixTwo n T (B.mScale n T) B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
        (B.derivBoundMax n 2) :=
  (min_le_right _ _).trans (min_le_right _ _)

@[simp] theorem deltaSix_zero_n {q T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T) (B : BoundDatum) :
    deltaSix 0 q T B = 0 := by
  have hpos51 : 0 < B.deltaFiveOne 0 q T := B.deltaFiveOne_pos 0 hq hT
  unfold deltaSix
  simp only [epsSixTwo_zero_n, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, min_self]
  exact min_eq_right hpos51.le

/-- Strict positivity `0 < δ_6(n, q, T, 𝔅)` whenever `1 ≤ n`, `1 ≤ q`, and `1 ≤ T`
(`c87:def:delta6`, `c87:aux:W7a-dag` Step 1). -/
theorem deltaSix_pos {n q T : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hT : 1 ≤ T) (B : BoundDatum) :
    0 < deltaSix n q T B := by
  have hKr_pos : 0 < max B.C_x (B.derivBoundMax n 2) :=
    lt_of_lt_of_le B.C_x_pos (le_max_left _ _)
  have he1_pos :
      0 < epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2) :=
    epsSixTwo_pos hn T _ zero_lt_one B.c_viii_pos hKr_pos (B.C_pos 0)
  have hem_pos :
      0 < epsSixTwo n T (B.mScale n T) B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2) :=
    epsSixTwo_pos hn T _ (B.mScale_pos n T) B.c_viii_pos hKr_pos (B.C_pos 0)
  exact lt_min (B.deltaFiveOne_pos n hq hT) (lt_min (sq_pos_of_pos he1_pos) hem_pos)

/-- Upper bound `δ_6(n, q, T, 𝔅) ≤ 1 / 2` whenever `1 ≤ T`. -/
theorem deltaSix_le_half (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) (B : BoundDatum) :
    deltaSix n q T B ≤ 1 / 2 :=
  (deltaSix_le_deltaFiveOne n q T B).trans
    (deltaFiveOne_le_half n q hT (B.derivBoundMax n T) B.C_x)

theorem deltaSix_lt_one (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) (B : BoundDatum) :
    deltaSix n q T B < 1 :=
  lt_of_le_of_lt (deltaSix_le_half n q hT B) (by norm_num)

/-- Square-root consequence for `c87:prop:6.3`: if `δ₀ ≤ δ_6(n, q, T, 𝔅)`, then
`√δ₀ ≤ ε_{6.2}(n, T, 1, c_viii, max(C_x, B^*_2), C_0, B^*_2)`. -/
theorem deltaSix_sqrt_le_epsSixTwo_one (n q T : ℕ) (B : BoundDatum) {δ₀ : ℝ}
    (hδ₀ : δ₀ ≤ deltaSix n q T B) :
    Real.sqrt δ₀ ≤
      epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
        (B.derivBoundMax n 2) := by
  have hKr_nn : 0 ≤ max B.C_x (B.derivBoundMax n 2) :=
    B.C_x_pos.le.trans (le_max_left _ _)
  have he_nn :
      0 ≤ epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2) :=
    epsSixTwo_nonneg n T 1 _ B.c_viii_pos.le hKr_nn (B.C_pos 0).le
  exact Real.sqrt_le_iff.mpr ⟨he_nn, hδ₀.trans (deltaSix_le_epsSixTwo_one_sq n q T B)⟩

/-- Half-power consequence for `c87:prop:6.3` and `c87:aux:W7a-dag` Step 2: if
`0 ≤ δ₀ ≤ δ_6(n, q, T, 𝔅)`, then
`δ₀^{1/2} ≤ ε_{6.2}(n, T, 1, c_viii, max(C_x, B^*_2), C_0, B^*_2)`. -/
theorem deltaSix_rpow_half_le_epsSixTwo_one (n q T : ℕ) (B : BoundDatum) {δ₀ : ℝ}
    (_hδ₀_nn : 0 ≤ δ₀) (hδ₀ : δ₀ ≤ deltaSix n q T B) :
    Real.rpow δ₀ (1 / 2) ≤
      epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
        (B.derivBoundMax n 2) := by
  change δ₀ ^ ((1 : ℝ) / 2) ≤ _
  rw [← Real.sqrt_eq_rpow]
  exact deltaSix_sqrt_le_epsSixTwo_one n q T B hδ₀

/-- Finite-order jet independence of `deltaSix`: `δ_6(n, q, T, 𝔅)` depends on `(C_k)` only for
`k ≤ max T 2` (`k ≤ T` when `2 ≤ T`), together with `c_viii` and `C_x` (`c87:aux:W7a-dag`). -/
theorem deltaSix_congr (n q T : ℕ) {B₁ B₂ : BoundDatum}
    (hcv : B₁.c_viii = B₂.c_viii) (hCx : B₁.C_x = B₂.C_x)
    (hC : ∀ k : ℕ, k ≤ max T 2 → B₁.C k = B₂.C k) :
    deltaSix n q T B₁ = deltaSix n q T B₂ := by
  have hBmax_eq : ∀ N : ℕ, N ≤ max T 2 → B₁.derivBoundMax n N = B₂.derivBoundMax n N := by
    intro N hN
    apply le_antisymm
    · rw [BoundDatum.derivBoundMax_le_iff]
      intro k hk
      have hck : B₁.C k = B₂.C k := hC k (hk.trans hN)
      have hdb : B₁.derivBound n k = B₂.derivBound n k := by
        simp [BoundDatum.derivBound, hck]
      rw [hdb]
      exact B₂.le_derivBoundMax n hk
    · rw [BoundDatum.derivBoundMax_le_iff]
      intro k hk
      have hck : B₁.C k = B₂.C k := hC k (hk.trans hN)
      have hdb : B₂.derivBound n k = B₁.derivBound n k := by
        simp [BoundDatum.derivBound, hck]
      rw [hdb]
      exact B₁.le_derivBoundMax n hk
  have hBT : B₁.derivBoundMax n T = B₂.derivBoundMax n T := hBmax_eq T (le_max_left T 2)
  have hB2 : B₁.derivBoundMax n 2 = B₂.derivBoundMax n 2 := hBmax_eq 2 (le_max_right T 2)
  have hC0 : B₁.C 0 = B₂.C 0 := hC 0 (Nat.zero_le _)
  have hm : B₁.mScale n T = B₂.mScale n T := by
    simp [BoundDatum.mScale, hBT]
  have hd51 : B₁.deltaFiveOne n q T = B₂.deltaFiveOne n q T := by
    simp [BoundDatum.deltaFiveOne, hBT, hCx]
  simp only [deltaSix, hd51, hcv, hCx, hB2, hC0, hm]

end DeltaSixAPI

namespace BoundDatum

/-- Method projection `B.deltaSix n q T = Catlin.C87.deltaSix n q T B`. -/
noncomputable def deltaSix (B : BoundDatum) (n q T : ℕ) : ℝ :=
  Catlin.C87.deltaSix n q T B

theorem deltaSix_pos (B : BoundDatum) {n q T : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hT : 1 ≤ T) :
    0 < B.deltaSix n q T :=
  Catlin.C87.deltaSix_pos hn hq hT B

theorem deltaSix_lt_one (B : BoundDatum) (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    B.deltaSix n q T < 1 :=
  Catlin.C87.deltaSix_lt_one n q hT B

/-- Upward antimonotonicity of `deltaSix` under `BoundDatum.Dominates`
(`c87:aux:W7b-order` Stage 4 & Stage 7). -/
theorem Dominates.deltaSix_ge {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n q T : ℕ) :
    Catlin.C87.deltaSix n q T B₂ ≤ Catlin.C87.deltaSix n q T B₁ := by
  have hKr₁_pos : 0 < max B₁.C_x (B₁.derivBoundMax n 2) :=
    lt_of_lt_of_le B₁.C_x_pos (le_max_left _ _)
  have hKr_le : max B₁.C_x (B₁.derivBoundMax n 2) ≤ max B₂.C_x (B₂.derivBoundMax n 2) :=
    max_le_max hdom.C_x_le (hdom.derivBoundMax_le n 2)
  have he1_le :
      Catlin.C87.epsSixTwo n T 1 B₂.c_viii (max B₂.C_x (B₂.derivBoundMax n 2)) (B₂.C 0)
          (B₂.derivBoundMax n 2) ≤
        Catlin.C87.epsSixTwo n T 1 B₁.c_viii (max B₁.C_x (B₁.derivBoundMax n 2)) (B₁.C 0)
          (B₁.derivBoundMax n 2) :=
    hdom.epsSixTwo_ge n T zero_le_one hKr₁_pos le_rfl hKr_le
  have he1_nn :
      0 ≤ Catlin.C87.epsSixTwo n T 1 B₂.c_viii (max B₂.C_x (B₂.derivBoundMax n 2)) (B₂.C 0)
            (B₂.derivBoundMax n 2) :=
    epsSixTwo_nonneg n T 1 _ B₂.c_viii_pos.le
      (B₂.C_x_pos.le.trans (le_max_left _ _)) (B₂.C_pos 0).le
  have hem_le :
      Catlin.C87.epsSixTwo n T (B₂.mScale n T) B₂.c_viii (max B₂.C_x (B₂.derivBoundMax n 2))
          (B₂.C 0) (B₂.derivBoundMax n 2) ≤
        Catlin.C87.epsSixTwo n T (B₁.mScale n T) B₁.c_viii (max B₁.C_x (B₁.derivBoundMax n 2))
          (B₁.C 0) (B₁.derivBoundMax n 2) :=
    hdom.epsSixTwo_ge n T (B₂.mScale_pos n T).le hKr₁_pos (hdom.mScale_ge n T) hKr_le
  unfold Catlin.C87.deltaSix
  exact min_le_min (hdom.deltaFiveOne_ge n q T)
    (min_le_min (pow_le_pow_left₀ he1_nn he1_le 2) hem_le)

end BoundDatum

namespace StandingData

variable {n : ℕ}

/-- Standing-data projection `S.deltaSix B = deltaSix n S.q S.T B`. -/
noncomputable def deltaSix (S : StandingData n) (B : BoundDatum) : ℝ :=
  Catlin.C87.deltaSix n S.q S.T B

theorem deltaSix_pos (S : StandingData n) (B : BoundDatum) : 0 < S.deltaSix B :=
  Catlin.C87.deltaSix_pos S.one_le_n S.one_le_q S.one_le_T B

theorem deltaSix_lt_one (S : StandingData n) (B : BoundDatum) : S.deltaSix B < 1 :=
  Catlin.C87.deltaSix_lt_one n S.q S.one_le_T B

end StandingData

namespace Sec5Standing

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- §5 standing-data projection `H.deltaSix = deltaSix n S.q S.T B`. -/
noncomputable def deltaSix (_ : Sec5Standing S B p v) : ℝ :=
  Catlin.C87.deltaSix n S.q S.T B

theorem deltaSix_pos (H : Sec5Standing S B p v) : 0 < H.deltaSix :=
  S.deltaSix_pos B

theorem deltaSix_lt_one (H : Sec5Standing S B p v) : H.deltaSix < 1 :=
  S.deltaSix_lt_one B

end Sec5Standing

end Catlin.C87
