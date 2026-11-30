import Mathlib
import Catlin.C84.W4a.LevelPredicate

set_option autoImplicit false

/-!
# Catlin.C84.W4a.LevelInterfaces

Interface requirements `(I-6.2)` on W3 and `(I-6.4)` on W2 (`Catlin.C84.W4.levelInterfaces`,
blueprint node `c84:aux:W4-interface-23`, Convention 10.15, Catlin 1984 §§6, 7, 9), together with:
* equivalence between W3's `(T1)`–`(T6)` formulation of Theorem 6.2 (`B.c` admissibility and
  `tailProj` vanishing) and `Level62 p η` (`Λ.toRealTuple` admissibility and `tailSubspace`
  vanishing, `c84:aux:W4-61-implies-T`);
* base-case `η = p + 1` specializations (discharging the vacuous `P_p(p)` hypothesis);
* abstract non-circularity verification (`inductiveStep_of_components` in Catlin's `S1`–`S6` order
  and `masterInduction_of_step` by induction on `η - p`, both proved with `0 sorry`).
-/

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. The level implications `(I-6.2)` and `(I-6.4)` (`c84:aux:W4-interface-23`) -/

/-- Level implication `(I-6.2)` at rank `p` and level `η` (Convention 10.15 (1)):
for `η ≥ p + 1`, `P_p(η - 1) ⇒ (6.2)_η` (vacuous hypothesis `P_p(p)` when `η = p + 1`;
provided by W3's `c84:aux:W3-main` and `c84:aux:W4-61-implies-T`). -/
def InterfaceI62At (p η : ℕ) : Prop :=
  p + 1 ≤ η → levelPredicate p (η - 1) → Level62 p η

/-- Universal W3 level interface `(I-6.2)`: `P_p(η - 1) ⇒ (6.2)_η` for all `p ≥ 0` and
`η ≥ p + 1`. -/
def InterfaceI62 : Prop :=
  ∀ p η : ℕ, InterfaceI62At p η

/-- Level implication `(I-6.4)` at rank `p` and level `η` (Convention 10.15 (2)):
for `η ≥ p + 1`, `P_p(η - 1) ∧ (6.1)_η ⇒ (6.4)_η` (provided by W2's `c84:aux:W2-I64`). -/
def InterfaceI64At (p η : ℕ) : Prop :=
  p + 1 ≤ η → levelPredicate p (η - 1) → Level61 p η → Level64 p η

/-- Universal W2 level interface `(I-6.4)`: `P_p(η - 1) ∧ (6.1)_η ⇒ (6.4)_η` for all `p ≥ 0` and
`η ≥ p + 1`. -/
def InterfaceI64 : Prop :=
  ∀ p η : ℕ, InterfaceI64At p η

/-- [c84:aux:W4-interface-23] Bundled interface requirements `(I-6.2)` on W3 and `(I-6.4)` on W2
(Convention 10.15) through which the master simultaneous induction (`c84:thm:induction`,
`c84:aux:W4-step`) uses Theorems 6.2 and 6.4 at each level `η ≥ p + 1`. -/
structure levelInterfaces : Prop where
  /-- `(I-6.2)`: for every `p` and `η ≥ p + 1`, `P_p(η - 1) ⇒ (6.2)_η`. -/
  i62 : InterfaceI62
  /-- `(I-6.4)`: for every `p` and `η ≥ p + 1`, `P_p(η - 1) ∧ (6.1)_η ⇒ (6.4)_η`. -/
  i64 : InterfaceI64

/-! ## 2. Junk-level (`η ≤ p`) and base-case (`η = p + 1`) API -/

theorem interfaceI62At_of_le_p {p η : ℕ} (hη : η ≤ p) : InterfaceI62At p η :=
  fun hge _ => absurd hge (by omega)

theorem interfaceI64At_of_le_p {p η : ℕ} (hη : η ≤ p) : InterfaceI64At p η :=
  fun hge _ _ => absurd hge (by omega)

/-- At the base level `η = p + 1`, `(I-6.2)` requires no lower-level assumption (`P_p(p)` holds
automatically). -/
theorem InterfaceI62At.base {p : ℕ} (h : InterfaceI62At p (p + 1)) : Level62 p (p + 1) :=
  h le_rfl (by simp)

/-- At the base level `η = p + 1`, `(I-6.4)` derives `(6.4)_{p+1}` from `(6.1)_{p+1}` alone. -/
theorem InterfaceI64At.base {p : ℕ} (h : InterfaceI64At p (p + 1))
    (h61 : Level61 p (p + 1)) : Level64 p (p + 1) :=
  h le_rfl (by simp) h61

theorem levelInterfaces.apply_i62 (h : levelInterfaces) {p η : ℕ} (hη : p + 1 ≤ η)
    (hPrev : levelPredicate p (η - 1)) : Level62 p η :=
  h.i62 p η hη hPrev

theorem levelInterfaces.apply_i64 (h : levelInterfaces) {p η : ℕ} (hη : p + 1 ≤ η)
    (hPrev : levelPredicate p (η - 1)) (h61 : Level61 p η) : Level64 p η :=
  h.i64 p η hη hPrev h61

/-! ## 3. Bridge between W3's `(T1)`–`(T6)` form of Theorem 6.2 and `(6.2)_v` -/

/-- W3's hypotheses `(T1)`–`(T6)` of Theorem 6.2 (`c84:thm:6.2`, where `(T5)` states admissibility
with respect to `B.c`). -/
structure Thm62W3Hyp {n : ℕ} (p v : ℕ) (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) : Prop where
  hv : v < n
  inGammaNV : Λ.InGammaNV (v + 1)
  isStandard : IsStandardWeight p Λ
  isHomog : B ∈ HomogeneousSystem p v Λ
  isNormalized : Normalized p v B.toBoundaryData
  commutator_eq : commutatorMultitypeV B = Λ.prefixTuple v
  lists_vanish_c : ∀ (w : Word n) (X : VField n),
    w.IsOrdered →
    w.IsAdmissible p ⟨v, hv⟩ B.c →
    X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
    B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
    evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0
  isPsh : IsPshOn Set.univ B.r1

/-- Equivalence between `Thm61Hyp` and W3's `Thm62W3Hyp` (`c84:aux:W4-61-implies-T`). -/
theorem thm61Hyp_iff_thm62W3Hyp {n p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n Set.univ 0 p v} :
    Thm61Hyp p v Λ B ↔ Thm62W3Hyp p v Λ B := by
  constructor
  · intro h
    refine ⟨h.hv, h.inGammaNV, h.isStandard, h.isHomog, h.isNormalized, h.commutator_eq,
      fun w X hord hadm hX hT => ?_, h.isPsh⟩
    have hadm' :=
      (isAdmissible_c_iff_toRealTuple h.hv h.isStandard.isFinite h.commutator_eq w).mp hadm
    exact h.lists_vanish h.hv w X hord hadm' hX hT
  · intro h
    refine ⟨h.hv, h.inGammaNV, h.isStandard, h.isHomog, h.isNormalized, h.isPsh,
      h.commutator_eq, fun hv' w X hord hadm hX hT => ?_⟩
    have hadm' :=
      (isAdmissible_c_iff_toRealTuple hv' h.isStandard.isFinite h.commutator_eq w).mpr hadm
    exact h.lists_vanish_c w X hord hadm' hX hT

/-- `Level62 p v` is equivalent to W3's `(T1)`–`(T6) ⇒ r_k(0, …, 0, z'') = 0` formulation. -/
theorem level62_iff_w3 {p v : ℕ} :
    Level62 p v ↔
      ∀ ⦃n : ℕ⦄ (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p v),
        Thm62W3Hyp p v Λ B →
        ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n, B.r k (tailProj v z) = 0 := by
  unfold Level62
  constructor
  · intro h n Λ B hW3
    exact thm62Concl_iff_tailProj.mp (h Λ B (thm61Hyp_iff_thm62W3Hyp.mpr hW3))
  · intro h n Λ B h61
    exact thm62Concl_iff_tailProj.mpr (h Λ B (thm61Hyp_iff_thm62W3Hyp.mp h61))

/-! ## 4. Non-circularity assembly of `c84:aux:W4-step` (`S1`–`S6`) and `c84:thm:induction` -/

/-- Exact `S1`–`S6` assembly of Proposition 10.17 (`c84:aux:W4-step`): given `levelInterfaces`
(`(I-6.2)` and `(I-6.4)`) and the four W4 level implications at level `η ≥ p + 1`, `P_p(η - 1)`
implies `P_p(η)`. -/
theorem inductiveStep_of_components {p η : ℕ} (hη : p + 1 ≤ η)
    (hInt : levelInterfaces)
    (hS1 : (∀ μ : ℕ, p + 1 ≤ μ → μ ≤ η - 1 → Level22b p μ) → Level22a p η)
    (hS3 : Level62 p η → (p + 2 ≤ η → Level63 p (η - 1)) →
      (∀ κ : ℕ, p + 1 ≤ κ → κ ≤ η - 1 → Level64 p κ) → Level61 p η)
    (hS5 : (p + 2 ≤ η → Level63 p (η - 1)) →
      Level22a p η → Level61 p η → Level64 p η → Level63 p η)
    (hS6 : Level61 p η → Level22a p η → Level22b p η)
    (hPrev : levelPredicate p (η - 1)) :
    levelPredicate p η := by
  -- S1: (2.2a)_η from (2.2b)_μ for p + 1 ≤ μ ≤ η - 1
  have s1_22a : Level22a p η :=
    hS1 (fun μ hμ1 hμ2 => hPrev.thm22b hμ1 hμ2)
  -- S2: (6.2)_η from P_p(η - 1) via (I-6.2)
  have s2_62 : Level62 p η :=
    hInt.apply_i62 hη hPrev
  -- S3: (6.1)_η from (6.2)_η, (6.3)_{η-1}, and (6.4)_κ (κ ≤ η - 1)
  have s3_61 : Level61 p η :=
    hS3 s2_62
      (fun hge => hPrev.thm63 (by omega) le_rfl)
      (fun κ hκ1 hκ2 => hPrev.thm64 hκ1 hκ2)
  -- S4: (6.4)_η from P_p(η - 1) and (6.1)_η via (I-6.4)
  have s4_64 : Level64 p η :=
    hInt.apply_i64 hη hPrev s3_61
  -- S5: (6.3)_η from (6.3)_{η-1}, (2.2a)_η, (6.1)_η, and (6.4)_η
  have s5_63 : Level63 p η :=
    hS5 (fun hge => hPrev.thm63 (by omega) le_rfl) s1_22a s3_61 s4_64
  -- S6: (2.2b)_η from (6.1)_η and (2.2a)_η
  have s6_22b : Level22b p η :=
    hS6 s3_61 s1_22a
  exact (levelPredicate_succ_iff hη).mpr
    ⟨hPrev, ⟨s3_61, s2_62, s5_63, s4_64, s1_22a, s6_22b⟩⟩

/-- Abstract master induction (`c84:thm:induction`): if `P_p(η - 1) ⇒ P_p(η)` holds for every
`η ≥ p + 1`, then `P_p(η)` holds for every `η : ℕ` (by induction on `η - p`). -/
theorem masterInduction_of_step {p : ℕ}
    (hStep : ∀ η : ℕ, p + 1 ≤ η → levelPredicate p (η - 1) → levelPredicate p η) :
    ∀ η : ℕ, levelPredicate p η := by
  have hShift : ∀ k : ℕ, levelPredicate p (p + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hge : p + 1 ≤ p + (k + 1) := by omega
      have hsub : p + (k + 1) - 1 = p + k := by omega
      exact hStep (p + (k + 1)) hge (hsub ▸ ih)
  intro η
  by_cases hle : η ≤ p
  · exact levelPredicate_of_le hle
  · have heq : p + (η - p) = η := by omega
    exact heq ▸ hShift (η - p)

end Catlin.C84.W4
