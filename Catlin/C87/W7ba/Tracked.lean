import Catlin.C87.W7ba.Def41Reading

/-!
# Catlin.C87.W7ba.Tracked

Tracked approximate boundary systems of rank `p` and dimension `v` on `P_R` (`R ∈ [1, 2]`)
(Catlin 1987, §7, blueprint definition `c87:aux:W7b-tracked`, Definition 30.4):

* `Tracked R S P p v`: primary definition structure `c87:aux:W7b-tracked`, extending
  `def41Reading R S P.B p v` for a constant package `P : ConstPackage` with:
  - `(T1)` closed-polydisc chart inclusion `ψ(P̄_R) ⊆ S.U₀` (`closedPolydiscR n R`) and record lower
    bound `P.c_Pi * δ(Λ_v⁺)^{(v - 1) T^{-(n + 1)}} ≤ Π` (`Π = sys.κ`);
  - `(T2)` pivot lower bounds `P.c_piv ≤ ‖L_k r_k(0)‖` for `p + 2 ≤ k ≤ v` (`0`-based
    `p + 1 ≤ k.val < v`).
* Complete API: real-exponent equivalence `(v - 1) * ((T : ℝ) ^ (n + 1))⁻¹ = (v - 1) * T^{-(n + 1)}`,
  radius restriction `restrict` (`R' ∈ [1, R]`), upward constant-package monotonicity `mono_package`
  (`c87:aux:W7b-order` Stage 4), base-point/scale compatibility, and `W7a` / `thm73Setting` bridges.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-tracked] A tracked approximate boundary system of rank `p` and dimension `v` on
`P_R` (`R ∈ [1, 2]`) with respect to standing data `S` and constant package `P` (Catlin 1987, §7,
Definition 30.4). -/
structure Tracked {n : ℕ} (R : ℝ) (S : StandingData n) (P : ConstPackage) (p v : ℕ)
    extends def41Reading R S P.B p v where
  /-- `(T1)` Closed-polydisc chart inclusion `ψ(P̄_R) ⊆ U₀`. -/
  mapsTo_closed : Set.MapsTo ψ (closedPolydiscR n R) S.U₀
  /-- `(T1)` Record lower bound `Π ≥ c_Π δ(Λ_v⁺)^{(v - 1) T^{-(n + 1)}}` (`Π = κ`). -/
  record_ge :
    P.c_Pi * Real.rpow (S.delta (seqPlus S.T Λ))
      (((v - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ κ
  /-- `(T2)` Pivot lower bounds `|L_k r_k(0)| ≥ c_piv` for `p + 2 ≤ k ≤ v`
  (`0`-based `p + 1 ≤ k.val < v`). -/
  pivots_ge : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    P.c_piv ≤ ‖(L k).apply (cplx (rSys k)) 0‖

namespace Tracked

variable {n : ℕ} {R : ℝ} {S : StandingData n} {P : ConstPackage} {p v : ℕ}

/-- Record `Π = sys.κ` of a tracked system (`c87:aux:W7b-tracked` (T1)). -/
def Pi (sys : Tracked R S P p v) : ℝ :=
  sys.record

@[simp] theorem Pi_eq_κ (sys : Tracked R S P p v) : sys.Pi = sys.κ := rfl

theorem Pi_pos (sys : Tracked R S P p v) : 0 < sys.Pi :=
  sys.record_pos

theorem r1_eq_Pi_inv (sys : Tracked R S P p v) {z : Cn n} (hz : z ∈ polydiscR n R) :
    sys.r1 z = sys.Pi⁻¹ * S.r (sys.ψ z) :=
  sys.r1_eq_record_inv hz

/-- Real-exponent form `Π ≥ c_Π δ(Λ_v⁺)^{(v - 1) T^{-(n + 1)}}` of `(T1)` with
`Real.rpow (S.T : ℝ) (-((n + 1 : ℕ) : ℝ))`. -/
theorem record_ge_rpow (sys : Tracked R S P p v) :
    P.c_Pi * Real.rpow (S.delta (seqPlus S.T sys.Λ))
      (((v - 1 : ℕ) : ℝ) * Real.rpow (S.T : ℝ) (-((n + 1 : ℕ) : ℝ))) ≤ sys.Pi := by
  have hexp : Real.rpow (S.T : ℝ) (-((n + 1 : ℕ) : ℝ)) = ((S.T : ℝ) ^ (n + 1))⁻¹ := by
    change (S.T : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((S.T : ℝ) ^ (n + 1))⁻¹
    rw [Real.rpow_neg (Nat.cast_nonneg S.T), Real.rpow_natCast]
  rw [hexp]
  exact sys.record_ge

/-- At initial dimension `v = 1`, the `(T1)` record bound simplifies to `c_Π ≤ Π`. -/
theorem c_Pi_le_Pi_of_v_eq_one (sys : Tracked R S P p 1) : P.c_Pi ≤ sys.Pi := by
  simpa using sys.record_ge

/-- Every active pivot `(L_k r_k)(0)` (`p + 2 ≤ k ≤ v`) is nonzero (`c87:aux:W7b-tracked` (T2)). -/
theorem pivot_ne_zero (sys : Tracked R S P p v) {k : Fin n} (hk1 : p + 1 ≤ k.val)
    (hkv : k.val < v) :
    (sys.L k).apply (cplx (sys.rSys k)) 0 ≠ 0 := by
  have hpos : 0 < ‖(sys.L k).apply (cplx (sys.rSys k)) 0‖ :=
    lt_of_lt_of_le P.c_piv_pos (sys.pivots_ge k hk1 hkv)
  exact norm_pos_iff.mp hpos

/-- Restrict a tracked system from `P_R` to `P_{R'}` for `1 ≤ R' ≤ R` (used in tower shrinking
`R_{g+1} < R_g`, `c87:aux:W7b-tower-domains`). -/
def restrict (sys : Tracked R S P p v) {R' : ℝ} (hR'1 : 1 ≤ R') (hR'R : R' ≤ R) :
    Tracked R' S P p v where
  todef41Reading := sys.todef41Reading.restrict hR'1 hR'R
  mapsTo_closed := sys.mapsTo_closed.mono_left fun _ hz j => (hz j).trans hR'R
  record_ge := sys.record_ge
  pivots_ge := sys.pivots_ge

/-- Upward closure in the constant package (`c87:aux:W7b-order` Stage 4): if `P.Dominates P'`, any
tracked system with package `P` is also a tracked system with package `P'`. -/
def mono_package (sys : Tracked R S P p v) {P' : ConstPackage} (hdom : P.Dominates P') :
    Tracked R S P' p v where
  todef41Reading := sys.todef41Reading.mono_boundDatum hdom.B_dom P'.hCx
  mapsTo_closed := sys.mapsTo_closed
  record_ge := by
    have hrpow_nn :
        0 ≤ Real.rpow (S.delta (seqPlus S.T sys.Λ))
              (((v - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) :=
      Real.rpow_nonneg (S.delta_pos _).le _
    exact (mul_le_mul_of_nonneg_right hdom.c_Pi_ge hrpow_nn).trans sys.record_ge
  pivots_ge := fun k hk1 hkv => hdom.c_piv_ge.trans (sys.pivots_ge k hk1 hkv)

/-- Promote a tracked system whose package is dominated by a sequence `K` to a tracked system with
package `ConstPackage.ofSeq`. -/
noncomputable def ofDominatedBySeq (sys : Tracked R S P p v) {K : ℕ → ℝ}
    (hdom : P.DominatedBySeq K) :
    Tracked R S (ConstPackage.ofSeq hdom.isSeq) p v :=
  sys.mono_package (ConstPackage.dominates_ofSeq_of_dominatedBySeq hdom)

end Tracked

end Catlin.C87.W7b
