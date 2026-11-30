import Catlin.C87.W7ba.Standing

/-!
# Catlin.C87.W7ba.Def41Reading

W7b reading of Catlin's repaired Definition 4.1 on `P_R = R · 𝔻ⁿ` (`R ∈ [1, 2]`) and constant
packages `K` / `(K_m)_{m ≥ 0}` (Catlin 1987, §§4, 7, blueprint convention
`c87:aux:W7b-def41-reading`, Convention 30.2):

* `SatisfiesSa B`: specialization `(S-a)` (`B.C_x = 1` in clause (x)).
* `ConstPackage`: W7b constant package `(𝔅, C♯, c_Π, c_piv)` with `B.C_x = 1`, `c_Π ∈ (0, 1]`,
  `c_piv > 0`, upward dominance `Dominates`, nondecreasing dominating sequences `IsPackageSeq` /
  `DominatedBySeq`, and lossless conversions `toSeq` and `ofSeq`.
* `def41Reading R S B p v`: primary convention structure `c87:aux:W7b-def41-reading` extending
  `ApproxBoundarySystemOnR R S B p v` with `R ∈ [1, 2]` and `B.C_x = 1`, together with record
  projection `record` (`Π = κ`), restriction to `P_{R'}` and `𝔻ⁿ` (`toApproxBoundarySystem`,
  `toSec5Standing`), `C♯` scale/Jacobian bounds, and `(S-a)` sub-weight origin bound `cl_x_unit`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Specialization `(S-a)` and constant packages (`ConstPackage`, `(K_m)_{m ≥ 0}`) -/

/-- Specialization `(S-a)` of Convention `c87:aux:W7b-def41-reading`: clause (x) has constant
`C_x = 1`. -/
def SatisfiesSa (B : BoundDatum) : Prop :=
  B.C_x = 1

@[simp] theorem satisfiesSa_withCxOne (B : BoundDatum) : SatisfiesSa B.withCxOne := rfl

@[simp] theorem satisfiesSa_constUnit (c : ℝ) (hc : 0 < c) :
    SatisfiesSa (BoundDatum.constUnit c hc) := rfl

/-- A W7b constant package (`c87:aux:W7b-def41-reading`, `c87:aux:W7b-tracked`, `c87:aux:W7b-order`):
a `BoundDatum` `B` satisfying `(S-a)` (`B.C_x = 1`) together with the tracked record lower constant
`c_Π ∈ (0, 1]` and tracked pivot lower constant `c_piv > 0` (`C♯ = B.CSharp = max(C_iii, C_ord)`). -/
structure ConstPackage where
  /-- Underlying Definition 4.1 bound datum `𝔅`. -/
  B : BoundDatum
  /-- Specialization `(S-a)`: `B.C_x = 1`. -/
  hCx : B.C_x = 1
  /-- Tracked record lower-bound constant `c_Π ∈ (0, 1]` (`c87:aux:W7b-tracked` (T1)). -/
  c_Pi : ℝ
  /-- `0 < c_Π`. -/
  c_Pi_pos : 0 < c_Pi
  /-- `c_Π ≤ 1`. -/
  c_Pi_le_one : c_Pi ≤ 1
  /-- Tracked pivot lower-bound constant `c_piv > 0` (`c87:aux:W7b-tracked` (T2)). -/
  c_piv : ℝ
  /-- `0 < c_piv`. -/
  c_piv_pos : 0 < c_piv

/-- A nondecreasing package sequence `K = (K_m)_{m ≥ 0}` with `1 ≤ K_0`
(`c87:aux:W7b-def41-reading`, `c87:aux:W7b-class`). -/
def IsPackageSeq (K : ℕ → ℝ) : Prop :=
  Monotone K ∧ 1 ≤ K 0

namespace ConstPackage

/-- Combined scale constant `C♯ := max(C_iii, C_ord)` (`c87:aux:W7b-def41-reading` (iii)). -/
noncomputable def CSharp (P : ConstPackage) : ℝ :=
  P.B.CSharp

theorem one_le_CSharp (P : ConstPackage) : 1 ≤ P.CSharp :=
  P.B.one_le_CSharp

theorem CSharp_pos (P : ConstPackage) : 0 < P.CSharp :=
  lt_of_lt_of_le zero_lt_one P.one_le_CSharp

theorem C_iii_le_CSharp (P : ConstPackage) : P.B.C_iii ≤ P.CSharp :=
  le_max_left _ _

theorem C_ord_le_CSharp (P : ConstPackage) : P.B.C_ord ≤ P.CSharp :=
  le_max_right _ _

theorem hc_Pi (P : ConstPackage) : P.c_Pi ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨P.c_Pi_pos, P.c_Pi_le_one⟩

/-- Unit constant package with `C_k = c` (`c > 0`) and all other constants equal to `1`. -/
def constUnit (c : ℝ) (hc : 0 < c) : ConstPackage where
  B := BoundDatum.constUnit c hc
  hCx := rfl
  c_Pi := 1
  c_Pi_pos := zero_lt_one
  c_Pi_le_one := le_rfl
  c_piv := 1
  c_piv_pos := zero_lt_one

/-- Upward dominance relation `P₁ ≤ P₂` on constant packages (`c87:aux:W7b-order` Stage 4):
`P₁.B.Dominates P₂.B`, `P₂.c_Pi ≤ P₁.c_Pi`, and `P₂.c_piv ≤ P₁.c_piv` (preserving `C_x = 1` via
`P₂.hCx`). -/
structure Dominates (P₁ P₂ : ConstPackage) : Prop where
  B_dom : P₁.B.Dominates P₂.B
  c_Pi_ge : P₂.c_Pi ≤ P₁.c_Pi
  c_piv_ge : P₂.c_piv ≤ P₁.c_piv

theorem Dominates.refl (P : ConstPackage) : P.Dominates P :=
  ⟨BoundDatum.Dominates.refl P.B, le_rfl, le_rfl⟩

theorem Dominates.trans {P₁ P₂ P₃ : ConstPackage} (h₁₂ : P₁.Dominates P₂)
    (h₂₃ : P₂.Dominates P₃) : P₁.Dominates P₃ :=
  ⟨h₁₂.B_dom.trans h₂₃.B_dom, h₂₃.c_Pi_ge.trans h₁₂.c_Pi_ge, h₂₃.c_piv_ge.trans h₁₂.c_piv_ge⟩

theorem Dominates.CSharp_le {P₁ P₂ : ConstPackage} (h : P₁.Dominates P₂) :
    P₁.CSharp ≤ P₂.CSharp :=
  max_le_max h.B_dom.C_iii_le h.B_dom.C_ord_le

/-- Sequence domination of a constant package `P` by `K = (K_m)_{m ≥ 0}`
(`c87:aux:W7b-def41-reading`): `K` is nondecreasing with `1 ≤ K_0`, `C_m ≤ K_m` for all `m`, all
scalar upper constants lie `≤ K_0`, and `(K_0)⁻¹` lies below all lower constants. -/
structure DominatedBySeq (P : ConstPackage) (K : ℕ → ℝ) : Prop where
  isSeq : IsPackageSeq K
  C_le : ∀ m : ℕ, P.B.C m ≤ K m
  CSharp_le : P.CSharp ≤ K 0
  C_viii_le : P.B.C_viii ≤ K 0
  C_xi_le : P.B.C_xi ≤ K 0
  c_iii_ge : (K 0)⁻¹ ≤ P.B.c_iii
  c_viii_ge : (K 0)⁻¹ ≤ P.B.c_viii
  c_xi_ge : (K 0)⁻¹ ≤ P.B.c_xi
  c_Pi_ge : (K 0)⁻¹ ≤ P.c_Pi
  c_piv_ge : (K 0)⁻¹ ≤ P.c_piv

/-- Base scalar bound aggregating all order-`0` upper constants and reciprocals of lower constants
of `P`. -/
noncomputable def baseBound (P : ConstPackage) : ℝ :=
  max P.CSharp
    (max P.B.C_viii
      (max P.B.C_xi
        (max P.B.c_iii⁻¹
          (max P.B.c_viii⁻¹
            (max P.B.c_xi⁻¹
              (max P.c_Pi⁻¹ P.c_piv⁻¹))))))

theorem one_le_baseBound (P : ConstPackage) : 1 ≤ P.baseBound :=
  P.one_le_CSharp.trans (le_max_left _ _)

/-- Canonical nondecreasing dominating sequence `K = (K_m)_{m ≥ 0}` associated to `P : ConstPackage`
(`c87:aux:W7b-def41-reading`). -/
noncomputable def toSeq (P : ConstPackage) (m : ℕ) : ℝ :=
  max P.baseBound ((Finset.Iic m).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩ P.B.C)

theorem isPackageSeq_toSeq (P : ConstPackage) : IsPackageSeq P.toSeq := by
  refine ⟨fun m₁ m₂ hm => max_le_max le_rfl ?_, P.one_le_baseBound.trans (le_max_left _ _)⟩
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact Finset.le_sup' P.B.C (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans hm))

theorem dominatedBySeq_toSeq (P : ConstPackage) : P.DominatedBySeq P.toSeq := by
  have hb_le : P.baseBound ≤ P.toSeq 0 := le_max_left _ _
  have hK0_pos : 0 < P.toSeq 0 := lt_of_lt_of_le zero_lt_one (P.isPackageSeq_toSeq.2)
  have inv_bound : ∀ {c : ℝ}, 0 < c → c⁻¹ ≤ P.baseBound → (P.toSeq 0)⁻¹ ≤ c := by
    intro c hc hle
    have hinv : (P.toSeq 0)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hc) (hle.trans hb_le)
    simpa using hinv
  refine
    { isSeq := P.isPackageSeq_toSeq
      C_le := fun m =>
        (Finset.le_sup' P.B.C (Finset.mem_Iic.mpr le_rfl)).trans (le_max_right _ _)
      CSharp_le := (le_max_left _ _).trans hb_le
      C_viii_le := ((le_max_left _ _).trans (le_max_right _ _)).trans hb_le
      C_xi_le :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb_le
      c_iii_ge := inv_bound P.B.c_iii_pos
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      c_viii_ge := inv_bound P.B.c_viii_pos
        (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _))
      c_xi_ge := inv_bound P.B.c_xi_pos
        ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
      c_Pi_ge := inv_bound P.c_Pi_pos
        (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      c_piv_ge := inv_bound P.c_piv_pos
        (((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)) }

/-- Canonical `ConstPackage` built from any nondecreasing sequence `K` with `1 ≤ K 0`
(`c87:aux:W7b-def41-reading`, `c87:aux:W7b-order` Stage 4). -/
noncomputable def ofSeq {K : ℕ → ℝ} (hK : IsPackageSeq K) : ConstPackage :=
  have hK0_pos : 0 < K 0 := lt_of_lt_of_le zero_lt_one hK.2
  have hinv_pos : 0 < (K 0)⁻¹ := inv_pos.mpr hK0_pos
  have hinv_le : (K 0)⁻¹ ≤ 1 := (inv_anti₀ zero_lt_one hK.2).trans_eq inv_one
  { B :=
      { C := K
        C_pos := fun m => lt_of_lt_of_le hK0_pos (hK.1 (Nat.zero_le m))
        C_iii := K 0
        c_iii := (K 0)⁻¹
        C_ord := K 0
        C_x := 1
        c_viii := (K 0)⁻¹
        C_viii := K 0
        c_xi := (K 0)⁻¹
        C_xi := K 0
        one_le_C_iii := hK.2
        c_iii_pos := hinv_pos
        c_iii_le_one := hinv_le
        one_le_C_ord := hK.2
        one_le_C_x := le_rfl
        c_viii_pos := hinv_pos
        c_viii_le_one := hinv_le
        one_le_C_viii := hK.2
        c_xi_pos := hinv_pos
        c_xi_le_one := hinv_le
        one_le_C_xi := hK.2 }
    hCx := rfl
    c_Pi := (K 0)⁻¹
    c_Pi_pos := hinv_pos
    c_Pi_le_one := hinv_le
    c_piv := (K 0)⁻¹
    c_piv_pos := hinv_pos }

/-- If `P` is dominated by a sequence `K`, then `P` is dominated as a `ConstPackage` by
`ConstPackage.ofSeq hK`. -/
theorem dominates_ofSeq_of_dominatedBySeq {P : ConstPackage} {K : ℕ → ℝ}
    (hdom : P.DominatedBySeq K) :
    P.Dominates (ofSeq hdom.isSeq) :=
  { B_dom :=
      { C_le := hdom.C_le
        C_iii_le := P.C_iii_le_CSharp.trans hdom.CSharp_le
        c_iii_ge := hdom.c_iii_ge
        C_ord_le := P.C_ord_le_CSharp.trans hdom.CSharp_le
        C_x_le := by simp [ofSeq, P.hCx]
        c_viii_ge := hdom.c_viii_ge
        C_viii_le := hdom.C_viii_le
        c_xi_ge := hdom.c_xi_ge
        C_xi_le := hdom.C_xi_le }
    c_Pi_ge := hdom.c_Pi_ge
    c_piv_ge := hdom.c_piv_ge }

end ConstPackage

/-! ### 2. Primary convention node `Catlin.C87.W7b.def41Reading` (`c87:aux:W7b-def41-reading`) -/

/-- [c87:aux:W7b-def41-reading] Approximate boundary system on `P_R = R · 𝔻ⁿ` (`R ∈ [1, 2]`) with
W7b specializations `(S-a)` (`C_x = 1` in clause (x)) and `(S-b)` (`Π = κ` in clause (ii))
(Catlin 1987, §§4, 7, Convention 30.2). -/
structure def41Reading {n : ℕ} (R : ℝ) (S : StandingData n) (B : BoundDatum) (p v : ℕ)
    extends ApproxBoundarySystemOnR R S B p v where
  /-- Radius condition `R ∈ [1, 2]`. -/
  hR : R ∈ Set.Icc (1 : ℝ) 2
  /-- Specialization `(S-a)`: clause (x) constant equals `1`. -/
  hCx : B.C_x = 1

namespace def41Reading

variable {n : ℕ} {R : ℝ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

theorem one_le_R (sys : def41Reading R S B p v) : 1 ≤ R := sys.hR.1

theorem R_le_two (sys : def41Reading R S B p v) : R ≤ 2 := sys.hR.2

theorem R_pos (sys : def41Reading R S B p v) : 0 < R :=
  lt_of_lt_of_le zero_lt_one sys.one_le_R

/-- Specialization `(S-b)`: the record `Π := κ > 0` of clause (ii)
(`c87:aux:W7b-def41-reading`, `c87:aux:W7b-tracked`). -/
def record (sys : def41Reading R S B p v) : ℝ :=
  sys.κ

theorem record_pos (sys : def41Reading R S B p v) : 0 < sys.record :=
  sys.cl_ii_κ_pos

/-- Primary defining function `r_1 = sys.rSys ⟨0, S.n_pos⟩`. -/
def r1 (sys : def41Reading R S B p v) : Cn n → ℝ :=
  sys.rSys ⟨0, S.n_pos⟩

/-- Clause (ii) with `(S-b)`: `r_1(z) = Π⁻¹ * r(ψ(z))` on `P_R`. -/
theorem r1_eq_record_inv (sys : def41Reading R S B p v) {z : Cn n} (hz : z ∈ polydiscR n R) :
    sys.r1 z = sys.record⁻¹ * S.r (sys.ψ z) :=
  sys.cl_ii_r1 z hz

/-- Restrict a `def41Reading` system on `P_R` to `ApproxBoundarySystem` on `𝔻ⁿ` (`P_1 ⊆ P_R`),
making every result of `W7a` directly applicable with the same bound datum `B`
(`c87:aux:W7b-def41-reading`). -/
def toApproxBoundarySystem (sys : def41Reading R S B p v) :
    ApproxBoundarySystem S B p v :=
  sys.toApproxBoundarySystemOnR.toApproxBoundarySystem sys.one_le_R

@[simp] theorem r1_zero_eq_zero (sys : def41Reading R S B p v) : sys.r1 0 = 0 :=
  sys.toApproxBoundarySystem.r1_zero_eq_zero

/-- Package a non-terminal `def41Reading` system (`v ≤ n - q`) as `Sec5Standing S B p v` for direct
use in `c87:lem:5.1`, `c87:prop:5.3`, and `c87:prop:6.5`. -/
def toSec5Standing (sys : def41Reading R S B p v) (hv : v ≤ n - S.q) :
    Sec5Standing S B p v :=
  Sec5Standing.ofSystem sys.toApproxBoundarySystem hv

/-- Restrict a `def41Reading` system from `P_R` to `P_{R'}` for `1 ≤ R' ≤ R`. -/
def restrict (sys : def41Reading R S B p v) {R' : ℝ} (hR'1 : 1 ≤ R') (hR'R : R' ≤ R) :
    def41Reading R' S B p v where
  toApproxBoundarySystemOnR := sys.toApproxBoundarySystemOnR.restrict hR'R
  hR := ⟨hR'1, hR'R.trans sys.R_le_two⟩
  hCx := sys.hCx

/-- Construct a `def41Reading` on `P_1 = 𝔻ⁿ` from an `ApproxBoundarySystem` with `B.C_x = 1`. -/
def ofApproxBoundarySystem (sys : ApproxBoundarySystem S B p v) (hCx : B.C_x = 1) :
    def41Reading 1 S B p v where
  toApproxBoundarySystemOnR := sys.toOnROne
  hR := ⟨le_rfl, by norm_num⟩
  hCx := hCx

/-- Upward closure in the bound datum `B` preserving `(S-a)` (`B'.C_x = 1`). -/
def mono_boundDatum (sys : def41Reading R S B p v) {B' : BoundDatum}
    (hdom : B.Dominates B') (hCx' : B'.C_x = 1) :
    def41Reading R S B' p v :=
  have hM_pos : ∀ j : Fin n, 0 < sys.M j := sys.toApproxBoundarySystem.M_pos
  have hprod_pos : 0 < ∏ j : Fin n, sys.M j := sys.toApproxBoundarySystem.prod_M_pos
  { toApproxSystemData := sys.toApproxSystemData
    hpv := sys.hpv
    hvn := sys.hvn
    smooth_r1 := sys.smooth_r1
    smooth_rk := sys.smooth_rk
    smooth_Lk := sys.smooth_Lk
    Λ := sys.Λ
    cl_i_len := sys.cl_i_len
    cl_i_mem := sys.cl_i_mem
    cl_i_two := sys.cl_i_two
    ψ := sys.ψ
    ψInv := sys.ψInv
    κ := sys.κ
    cl_ii_hol_ψ := sys.cl_ii_hol_ψ
    cl_ii_hol_ψInv := sys.cl_ii_hol_ψInv
    cl_ii_leftInv := sys.cl_ii_leftInv
    cl_ii_rightInv := sys.cl_ii_rightInv
    cl_ii_origin := sys.cl_ii_origin
    cl_ii_mapsTo := sys.cl_ii_mapsTo
    cl_ii_κ_pos := sys.cl_ii_κ_pos
    cl_ii_r1 := sys.cl_ii_r1
    M := sys.M
    cl_iii_a := sys.cl_iii_a
    cl_iii_b := sys.cl_iii_b
    cl_iii_c := fun i j hij =>
      (sys.cl_iii_c i j hij).trans (mul_le_mul_of_nonneg_right hdom.C_ord_le (hM_pos j).le)
    cl_iii_d := fun i j z hz =>
      (sys.cl_iii_d i j z hz).trans (mul_le_mul_of_nonneg_right hdom.C_iii_le (hM_pos j).le)
    cl_iii_e := fun z hz =>
      ⟨(mul_le_mul_of_nonneg_right hdom.c_iii_ge hprod_pos.le).trans (sys.cl_iii_e z hz).1,
       (sys.cl_iii_e z hz).2.trans (mul_le_mul_of_nonneg_right hdom.C_iii_le hprod_pos.le)⟩
    cl_iv := sys.cl_iv
    R₁ := sys.R₁
    cl_v_smooth := sys.cl_v_smooth
    cl_v_zero := sys.cl_v_zero
    cl_v_dzero := sys.cl_v_dzero
    cl_v_eq := sys.cl_v_eq
    cl_v_a := sys.cl_v_a
    cl_v_b := sys.cl_v_b
    cl_v_c := sys.cl_v_c
    cl_v_d := fun α β z hz => (sys.cl_v_d α β z hz).trans (hdom.C_le _)
    Rk := sys.Rk
    cl_vi_smooth := sys.cl_vi_smooth
    cl_vi_eq := sys.cl_vi_eq
    cl_vi_a := sys.cl_vi_a
    cl_vi_b := sys.cl_vi_b
    cl_vi_c := fun k hk1 hkv α β z hz => (sys.cl_vi_c k hk1 hkv α β z hz).trans (hdom.C_le _)
    cl_vii := fun k i hk1 hkv α β z hz => (sys.cl_vii k i hk1 hkv α β z hz).trans (hdom.C_le _)
    cl_viii_levi := fun k hk1 hkp z hz =>
      ⟨hdom.c_viii_ge.trans (sys.cl_viii_levi k hk1 hkp z hz).1,
       (sys.cl_viii_levi k hk1 hkp z hz).2.trans hdom.C_viii_le⟩
    cl_viii_det := fun z hz =>
      ⟨hdom.c_viii_ge.trans (sys.cl_viii_det z hz).1,
       (sys.cl_viii_det z hz).2.trans hdom.C_viii_le⟩
    cl_ix_tang := sys.cl_ix_tang
    cl_ix_orth := sys.cl_ix_orth
    cl_x := fun α β hw =>
      (sys.cl_x α β hw).trans
        (mul_le_mul_of_nonneg_right hdom.C_x_le (Real.rpow_nonneg (S.delta_pos _).le _))
    w := sys.w
    useIm := sys.useIm
    cl_xi_len := sys.cl_xi_len
    cl_xi_alpha := sys.cl_xi_alpha
    cl_xi_beta := sys.cl_xi_beta
    cl_xi_gamma := sys.cl_xi_gamma
    cl_xi_delta := fun k hk1 hkv =>
      ⟨hdom.c_xi_ge.trans (sys.cl_xi_delta k hk1 hkv).1,
       (sys.cl_xi_delta k hk1 hkv).2.trans hdom.C_xi_le⟩
    cl_xii := sys.cl_xii
    hR := sys.hR
    hCx := hCx' }

/-- Clause (iii) consequence with `C♯ = max(C_iii, C_ord)`: `M_i ≤ C♯ M_j` for `i ≤ j`. -/
theorem M_le_CSharp_mul (sys : def41Reading R S B p v) {i j : Fin n} (hij : i ≤ j) :
    sys.M i ≤ B.CSharp * sys.M j :=
  (sys.cl_iii_c i j hij).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sys.toApproxBoundarySystem.M_pos j).le)

/-- Clause (iii) consequence with `C♯`: `‖∂ψ_i / ∂z_j(z)‖ ≤ C♯ M_j` on `P_R`. -/
theorem dz_ψ_le_CSharp (sys : def41Reading R S B p v) (i j : Fin n) {z : Cn n}
    (hz : z ∈ polydiscR n R) :
    ‖dz j (fun w => sys.ψ w i) z‖ ≤ B.CSharp * sys.M j :=
  (sys.cl_iii_d i j z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sys.toApproxBoundarySystem.M_pos j).le)

/-- Clause (iii) consequence with `C♯`:
`c_iii ∏_j M_j ≤ ‖det dψ(z)‖ ≤ C♯ ∏_j M_j` on `P_R`. -/
theorem det_holJac_bounds_CSharp (sys : def41Reading R S B p v) {z : Cn n}
    (hz : z ∈ polydiscR n R) :
    B.c_iii * (∏ j : Fin n, sys.M j) ≤ ‖(Catlin.holJacMatrix sys.ψ z).det‖ ∧
    ‖(Catlin.holJacMatrix sys.ψ z).det‖ ≤ B.CSharp * (∏ j : Fin n, sys.M j) :=
  ⟨(sys.cl_iii_e z hz).1,
   (sys.cl_iii_e z hz).2.trans
     (mul_le_mul_of_nonneg_right (le_max_left _ _) sys.toApproxBoundarySystem.prod_M_pos.le)⟩

/-- Clause (x) specialized with `(S-a)` (`C_x = 1`):
`‖D^α D̄^β r_1(0)‖ ≤ δ(Λ_v)^{(1 - w_{Λ_v}(α + β)) / 2}` whenever `w_{Λ_v}(α + β) < 1`. -/
theorem cl_x_unit (sys : def41Reading R S B p v) (α β : Fin n → ℕ)
    (hw : listWt sys.Λ (α + β) < 1) :
    ‖wirt α β (cplx sys.r1) 0‖ ≤
      Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2) := by
  have hx := sys.cl_x α β hw
  rw [sys.hCx, one_mul] at hx
  exact hx

end def41Reading

end Catlin.C87.W7b
