import Catlin.C87.W7a2.Sec5Standing
import Catlin.C87.W7a3.ScaledJet

/-!
# Catlin.C87.W7a3.ScaleData

Scale data `(ℬ_v, ε, τ, c_τ)`, the anisotropic coordinate scale vector `d = (d_1, …, d_n)`, and
running derivative-bound maxima `C^*_N` (blueprint convention `c87:conv:W7a-scale-data`,
Catlin 1987, §6, pp. 164–167):

* `BoundDatum.Cstar B N = max_{0 ≤ k ≤ N} C_k` (`C^*_N`), with
  `B.derivBoundMax n N = B.Cstar N + n + 2`.
* `scaleVec n Λ ε τ`: coordinate scale vector `d_j = ε^{1/λ_j}` for `j < Λ.length` (`1 ≤ j ≤ v`)
  and `d_j = τ` for `j ≥ Λ.length` (`v < j ≤ n`), usable both standalone (e.g. `Prop64`, `Prop65`)
  and through `ScaleData.d`.
* `ApproxBoundarySystem.lamV`: last multitype entry `λ_v = Λ.getLast _`, with `1 ≤ λ_v ≤ T` and
  `λ_v ≤ tildeLam Λ`.
* `ScaleData S B p v`: extends `ApproxBoundarySystem S B p v` by scales `ε ∈ (0, 1)`, `τ ∈ (0, 1]`,
  and `c_tau ∈ (0, 1]` satisfying `c_tau * ε^{1/λ_v} ≤ τ` when `v < n` (vacuous when `v = n`).
* Conventions proved as lemmas: `IsScaleVec D.d`, `D.d_zero` (`d_1 = ε`), `D.d_levi`
  (`d_j = ε^{1/2}` for `2 ≤ j ≤ p + 1`), `D.scaleInvProd_d_eq_rpow`
  (`d^{-ν} = ε^{-a(ν)} τ^{-b(ν)}`), `ScaleData.ofEqualTail` (`Prop63` seed `τ = ε^{1/λ_v}`,
  `c_tau = 1` with `d^{-ν} = ε^{-w_{Λ_v}(ν)}`), and `D.coeff_mem_ScaledJet`
  (`a^k_i ∈ 𝓙^N_d(1; C^*_N)`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### 1. Running derivative-bound maximum `C^*_N := max_{k ≤ N} C_k` -/

namespace BoundDatum

/-- Running maximum `C^*_N := max_{0 ≤ k ≤ N} C_k` of the derivative-bound sequence `(C_k)` of `B`
(`c87:conv:W7a-scale-data`). -/
noncomputable def Cstar (B : BoundDatum) (N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ B.C

theorem le_Cstar (B : BoundDatum) {k N : ℕ} (hk : k ≤ N) :
    B.C k ≤ B.Cstar N :=
  Finset.le_sup' B.C (Finset.mem_Iic.mpr hk)

theorem Cstar_le_iff (B : BoundDatum) (N : ℕ) {M : ℝ} :
    B.Cstar N ≤ M ↔ ∀ k : ℕ, k ≤ N → B.C k ≤ M := by
  constructor
  · intro h k hk
    exact (B.le_Cstar hk).trans h
  · intro h
    exact Finset.sup'_le _ _ fun k hk => h k (Finset.mem_Iic.mp hk)

@[simp] theorem Cstar_zero (B : BoundDatum) : B.Cstar 0 = B.C 0 := by
  apply le_antisymm
  · rw [Cstar_le_iff]
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact le_rfl
  · exact B.le_Cstar le_rfl

theorem Cstar_pos (B : BoundDatum) (N : ℕ) : 0 < B.Cstar N :=
  lt_of_lt_of_le (B.C_pos 0) (B.le_Cstar (Nat.zero_le N))

theorem Cstar_nonneg (B : BoundDatum) (N : ℕ) : 0 ≤ B.Cstar N :=
  (B.Cstar_pos N).le

theorem Cstar_mono (B : BoundDatum) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    B.Cstar N₁ ≤ B.Cstar N₂ := by
  rw [Cstar_le_iff]
  intro k hk
  exact B.le_Cstar (hk.trans hN)

/-- Exact relation `B^*_N = C^*_N + n + 2` between `derivBoundMax` and `Cstar`. -/
theorem derivBoundMax_eq_Cstar_add (B : BoundDatum) (n N : ℕ) :
    B.derivBoundMax n N = B.Cstar N + (n : ℝ) + 2 := by
  apply le_antisymm
  · rw [derivBoundMax_le_iff]
    intro k hk
    have hck : B.C k ≤ B.Cstar N := B.le_Cstar hk
    unfold derivBound
    linarith
  · have hsub : B.Cstar N ≤ B.derivBoundMax n N - (n : ℝ) - 2 := by
      rw [Cstar_le_iff]
      intro k hk
      have hbk : B.derivBound n k ≤ B.derivBoundMax n N := B.le_derivBoundMax n hk
      unfold derivBound at hbk
      linarith
    linarith

theorem Cstar_lt_derivBoundMax (B : BoundDatum) (n N : ℕ) :
    B.Cstar N < B.derivBoundMax n N := by
  rw [B.derivBoundMax_eq_Cstar_add n N]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem C_zero_lt_derivBoundMax (B : BoundDatum) (n N : ℕ) :
    B.C 0 < B.derivBoundMax n N :=
  lt_of_le_of_lt (B.le_Cstar (Nat.zero_le N)) (B.Cstar_lt_derivBoundMax n N)

theorem Dominates.Cstar_le {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (N : ℕ) :
    B₁.Cstar N ≤ B₂.Cstar N := by
  rw [Cstar_le_iff]
  intro k hk
  exact (hdom.C_le k).trans (B₂.le_Cstar hk)

end BoundDatum

/-! ### 2. Standalone anisotropic coordinate scale vector `scaleVec` -/

/-- Anisotropic coordinate scale vector `d = (d_1, …, d_n)` associated to a weight list
`Λ = (λ_1, …, λ_v)` and scales `(ε, τ)`: `d_j = ε^{1/λ_j}` for `0`-based `j < Λ.length`
(`1 ≤ j ≤ v`) and `d_j = τ` for `j ≥ Λ.length` (`v < j ≤ n`) (`c87:conv:W7a-scale-data`). -/
noncomputable def scaleVec (n : ℕ) (Λ : _root_.List ℝ) (ε τ : ℝ) : Fin n → ℝ :=
  fun j => if hj : j.val < Λ.length then Real.rpow ε (1 / (Λ[j.val]'hj)) else τ

section ScaleVecAPI

variable {n : ℕ}

theorem scaleVec_of_lt (Λ : _root_.List ℝ) (ε τ : ℝ) {j : Fin n} (hj : j.val < Λ.length) :
    scaleVec n Λ ε τ j = Real.rpow ε (1 / (Λ[j.val]'hj)) := by
  simp [scaleVec, hj]

theorem scaleVec_of_ge (Λ : _root_.List ℝ) (ε τ : ℝ) {j : Fin n} (hj : Λ.length ≤ j.val) :
    scaleVec n Λ ε τ j = τ := by
  have hnot : ¬ j.val < Λ.length := Nat.not_lt.mpr hj
  simp [scaleVec, hnot]

@[simp] theorem scaleVec_nil (ε τ : ℝ) :
    scaleVec n [] ε τ = fun _ => τ := by
  funext j
  simp [scaleVec]

theorem scaleVec_pos {Λ : _root_.List ℝ} (_hΛ : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (j : Fin n) :
    0 < scaleVec n Λ ε τ j := by
  by_cases hj : j.val < Λ.length
  · rw [scaleVec_of_lt Λ ε τ hj]
    exact Real.rpow_pos_of_pos hε _
  · rw [scaleVec_of_ge Λ ε τ (Nat.le_of_not_lt hj)]
    exact hτ

theorem isScaleVec_scaleVec {Λ : _root_.List ℝ}
    (hΛ : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi)
    {ε τ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) :
    IsScaleVec (scaleVec n Λ ε τ) := by
  intro j
  by_cases hj : j.val < Λ.length
  · rw [scaleVec_of_lt Λ ε τ hj]
    have hlam : 0 < Λ[j.val]'hj := hΛ j.val hj
    exact ⟨Real.rpow_pos_of_pos hε_pos _,
      Real.rpow_le_one hε_pos.le hε_le (one_div_nonneg.mpr hlam.le)⟩
  · rw [scaleVec_of_ge Λ ε τ (Nat.le_of_not_lt hj)]
    exact ⟨hτ_pos, hτ_le⟩

private theorem finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 < ε)
    (g : ι → ℝ) :
    (∏ i ∈ s, Real.rpow ε (g i)) = Real.rpow ε (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (1 : ℝ) = ε ^ (0 : ℝ)
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    exact (Real.rpow_add hε (g a) (∑ i ∈ s, g i)).symm

/-- Decomposition `d^ν = ε^{a(ν)} τ^{b(ν)}` (with `ℕ`-power on `τ`) for `0 < ε`
(`c87:conv:W7a-scale-data`, `c87:prop:6.5` Step 2). -/
theorem scaleProd_scaleVec_eq_pow (Λ : _root_.List ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ)
    (ν : Fin n → ℕ) :
    scaleProd (scaleVec n Λ ε τ) ν =
      Real.rpow ε (headWt Λ ν) * τ ^ tailAbs Λ.length ν := by
  have hfactor : ∀ j : Fin n,
      (scaleVec n Λ ε τ j) ^ (ν j) =
        Real.rpow ε (if hj : j.val < Λ.length then (ν j : ℝ) / (Λ[j.val]'hj) else 0) *
          τ ^ (if Λ.length ≤ j.val then ν j else 0) := by
    intro j
    by_cases hj : j.val < Λ.length
    · have hnot : ¬ Λ.length ≤ j.val := Nat.not_le_of_lt hj
      rw [scaleVec_of_lt Λ ε τ hj]
      simp only [hj, hnot, ↓reduceDIte, ↓reduceIte, pow_zero, mul_one]
      change (ε ^ (1 / (Λ[j.val]'hj))) ^ (ν j) = ε ^ ((ν j : ℝ) / (Λ[j.val]'hj))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_eq_div]
    · have hge : Λ.length ≤ j.val := Nat.le_of_not_lt hj
      rw [scaleVec_of_ge Λ ε τ hge]
      simp [hj, hge]
  unfold scaleProd headWt tailAbs
  calc (∏ j : Fin n, (scaleVec n Λ ε τ j) ^ (ν j))
      = ∏ j : Fin n,
          (Real.rpow ε (if hj : j.val < Λ.length then (ν j : ℝ) / (Λ[j.val]'hj) else 0) *
            τ ^ (if Λ.length ≤ j.val then ν j else 0)) :=
        Finset.prod_congr rfl fun j _ => hfactor j
    _ = (∏ j : Fin n, Real.rpow ε (if hj : j.val < Λ.length then (ν j : ℝ) / (Λ[j.val]'hj) else 0)) *
          (∏ j : Fin n, τ ^ (if Λ.length ≤ j.val then ν j else 0)) :=
        Finset.prod_mul_distrib
    _ = Real.rpow ε (∑ j : Fin n, if hj : j.val < Λ.length then (ν j : ℝ) / (Λ[j.val]'hj) else 0) *
          τ ^ (∑ j : Fin n, if Λ.length ≤ j.val then ν j else 0) := by
        rw [finset_prod_rpow_of_pos Finset.univ hε, Finset.prod_pow_eq_pow_sum]

/-- Real-power form `d^ν = ε^{a(ν)} τ^{b(ν)}` for `0 < ε` and `0 ≤ τ`. -/
theorem scaleProd_scaleVec_eq_rpow (Λ : _root_.List ℝ) {ε τ : ℝ} (hε : 0 < ε) (_hτ : 0 ≤ τ)
    (ν : Fin n → ℕ) :
    scaleProd (scaleVec n Λ ε τ) ν =
      Real.rpow ε (headWt Λ ν) * Real.rpow τ (tailAbs Λ.length ν : ℝ) := by
  rw [scaleProd_scaleVec_eq_pow Λ hε τ ν]
  change Real.rpow ε (headWt Λ ν) * τ ^ tailAbs Λ.length ν =
    Real.rpow ε (headWt Λ ν) * τ ^ (tailAbs Λ.length ν : ℝ)
  rw [Real.rpow_natCast]

/-- Inverse scale product identity `d^{-ν} = ε^{-a(ν)} (τ^{b(ν)})⁻¹` for `0 < ε`
(`c87:conv:W7a-scale-data`). -/
theorem scaleInvProd_scaleVec_eq_inv_pow (Λ : _root_.List ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ)
    (ν : Fin n → ℕ) :
    scaleInvProd (scaleVec n Λ ε τ) ν =
      Real.rpow ε (-headWt Λ ν) * (τ ^ tailAbs Λ.length ν)⁻¹ := by
  rw [scaleInvProd_eq_inv_scaleProd, scaleProd_scaleVec_eq_pow Λ hε τ ν, mul_inv]
  change (ε ^ headWt Λ ν)⁻¹ * (τ ^ tailAbs Λ.length ν)⁻¹ =
    ε ^ (-headWt Λ ν) * (τ ^ tailAbs Λ.length ν)⁻¹
  rw [← Real.rpow_neg hε.le]

/-- Real-power identity `d^{-ν} = ε^{-a(ν)} τ^{-b(ν)}` for `0 < ε` and `0 ≤ τ`
(`c87:conv:W7a-scale-data`). -/
theorem scaleInvProd_scaleVec_eq_rpow (Λ : _root_.List ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ)
    (ν : Fin n → ℕ) :
    scaleInvProd (scaleVec n Λ ε τ) ν =
      Real.rpow ε (-headWt Λ ν) * Real.rpow τ (-(tailAbs Λ.length ν : ℝ)) := by
  rw [scaleInvProd_scaleVec_eq_inv_pow Λ hε τ ν]
  change Real.rpow ε (-headWt Λ ν) * (τ ^ tailAbs Λ.length ν)⁻¹ =
    Real.rpow ε (-headWt Λ ν) * τ ^ (-(tailAbs Λ.length ν : ℝ))
  rw [Real.rpow_neg hτ, Real.rpow_natCast]

end ScaleVecAPI

/-! ### 3. Last multitype weight `λ_v` of an `ApproxBoundarySystem` -/

namespace ApproxBoundarySystem

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Last multitype weight `λ_v := Λ.getLast _` of `sys : ApproxBoundarySystem S B p v`. -/
def lamV (sys : ApproxBoundarySystem S B p v) : ℝ :=
  sys.Λ.getLast sys.Λ_ne_nil

theorem lamV_eq_getElem (sys : ApproxBoundarySystem S B p v) :
    sys.lamV = sys.Λ[v - 1]'(by rw [sys.cl_i_len]; exact Nat.sub_lt sys.one_le_v Nat.zero_lt_one) := by
  unfold lamV
  rw [_root_.List.getLast_eq_getElem]
  congr 1
  rw [sys.cl_i_len]

theorem lamV_eq_getLastD (sys : ApproxBoundarySystem S B p v) (d : ℝ) :
    sys.lamV = sys.Λ.getLastD d := by
  unfold lamV
  have h : ∀ (l : _root_.List ℝ) (hl : l ≠ []), l.getLast hl = l.getLastD d := by
    intro l hl
    induction l with
    | nil => exact False.elim (hl rfl)
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b u => exact ih (_root_.List.cons_ne_nil b u)
  exact h sys.Λ sys.Λ_ne_nil

theorem one_le_lamV (sys : ApproxBoundarySystem S B p v) : 1 ≤ sys.lamV := by
  rw [sys.lamV_eq_getElem]
  exact one_le_entry_of_mem_GammaPrime sys.cl_i_mem (v - 1) _

theorem lamV_pos (sys : ApproxBoundarySystem S B p v) : 0 < sys.lamV :=
  lt_of_lt_of_le zero_lt_one sys.one_le_lamV

theorem lamV_le_T (sys : ApproxBoundarySystem S B p v) : sys.lamV ≤ (S.T : ℝ) := by
  rw [sys.lamV_eq_getElem]
  rcases Nat.eq_zero_or_pos (v - 1) with h0 | hpos
  · have hlen0 : 0 < sys.Λ.length := by rw [sys.cl_i_len]; exact sys.one_le_v
    have heq1 : sys.Λ[v - 1]'(by rw [sys.cl_i_len]; exact Nat.sub_lt sys.one_le_v Nat.zero_lt_one) = 1 := by
      have : sys.Λ[0]'hlen0 = 1 := sys.lam_first_eq_one
      simpa [h0] using this
    rw [heq1]
    exact_mod_cast S.one_le_T
  · exact (sys.cl_i_mem.2.2.2.1 (v - 1) _ hpos).2

theorem lamV_le_tildeLam (sys : ApproxBoundarySystem S B p v) :
    sys.lamV ≤ tildeLam sys.Λ := by
  unfold tildeLam
  rw [← sys.lamV_eq_getLastD 1]
  exact le_max_right 2 sys.lamV

theorem lamV_eq_tildeLam_of_two_le (sys : ApproxBoundarySystem S B p v) (hv : 2 ≤ v) :
    sys.lamV = tildeLam sys.Λ := by
  unfold tildeLam
  rw [← sys.lamV_eq_getLastD 1]
  have hge2 : 2 ≤ sys.lamV := by
    rw [sys.lamV_eq_getElem]
    exact (sys.cl_i_mem.2.2.2.1 (v - 1) _ (by omega)).1
  exact (max_eq_right hge2).symm

end ApproxBoundarySystem

/-! ### 4. Scale data convention `ScaleData` (`c87:conv:W7a-scale-data`) -/

/-- [c87:conv:W7a-scale-data] Scale data `(ℬ_v, ε, τ, c_τ)` for an approximate boundary system
`ℬ_v` of rank `p` and dimension `v ≤ n` with bound datum `B`: scales `ε ∈ (0, 1)`, `τ ∈ (0, 1]`,
and `c_τ ∈ (0, 1]` satisfying `c_τ ε^{1/λ_v} ≤ τ` when `v < n` (vacuous if `v = n`,
Catlin 1987, §6). -/
structure ScaleData {n : ℕ} (S : StandingData n) (B : BoundDatum) (p v : ℕ)
    extends ApproxBoundarySystem S B p v where
  /-- Normal scale `ε ∈ (0, 1)`. -/
  ε : ℝ
  /-- Tail coordinate scale `τ ∈ (0, 1]` for indices `j > v`. -/
  τ : ℝ
  /-- Lower comparison constant `c_τ ∈ (0, 1]` in `c_τ ε^{1/λ_v} ≤ τ`. -/
  c_tau : ℝ
  /-- `0 < ε`. -/
  ε_pos : 0 < ε
  /-- `ε < 1`. -/
  ε_lt_one : ε < 1
  /-- `0 < τ`. -/
  τ_pos : 0 < τ
  /-- `τ ≤ 1`. -/
  τ_le_one : τ ≤ 1
  /-- `0 < c_τ`. -/
  c_tau_pos : 0 < c_tau
  /-- `c_τ ≤ 1`. -/
  c_tau_le_one : c_tau ≤ 1
  /-- Tail scale lower bound `c_τ ε^{1/λ_v} ≤ τ` (vacuous when `v = n`). -/
  tau_ge : v < n →
    c_tau * Real.rpow ε (1 / Λ.getLast (ne_nil_of_mem_GammaPrime cl_i_mem)) ≤ τ

namespace ScaleData

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Package an `ApproxBoundarySystem S B p v` together with `(ε, τ, c_tau)` as `ScaleData`. -/
def ofSystem (sys : ApproxBoundarySystem S B p v) (ε τ c_tau : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hc_pos : 0 < c_tau) (hc_le : c_tau ≤ 1)
    (htau_ge : v < n → c_tau * Real.rpow ε (1 / sys.lamV) ≤ τ) :
    ScaleData S B p v where
  toApproxBoundarySystem := sys
  ε := ε
  τ := τ
  c_tau := c_tau
  ε_pos := hε_pos
  ε_lt_one := hε_lt
  τ_pos := hτ_pos
  τ_le_one := hτ_le
  c_tau_pos := hc_pos
  c_tau_le_one := hc_le
  tau_ge := htau_ge

@[simp] theorem ofSystem_toApproxBoundarySystem (sys : ApproxBoundarySystem S B p v)
    (ε τ c_tau : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hc_pos : 0 < c_tau) (hc_le : c_tau ≤ 1)
    (htau_ge : v < n → c_tau * Real.rpow ε (1 / sys.lamV) ≤ τ) :
    (ofSystem sys ε τ c_tau hε_pos hε_lt hτ_pos hτ_le hc_pos hc_le htau_ge).toApproxBoundarySystem =
      sys := rfl

@[simp] theorem ofSystem_ε (sys : ApproxBoundarySystem S B p v)
    (ε τ c_tau : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hc_pos : 0 < c_tau) (hc_le : c_tau ≤ 1)
    (htau_ge : v < n → c_tau * Real.rpow ε (1 / sys.lamV) ≤ τ) :
    (ofSystem sys ε τ c_tau hε_pos hε_lt hτ_pos hτ_le hc_pos hc_le htau_ge).ε = ε := rfl

@[simp] theorem ofSystem_τ (sys : ApproxBoundarySystem S B p v)
    (ε τ c_tau : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hc_pos : 0 < c_tau) (hc_le : c_tau ≤ 1)
    (htau_ge : v < n → c_tau * Real.rpow ε (1 / sys.lamV) ≤ τ) :
    (ofSystem sys ε τ c_tau hε_pos hε_lt hτ_pos hτ_le hc_pos hc_le htau_ge).τ = τ := rfl

@[simp] theorem ofSystem_c_tau (sys : ApproxBoundarySystem S B p v)
    (ε τ c_tau : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hc_pos : 0 < c_tau) (hc_le : c_tau ≤ 1)
    (htau_ge : v < n → c_tau * Real.rpow ε (1 / sys.lamV) ≤ τ) :
    (ofSystem sys ε τ c_tau hε_pos hε_lt hτ_pos hτ_le hc_pos hc_le htau_ge).c_tau = c_tau := rfl

/-- Last multitype entry `λ_v` of `D : ScaleData S B p v`. -/
def lamV (D : ScaleData S B p v) : ℝ :=
  D.toApproxBoundarySystem.lamV

/-- Coordinate scale vector `d_j := ε^{1/λ_j}` (`1 ≤ j ≤ v`), `d_j := τ` (`v < j ≤ n`)
(`c87:conv:W7a-scale-data`). -/
noncomputable def d (D : ScaleData S B p v) : Fin n → ℝ :=
  scaleVec n D.Λ D.ε D.τ

/-- Running maximum `C^*_N := max_{k ≤ N} C_k` projected from `B` (`c87:conv:W7a-scale-data`). -/
noncomputable def Cstar (_ : ScaleData S B p v) (N : ℕ) : ℝ :=
  B.Cstar N

/-- Primary defining function `r_1 = D.rSys ⟨0, S.n_pos⟩`. -/
def r1 (D : ScaleData S B p v) : Cn n → ℝ :=
  D.toApproxBoundarySystem.r1

theorem tau_ge_lamV (D : ScaleData S B p v) (hv : v < n) :
    D.c_tau * Real.rpow D.ε (1 / D.lamV) ≤ D.τ :=
  D.tau_ge hv

/-- `D.d` is a valid scale vector (`0 < d_j ≤ 1` for all `j : Fin n`,
`c87:aux:W7a-scale-facts` (1)). -/
theorem isScaleVec_d (D : ScaleData S B p v) : IsScaleVec D.d :=
  isScaleVec_scaleVec (fun i hi => entry_pos_of_mem_GammaPrime D.cl_i_mem i hi)
    D.ε_pos D.ε_lt_one.le D.τ_pos D.τ_le_one

theorem d_pos (D : ScaleData S B p v) (j : Fin n) : 0 < D.d j :=
  D.isScaleVec_d.pos j

theorem d_nonneg (D : ScaleData S B p v) (j : Fin n) : 0 ≤ D.d j :=
  D.isScaleVec_d.nonneg j

theorem d_le_one (D : ScaleData S B p v) (j : Fin n) : D.d j ≤ 1 :=
  D.isScaleVec_d.le_one j

theorem d_of_lt (D : ScaleData S B p v) {j : Fin n} (hj : j.val < v) :
    D.d j = Real.rpow D.ε (1 / (D.Λ[j.val]'(by rw [D.cl_i_len]; exact hj))) :=
  scaleVec_of_lt D.Λ D.ε D.τ (by rw [D.cl_i_len]; exact hj)

theorem d_of_ge (D : ScaleData S B p v) {j : Fin n} (hj : v ≤ j.val) :
    D.d j = D.τ :=
  scaleVec_of_ge D.Λ D.ε D.τ (by rw [D.cl_i_len]; exact hj)

/-- `d_1 = ε` (`0`-based `D.d ⟨0, S.n_pos⟩ = D.ε`, `c87:conv:W7a-scale-data`). -/
@[simp] theorem d_zero (D : ScaleData S B p v) :
    D.d ⟨0, S.n_pos⟩ = D.ε := by
  have h0v : 0 < v := D.toApproxBoundarySystem.one_le_v
  rw [D.d_of_lt h0v, D.toApproxBoundarySystem.lam_first_eq_one]
  change D.ε ^ ((1 : ℝ) / 1) = D.ε
  simp

/-- `d_j = ε^{1/2}` for Levi indices `2 ≤ j ≤ p + 1` (`0`-based `1 ≤ j.val ≤ p`,
`c87:conv:W7a-scale-data`). -/
theorem d_levi (D : ScaleData S B p v) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    D.d j = Real.rpow D.ε (1 / 2) := by
  have hjv : j.val < v := Nat.lt_of_le_of_lt hjp D.hpv
  rw [D.d_of_lt hjv, D.cl_i_two j.val (by rw [D.cl_i_len]; exact hjv) hj1 hjp]

/-- `d_v = ε^{1/λ_v}` (`0`-based index `v - 1`, `c87:conv:W7a-scale-data`). -/
theorem d_last_active (D : ScaleData S B p v) :
    D.d ⟨v - 1, by have := D.toApproxBoundarySystem.one_le_v; have := D.hvn; omega⟩ =
      Real.rpow D.ε (1 / D.lamV) := by
  have hv1 : v - 1 < v := Nat.sub_lt D.toApproxBoundarySystem.one_le_v Nat.zero_lt_one
  rw [D.d_of_lt (j := ⟨v - 1, _⟩) hv1]
  congr 2
  exact D.toApproxBoundarySystem.lamV_eq_getElem.symm

/-- Decomposition `d^{-ν} = ε^{-a(ν)} (τ^{b(ν)})⁻¹` (`c87:conv:W7a-scale-data`). -/
theorem scaleInvProd_d_eq_inv_pow (D : ScaleData S B p v) (ν : Fin n → ℕ) :
    scaleInvProd D.d ν =
      Real.rpow D.ε (-headWt D.Λ ν) * (D.τ ^ tailAbs v ν)⁻¹ := by
  unfold d
  rw [scaleInvProd_scaleVec_eq_inv_pow D.Λ D.ε_pos D.τ ν, D.cl_i_len]

/-- Real-power decomposition `d^{-ν} = ε^{-a(ν)} τ^{-b(ν)}` (`c87:conv:W7a-scale-data`). -/
theorem scaleInvProd_d_eq_rpow (D : ScaleData S B p v) (ν : Fin n → ℕ) :
    scaleInvProd D.d ν =
      Real.rpow D.ε (-headWt D.Λ ν) * Real.rpow D.τ (-(tailAbs v ν : ℝ)) := by
  unfold d
  rw [scaleInvProd_scaleVec_eq_rpow D.Λ D.ε_pos D.τ_pos.le ν, D.cl_i_len]

/-- Single-scale specialization `(ε, τ := ε^{1/λ_v}, c_τ := 1)` used in `c87:prop:6.3`. -/
noncomputable def ofEqualTail (sys : ApproxBoundarySystem S B p v) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) : ScaleData S B p v :=
  ofSystem sys ε (Real.rpow ε (1 / sys.lamV)) 1
    hε_pos hε_lt
    (Real.rpow_pos_of_pos hε_pos _)
    (Real.rpow_le_one hε_pos.le hε_lt.le (one_div_nonneg.mpr sys.lamV_pos.le))
    zero_lt_one le_rfl
    (fun _ => by simp)

@[simp] theorem ofEqualTail_toApproxBoundarySystem (sys : ApproxBoundarySystem S B p v) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (ofEqualTail sys ε hε_pos hε_lt).toApproxBoundarySystem = sys := rfl

@[simp] theorem ofEqualTail_ε (sys : ApproxBoundarySystem S B p v) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (ofEqualTail sys ε hε_pos hε_lt).ε = ε := rfl

@[simp] theorem ofEqualTail_τ (sys : ApproxBoundarySystem S B p v) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (ofEqualTail sys ε hε_pos hε_lt).τ = Real.rpow ε (1 / sys.lamV) := rfl

@[simp] theorem ofEqualTail_c_tau (sys : ApproxBoundarySystem S B p v) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (ofEqualTail sys ε hε_pos hε_lt).c_tau = 1 := rfl

/-- Under `ofEqualTail`, `d^{-ν} = ε^{-w_{Λ_v}(ν)}` (`c87:prop:6.3` Step 1). -/
theorem scaleInvProd_ofEqualTail (sys : ApproxBoundarySystem S B p v) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (ν : Fin n → ℕ) :
    scaleInvProd (ofEqualTail sys ε hε_pos hε_lt).d ν =
      Real.rpow ε (-listWt sys.Λ ν) := by
  rw [(ofEqualTail sys ε hε_pos hε_lt).scaleInvProd_d_eq_rpow ν]
  simp only [ofEqualTail_ε, ofEqualTail_τ, ofEqualTail_toApproxBoundarySystem]
  change ε ^ (-headWt sys.Λ ν) * (ε ^ (1 / sys.lamV)) ^ (-(tailAbs v ν : ℝ)) =
    ε ^ (-listWt sys.Λ ν)
  rw [← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]
  congr 1
  have hwt := listWt_eq_headWt_add_tailAbs sys.Λ_ne_nil ν
  rw [sys.cl_i_len] at hwt
  rw [hwt]
  unfold ApproxBoundarySystem.lamV
  ring

/-- Clause (vii) origin jet seed: for `2 ≤ k ≤ v` (`0`-based `1 ≤ k.val < v`) and all `i : Fin n`,
`a^k_i ∈ 𝓙^N_d(1; C^*_N)` (`c87:aux:W7a-levi-fields` Step 1, `c87:aux:W7a-propagation` Step 2). -/
theorem coeff_mem_ScaledJet (D : ScaleData S B p v) (k i : Fin n)
    (hk1 : 1 ≤ k.val) (hkv : k.val < v) (N : ℕ) :
    (D.L k).coeff i ∈ ScaledJet D.d N 1 (B.Cstar N) := by
  have hsmooth_L : ContDiffOn ℝ ∞ (D.L k) (unitPolydisc n) := D.smooth_Lk k hk1 hkv
  have hsmooth_c : ContDiffOn ℝ ∞ ((D.L k).coeff i) (unitPolydisc n) :=
    (VField.contDiffOn_iff_coeff (D.L k) (unitPolydisc n)).mp hsmooth_L i
  refine ScaledJet.of_origin_bound D.isScaleVec_d (B.Cstar_nonneg N)
    (SmoothNear.of_contDiffOn hsmooth_c isOpen_unitPolydisc zero_mem_unitPolydisc) ?_
  intro α β hle
  exact (D.cl_vii k i hk1 hkv α β 0 zero_mem_unitPolydisc).trans (B.le_Cstar hle)

/-- Upward closure of `ScaleData` under `BoundDatum.Dominates`. -/
def mono_boundDatum (D : ScaleData S B p v) {B' : BoundDatum} (hdom : B.Dominates B') :
    ScaleData S B' p v where
  toApproxBoundarySystem := D.toApproxBoundarySystem.mono_boundDatum hdom
  ε := D.ε
  τ := D.τ
  c_tau := D.c_tau
  ε_pos := D.ε_pos
  ε_lt_one := D.ε_lt_one
  τ_pos := D.τ_pos
  τ_le_one := D.τ_le_one
  c_tau_pos := D.c_tau_pos
  c_tau_le_one := D.c_tau_le_one
  tau_ge := D.tau_ge

end ScaleData

end Catlin.C87
