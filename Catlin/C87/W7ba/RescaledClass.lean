import Catlin.C87.W7ba.Def41Reading
import Catlin.C87.W7ba.WeightedDefs

/-!
# Catlin.C87.W7ba.RescaledClass

The rescaled system class `𝒮(v, p, Λ_{v+1}, K, ε)` on the unit polydisc `P_1` (`unitPolydisc n`)
for Catlin 1987, §7 (I) (Proposition 7.2 and its helper lemmas `c87:aux:W7b-in-class` through
`c87:aux:W7b-hyp-check`, blueprint definition `c87:aux:W7b-class`, Definition 30.18):

* `RescaledClass T v p Λ_ext K ε`: primary definition structure `c87:aux:W7b-class` extending
  `ApproxSystemData n` (`rSys` for `s_1, s_{p+2}, …, s_v` and `L` for `L'_2, …, L'_v`) with
  parameter hypotheses (`p + 1 ≤ v < n`, `Λ_ext.length = v + 1`, `Λ_ext ∈ GammaPrime n 1 T` —
  independent of `q`, since `GammaPrime n q T ⊆ GammaPrime n 1 T` for all `q ≥ 1` — `λ_{2..p+1} = 2`,
  `IsPackageSeq K`, `ε ∈ (0, 1]`), smoothness on `P_1`, and all ten clauses `(S1)`–`(S10)`.
* Upward package-sequence monotonicity `mono_K` (`K ≤ K'`), `C84.Weight n` promotion `c84Weight`
  (`InGammaNV (v + 1)`, `.recip = listRecip n Λ_ext`), pivot nonvanishing `pivot_ne_zero`, and
  explicit boundary Levi formulation `s10_leviAt` for `(S10)`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-class] A rescaled approximate boundary system
`ℬ = {s_1, s_{p+2}, …, s_v; L'_2, …, L'_v}` on `P_1 = unitPolydisc n` belonging to the class
`𝒮(v, p, Λ_{v+1}, K, ε)` (Catlin 1987, §7, Definition 30.18). -/
structure RescaledClass {n : ℕ} (T v p : ℕ) (Λ_ext : _root_.List ℝ) (K : ℕ → ℝ) (ε : ℝ)
    extends ApproxSystemData n where
  /-- Rank-dimension bound `0 ≤ p ≤ v - 1` (`p + 1 ≤ v`). -/
  hpv : p + 1 ≤ v
  /-- Strictly positive tail codimension `v ≤ n - 1` (`v < n`, implying `2 ≤ n`). -/
  hvn : v < n
  /-- `Λ_{v+1}` has length `v + 1`. -/
  hΛ_len : Λ_ext.length = v + 1
  /-- `Λ_{v+1} ∈ Γ'(T)` (at `q = 1`, which contains `GammaPrime n q T` for every `q ≥ 1`). -/
  hΛ_mem : Λ_ext ∈ GammaPrime n 1 T
  /-- `λ_i = 2` for `2 ≤ i ≤ p + 1` (`0`-based `1 ≤ i ≤ p`). -/
  hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2
  /-- `K = (K_m)_{m ≥ 0}` is nondecreasing. -/
  hK_mono : Monotone K
  /-- `1 ≤ K_0`. -/
  hK0 : 1 ≤ K 0
  /-- Smallness parameter `ε ∈ (0, 1]`. -/
  hε : ε ∈ Set.Ioc (0 : ℝ) 1
  /-- Smoothness `s_1 ∈ C^∞(P_1)`. -/
  smooth_s1 : ContDiffOn ℝ ∞ (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n)
  /-- Smoothness `s_i ∈ C^∞(P_1)` for `p + 2 ≤ i ≤ v` (`0`-based `p + 1 ≤ i.val < v`). -/
  smooth_si : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    ContDiffOn ℝ ∞ (rSys i) (unitPolydisc n)
  /-- Smoothness `L'_j ∈ C^∞(P_1; ℂⁿ)` for `2 ≤ j ≤ v` (`0`-based `1 ≤ j.val < v`). -/
  smooth_L : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
    ContDiffOn ℝ ∞ (L j) (unitPolydisc n)
  /-- `(S1)` Uniform Wirtinger bounds `sup_{P_1} |D^α D̄^β s_i| ≤ K_{|α+β|}` for active `i`. -/
  s1_bound_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
    ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
      ‖wirt α β (cplx (rSys i)) w‖ ≤ K (midxAbs α + midxAbs β)
  /-- `(S1)` Uniform Wirtinger bounds `sup_{P_1} |D^α D̄^β b^j_k| ≤ K_{|α+β|}` on coefficients of
  `L'_j` (`2 ≤ j ≤ v`). -/
  s1_bound_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
    ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
      ‖wirt α β ((L j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β)
  /-- `(S2)` `s_1(0) = 0`. -/
  s2_zero : rSys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0
  /-- `(S2)` Remainder `R_1` in clause (v) for `s_1` on `P_1`. -/
  R₁ : Cn n → ℝ
  /-- `(S2)` `R_1 ∈ C^∞(P_1)`. -/
  s2_smooth : ContDiffOn ℝ ∞ R₁ (unitPolydisc n)
  /-- `(S2)` `R_1(0) = 0`. -/
  s2_R1_zero : R₁ 0 = 0
  /-- `(S2)` `dR_1(0) = 0`. -/
  s2_R1_dzero : fderiv ℝ R₁ 0 = 0
  /-- `(S2)` `s_1(w) = 2 Re w_1 + ∑_{k=2}^{p+1} ‖w_k‖² + R_1(w)` on `P_1`. -/
  s2_eq : ∀ w ∈ unitPolydisc n,
    rSys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
      2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w
  /-- `(S2)` Clause (v-a): `D^α R_1(0) = 0` for `α_1 = 0`, `1 ≤ |α| ≤ T`. -/
  s2_va : ∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ T →
    wirt α 0 (cplx R₁) 0 = 0
  /-- `(S2)` Clause (v-b): `∂_j ∂̄_j R_1(0) = 0` for `2 ≤ j ≤ p + 1`. -/
  s2_vb : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    dz j (dzbar j (cplx R₁)) 0 = 0
  /-- `(S2)` Clause (v-c): `D^α ∂̄_j R_1(0) = 0` for `2 ≤ j ≤ p + 1`, `|α| ≤ T - 1`,
  `α_1 = ⋯ = α_j = 0`. -/
  s2_vc : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
    midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
    wirt α 0 (dzbar j (cplx R₁)) 0 = 0
  /-- `(S2)` Clause (v-d): `‖D^α D̄^β R_1(w)‖ ≤ K_{|α+β|}` on `P_1`. -/
  s2_vd : ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
    ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β)
  /-- `(S3)` Remainders `R_i` (`p + 2 ≤ i ≤ v`) in clause (vi) on `P_1`. -/
  Rk : Fin n → Cn n → ℝ
  /-- `(S3)` `R_i ∈ C^∞(P_1)` for `p + 2 ≤ i ≤ v`. -/
  s3_smooth : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)
  /-- `(S3)` `s_i(w) = 2 Re w_i + R_i(w)` on `P_1` for `p + 2 ≤ i ≤ v`. -/
  s3_eq : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
    rSys i w = 2 * (w i).re + Rk i w
  /-- `(S3)` Clause (vi-a): `D^α R_i(0) = 0` for `1 ≤ |α| ≤ T` and `α_1 = ⋯ = α_i = 0`. -/
  s3_via : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
      (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0
  /-- `(S3)` Clause (vi-b): `∂_{w_i} R_i(0) = 0` for `p + 2 ≤ i ≤ v`. -/
  s3_vib : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    dz i (cplx (Rk i)) 0 = 0
  /-- `(S3)` Clause (vi-c): `‖D^α D̄^β R_i(w)‖ ≤ K_{|α+β|}` on `P_1` for `p + 2 ≤ i ≤ v`. -/
  s3_vic : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
      ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β)
  /-- `(S4)` Levi diagonal lower bound `∂∂̄ s_1(L'_k, L̄'_k)(0) ≥ K_0⁻¹` for `2 ≤ k ≤ p + 1`. -/
  s4_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
    (K 0)⁻¹ ≤
      (CVField.ddbar (cplx (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (L k)) (CVField.ofBar (L k)) 0).re
  /-- `(S4)` Submatrix determinant lower bound `|det [b^k_i(0)]_{2 ≤ k, i ≤ p+1}| ≥ K_0⁻¹`. -/
  s4_det :
    (K 0)⁻¹ ≤ ‖(leviSubmatrix L p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖
  /-- `(S5)` Tangential annihilation `L'_i s_k ≡ 0` on `P_1` for `k < i`. -/
  s5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
    ∀ w ∈ unitPolydisc n, (L i).apply (cplx (rSys k)) w = 0
  /-- `(S5)` Levi orthogonality `∂∂̄ s_1(L'_i, L̄'_j) ≡ 0` on `P_1` for `2 ≤ j ≤ p + 1`,
  `2 ≤ i ≤ v`, `i ≠ j`. -/
  s5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
    ∀ w ∈ unitPolydisc n,
      CVField.ddbar (cplx (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (L i)) (CVField.ofBar (L j)) w = 0
  /-- `(S6)` Defining words `w_k` (`p + 2 ≤ k ≤ v`) as in clause (xi). -/
  w : Fin n → C84.Word n
  /-- `(S6)` Real/imaginary choices `useIm k` (`p + 2 ≤ k ≤ v`) as in clause (xii). -/
  useIm : Fin n → Bool
  /-- `(S6)` `ℓ_k ≥ 3` for `p + 2 ≤ k ≤ v`. -/
  s6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w k).length
  /-- `(S6)` Letters of `w_k` lie in `{p + 2, …, k}` (`0`-based `p + 1 ≤ μ.val ≤ k.val`). -/
  s6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsRangeWord (p + 1) k.val
  /-- `(S6)` `w_k` is ordered (indices nonincreasing left to right). -/
  s6_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsOrdered
  /-- `(S6)` `w_k` has `l^k_k ≥ 1` and `∑_{μ=p+2}^k l^k_μ / λ_μ = 1`. -/
  s6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    1 ≤ (w k).countIdx k ∧
    (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((w k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1
  /-- `(S6)` List amplitude lower bound `|𝓛_k ∂∂̄ s_1(0)| ≥ K_0⁻¹` for `p + 2 ≤ k ≤ v`. -/
  s6_amp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (K 0)⁻¹ ≤
      ‖C84.evalListDdbar (cplx (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (C84.Word.realize L (w k)) 0‖
  /-- `(S6)` Clause (xii) identity `s_k = Re(𝓛_k' ∂∂̄ s_1)` or `Im(𝓛_k' ∂∂̄ s_1)` on `P_1`. -/
  s6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
    rSys k z = C84.realPartChoice (useIm k)
      (C84.evalListDdbar (cplx (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (C84.Word.realize L (w k).tail) z)
  /-- `(S7)` Pivot lower bounds `|L'_k s_k(0)| ≥ K_0⁻¹` for `p + 2 ≤ k ≤ v`. -/
  s7_piv : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (K 0)⁻¹ ≤ ‖(L k).apply (cplx (rSys k)) 0‖
  /-- `(S8)` Origin jet bounds `|D^α D̄^β s_i(0)| ≤ K_{|α+β|} ε^{1/λ_i - |α+β|_{Λ̃}}` for active `i`. -/
  s8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
    ∀ (α β : Fin n → ℕ),
      ‖wirt α β (cplx (rSys i)) 0‖ ≤
        K (midxAbs α + midxAbs β) *
          Real.rpow ε (listRecip n Λ_ext i - listWt Λ_ext (α + β))
  /-- `(S8)` Origin jet bounds `|D^α D̄^β b^j_k(0)| ≤ K_{|α+β|} ε^{1/λ̃_k - 1/λ_j - |α+β|_{Λ̃}}`
  for `2 ≤ j ≤ v`. -/
  s8_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
    ∀ (α β : Fin n → ℕ),
      ‖wirt α β ((L j).coeff k) 0‖ ≤
        K (midxAbs α + midxAbs β) *
          Real.rpow ε (listRecip n Λ_ext k - listRecip n Λ_ext j - listWt Λ_ext (α + β))
  /-- `(S9)` Active weight-`1` tail multi-index `(ᾱ, β̄)` ( holomorphic part `alphaBar`). -/
  alphaBar : Fin n → ℕ
  /-- `(S9)` Active weight-`1` tail multi-index `(ᾱ, β̄)` (antiholomorphic part `betaBar`). -/
  betaBar : Fin n → ℕ
  /-- `(S9)` Exact unit weight `|ᾱ + β̄|_{Λ̃} = 1`. -/
  s9_wt : listWt Λ_ext (alphaBar + betaBar) = 1
  /-- `(S9)` Positive tail degree `|ᾱ + β̄|'' > 0`. -/
  s9_tail_pos : 0 < tailAbs v (alphaBar + betaBar)
  /-- `(S9)` Non-degeneracy `|D^{ᾱ} D̄^{β̄} s_1(0)| ≥ K_0⁻¹`. -/
  s9_amp :
    (K 0)⁻¹ ≤ ‖wirt alphaBar betaBar (cplx (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0‖
  /-- `(S10)` Levi pseudoconvexity of `{s_1 = 0}` on `P_1`: for `w ∈ P_1` with `s_1(w) = 0` and
  `∂ s_1(w) V = 0`, `∂∂̄ s_1(w)(V, V̄) ≥ 0` (`LeviPscOn s_1 (unitPolydisc n)`). -/
  s10_psc : LeviPscOn (rSys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n)

namespace RescaledClass

variable {n T v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}

theorem two_le_n (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 2 ≤ n := by
  have := sys.hpv
  have := sys.hvn
  omega

theorem one_le_n (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 1 ≤ n :=
  Nat.le_trans (by decide : 1 ≤ 2) sys.two_le_n

theorem n_pos (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 0 < n :=
  Nat.zero_lt_of_lt sys.hvn

theorem one_le_v (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 1 ≤ v :=
  Nat.le_trans (Nat.le_add_left 1 p) sys.hpv

theorem v_le_n_sub_one (sys : RescaledClass (n := n) T v p Λ_ext K ε) : v ≤ n - 1 := by
  have := sys.hvn
  omega

theorem p_lt_n (sys : RescaledClass (n := n) T v p Λ_ext K ε) : p < n :=
  Nat.lt_of_lt_of_le sys.hpv (Nat.le_of_lt sys.hvn)

theorem isPackageSeq (sys : RescaledClass (n := n) T v p Λ_ext K ε) : IsPackageSeq K :=
  ⟨sys.hK_mono, sys.hK0⟩

theorem K0_pos (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 0 < K 0 :=
  lt_of_lt_of_le zero_lt_one sys.hK0

theorem K0_inv_pos (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 0 < (K 0)⁻¹ :=
  inv_pos.mpr sys.K0_pos

theorem ε_pos (sys : RescaledClass (n := n) T v p Λ_ext K ε) : 0 < ε :=
  sys.hε.1

theorem ε_le_one (sys : RescaledClass (n := n) T v p Λ_ext K ε) : ε ≤ 1 :=
  sys.hε.2

/-- Primary rescaled defining function `s_1 = sys.rSys ⟨0, sys.n_pos⟩`. -/
def s1 (sys : RescaledClass (n := n) T v p Λ_ext K ε) : Cn n → ℝ :=
  sys.rSys ⟨0, sys.n_pos⟩

@[simp] theorem s1_zero (sys : RescaledClass (n := n) T v p Λ_ext K ε) : sys.s1 0 = 0 :=
  sys.s2_zero

/-- Selected weight `λ_{v+1} := Λ_ext[v]` (`0`-based index `v`). -/
def lamNext (sys : RescaledClass (n := n) T v p Λ_ext K ε) : ℝ :=
  Λ_ext[v]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_self v)

/-- Previous weight `λ_v := Λ_ext[v - 1]` (`0`-based index `v - 1`). -/
def lamPrev (sys : RescaledClass (n := n) T v p Λ_ext K ε) : ℝ :=
  Λ_ext[v - 1]'(by have := sys.one_le_v; rw [sys.hΛ_len]; omega)

theorem lam_first_eq_one (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    Λ_ext[0]'(by rw [sys.hΛ_len]; exact Nat.succ_pos v) = 1 :=
  sys.hΛ_mem.2.2.1 _

theorem two_le_lamNext (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    2 ≤ sys.lamNext :=
  (sys.hΛ_mem.2.2.2.1 v (by rw [sys.hΛ_len]; exact Nat.lt_succ_self v) sys.one_le_v).1

theorem lamNext_le_T (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    sys.lamNext ≤ (T : ℝ) :=
  (sys.hΛ_mem.2.2.2.1 v (by rw [sys.hΛ_len]; exact Nat.lt_succ_self v) sys.one_le_v).2

theorem lamPrev_le_lamNext (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    sys.lamPrev ≤ sys.lamNext :=
  mono_of_mem_GammaPrime sys.hΛ_mem _ _ (Nat.sub_le v 1)

/-- Canonical Catlin 1984 weight `C84.Weight n` in `Γ_{n, v+1}` associated to `sys`. -/
noncomputable def c84Weight (sys : RescaledClass (n := n) T v p Λ_ext K ε) : C84.Weight n :=
  c84WeightOfGammaPrime sys.hΛ_mem

theorem c84Weight_inGammaNV (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    sys.c84Weight.InGammaNV (v + 1) := by
  rw [← sys.hΛ_len]
  exact c84WeightOfGammaPrime_inGammaNV sys.hΛ_mem

@[simp] theorem c84Weight_recip (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    sys.c84Weight.recip = listRecip n Λ_ext :=
  c84WeightOfGammaPrime_recip sys.hΛ_mem

/-- Explicit boundary-point formulation of `(S10)`: for `w ∈ P_1` with `s_1(w) = 0` and
`∂ s_1(w) V = 0`, `Re(∂∂̄ s_1(w)(V, V̄)) ≥ 0`. -/
theorem s10_leviAt (sys : RescaledClass (n := n) T v p Λ_ext K ε)
    {w V : Cn n} (hw : w ∈ unitPolydisc n) (hs1 : sys.s1 w = 0) (hd : dAt (cplx sys.s1) w V = 0) :
    0 ≤ (leviAt (cplx sys.s1) w V V).re :=
  sys.s10_psc w hw hs1 V hd

/-- Every pivot `(L'_k s_k)(0)` (`p + 2 ≤ k ≤ v`) is nonzero by `(S7)`. -/
theorem pivot_ne_zero (sys : RescaledClass (n := n) T v p Λ_ext K ε)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    (sys.L k).apply (cplx (sys.rSys k)) 0 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le sys.K0_inv_pos (sys.s7_piv k hk1 hkv))

/-- Upward closure of `RescaledClass` in the dominating sequence `K`: if `K ≤ K'` pointwise and
`K'` is nondecreasing, then `sys` also belongs to `RescaledClass T v p Λ_ext K' ε`. -/
def mono_K (sys : RescaledClass (n := n) T v p Λ_ext K ε) {K' : ℕ → ℝ}
    (hK'_mono : Monotone K') (hKK' : ∀ m : ℕ, K m ≤ K' m) :
    RescaledClass (n := n) T v p Λ_ext K' ε :=
  have hK'0 : 1 ≤ K' 0 := sys.hK0.trans (hKK' 0)
  have hinv_le : (K' 0)⁻¹ ≤ (K 0)⁻¹ := inv_anti₀ sys.K0_pos (hKK' 0)
  have hrpow_nn : ∀ e : ℝ, 0 ≤ Real.rpow ε e := fun _ => Real.rpow_nonneg sys.ε_pos.le _
  { toApproxSystemData := sys.toApproxSystemData
    hpv := sys.hpv
    hvn := sys.hvn
    hΛ_len := sys.hΛ_len
    hΛ_mem := sys.hΛ_mem
    hΛ_two := sys.hΛ_two
    hK_mono := hK'_mono
    hK0 := hK'0
    hε := sys.hε
    smooth_s1 := sys.smooth_s1
    smooth_si := sys.smooth_si
    smooth_L := sys.smooth_L
    s1_bound_s := fun i hi α β w hw => (sys.s1_bound_s i hi α β w hw).trans (hKK' _)
    s1_bound_b := fun j k hj1 hjv α β w hw => (sys.s1_bound_b j k hj1 hjv α β w hw).trans (hKK' _)
    s2_zero := sys.s2_zero
    R₁ := sys.R₁
    s2_smooth := sys.s2_smooth
    s2_R1_zero := sys.s2_R1_zero
    s2_R1_dzero := sys.s2_R1_dzero
    s2_eq := sys.s2_eq
    s2_va := sys.s2_va
    s2_vb := sys.s2_vb
    s2_vc := sys.s2_vc
    s2_vd := fun α β w hw => (sys.s2_vd α β w hw).trans (hKK' _)
    Rk := sys.Rk
    s3_smooth := sys.s3_smooth
    s3_eq := sys.s3_eq
    s3_via := sys.s3_via
    s3_vib := sys.s3_vib
    s3_vic := fun i hi1 hiv α β w hw => (sys.s3_vic i hi1 hiv α β w hw).trans (hKK' _)
    s4_levi := fun k hk1 hkp => hinv_le.trans (sys.s4_levi k hk1 hkp)
    s4_det := hinv_le.trans sys.s4_det
    s5_tang := sys.s5_tang
    s5_orth := sys.s5_orth
    w := sys.w
    useIm := sys.useIm
    s6_len := sys.s6_len
    s6_alpha := sys.s6_alpha
    s6_beta := sys.s6_beta
    s6_gamma := sys.s6_gamma
    s6_amp := fun k hk1 hkv => hinv_le.trans (sys.s6_amp k hk1 hkv)
    s6_xii := sys.s6_xii
    s7_piv := fun k hk1 hkv => hinv_le.trans (sys.s7_piv k hk1 hkv)
    s8_s := fun i hi α β =>
      (sys.s8_s i hi α β).trans (mul_le_mul_of_nonneg_right (hKK' _) (hrpow_nn _))
    s8_b := fun j k hj1 hjv α β =>
      (sys.s8_b j k hj1 hjv α β).trans (mul_le_mul_of_nonneg_right (hKK' _) (hrpow_nn _))
    alphaBar := sys.alphaBar
    betaBar := sys.betaBar
    s9_wt := sys.s9_wt
    s9_tail_pos := sys.s9_tail_pos
    s9_amp := hinv_le.trans sys.s9_amp
    s10_psc := sys.s10_psc }

end RescaledClass

end Catlin.C87.W7b
