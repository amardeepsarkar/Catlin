import Mathlib
import Catlin.C87.W7a1.StandingData
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.C87.W7a1.ApproxBoundarySystem

The repaired Definition 4.1 of Catlin 1987: approximate boundary systems
`ℬ_v = {r_1, r_{p+2}, …, r_v; L_2, …, L_v}` of rank `p` and dimension `v`
(blueprint definition `c87:def:4.1`, Catlin 1987, Def. 4.1, pp. 157–159, incorporating
Erratum `c87:err:4.1-iv` on coordinate tail `q`-discs `M^q_η` and `C_ord` in clause (iii-c)):

* `tailDisc n q η`: coordinate tail `q`-disc `M^q_η = {z ∈ ℂⁿ : z_1 = ⋯ = z_{n-q} = 0, ∑_{j > n-q} ‖z_j‖² < η²}`,
  with Euclidean norm characterization and isometric embedding `tailEmbed` (`coordEmbedCLM`).
* `ApproxSystemData n`: raw tuple `(rSys, L)` of functions and `(1,0)` vector fields (`0`-indexed:
  `rSys 0` is `r_1`, `rSys k` for `p + 1 ≤ k.val < v` is `r_{p+2}, …, r_v`, and `L k` for
  `1 ≤ k.val < v` is `L_2, …, L_v`).
* `leviSubmatrix L p hp z`: the `p × p` coefficient block `(a^k_i(z))_{2 ≤ k, i ≤ p+1}` of clause
  (viii), whose determinant at `p = 0` is `1`.
* `ApproxBoundarySystem S B p v`: the full repaired Definition 4.1 on `unitPolydisc n` (`𝔻ⁿ`),
  with derived positivity `M_pos`, boundedness `bddAbove_abs_r1_tailDisc` (certifying that the
  `sSup` in clause (iv) is never empty or unbounded), `isBiholomorphOn_ψ`, and upward monotonicity
  `mono_boundDatum`.
* `ApproxBoundarySystemOnR R S B p v`: radius-`R` counterpart on `polydiscR n R` (`R · 𝔻ⁿ`, `P_R`
  in `W7b`), with restriction `restrict` and `toApproxBoundarySystem` (`1 ≤ R`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### 1. Coordinate tail `q`-disc `M^q_η` and Levi submatrix -/

/-- Coordinate tail `q`-disc `M^q_η := {z ∈ ℂⁿ : z_1 = ⋯ = z_{n-q} = 0, ∑_{j > n-q} ‖z_j‖² < η²}`
in repaired clause (iv) of `c87:def:4.1` (`Erratum c87:err:4.1-iv`). -/
def tailDisc (n q : ℕ) (η : ℝ) : Set (Cn n) :=
  {z : Cn n |
    (∀ j : Fin n, j.val < n - q → z j = 0) ∧
    (∑ j : Fin n, if n - q ≤ j.val then ‖z j‖ ^ 2 else 0) < η ^ 2}

section TailDiscAPI

variable {n q : ℕ}

@[simp] theorem mem_tailDisc {η : ℝ} {z : Cn n} :
    z ∈ tailDisc n q η ↔
      (∀ j : Fin n, j.val < n - q → z j = 0) ∧
      (∑ j : Fin n, if n - q ≤ j.val then ‖z j‖ ^ 2 else 0) < η ^ 2 := Iff.rfl

theorem zero_mem_tailDisc {η : ℝ} (hη : 0 < η) :
    (0 : Cn n) ∈ tailDisc n q η := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have hsum : (∑ j : Fin n, if n - q ≤ j.val then ‖(0 : Cn n) j‖ ^ 2 else 0) = 0 := by
    simp
  rw [hsum]
  exact sq_pos_of_pos hη

theorem tailDisc_nonempty {η : ℝ} (hη : 0 < η) :
    (tailDisc n q η).Nonempty :=
  ⟨0, zero_mem_tailDisc hη⟩

theorem tailDisc_eq_empty_of_zero :
    tailDisc n q 0 = ∅ := by
  ext z
  simp only [mem_tailDisc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  apply not_lt_of_ge
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hj : n - q ≤ j.val <;> simp [hj]

theorem tail_sum_eq_norm_sq {z : Cn n} (hz : ∀ j : Fin n, j.val < n - q → z j = 0) :
    (∑ j : Fin n, if n - q ≤ j.val then ‖z j‖ ^ 2 else 0) = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : n - q ≤ j.val
  · simp [hj]
  · simp [hj, hz j (Nat.lt_of_not_ge hj)]

/-- Euclidean-norm characterization of `M^q_η` for `0 < η` (`c87:aux:W7b-def41-reading` (iv)). -/
theorem mem_tailDisc_iff_norm_lt {η : ℝ} (hη : 0 < η) {z : Cn n} :
    z ∈ tailDisc n q η ↔
      (∀ j : Fin n, j.val < n - q → z j = 0) ∧ ‖z‖ < η := by
  rw [mem_tailDisc]
  constructor
  · rintro ⟨hz, hsum⟩
    rw [tail_sum_eq_norm_sq hz] at hsum
    refine ⟨hz, ?_⟩
    nlinarith [norm_nonneg z]
  · rintro ⟨hz, hlt⟩
    refine ⟨hz, ?_⟩
    rw [tail_sum_eq_norm_sq hz]
    nlinarith [norm_nonneg z]

theorem tailDisc_mono {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (h : η₁ ≤ η₂) :
    tailDisc n q η₁ ⊆ tailDisc n q η₂ := by
  intro z ⟨hz, hsum⟩
  refine ⟨hz, lt_of_lt_of_le hsum ?_⟩
  nlinarith

theorem tailDisc_subset_polydiscR {η R : ℝ} (hη : 0 < η) (hηR : η ≤ R) :
    tailDisc n q η ⊆ polydiscR n R := by
  intro z hz
  obtain ⟨_, hnorm⟩ := (mem_tailDisc_iff_norm_lt hη).mp hz
  intro j
  exact lt_of_le_of_lt (PiLp.norm_apply_le z j) (lt_of_lt_of_le hnorm hηR)

theorem tailDisc_subset_unitPolydisc {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    tailDisc n q η ⊆ unitPolydisc n :=
  tailDisc_subset_polydiscR hη hη1

/-- Tail coordinate embedding `Fin q ↪ Fin n` sending `i` to `n - q + i` (`q ≤ n`), bridging
`tailDisc` directly to `Catlin.Cited.coordEmbedCLM` for `c87:lem:5.1`. -/
def tailEmbed {n q : ℕ} (hq : q ≤ n) : Fin q ↪ Fin n where
  toFun i := ⟨n - q + i.val, by omega⟩
  inj' i₁ i₂ h := Fin.ext (by have := Fin.mk.inj h; omega)

theorem coordEmbedCLM_tailEmbed_mem_tailDisc_iff {q : ℕ} (hq : q ≤ n) {η : ℝ} (hη : 0 < η)
    (ζ : Cn q) :
    Catlin.Cited.coordEmbedCLM (tailEmbed hq) ζ ∈ tailDisc n q η ↔ ‖ζ‖ < η := by
  rw [mem_tailDisc_iff_norm_lt hη, Catlin.Cited.norm_coordEmbedCLM]
  refine and_iff_right fun j hj => ?_
  refine Catlin.Cited.coordEmbedCLM_apply_of_forall_ne (tailEmbed hq) ζ fun i hjeq => ?_
  have hval : j.val = n - q + i.val := congrArg Fin.val hjeq
  omega

end TailDiscAPI

/-- Raw system data `ℬ_v = {r_1, r_{p+2}, …, r_v; L_2, …, L_v}` on `ℂⁿ` (`c87:def:4.1`).
Index convention:
* `rSys ⟨0, hn⟩` is `r_1`; `rSys k` for `p + 1 ≤ k.val < v` is `r_{p+2}, …, r_v`.
* `L k` for `1 ≤ k.val < v` is `L_2, …, L_v`.
Values outside the active index ranges are unread junk. -/
structure ApproxSystemData (n : ℕ) where
  /-- Real functions `r_1` (at `0`) and `r_{p+2}, …, r_v` (at `p + 1 ≤ k.val < v`). -/
  rSys : Fin n → Cn n → ℝ
  /-- `(1,0)` vector fields `L_2, …, L_v` (at `1 ≤ k.val < v`). -/
  L : Fin n → VField n

/-- The `p × p` Levi coefficient block `(a^k_i(z))_{2 ≤ k, i ≤ p+1}` (`0`-based rows/columns
`1 ≤ k.val, i.val ≤ p`) in clause (viii) of `c87:def:4.1`. -/
def leviSubmatrix {n : ℕ} (L : Fin n → VField n) (p : ℕ) (hp : p < n) (z : Cn n) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k i : Fin p =>
    (L ⟨k.val + 1, by omega⟩).coeff ⟨i.val + 1, by omega⟩ z

@[simp] theorem leviSubmatrix_apply {n : ℕ} (L : Fin n → VField n) (p : ℕ) (hp : p < n)
    (z : Cn n) (k i : Fin p) :
    leviSubmatrix L p hp z k i =
      (L ⟨k.val + 1, by omega⟩).coeff ⟨i.val + 1, by omega⟩ z := rfl

@[simp] theorem leviSubmatrix_det_zero {n : ℕ} (L : Fin n → VField n) (hp : 0 < n) (z : Cn n) :
    (leviSubmatrix L 0 hp z).det = 1 := by
  simp [leviSubmatrix]

/-! ### 2. Repaired Definition 4.1 (`ApproxBoundarySystem`) on `𝔻ⁿ` -/

/-- [c87:def:4.1] An approximate boundary system `ℬ_v = {r_1, r_{p+2}, …, r_v; L_2, …, L_v}` of
rank `p` and dimension `v` on the unit polydisc `𝔻ⁿ` with respect to standing data `S` and bound
datum `B` (Catlin 1987, Def. 4.1, pp. 157–159, repaired). -/
structure ApproxBoundarySystem {n : ℕ} (S : StandingData n) (B : BoundDatum) (p v : ℕ)
    extends ApproxSystemData n where
  /-- Range lower bound `p + 1 ≤ v`. -/
  hpv : p + 1 ≤ v
  /-- Range upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Smoothness `r_1 ∈ C^∞(𝔻ⁿ)`. -/
  smooth_r1 : ContDiffOn ℝ ∞ (rSys ⟨0, S.n_pos⟩) (unitPolydisc n)
  /-- Smoothness `r_k ∈ C^∞(𝔻ⁿ)` for `p + 2 ≤ k ≤ v` (`0`-based `p + 1 ≤ k.val < v`). -/
  smooth_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (rSys k) (unitPolydisc n)
  /-- Smoothness `L_k ∈ C^∞(𝔻ⁿ; ℂⁿ)` for `2 ≤ k ≤ v` (`0`-based `1 ≤ k.val < v`). -/
  smooth_Lk : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (L k) (unitPolydisc n)
  /-- Multitype sequence `Λ_v = (λ_1, …, λ_v)` of `ℬ_v`. -/
  Λ : _root_.List ℝ
  /-- Clause (i): `Λ_v` has length `v`. -/
  cl_i_len : Λ.length = v
  /-- Clause (i): `Λ_v ∈ Γ'(T)`. -/
  cl_i_mem : Λ ∈ GammaPrime n S.q S.T
  /-- Clause (i): `λ_i = 2` for `2 ≤ i ≤ p + 1` (`0`-based `1 ≤ i ≤ p`). -/
  cl_i_two : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → i ≤ p → Λ[i]'hi = 2
  /-- Biholomorphism `ψ : ℂⁿ → ℂⁿ` of clause (ii). -/
  ψ : Cn n → Cn n
  /-- Holomorphic inverse `ψ⁻¹ : ℂⁿ → ℂⁿ` of `ψ`. -/
  ψInv : Cn n → Cn n
  /-- Positive scaling factor `κ > 0` (`Π` in `W7b`) of clause (ii). -/
  κ : ℝ
  /-- Clause (ii): `ψ` is holomorphic on `ℂⁿ`. -/
  cl_ii_hol_ψ : Differentiable ℂ ψ
  /-- Clause (ii): `ψ⁻¹` is holomorphic on `ℂⁿ`. -/
  cl_ii_hol_ψInv : Differentiable ℂ ψInv
  /-- Clause (ii): `ψ⁻¹ ∘ ψ = id`. -/
  cl_ii_leftInv : Function.LeftInverse ψInv ψ
  /-- Clause (ii): `ψ ∘ ψ⁻¹ = id`. -/
  cl_ii_rightInv : Function.RightInverse ψInv ψ
  /-- Clause (ii): `ψ(0) = z₀'`. -/
  cl_ii_origin : ψ 0 = S.z₀'
  /-- Clause (ii): `ψ(𝔻ⁿ) ⊆ U₀`. -/
  cl_ii_mapsTo : Set.MapsTo ψ (unitPolydisc n) S.U₀
  /-- Clause (ii): `0 < κ`. -/
  cl_ii_κ_pos : 0 < κ
  /-- Clause (ii): `r_1 = κ⁻¹ (r ∘ ψ)` on `𝔻ⁿ`. -/
  cl_ii_r1 : ∀ z ∈ unitPolydisc n, rSys ⟨0, S.n_pos⟩ z = κ⁻¹ * S.r (ψ z)
  /-- Coordinate scale numbers `M_1, …, M_n` of clause (iii). -/
  M : Fin n → ℝ
  /-- Clause (iii-a): `δ(Λ_v⁺)^{1/4} ≤ M_1` and `M_j ≤ 1` for all `j`. -/
  cl_iii_a :
    Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ ∧
    ∀ j : Fin n, M j ≤ 1
  /-- Clause (iii-b): `M_v = M_{v+1} = ⋯ = M_n` (`0`-based `v - 1 ≤ j.val`). -/
  cl_iii_b : ∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩
  /-- Clause (iii-c): `M_i ≤ C_ord M_j` whenever `1 ≤ i ≤ j ≤ n`. -/
  cl_iii_c : ∀ i j : Fin n, i ≤ j → M i ≤ B.C_ord * M j
  /-- Clause (iii-d): `‖∂ψ_i / ∂z_j(z)‖ ≤ C_iii M_j` on `𝔻ⁿ`. -/
  cl_iii_d : ∀ (i j : Fin n), ∀ z ∈ unitPolydisc n,
    ‖dz j (fun w => ψ w i) z‖ ≤ B.C_iii * M j
  /-- Clause (iii-e): `c_iii ∏_j M_j ≤ ‖det(∂ψ_i / ∂z_j(z))‖ ≤ C_iii ∏_j M_j` on `𝔻ⁿ`. -/
  cl_iii_e : ∀ z ∈ unitPolydisc n,
    B.c_iii * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖ ∧
    ‖(Catlin.holJacMatrix ψ z).det‖ ≤ B.C_iii * (∏ j : Fin n, M j)
  /-- Clause (iv) (repaired: required when `v ≤ n - q`): for `0 < η ≤ δ(Λ_v⁺)^{1/(T₀+v)}`,
  `sup_{z ∈ M^q_η} |r_1(z)| ≥ η^{T₀+v}`. -/
  cl_iv : v ≤ n - S.q →
    ∀ η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T Λ)) (((S.T₀ + v : ℕ) : ℝ)⁻¹)),
      η ^ (S.T₀ + v) ≤ sSup ((fun z => |rSys ⟨0, S.n_pos⟩ z|) '' tailDisc n S.q η)
  /-- Remainder `R_1` in clause (v). -/
  R₁ : Cn n → ℝ
  /-- Clause (v): `R_1 ∈ C^∞(𝔻ⁿ)`. -/
  cl_v_smooth : ContDiffOn ℝ ∞ R₁ (unitPolydisc n)
  /-- Clause (v): `R_1(0) = 0`. -/
  cl_v_zero : R₁ 0 = 0
  /-- Clause (v): `dR_1(0) = 0`. -/
  cl_v_dzero : fderiv ℝ R₁ 0 = 0
  /-- Clause (v): `r_1(z) = 2 Re z_1 + ∑_{k=2}^{p+1} ‖z_k‖² + R_1(z)` on `𝔻ⁿ`. -/
  cl_v_eq : ∀ z ∈ unitPolydisc n,
    rSys ⟨0, S.n_pos⟩ z =
      2 * (z ⟨0, S.n_pos⟩).re +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁ z
  /-- Clause (v-a): `D^α R_1(0) = 0` whenever `α_1 = 0` and `1 ≤ |α| ≤ T`. -/
  cl_v_a : ∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
    wirt α 0 (cplx R₁) 0 = 0
  /-- Clause (v-b): `∂² R_1 / ∂z_j ∂z̄_j(0) = 0` for `2 ≤ j ≤ p + 1` (`0`-based `1 ≤ j.val ≤ p`). -/
  cl_v_b : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    dz j (dzbar j (cplx R₁)) 0 = 0
  /-- Clause (v-c): `D^α (∂R_1 / ∂z̄_j)(0) = 0` whenever `2 ≤ j ≤ p + 1`, `|α| ≤ T - 1`, and
  `α_1 = ⋯ = α_j = 0`. -/
  cl_v_c : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
    midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
    wirt α 0 (dzbar j (cplx R₁)) 0 = 0
  /-- Clause (v-d): `‖D^α D̄^β R_1(z)‖ ≤ C_{|α|+|β|}` on `𝔻ⁿ`. -/
  cl_v_d : ∀ (α β : Fin n → ℕ), ∀ z ∈ unitPolydisc n,
    ‖wirt α β (cplx R₁) z‖ ≤ B.C (midxAbs α + midxAbs β)
  /-- Remainders `R_k` (`p + 2 ≤ k ≤ v`) in clause (vi). -/
  Rk : Fin n → Cn n → ℝ
  /-- Clause (vi): `R_k ∈ C^∞(𝔻ⁿ)` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (Rk k) (unitPolydisc n)
  /-- Clause (vi): `r_k(z) = 2 Re z_k + R_k(z)` on `𝔻ⁿ` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_eq : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
    rSys k z = 2 * (z k).re + Rk k z
  /-- Clause (vi-a): `D^α R_k(0) = 0` whenever `1 ≤ |α| ≤ T` and `α_1 = ⋯ = α_k = 0`. -/
  cl_vi_a : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
      (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk k)) 0 = 0
  /-- Clause (vi-b): `∂R_k / ∂z_k(0) = 0` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    dz k (cplx (Rk k)) 0 = 0
  /-- Clause (vi-c): `‖D^α D̄^β R_k(z)‖ ≤ C_{|α|+|β|}` on `𝔻ⁿ` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_c : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ unitPolydisc n,
      ‖wirt α β (cplx (Rk k)) z‖ ≤ B.C (midxAbs α + midxAbs β)
  /-- Clause (vii): `‖D^α D̄^β a^k_i(z)‖ ≤ C_{|α|+|β|}` on `𝔻ⁿ` for `2 ≤ k ≤ v`, `1 ≤ i ≤ n`. -/
  cl_vii : ∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ unitPolydisc n,
      ‖wirt α β ((L k).coeff i) z‖ ≤ B.C (midxAbs α + midxAbs β)
  /-- Clause (viii), first part: `c_viii ≤ ∂∂̄r_1(L_k, L̄_k)(z) ≤ C_viii` on `𝔻ⁿ` for `2 ≤ k ≤ p + 1`. -/
  cl_viii_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ unitPolydisc n,
    B.c_viii ≤ (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ∧
    (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ≤ B.C_viii
  /-- Clause (viii), second part: `c_viii ≤ ‖det[a^k_i(z)]_{2 ≤ k, i ≤ p+1}‖ ≤ C_viii` on `𝔻ⁿ`. -/
  cl_viii_det : ∀ z ∈ unitPolydisc n,
    B.c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖ ∧
    ‖(leviSubmatrix L p (by omega) z).det‖ ≤ B.C_viii
  /-- Clause (ix), first part: `L_i r_k ≡ 0` on `𝔻ⁿ` for `k ∈ {1, p+2, …, v}`, `2 ≤ i ≤ v`, `k < i`. -/
  cl_ix_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
    ∀ z ∈ unitPolydisc n, (L i).apply (cplx (rSys k)) z = 0
  /-- Clause (ix), second part: `∂∂̄r_1(L_i, L̄_j) ≡ 0` on `𝔻ⁿ` for `2 ≤ j ≤ p + 1`, `2 ≤ i ≤ v`,
  `i ≠ j`. -/
  cl_ix_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
    ∀ z ∈ unitPolydisc n,
      CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L i)) (CVField.ofBar (L j)) z = 0
  /-- Clause (x): `‖D^α D̄^β r_1(0)‖ ≤ C_x δ(Λ_v)^{(1 - w_{Λ_v}(α+β))/2}` whenever
  `w_{Λ_v}(α + β) < 1`. -/
  cl_x : ∀ (α β : Fin n → ℕ), listWt Λ (α + β) < 1 →
    ‖wirt α β (cplx (rSys ⟨0, S.n_pos⟩)) 0‖ ≤
      B.C_x * Real.rpow (S.delta Λ) ((1 - listWt Λ (α + β)) / 2)
  /-- Defining words `w_k` (`p + 2 ≤ k ≤ v`) realizing `𝓛_k = Word.realize L (w k)` in (xi)–(xii). -/
  w : Fin n → C84.Word n
  /-- Choice `useIm k ∈ {false ↦ Re, true ↦ Im}` (`p + 2 ≤ k ≤ v`) in clause (xii). -/
  useIm : Fin n → Bool
  /-- Clause (xi): `ℓ_k ≥ 3` for `p + 2 ≤ k ≤ v`. -/
  cl_xi_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w k).length
  /-- Clause (xi-α): letters of `w_k` belong to `{p + 2, …, k}` (`0`-based `p + 1 ≤ μ.val ≤ k.val`). -/
  cl_xi_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsRangeWord (p + 1) k.val
  /-- Clause (xi-β): `w_k` is ordered (indices nonincreasing from left to right, `c84:def:list`). -/
  cl_xi_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsOrdered
  /-- Clause (xi-γ): counts `l^k_μ` satisfy `l^k_k ≥ 1` and `∑_{μ=p+2}^k l^k_μ / λ_μ = 1`. -/
  cl_xi_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    1 ≤ (w k).countIdx k ∧
    (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((w k).countIdx μ : ℝ) / Λ.getD μ.val 0 else 0) = 1
  /-- Clause (xi-δ): `c_xi ≤ ‖(𝓛_k ∂∂̄r_1)(0)‖ ≤ C_xi` for `p + 2 ≤ k ≤ v`. -/
  cl_xi_delta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    B.c_xi ≤ ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ∧
    ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ≤ B.C_xi
  /-- Clause (xii): `r_k = Re(𝓛_k' ∂∂̄r_1)` or `Im(𝓛_k' ∂∂̄r_1)` on `𝔻ⁿ` for `p + 2 ≤ k ≤ v`. -/
  cl_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
    rSys k z = C84.realPartChoice (useIm k)
      (C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k).tail) z)

/-! ### 3. Derived API for `ApproxBoundarySystem` -/

namespace ApproxBoundarySystem

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Primary function `r_1 = sys.rSys ⟨0, S.n_pos⟩`. -/
def r1 (sys : ApproxBoundarySystem S B p v) : Cn n → ℝ :=
  sys.rSys ⟨0, S.n_pos⟩

@[simp] theorem r1_zero_eq_zero (sys : ApproxBoundarySystem S B p v) : sys.r1 0 = 0 := by
  change sys.rSys ⟨0, S.n_pos⟩ 0 = 0
  rw [sys.cl_ii_r1 0 zero_mem_unitPolydisc, sys.cl_ii_origin, S.r_z₀'_eq_zero, mul_zero]

/-- Realized complex vector-field list `𝓛_k` (`p + 2 ≤ k ≤ v`) in clause (xi). -/
def listLk (sys : ApproxBoundarySystem S B p v) (k : Fin n) : _root_.List (CVField n) :=
  C84.Word.realize sys.L (sys.w k)

/-- Truncated complex vector-field list `𝓛_k' = (L^k_2, …, L^k_{ℓ_k})` in clause (xii). -/
def listLkPrime (sys : ApproxBoundarySystem S B p v) (k : Fin n) : _root_.List (CVField n) :=
  C84.Word.realize sys.L (sys.w k).tail

@[simp] theorem listLkPrime_eq_tail (sys : ApproxBoundarySystem S B p v) (k : Fin n) :
    sys.listLkPrime k = (sys.listLk k).tail :=
  C84.Word.realize_tail sys.L (sys.w k)

theorem one_le_v (sys : ApproxBoundarySystem S B p v) : 1 ≤ v :=
  Nat.le_trans (Nat.le_add_left 1 p) sys.hpv

theorem p_lt_n (sys : ApproxBoundarySystem S B p v) : p < n := by
  have := sys.hpv
  have := sys.hvn
  omega

theorem v_le_topDim (sys : ApproxBoundarySystem S B p v) : v ≤ n - S.q + 1 := by
  rw [← sys.cl_i_len]
  exact sys.cl_i_mem.2.1

theorem Λ_ne_nil (sys : ApproxBoundarySystem S B p v) : sys.Λ ≠ [] :=
  ne_nil_of_mem_GammaPrime sys.cl_i_mem

theorem lam_first_eq_one (sys : ApproxBoundarySystem S B p v) :
    sys.Λ[0]'(by rw [sys.cl_i_len]; exact sys.one_le_v) = 1 :=
  sys.cl_i_mem.2.2.1 _

/-- Every scale number `M_j` is strictly positive (derived from clauses (iii-a) and (iii-c)). -/
theorem M_pos (sys : ApproxBoundarySystem S B p v) (j : Fin n) : 0 < sys.M j := by
  have hd_pos : 0 < S.delta (seqPlus S.T sys.Λ) := S.delta_pos _
  have hm0_pos : 0 < sys.M ⟨0, S.n_pos⟩ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) sys.cl_iii_a.1
  have h0j : (⟨0, S.n_pos⟩ : Fin n) ≤ j := Nat.zero_le j.val
  have hord := sys.cl_iii_c ⟨0, S.n_pos⟩ j h0j
  have hcord_pos : 0 < B.C_ord := B.C_ord_pos
  by_contra hnp
  have hj_le : sys.M j ≤ 0 := not_lt.mp hnp
  have hprod_le : B.C_ord * sys.M j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcord_pos.le hj_le
  linarith

theorem prod_M_pos (sys : ApproxBoundarySystem S B p v) : 0 < ∏ j : Fin n, sys.M j :=
  Finset.prod_pos fun j _ => sys.M_pos j

theorem cl_iii_b_symm (sys : ApproxBoundarySystem S B p v) {i j : Fin n}
    (hi : v - 1 ≤ i.val) (hj : v - 1 ≤ j.val) :
    sys.M i = sys.M j := by
  rw [sys.cl_iii_b i hi, sys.cl_iii_b j hj]

/-- `sys.ψ` is a global biholomorphism of `ℂⁿ` (`Catlin.IsBiholomorphOn`). -/
theorem isBiholomorphOn_ψ (sys : ApproxBoundarySystem S B p v) :
    Catlin.IsBiholomorphOn sys.ψ Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, sys.cl_ii_hol_ψ.differentiableOn, Set.mapsTo_univ _ _,
    sys.ψInv, sys.cl_ii_hol_ψInv.differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => sys.cl_ii_leftInv w, fun z _ => sys.cl_ii_rightInv z⟩

private theorem fderiv_cplx_R1_zero (sys : ApproxBoundarySystem S B p v) :
    fderiv ℝ (cplx sys.R₁) 0 = 0 := by
  have hd : DifferentiableAt ℝ sys.R₁ 0 :=
    (sys.cl_v_smooth.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
      (by simp)
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
  change fderiv ℝ (cplx sys.R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ sys.R₁ 0) at hcomp
  rw [hcomp, sys.cl_v_dzero]
  ext w
  simp

theorem dz_R1_zero (sys : ApproxBoundarySystem S B p v) (j : Fin n) :
    dz j (cplx sys.R₁) 0 = 0 := by
  simp [dz, dzDir, sys.fderiv_cplx_R1_zero]

theorem dzbar_R1_zero (sys : ApproxBoundarySystem S B p v) (j : Fin n) :
    dzbar j (cplx sys.R₁) 0 = 0 := by
  simp [dzbar, dzbarDir, sys.fderiv_cplx_R1_zero]

/-- Equivalent single-bar multi-index form `wirt α (unitMidx j) (cplx R₁) 0 = 0` of clause (v-c). -/
theorem cl_v_c_unitMidx (sys : ApproxBoundarySystem S B p v) (j : Fin n) (α : Fin n → ℕ)
    (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) (hα : midxAbs α ≤ S.T - 1)
    (hzero : ∀ i : Fin n, i ≤ j → α i = 0) :
    wirt α (unitMidx j) (cplx sys.R₁) 0 = 0 := by
  rw [wirt_single_bar_eq]
  exact sys.cl_v_c j α hj1 hjp hα hzero

/-- Pointwise bound `|r_1(z)| ≤ C_0 + n + 2` on `𝔻ⁿ` (the order-`0` case of
`c87:aux:W7a-derivative-bounds`, certifying `BddAbove` in clause (iv)). -/
theorem abs_r1_le_on_unitPolydisc (sys : ApproxBoundarySystem S B p v) {z : Cn n}
    (hz : z ∈ unitPolydisc n) :
    |sys.r1 z| ≤ B.C 0 + (n : ℝ) + 2 := by
  have heq := sys.cl_v_eq z hz
  change |sys.rSys ⟨0, S.n_pos⟩ z| ≤ _
  rw [heq]
  have h1 : |2 * (z ⟨0, S.n_pos⟩).re| ≤ 2 := by
    have hlt : ‖z ⟨0, S.n_pos⟩‖ < 1 := hz ⟨0, S.n_pos⟩
    have hre : |(z ⟨0, S.n_pos⟩).re| ≤ ‖z ⟨0, S.n_pos⟩‖ := Complex.abs_re_le_norm _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2 : |(∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)| ≤ (n : ℝ) := by
    have hnn : 0 ≤ ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun k _ => by by_cases hk : 1 ≤ k.val ∧ k.val ≤ p <;> simp [hk]
    rw [abs_of_nonneg hnn]
    calc (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)
        ≤ ∑ _ : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
          · simp only [hk, and_self, ↓reduceIte]
            have hzk : ‖z k‖ < 1 := hz k
            nlinarith [norm_nonneg (z k)]
          · simp [hk]
      _ = (n : ℝ) := by simp
  have h3 : |sys.R₁ z| ≤ B.C 0 := by
    have hd := sys.cl_v_d 0 0 z hz
    simpa [wirt_zero, cplx] using hd
  have hab1 := abs_add_le
    (2 * (z ⟨0, S.n_pos⟩).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)
    (sys.R₁ z)
  have hab2 := abs_add_le
    (2 * (z ⟨0, S.n_pos⟩).re)
    (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)
  linarith

/-- The set `{|r_1(z)| : z ∈ M^q_η}` in clause (iv) is bounded above whenever `0 < η ≤ 1`
(in particular for all `0 < η ≤ δ(Λ_v⁺)^{1/(T₀+v)}`). -/
theorem bddAbove_abs_r1_tailDisc (sys : ApproxBoundarySystem S B p v) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    BddAbove ((fun z => |sys.r1 z|) '' tailDisc n S.q η) := by
  refine ⟨B.C 0 + (n : ℝ) + 2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact sys.abs_r1_le_on_unitPolydisc (tailDisc_subset_unitPolydisc hη_pos hη_le hz)

/-- Upward closure in the bound datum (`c87:aux:W7b-order` Stage 4): if `B` is dominated by `B'`,
any approximate boundary system with bound datum `B` is also one with bound datum `B'`. -/
def mono_boundDatum (sys : ApproxBoundarySystem S B p v) {B' : BoundDatum}
    (hdom : B.Dominates B') : ApproxBoundarySystem S B' p v where
  toApproxSystemData := sys.toApproxSystemData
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
    (sys.cl_iii_c i j hij).trans
      (mul_le_mul_of_nonneg_right hdom.C_ord_le (sys.M_pos j).le)
  cl_iii_d := fun i j z hz =>
    (sys.cl_iii_d i j z hz).trans
      (mul_le_mul_of_nonneg_right hdom.C_iii_le (sys.M_pos j).le)
  cl_iii_e := fun z hz =>
    ⟨(mul_le_mul_of_nonneg_right hdom.c_iii_ge sys.prod_M_pos.le).trans (sys.cl_iii_e z hz).1,
     (sys.cl_iii_e z hz).2.trans (mul_le_mul_of_nonneg_right hdom.C_iii_le sys.prod_M_pos.le)⟩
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

end ApproxBoundarySystem

/-! ### 4. Radius-`R` approximate boundary system on `R · 𝔻ⁿ` (`P_R` in `W7b`) -/

/-- Approximate boundary system on `polydiscR n R` (`P_R = R · 𝔻ⁿ` in `c87:aux:W7b-def41-reading`),
replacing `unitPolydisc n` by `polydiscR n R` in every clause of `ApproxBoundarySystem`. -/
structure ApproxBoundarySystemOnR {n : ℕ} (R : ℝ) (S : StandingData n) (B : BoundDatum)
    (p v : ℕ) extends ApproxSystemData n where
  hpv : p + 1 ≤ v
  hvn : v ≤ n
  smooth_r1 : ContDiffOn ℝ ∞ (rSys ⟨0, S.n_pos⟩) (polydiscR n R)
  smooth_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (rSys k) (polydiscR n R)
  smooth_Lk : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (L k) (polydiscR n R)
  Λ : _root_.List ℝ
  cl_i_len : Λ.length = v
  cl_i_mem : Λ ∈ GammaPrime n S.q S.T
  cl_i_two : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → i ≤ p → Λ[i]'hi = 2
  ψ : Cn n → Cn n
  ψInv : Cn n → Cn n
  κ : ℝ
  cl_ii_hol_ψ : Differentiable ℂ ψ
  cl_ii_hol_ψInv : Differentiable ℂ ψInv
  cl_ii_leftInv : Function.LeftInverse ψInv ψ
  cl_ii_rightInv : Function.RightInverse ψInv ψ
  cl_ii_origin : ψ 0 = S.z₀'
  cl_ii_mapsTo : Set.MapsTo ψ (polydiscR n R) S.U₀
  cl_ii_κ_pos : 0 < κ
  cl_ii_r1 : ∀ z ∈ polydiscR n R, rSys ⟨0, S.n_pos⟩ z = κ⁻¹ * S.r (ψ z)
  M : Fin n → ℝ
  cl_iii_a :
    Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ ∧
    ∀ j : Fin n, M j ≤ 1
  cl_iii_b : ∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩
  cl_iii_c : ∀ i j : Fin n, i ≤ j → M i ≤ B.C_ord * M j
  cl_iii_d : ∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
    ‖dz j (fun w => ψ w i) z‖ ≤ B.C_iii * M j
  cl_iii_e : ∀ z ∈ polydiscR n R,
    B.c_iii * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖ ∧
    ‖(Catlin.holJacMatrix ψ z).det‖ ≤ B.C_iii * (∏ j : Fin n, M j)
  cl_iv : v ≤ n - S.q →
    ∀ η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T Λ)) (((S.T₀ + v : ℕ) : ℝ)⁻¹)),
      η ^ (S.T₀ + v) ≤ sSup ((fun z => |rSys ⟨0, S.n_pos⟩ z|) '' tailDisc n S.q η)
  R₁ : Cn n → ℝ
  cl_v_smooth : ContDiffOn ℝ ∞ R₁ (polydiscR n R)
  cl_v_zero : R₁ 0 = 0
  cl_v_dzero : fderiv ℝ R₁ 0 = 0
  cl_v_eq : ∀ z ∈ polydiscR n R,
    rSys ⟨0, S.n_pos⟩ z =
      2 * (z ⟨0, S.n_pos⟩).re +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁ z
  cl_v_a : ∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
    wirt α 0 (cplx R₁) 0 = 0
  cl_v_b : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    dz j (dzbar j (cplx R₁)) 0 = 0
  cl_v_c : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
    midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
    wirt α 0 (dzbar j (cplx R₁)) 0 = 0
  cl_v_d : ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
    ‖wirt α β (cplx R₁) z‖ ≤ B.C (midxAbs α + midxAbs β)
  Rk : Fin n → Cn n → ℝ
  cl_vi_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (Rk k) (polydiscR n R)
  cl_vi_eq : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ polydiscR n R,
    rSys k z = 2 * (z k).re + Rk k z
  cl_vi_a : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
      (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk k)) 0 = 0
  cl_vi_b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    dz k (cplx (Rk k)) 0 = 0
  cl_vi_c : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
      ‖wirt α β (cplx (Rk k)) z‖ ≤ B.C (midxAbs α + midxAbs β)
  cl_vii : ∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
      ‖wirt α β ((L k).coeff i) z‖ ≤ B.C (midxAbs α + midxAbs β)
  cl_viii_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
    B.c_viii ≤ (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ∧
    (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ≤ B.C_viii
  cl_viii_det : ∀ z ∈ polydiscR n R,
    B.c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖ ∧
    ‖(leviSubmatrix L p (by omega) z).det‖ ≤ B.C_viii
  cl_ix_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
    ∀ z ∈ polydiscR n R, (L i).apply (cplx (rSys k)) z = 0
  cl_ix_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
    ∀ z ∈ polydiscR n R,
      CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L i)) (CVField.ofBar (L j)) z = 0
  cl_x : ∀ (α β : Fin n → ℕ), listWt Λ (α + β) < 1 →
    ‖wirt α β (cplx (rSys ⟨0, S.n_pos⟩)) 0‖ ≤
      B.C_x * Real.rpow (S.delta Λ) ((1 - listWt Λ (α + β)) / 2)
  w : Fin n → C84.Word n
  useIm : Fin n → Bool
  cl_xi_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w k).length
  cl_xi_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsRangeWord (p + 1) k.val
  cl_xi_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsOrdered
  cl_xi_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    1 ≤ (w k).countIdx k ∧
    (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((w k).countIdx μ : ℝ) / Λ.getD μ.val 0 else 0) = 1
  cl_xi_delta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    B.c_xi ≤ ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ∧
    ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ≤ B.C_xi
  cl_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ polydiscR n R,
    rSys k z = C84.realPartChoice (useIm k)
      (C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k).tail) z)

namespace ApproxBoundarySystemOnR

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Restrict a system from `polydiscR n R₂` to `polydiscR n R₁` (`R₁ ≤ R₂`). -/
def restrict {R₁ R₂ : ℝ} (sys : ApproxBoundarySystemOnR R₂ S B p v) (hR : R₁ ≤ R₂) :
    ApproxBoundarySystemOnR R₁ S B p v where
  toApproxSystemData := sys.toApproxSystemData
  hpv := sys.hpv
  hvn := sys.hvn
  smooth_r1 := sys.smooth_r1.mono (polydiscR_mono hR)
  smooth_rk := fun k hk1 hkv => (sys.smooth_rk k hk1 hkv).mono (polydiscR_mono hR)
  smooth_Lk := fun k hk1 hkv => (sys.smooth_Lk k hk1 hkv).mono (polydiscR_mono hR)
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
  cl_ii_mapsTo := sys.cl_ii_mapsTo.mono_left (polydiscR_mono hR)
  cl_ii_κ_pos := sys.cl_ii_κ_pos
  cl_ii_r1 := fun z hz => sys.cl_ii_r1 z (polydiscR_mono hR hz)
  M := sys.M
  cl_iii_a := sys.cl_iii_a
  cl_iii_b := sys.cl_iii_b
  cl_iii_c := sys.cl_iii_c
  cl_iii_d := fun i j z hz => sys.cl_iii_d i j z (polydiscR_mono hR hz)
  cl_iii_e := fun z hz => sys.cl_iii_e z (polydiscR_mono hR hz)
  cl_iv := sys.cl_iv
  R₁ := sys.R₁
  cl_v_smooth := sys.cl_v_smooth.mono (polydiscR_mono hR)
  cl_v_zero := sys.cl_v_zero
  cl_v_dzero := sys.cl_v_dzero
  cl_v_eq := fun z hz => sys.cl_v_eq z (polydiscR_mono hR hz)
  cl_v_a := sys.cl_v_a
  cl_v_b := sys.cl_v_b
  cl_v_c := sys.cl_v_c
  cl_v_d := fun α β z hz => sys.cl_v_d α β z (polydiscR_mono hR hz)
  Rk := sys.Rk
  cl_vi_smooth := fun k hk1 hkv => (sys.cl_vi_smooth k hk1 hkv).mono (polydiscR_mono hR)
  cl_vi_eq := fun k hk1 hkv z hz => sys.cl_vi_eq k hk1 hkv z (polydiscR_mono hR hz)
  cl_vi_a := sys.cl_vi_a
  cl_vi_b := sys.cl_vi_b
  cl_vi_c := fun k hk1 hkv α β z hz => sys.cl_vi_c k hk1 hkv α β z (polydiscR_mono hR hz)
  cl_vii := fun k i hk1 hkv α β z hz => sys.cl_vii k i hk1 hkv α β z (polydiscR_mono hR hz)
  cl_viii_levi := fun k hk1 hkp z hz => sys.cl_viii_levi k hk1 hkp z (polydiscR_mono hR hz)
  cl_viii_det := fun z hz => sys.cl_viii_det z (polydiscR_mono hR hz)
  cl_ix_tang := fun i k hi1 hiv hk hlt z hz =>
    sys.cl_ix_tang i k hi1 hiv hk hlt z (polydiscR_mono hR hz)
  cl_ix_orth := fun i j hj1 hjp hi1 hiv hne z hz =>
    sys.cl_ix_orth i j hj1 hjp hi1 hiv hne z (polydiscR_mono hR hz)
  cl_x := sys.cl_x
  w := sys.w
  useIm := sys.useIm
  cl_xi_len := sys.cl_xi_len
  cl_xi_alpha := sys.cl_xi_alpha
  cl_xi_beta := sys.cl_xi_beta
  cl_xi_gamma := sys.cl_xi_gamma
  cl_xi_delta := sys.cl_xi_delta
  cl_xii := fun k hk1 hkv z hz => sys.cl_xii k hk1 hkv z (polydiscR_mono hR hz)

/-- Restrict a system on `P_R` (`1 ≤ R`) to `ApproxBoundarySystem` on `𝔻ⁿ`
(`c87:aux:W7b-def41-reading`: "restricting to `𝔻ⁿ` gives a system in the sense of Definition 4.1
with the same bound datum"). -/
def toApproxBoundarySystem {R : ℝ} (sys : ApproxBoundarySystemOnR R S B p v) (hR : 1 ≤ R) :
    ApproxBoundarySystem S B p v := by
  let s1 := sys.restrict hR
  exact
    { toApproxSystemData := s1.toApproxSystemData
      hpv := s1.hpv
      hvn := s1.hvn
      smooth_r1 := s1.smooth_r1
      smooth_rk := s1.smooth_rk
      smooth_Lk := s1.smooth_Lk
      Λ := s1.Λ
      cl_i_len := s1.cl_i_len
      cl_i_mem := s1.cl_i_mem
      cl_i_two := s1.cl_i_two
      ψ := s1.ψ
      ψInv := s1.ψInv
      κ := s1.κ
      cl_ii_hol_ψ := s1.cl_ii_hol_ψ
      cl_ii_hol_ψInv := s1.cl_ii_hol_ψInv
      cl_ii_leftInv := s1.cl_ii_leftInv
      cl_ii_rightInv := s1.cl_ii_rightInv
      cl_ii_origin := s1.cl_ii_origin
      cl_ii_mapsTo := s1.cl_ii_mapsTo
      cl_ii_κ_pos := s1.cl_ii_κ_pos
      cl_ii_r1 := s1.cl_ii_r1
      M := s1.M
      cl_iii_a := s1.cl_iii_a
      cl_iii_b := s1.cl_iii_b
      cl_iii_c := s1.cl_iii_c
      cl_iii_d := s1.cl_iii_d
      cl_iii_e := s1.cl_iii_e
      cl_iv := s1.cl_iv
      R₁ := s1.R₁
      cl_v_smooth := s1.cl_v_smooth
      cl_v_zero := s1.cl_v_zero
      cl_v_dzero := s1.cl_v_dzero
      cl_v_eq := s1.cl_v_eq
      cl_v_a := s1.cl_v_a
      cl_v_b := s1.cl_v_b
      cl_v_c := s1.cl_v_c
      cl_v_d := s1.cl_v_d
      Rk := s1.Rk
      cl_vi_smooth := s1.cl_vi_smooth
      cl_vi_eq := s1.cl_vi_eq
      cl_vi_a := s1.cl_vi_a
      cl_vi_b := s1.cl_vi_b
      cl_vi_c := s1.cl_vi_c
      cl_vii := s1.cl_vii
      cl_viii_levi := s1.cl_viii_levi
      cl_viii_det := s1.cl_viii_det
      cl_ix_tang := s1.cl_ix_tang
      cl_ix_orth := s1.cl_ix_orth
      cl_x := s1.cl_x
      w := s1.w
      useIm := s1.useIm
      cl_xi_len := s1.cl_xi_len
      cl_xi_alpha := s1.cl_xi_alpha
      cl_xi_beta := s1.cl_xi_beta
      cl_xi_gamma := s1.cl_xi_gamma
      cl_xi_delta := s1.cl_xi_delta
      cl_xii := s1.cl_xii }

end ApproxBoundarySystemOnR

/-- View an `ApproxBoundarySystem` on `𝔻ⁿ` as an `ApproxBoundarySystemOnR 1`. -/
def ApproxBoundarySystem.toOnROne {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v) : ApproxBoundarySystemOnR 1 S B p v where
  toApproxSystemData := sys.toApproxSystemData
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
  cl_iii_c := sys.cl_iii_c
  cl_iii_d := sys.cl_iii_d
  cl_iii_e := sys.cl_iii_e
  cl_iv := sys.cl_iv
  R₁ := sys.R₁
  cl_v_smooth := sys.cl_v_smooth
  cl_v_zero := sys.cl_v_zero
  cl_v_dzero := sys.cl_v_dzero
  cl_v_eq := sys.cl_v_eq
  cl_v_a := sys.cl_v_a
  cl_v_b := sys.cl_v_b
  cl_v_c := sys.cl_v_c
  cl_v_d := sys.cl_v_d
  Rk := sys.Rk
  cl_vi_smooth := sys.cl_vi_smooth
  cl_vi_eq := sys.cl_vi_eq
  cl_vi_a := sys.cl_vi_a
  cl_vi_b := sys.cl_vi_b
  cl_vi_c := sys.cl_vi_c
  cl_vii := sys.cl_vii
  cl_viii_levi := sys.cl_viii_levi
  cl_viii_det := sys.cl_viii_det
  cl_ix_tang := sys.cl_ix_tang
  cl_ix_orth := sys.cl_ix_orth
  cl_x := sys.cl_x
  w := sys.w
  useIm := sys.useIm
  cl_xi_len := sys.cl_xi_len
  cl_xi_alpha := sys.cl_xi_alpha
  cl_xi_beta := sys.cl_xi_beta
  cl_xi_gamma := sys.cl_xi_gamma
  cl_xi_delta := sys.cl_xi_delta
  cl_xii := sys.cl_xii

end Catlin.C87
