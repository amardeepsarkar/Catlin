import Catlin.C87.W8a.Setting
import Catlin.C87.W7a1.ApproxBoundarySystem
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.C87.W8a.LWData

Local weight data of class `K = (C_N, c_N, c_D)` at `a ∈ bΩ ∩ U₀` with scale `δ ∈ (0, 1]` and drop
set `P ⊆ bΩ` (blueprint definition `c87:aux:W8-LW-data`, Definition 33.17, Catlin 1987, §9):

* `LWClass`: constant class `K = (C_N, c_N, c_D)` with `1 ≤ C_N`, `0 < c_N ≤ 1`, `0 < c_D`, upward
  dominance `LWClass.Dominates`, and unit class `LWClass.unit`.
* `indexSetI n p d`, `maxAbsRk p d rk w`, `rhoSum p d rk w`: `0`-based index set
  `I = {k : Fin n | p + 1 ≤ k.val ∧ k.val < d}` (representing `{p + 2, …, d}`), maximum
  `max_{k ∈ I} |r_k(w)|` (`0` when `I = ∅`), and `ρ(w) = ∑_{k ∈ I} r_k(w)²`.
* `diagScale M`, `diagCLM M`, `diagMatrix M`, `ellipsoidOpen M η` (`ℰ_η`), `ellipsoidClosed M η`
  (`ℰ̄_η`), and `planeE n d` (`E = {t ∈ ℂⁿ : t_{d+1} = ⋯ = t_n = 0}`, proved of complex dimension
  `d` when `d ≤ n`).
* `LWData S K a δ P` (`[c87:aux:W8-LW-data]`): bundled local weight datum satisfying `(LW1)`–`(LW5)`.
* Complete API: smoothness of `ψ, R₁, R_k, ρ`, sign equivalences `r₁ < 0 / = 0 / ≤ 0` on `𝔻ⁿ`,
  compactness of `ℰ̄_η`, open image and holomorphic inverse of `ψ`, existential drop rule
  `drop_of_exists`, monotonicity in `P` and `K`, and explicit bounds `≤ C_N` on first, second, and
  third iterated `dz` / `dzbar` derivatives of `r₁` and `r_k` on `𝔻ⁿ`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate Topology

namespace Catlin.C87.W8

/-! ## 1. Constant class `K = (C_N, c_N, c_D)` -/

/-- Constant class `K = (C_N, c_N, c_D)` for `LWData` (`c87:aux:W8-LW-data`), with `1 ≤ C_N`,
`0 < c_N ≤ 1`, and `0 < c_D`. -/
structure LWClass where
  /-- Upper bound `C_N ≥ 1` on `M_j`, normalized Jacobian entries, and Wirtinger jets of orders `1..3`. -/
  C_N : ℝ
  /-- Lower bound `c_N ∈ (0, 1]` on `M_j / δ^{1/4}` and normalized Jacobian determinant. -/
  c_N : ℝ
  /-- Drop-threshold constant `c_D > 0` in `(LW5)`. -/
  c_D : ℝ
  one_le_C_N : 1 ≤ C_N
  c_N_pos : 0 < c_N
  c_N_le_one : c_N ≤ 1
  c_D_pos : 0 < c_D

namespace LWClass

theorem C_N_pos (K : LWClass) : 0 < K.C_N :=
  lt_of_lt_of_le zero_lt_one K.one_le_C_N

theorem c_N_le_C_N (K : LWClass) : K.c_N ≤ K.C_N :=
  K.c_N_le_one.trans K.one_le_C_N

/-- Canonical unit constant class `K = (1, 1, 1)`. -/
def unit : LWClass where
  C_N := 1
  c_N := 1
  c_D := 1
  one_le_C_N := le_rfl
  c_N_pos := zero_lt_one
  c_N_le_one := le_rfl
  c_D_pos := zero_lt_one

/-- Upward relaxation relation `Dominates K₁ K₂`: any datum of class `K₁` is also of class `K₂`
(`C_N` larger, `c_N` smaller, `c_D` larger). -/
structure Dominates (K₁ K₂ : LWClass) : Prop where
  C_N_le : K₁.C_N ≤ K₂.C_N
  c_N_ge : K₂.c_N ≤ K₁.c_N
  c_D_le : K₁.c_D ≤ K₂.c_D

theorem Dominates.refl (K : LWClass) : Dominates K K :=
  ⟨le_rfl, le_rfl, le_rfl⟩

theorem Dominates.trans {K₁ K₂ K₃ : LWClass} (h₁₂ : Dominates K₁ K₂)
    (h₂₃ : Dominates K₂ K₃) : Dominates K₁ K₃ :=
  ⟨h₁₂.C_N_le.trans h₂₃.C_N_le, h₂₃.c_N_ge.trans h₁₂.c_N_ge, h₁₂.c_D_le.trans h₂₃.c_D_le⟩

end LWClass

/-! ## 2. Auxiliary index set `I`, `max_{k ∈ I} |r_k|`, `ρ`, ellipsoids `ℰ_η`, and `d`-plane `E` -/

/-- `0`-based `Finset (Fin n)` representing `I = {p + 2, …, d}` (`p + 1 ≤ k.val < d`,
`c87:aux:W8-LW-data` `(LW1)`). -/
def indexSetI (n p d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => p + 1 ≤ k.val ∧ k.val < d

@[simp] theorem mem_indexSetI {n p d : ℕ} {k : Fin n} :
    k ∈ indexSetI n p d ↔ p + 1 ≤ k.val ∧ k.val < d := by
  simp [indexSetI]

theorem zero_notMem_indexSetI {n : ℕ} (hn : 0 < n) (p d : ℕ) :
    (⟨0, hn⟩ : Fin n) ∉ indexSetI n p d := by
  simp [mem_indexSetI]

theorem indexSetI_eq_empty_of_le {n p d : ℕ} (h : d ≤ p + 1) :
    indexSetI n p d = ∅ := by
  ext k
  simp only [mem_indexSetI, Finset.notMem_empty, iff_false]
  omega

theorem card_indexSetI {n p d : ℕ} (hd : d ≤ n) (hp : p + 1 ≤ d) :
    (indexSetI n p d).card = d - (p + 1) := by
  rw [← Fintype.card_fin (d - (p + 1))]
  change (indexSetI n p d).card = (Finset.univ : Finset (Fin (d - (p + 1)))).card
  symm
  refine Finset.card_bij (fun (i : Fin (d - (p + 1))) _ => (⟨p + 1 + i.val, by omega⟩ : Fin n))
    (fun i _ => by
      have hi := i.isLt
      rw [mem_indexSetI]
      change p + 1 ≤ p + 1 + i.val ∧ p + 1 + i.val < d
      exact ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      change p + 1 + i₁.val = p + 1 + i₂.val at hv
      omega))
    (fun k hk => ?_)
  rw [mem_indexSetI] at hk
  exact ⟨⟨k.val - (p + 1), by omega⟩, Finset.mem_univ _,
    Fin.ext (by change p + 1 + (k.val - (p + 1)) = k.val; omega)⟩

/-- Maximum `max_{k ∈ I} |r_k(w)|` (`0` when `I = ∅`, safeguarding `(LW5)` when `p = d - 1`). -/
noncomputable def maxAbsRk {n : ℕ} (p d : ℕ) (rk : Fin n → Cn n → ℝ) (w : Cn n) : ℝ :=
  if hne : (indexSetI n p d).Nonempty then
    (indexSetI n p d).sup' hne (fun k => |rk k w|)
  else 0

@[simp] theorem maxAbsRk_of_empty {n p d : ℕ} (h : d ≤ p + 1)
    (rk : Fin n → Cn n → ℝ) (w : Cn n) :
    maxAbsRk p d rk w = 0 := by
  have hemp := indexSetI_eq_empty_of_le (n := n) h
  simp [maxAbsRk, hemp]

theorem maxAbsRk_nonneg {n : ℕ} (p d : ℕ) (rk : Fin n → Cn n → ℝ) (w : Cn n) :
    0 ≤ maxAbsRk p d rk w := by
  unfold maxAbsRk
  split_ifs with hne
  · obtain ⟨k₀, hk₀⟩ := hne
    exact (abs_nonneg (rk k₀ w)).trans (Finset.le_sup' (fun k => |rk k w|) hk₀)
  · exact le_rfl

theorem abs_rk_le_maxAbsRk {n p d : ℕ} {rk : Fin n → Cn n → ℝ} {k : Fin n}
    (hk : k ∈ indexSetI n p d) (w : Cn n) :
    |rk k w| ≤ maxAbsRk p d rk w := by
  unfold maxAbsRk
  split_ifs with hne
  · exact Finset.le_sup' (fun j => |rk j w|) hk
  · exact False.elim (hne ⟨k, hk⟩)

/-- For any strictly positive threshold `c > 0`, `c ≤ max_{k ∈ I} |r_k(w)|` iff some `k ∈ I`
satisfies `c ≤ |r_k(w)|` (connecting `(LW5)` directly to `c87:thm:8.2`). -/
theorem le_maxAbsRk_iff_exists {n p d : ℕ} {rk : Fin n → Cn n → ℝ} {w : Cn n}
    {c : ℝ} (hc : 0 < c) :
    c ≤ maxAbsRk p d rk w ↔ ∃ k ∈ indexSetI n p d, c ≤ |rk k w| := by
  constructor
  · intro hle
    by_cases hne : (indexSetI n p d).Nonempty
    · simp only [maxAbsRk, hne, ↓reduceDIte] at hle
      obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j => |rk j w|)
      exact ⟨k, hk, heq ▸ hle⟩
    · simp only [maxAbsRk, hne, ↓reduceDIte] at hle
      linarith
  · rintro ⟨k, hk, hck⟩
    exact hck.trans (abs_rk_le_maxAbsRk hk w)

/-- Sum of squares `ρ(w) := ∑_{k ∈ I} r_k(w)²` (`c87:aux:W8-LW-data`, identically `0` if `I = ∅`). -/
def rhoSum {n : ℕ} (p d : ℕ) (rk : Fin n → Cn n → ℝ) (w : Cn n) : ℝ :=
  ∑ k ∈ indexSetI n p d, (rk k w) ^ 2

@[simp] theorem rhoSum_of_empty {n p d : ℕ} (h : d ≤ p + 1)
    (rk : Fin n → Cn n → ℝ) (w : Cn n) :
    rhoSum p d rk w = 0 := by
  simp [rhoSum, indexSetI_eq_empty_of_le (n := n) h]

theorem rhoSum_nonneg {n : ℕ} (p d : ℕ) (rk : Fin n → Cn n → ℝ) (w : Cn n) :
    0 ≤ rhoSum p d rk w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_rk_le_rhoSum {n p d : ℕ} {rk : Fin n → Cn n → ℝ} {k : Fin n}
    (hk : k ∈ indexSetI n p d) (w : Cn n) :
    (rk k w) ^ 2 ≤ rhoSum p d rk w := by
  unfold rhoSum
  exact Finset.single_le_sum (f := fun j => (rk j w) ^ 2) (fun _ _ => sq_nonneg _) hk

/-- Diagonal scaling `M w = (M_1 w_1, …, M_n w_n) ∈ ℂⁿ` (`c87:aux:W8-LW-data`). -/
def diagScale {n : ℕ} (M : Fin n → ℝ) (w : Cn n) : Cn n :=
  Cn.mk fun j => (M j : ℂ) * w j

/-- Diagonal matrix `diag(M_1, …, M_n) ∈ ℂ^{n × n}`. -/
def diagMatrix {n : ℕ} (M : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => (M j : ℂ)

/-- Continuous `ℂ`-linear endomorphism `w ↦ diagScale M w` on `ℂⁿ`. -/
noncomputable def diagCLM {n : ℕ} (M : Fin n → ℝ) : Cn n →L[ℂ] Cn n :=
  matrixToCLM (diagMatrix M)

@[simp] theorem diagScale_apply {n : ℕ} (M : Fin n → ℝ) (w : Cn n) (j : Fin n) :
    diagScale M w j = (M j : ℂ) * w j := rfl

@[simp] theorem diagScale_zero {n : ℕ} (M : Fin n → ℝ) :
    diagScale M 0 = 0 := by
  apply Cn.ext; intro j; simp [diagScale]

theorem diagCLM_apply_eq {n : ℕ} (M : Fin n → ℝ) (w : Cn n) :
    diagCLM M w = diagScale M w := by
  apply Cn.ext
  intro i
  rw [diagCLM, matrixToCLM_apply, diagScale_apply]
  rw [Finset.sum_eq_single i]
  · simp [diagMatrix]
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    simp [diagMatrix, Matrix.diagonal_apply_ne _ hij]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem norm_sq_diagScale {n : ℕ} (M : Fin n → ℝ) (w : Cn n) :
    ‖diagScale M w‖ ^ 2 = ∑ j : Fin n, (M j) ^ 2 * ‖w j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [diagScale, mul_pow]

/-- Open coordinate ellipsoid `ℰ_η := {w ∈ ℂⁿ : ‖M w‖ < η}` (`c87:aux:W8-LW-data`). -/
def ellipsoidOpen {n : ℕ} (M : Fin n → ℝ) (η : ℝ) : Set (Cn n) :=
  {w : Cn n | ‖diagScale M w‖ < η}

/-- Closed coordinate ellipsoid `ℰ̄_η := {w ∈ ℂⁿ : ‖M w‖ ≤ η}` (`c87:aux:W8-LW-data`). -/
def ellipsoidClosed {n : ℕ} (M : Fin n → ℝ) (η : ℝ) : Set (Cn n) :=
  {w : Cn n | ‖diagScale M w‖ ≤ η}

section EllipsoidAPI

variable {n : ℕ} (M : Fin n → ℝ)

@[simp] theorem mem_ellipsoidOpen {η : ℝ} {w : Cn n} :
    w ∈ ellipsoidOpen M η ↔ ‖diagScale M w‖ < η := Iff.rfl

@[simp] theorem mem_ellipsoidClosed {η : ℝ} {w : Cn n} :
    w ∈ ellipsoidClosed M η ↔ ‖diagScale M w‖ ≤ η := Iff.rfl

theorem ellipsoidOpen_subset_closed (η : ℝ) :
    ellipsoidOpen M η ⊆ ellipsoidClosed M η :=
  fun _ (hw : ‖diagScale M _‖ < η) => hw.le

theorem isOpen_ellipsoidOpen (η : ℝ) : IsOpen (ellipsoidOpen M η) := by
  have heq : ellipsoidOpen M η = {w : Cn n | ‖diagCLM M w‖ < η} := by
    ext w; simp [ellipsoidOpen, diagCLM_apply_eq]
  rw [heq]
  exact isOpen_lt (diagCLM M).continuous.norm continuous_const

theorem isClosed_ellipsoidClosed (η : ℝ) : IsClosed (ellipsoidClosed M η) := by
  have heq : ellipsoidClosed M η = {w : Cn n | ‖diagCLM M w‖ ≤ η} := by
    ext w; simp [ellipsoidClosed, diagCLM_apply_eq]
  rw [heq]
  exact isClosed_le (diagCLM M).continuous.norm continuous_const

theorem convex_ellipsoidOpen (η : ℝ) : Convex ℝ (ellipsoidOpen M η) := by
  have heq : ellipsoidOpen M η = (diagCLM M).restrictScalars ℝ ⁻¹' Metric.ball (0 : Cn n) η := by
    ext w; simp [ellipsoidOpen, diagCLM_apply_eq, Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact (convex_ball (0 : Cn n) η).linear_preimage ((diagCLM M).restrictScalars ℝ).toLinearMap

theorem convex_ellipsoidClosed (η : ℝ) : Convex ℝ (ellipsoidClosed M η) := by
  have heq : ellipsoidClosed M η =
      (diagCLM M).restrictScalars ℝ ⁻¹' Metric.closedBall (0 : Cn n) η := by
    ext w; simp [ellipsoidClosed, diagCLM_apply_eq, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (convex_closedBall (0 : Cn n) η).linear_preimage
    ((diagCLM M).restrictScalars ℝ).toLinearMap

theorem zero_mem_ellipsoidOpen {η : ℝ} (hη : 0 < η) :
    (0 : Cn n) ∈ ellipsoidOpen M η := by
  simpa [ellipsoidOpen] using hη

theorem zero_mem_ellipsoidClosed {η : ℝ} (hη : 0 ≤ η) :
    (0 : Cn n) ∈ ellipsoidClosed M η := by
  simpa [ellipsoidClosed] using hη

@[simp] theorem ellipsoidOpen_of_nonpos {η : ℝ} (hη : η ≤ 0) :
    ellipsoidOpen M η = ∅ := by
  ext w
  simp only [mem_ellipsoidOpen, Set.mem_empty_iff_false, iff_false]
  intro hlt
  linarith [norm_nonneg (diagScale M w)]

@[simp] theorem ellipsoidClosed_of_neg {η : ℝ} (hη : η < 0) :
    ellipsoidClosed M η = ∅ := by
  ext w
  simp only [mem_ellipsoidClosed, Set.mem_empty_iff_false, iff_false]
  intro hle
  linarith [norm_nonneg (diagScale M w)]

/-- When every `M_j > 0`, `ℰ̄_η` is compact in `ℂⁿ` (used in `c87:thm:9.1` Step 1 for `Z_λ`). -/
theorem isCompact_ellipsoidClosed {M : Fin n → ℝ} (hM : ∀ j : Fin n, 0 < M j) (η : ℝ) :
    IsCompact (ellipsoidClosed M η) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_ellipsoidClosed M η, ?_⟩
  rcases lt_or_ge η 0 with hneg | hη
  · rw [ellipsoidClosed_of_neg M hneg]
    exact Bornology.isBounded_empty
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (Metric.isBounded_closedBall (x := (0 : Cn 0)) (r := 1)).subset fun w _ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim w 0, norm_zero]
      norm_num
    · let mMin : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ M
      have hm_pos : 0 < mMin := (Finset.lt_inf'_iff _).mpr fun j _ => hM j
      have hm_le : ∀ j : Fin n, mMin ≤ M j := fun j => Finset.inf'_le M (Finset.mem_univ j)
      refine (Metric.isBounded_closedBall (x := (0 : Cn n)) (r := η / mMin)).subset fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : (mMin * ‖w‖) ^ 2 ≤ η ^ 2 := by
        calc (mMin * ‖w‖) ^ 2
            = mMin ^ 2 * ‖w‖ ^ 2 := mul_pow mMin ‖w‖ 2
          _ = ∑ j : Fin n, mMin ^ 2 * ‖w j‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          _ ≤ ∑ j : Fin n, (M j) ^ 2 * ‖w j‖ ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_pos.le (hm_le j) 2) (sq_nonneg _)
          _ = ‖diagScale M w‖ ^ 2 := (norm_sq_diagScale M w).symm
          _ ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      have hle_mul : mMin * ‖w‖ ≤ η := by
        nlinarith [mul_nonneg hm_pos.le (norm_nonneg w)]
      exact (le_div_iff₀' hm_pos).mpr hle_mul

end EllipsoidAPI

/-- Coordinate `d`-plane `E := {t ∈ ℂⁿ : t_{d+1} = ⋯ = t_n = 0}` (`0`-based `d ≤ j.val → t j = 0`,
`c87:aux:W8-LW-data`). -/
def planeE (n d : ℕ) : Submodule ℂ (Cn n) where
  carrier := {t : Cn n | ∀ j : Fin n, d ≤ j.val → t j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by simp [hx j hj, hy j hj]
  smul_mem' := fun c {x} hx j hj => by simp [hx j hj]

@[simp] theorem mem_planeE {n d : ℕ} {t : Cn n} :
    t ∈ planeE n d ↔ ∀ j : Fin n, d ≤ j.val → t j = 0 := Iff.rfl

/-- `Setting`-scoped `d`-plane `S.E = planeE n S.d` (`c87:aux:W8-LW-data`). -/
abbrev Setting.E {n : ℕ} (S : Setting n) : Submodule ℂ (Cn n) :=
  planeE n S.d

/-- Linear equivalence `ℂ^d ≃ₗ[ℂ] planeE n d` when `d ≤ n`. -/
def planeELinearEquiv {n d : ℕ} (hd : d ≤ n) : Cn d ≃ₗ[ℂ] planeE n d where
  toFun u :=
    ⟨Cn.mk fun j => if hj : j.val < d then u ⟨j.val, hj⟩ else 0,
      fun j hj => by
        have hnot : ¬ j.val < d := by omega
        simp [hnot]⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext; apply Cn.ext; intro j
    by_cases hj : j.val < d <;> simp [hj]
  map_smul' c u := by
    apply Subtype.ext; apply Cn.ext; intro j
    by_cases hj : j.val < d <;> simp [hj]
  invFun t := Cn.mk fun i : Fin d => t.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩
  left_inv u := by
    apply Cn.ext; intro i
    simp [i.isLt]
  right_inv t := by
    apply Subtype.ext; apply Cn.ext; intro j
    by_cases hj : j.val < d
    · simp [hj]
    · have hge : d ≤ j.val := Nat.le_of_not_lt hj
      simp [hj, t.2 j hge]

theorem finrank_planeE {n d : ℕ} (hd : d ≤ n) :
    Module.finrank ℂ (planeE n d) = d := by
  rw [← (planeELinearEquiv hd).finrank_eq,
    (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).finrank_eq, Module.finrank_fin_fun]

theorem Setting.finrank_E {n : ℕ} (S : Setting n) :
    Module.finrank ℂ S.E = S.d :=
  finrank_planeE S.d_le_n

/-! ## 3. Primary definition `Catlin.C87.W8.LWData` (`c87:aux:W8-LW-data`) -/

/-- [c87:aux:W8-LW-data] A local weight datum of class `K = (C_N, c_N, c_D)` at `a ∈ bΩ ∩ U₀` with
scale `δ ∈ (0, 1]` and drop set `P ⊆ bΩ` in a W8 `Setting`, bundling `(LW1)`–`(LW5)`
(Definition 33.17, Catlin 1987, §9). -/
structure LWData {n : ℕ} (S : Setting n) (K : LWClass) (a : Cn n) (δ : ℝ)
    (P : Set (Cn n)) where
  /-- Base point `a ∈ bΩ`. -/
  a_mem_frontier : a ∈ frontier S.Ω
  /-- Base point `a ∈ U₀`. -/
  a_mem_U₀ : a ∈ S.U₀
  /-- Scale positivity `0 < δ`. -/
  δ_pos : 0 < δ
  /-- Scale upper bound `δ ≤ 1`. -/
  δ_le_one : δ ≤ 1
  /-- Drop set inclusion `P ⊆ bΩ`. -/
  P_sub_frontier : P ⊆ frontier S.Ω
  /-- `(LW1)` Levi rank `p` (`0 ≤ p ≤ d - 1`). -/
  p : ℕ
  /-- `(LW1)` Upper bound `p ≤ d - 1` (`d = n - q + 1`). -/
  hp : p ≤ S.d - 1
  /-- `(LW2)` Normalized coordinate map `ψ : ℂⁿ → ℂⁿ` (restricted to `𝔻ⁿ`). -/
  ψ : Cn n → Cn n
  /-- `(LW2)` `ψ` is holomorphic on the open unit polydisc `𝔻ⁿ`. -/
  hol_ψ : DifferentiableOn ℂ ψ (unitPolydisc n)
  /-- `(LW2)` `ψ` is injective on `𝔻ⁿ`. -/
  injOn_ψ : Set.InjOn ψ (unitPolydisc n)
  /-- `(LW2)` `ψ(𝔻ⁿ) ⊆ U₀`. -/
  mapsTo_ψ : Set.MapsTo ψ (unitPolydisc n) S.U₀
  /-- `(LW2)` `det Dψ(w) ≠ 0` on `𝔻ⁿ`. -/
  det_ne_zero : ∀ w ∈ unitPolydisc n, (Catlin.holJacMatrix ψ w).det ≠ 0
  /-- `(LW2)` `ψ(0) = a`. -/
  ψ_zero : ψ 0 = a
  /-- `(LW3)` Coordinate scale numbers `M_1, …, M_n`. -/
  M : Fin n → ℝ
  /-- `(LW3)` `c_N δ^{1/4} ≤ M_j` for all `j`. -/
  M_lower : ∀ j : Fin n, K.c_N * Real.rpow δ ((1 : ℝ) / 4) ≤ M j
  /-- `(LW3)` `M_j ≤ C_N` for all `j`. -/
  M_upper : ∀ j : Fin n, M j ≤ K.C_N
  /-- `(LW3)` `‖∂_{w_j} ψ_i(w)‖ ≤ C_N M_j` on `𝔻ⁿ`. -/
  dz_ψ_le : ∀ (i j : Fin n), ∀ w ∈ unitPolydisc n,
    ‖dz j (fun z => ψ z i) w‖ ≤ K.C_N * M j
  /-- `(LW3)` `‖det Dψ(w)‖ ≥ c_N ∏_j M_j` on `𝔻ⁿ`. -/
  det_ge : ∀ w ∈ unitPolydisc n,
    K.c_N * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ w).det‖
  /-- `(LW4)` Primary normalized defining function `r_1 : ℂⁿ → ℝ`. -/
  r₁ : Cn n → ℝ
  /-- `(LW4)` Auxiliary real functions `r_k : ℂⁿ → ℝ` (`k ∈ I`, `0`-based `p + 1 ≤ k.val < d`). -/
  rk : Fin n → Cn n → ℝ
  /-- `(LW4)` Positive smooth multiplier `h_ψ : ℂⁿ → ℝ` on `𝔻ⁿ`. -/
  h_ψ : Cn n → ℝ
  /-- `(LW4)` Remainder `R_1 : ℂⁿ → ℝ` of `r_1`. -/
  R₁ : Cn n → ℝ
  /-- `(LW4)` Remainders `R_k : ℂⁿ → ℝ` of `r_k` (`k ∈ I`). -/
  Rk : Fin n → Cn n → ℝ
  /-- `(LW4)` `r_1 ∈ C^∞(𝔻ⁿ)`. -/
  smooth_r₁ : ContDiffOn ℝ ∞ r₁ (unitPolydisc n)
  /-- `(LW4)` `r_k ∈ C^∞(𝔻ⁿ)` for `k ∈ I` (`p + 1 ≤ k.val < d`). -/
  smooth_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < S.d →
    ContDiffOn ℝ ∞ (rk k) (unitPolydisc n)
  /-- `(LW4)` `h_ψ ∈ C^∞(𝔻ⁿ)`. -/
  smooth_h_ψ : ContDiffOn ℝ ∞ h_ψ (unitPolydisc n)
  /-- `(LW4)` `h_ψ > 0` on `𝔻ⁿ`. -/
  h_ψ_pos : ∀ w ∈ unitPolydisc n, 0 < h_ψ w
  /-- `(LW4)` `r_1 = h_ψ · (r ∘ ψ)` on `𝔻ⁿ`. -/
  r₁_eq_mul : ∀ w ∈ unitPolydisc n, r₁ w = h_ψ w * S.r (ψ w)
  /-- `(LW4)` All Wirtinger derivatives of orders `1, 2, 3` of `r_1` are bounded by `C_N` on `𝔻ⁿ`. -/
  wirt_r₁_le : ∀ (α β : Fin n → ℕ),
    1 ≤ midxAbs α + midxAbs β → midxAbs α + midxAbs β ≤ 3 →
    ∀ w ∈ unitPolydisc n, ‖wirt α β (cplx r₁) w‖ ≤ K.C_N
  /-- `(LW4)` All Wirtinger derivatives of orders `1, 2, 3` of `r_k` (`k ∈ I`) are bounded by
  `C_N` on `𝔻ⁿ`. -/
  wirt_rk_le : ∀ k : Fin n, p + 1 ≤ k.val → k.val < S.d →
    ∀ (α β : Fin n → ℕ),
      1 ≤ midxAbs α + midxAbs β → midxAbs α + midxAbs β ≤ 3 →
      ∀ w ∈ unitPolydisc n, ‖wirt α β (cplx (rk k)) w‖ ≤ K.C_N
  /-- `(LW4)` `r_1(w) = 2 Re w_1 + ∑_{j=2}^{p+1} ‖w_j‖² + R_1(w)` on `𝔻ⁿ`. -/
  r₁_decomp : ∀ w ∈ unitPolydisc n,
    r₁ w = 2 * (w ⟨0, S.n_pos⟩).re +
      (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then ‖w j‖ ^ 2 else 0) + R₁ w
  /-- `(LW4)` `R_1(0) = 0`. -/
  R₁_zero : R₁ 0 = 0
  /-- `(LW4)` `∂_{w_j} R_1(0) = 0` for `1 ≤ j ≤ n`. -/
  dz_R₁_zero : ∀ j : Fin n, dz j (cplx R₁) 0 = 0
  /-- `(LW4)` `∂_{w_k} ∂_{w̄_j} R_1(0) = 0` whenever `2 ≤ j ≤ p + 1` and `j ≤ k ≤ n`. -/
  dz_dzbar_R₁_zero : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → j ≤ k →
    dz k (dzbar j (cplx R₁)) 0 = 0
  /-- `(LW4)` `r_k(w) = 2 Re w_k + R_k(w)` on `𝔻ⁿ` for `k ∈ I`. -/
  rk_decomp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < S.d → ∀ w ∈ unitPolydisc n,
    rk k w = 2 * (w k).re + Rk k w
  /-- `(LW4)` `∂_{w_j} R_k(0) = 0` for `k ∈ I` and `k ≤ j ≤ n`. -/
  dz_Rk_zero : ∀ (k j : Fin n), p + 1 ≤ k.val → k.val < S.d → k ≤ j →
    dz j (cplx (Rk k)) 0 = 0
  /-- `(LW5)` Drop condition: if `w' ∈ 𝔻ⁿ`, `ψ(w') ∈ bΩ`, `‖ψ(w') - a‖ < δ^{1/2}`, and
  `max_{k ∈ I} |r_k(w')| ≥ c_D δ^4`, then `ψ(w') ∈ P`. -/
  drop : ∀ w' ∈ unitPolydisc n,
    ψ w' ∈ frontier S.Ω →
    ‖ψ w' - a‖ < Real.rpow δ ((1 : ℝ) / 2) →
    K.c_D * δ ^ 4 ≤ maxAbsRk p S.d rk w' →
    ψ w' ∈ P

/-! ## 4. Derived API for `LWData` -/

namespace LWData

variable {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}

/-- Index set `I := {p + 2, …, d}` (`0`-based `Finset (Fin n)`) of `D` (`c87:aux:W8-LW-data`). -/
def I (D : LWData S K a δ P) : Finset (Fin n) :=
  indexSetI n D.p S.d

/-- Cardinality `m := |I|` (`c87:aux:W8-LW-data`). -/
def m (D : LWData S K a δ P) : ℕ :=
  D.I.card

/-- Diagonal scaling `M w` of `D`. -/
def Mw (D : LWData S K a δ P) (w : Cn n) : Cn n :=
  diagScale D.M w

/-- Open ellipsoid `ℰ_η = {w : ‖M w‖ < η}` of `D`. -/
def ellipsoid (D : LWData S K a δ P) (η : ℝ) : Set (Cn n) :=
  ellipsoidOpen D.M η

/-- Closed ellipsoid `ℰ̄_η = {w : ‖M w‖ ≤ η}` of `D`. -/
def ellipsoidClosed (D : LWData S K a δ P) (η : ℝ) : Set (Cn n) :=
  W8.ellipsoidClosed D.M η

/-- Sum of squares `ρ(w) := ∑_{k ∈ I} r_k(w)²` of `D` (`c87:aux:W8-LW-data`). -/
def rho (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  rhoSum D.p S.d D.rk w

theorem p_add_one_le_d (D : LWData S K a δ P) : D.p + 1 ≤ S.d := by
  have hd := S.one_le_d
  have hp := D.hp
  omega

theorem p_lt_n (D : LWData S K a δ P) : D.p < n :=
  Nat.lt_of_lt_of_le D.p_add_one_le_d S.d_le_n

theorem m_eq (D : LWData S K a δ P) : D.m = S.d - (D.p + 1) :=
  card_indexSetI S.d_le_n D.p_add_one_le_d

theorem m_le_d (D : LWData S K a δ P) : D.m ≤ S.d := by
  rw [D.m_eq]
  omega

theorem M_pos (D : LWData S K a δ P) (j : Fin n) : 0 < D.M j := by
  have hlow := D.M_lower j
  have hpos : 0 < K.c_N * Real.rpow δ ((1 : ℝ) / 4) :=
    mul_pos K.c_N_pos (Real.rpow_pos_of_pos D.δ_pos _)
  exact lt_of_lt_of_le hpos hlow

theorem isCompact_ellipsoidClosed (D : LWData S K a δ P) (η : ℝ) :
    IsCompact (D.ellipsoidClosed η) :=
  W8.isCompact_ellipsoidClosed D.M_pos η

theorem r_a_eq_zero (D : LWData S K a δ P) : S.r a = 0 :=
  (S.mem_frontier_iff D.a_mem_U₀).mp D.a_mem_frontier

@[simp] theorem r₁_zero (D : LWData S K a δ P) : D.r₁ 0 = 0 := by
  rw [D.r₁_eq_mul 0 zero_mem_unitPolydisc, D.ψ_zero, D.r_a_eq_zero, mul_zero]

theorem r₁_neg_iff (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    D.r₁ w < 0 ↔ D.ψ w ∈ S.Ω := by
  rw [D.r₁_eq_mul w hw, mul_neg_iff]
  have hpos : 0 < D.h_ψ w := D.h_ψ_pos w hw
  have hnot : ¬ D.h_ψ w < 0 := not_lt_of_ge hpos.le
  simp only [hpos, true_and, hnot, false_and, or_false]
  exact (S.mem_Ω_iff (D.mapsTo_ψ hw)).symm

theorem r₁_eq_zero_iff (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    D.r₁ w = 0 ↔ D.ψ w ∈ frontier S.Ω := by
  rw [D.r₁_eq_mul w hw, mul_eq_zero]
  have hne : D.h_ψ w ≠ 0 := (D.h_ψ_pos w hw).ne'
  simp only [hne, false_or]
  exact (S.mem_frontier_iff (D.mapsTo_ψ hw)).symm

theorem r₁_nonpos_iff (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    D.r₁ w ≤ 0 ↔ D.ψ w ∈ closure S.Ω := by
  rw [D.r₁_eq_mul w hw, mul_nonpos_iff]
  have hpos : 0 < D.h_ψ w := D.h_ψ_pos w hw
  have hnot : ¬ D.h_ψ w ≤ 0 := not_le_of_gt hpos
  simp only [hpos.le, true_and, hnot, false_and, or_false]
  exact (S.mem_closure_iff (D.mapsTo_ψ hw)).symm

/-- `ψ` is real `C^∞` on `𝔻ⁿ` (automatic from `DifferentiableOn ℂ`). -/
theorem contDiffOn_ψ (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ D.ψ (unitPolydisc n) :=
  D.hol_ψ.contDiffOn_real isOpen_unitPolydisc le_rfl

/-- `ψ(𝔻ⁿ)` is open in `ℂⁿ` and admits a holomorphic inverse `ψ⁻¹ : ψ(𝔻ⁿ) → 𝔻ⁿ`
(`Catlin.holomorphic_injOn_inverse_function`). -/
theorem exists_holomorphic_inv (D : LWData S K a δ P) :
    IsOpen (D.ψ '' unitPolydisc n) ∧
      ∃ ψInv : Cn n → Cn n,
        DifferentiableOn ℂ ψInv (D.ψ '' unitPolydisc n) ∧
        Set.MapsTo ψInv (D.ψ '' unitPolydisc n) (unitPolydisc n) ∧
        (∀ w ∈ unitPolydisc n, ψInv (D.ψ w) = w) ∧
        (∀ z ∈ D.ψ '' unitPolydisc n, D.ψ (ψInv z) = z) := by
  have h := holomorphic_injOn_inverse_function isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero
  exact ⟨h.1, Function.invFunOn D.ψ (unitPolydisc n), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1⟩

/-- `R₁ ∈ C^∞(𝔻ⁿ)`, derived from `smooth_r₁` and `r₁_decomp` without adding extra structure fields. -/
theorem smooth_R₁ (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ D.R₁ (unitPolydisc n) := by
  have hcoord_re : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun w : Cn n => (w j).re) (unitPolydisc n) :=
    fun j => (Complex.reCLM.comp
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.contDiffOn
  have hcoord_im : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun w : Cn n => (w j).im) (unitPolydisc n) :=
    fun j => (Complex.imCLM.comp
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.contDiffOn
  have hnorm_sq : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun w : Cn n => ‖w j‖ ^ 2) (unitPolydisc n) := by
    intro j
    have heq : (fun w : Cn n => ‖w j‖ ^ 2) = fun w => (w j).re ^ 2 + (w j).im ^ 2 := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [heq]
    exact ((hcoord_re j).pow 2).add ((hcoord_im j).pow 2)
  have hquad : ContDiffOn ℝ ∞
      (fun w : Cn n => ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖w j‖ ^ 2 else 0)
      (unitPolydisc n) := by
    refine ContDiffOn.sum fun j _ => ?_
    by_cases hj : 1 ≤ j.val ∧ j.val ≤ D.p
    · simpa [hj] using hnorm_sq j
    · simp [hj, contDiffOn_const]
  have hmain : ContDiffOn ℝ ∞
      (fun w : Cn n => D.r₁ w -
        (2 * (w ⟨0, S.n_pos⟩).re +
          (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖w j‖ ^ 2 else 0)))
      (unitPolydisc n) :=
    D.smooth_r₁.sub ((contDiffOn_const.mul (hcoord_re ⟨0, S.n_pos⟩)).add hquad)
  refine hmain.congr fun w hw => ?_
  have hd := D.r₁_decomp w hw
  linarith

/-- `R_k ∈ C^∞(𝔻ⁿ)` for every `k ∈ I`, derived from `smooth_rk` and `rk_decomp`. -/
theorem smooth_Rk (D : LWData S K a δ P) {k : Fin n} (hk1 : D.p + 1 ≤ k.val)
    (hk2 : k.val < S.d) :
    ContDiffOn ℝ ∞ (D.Rk k) (unitPolydisc n) := by
  have hre : ContDiffOn ℝ ∞ (fun w : Cn n => (w k).re) (unitPolydisc n) :=
    (Complex.reCLM.comp
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.contDiffOn
  have hmain : ContDiffOn ℝ ∞ (fun w : Cn n => D.rk k w - 2 * (w k).re) (unitPolydisc n) :=
    (D.smooth_rk k hk1 hk2).sub (contDiffOn_const.mul hre)
  refine hmain.congr fun w hw => ?_
  have hd := D.rk_decomp k hk1 hk2 w hw
  linarith

/-- `ρ = ∑_{k ∈ I} r_k² ∈ C^∞(𝔻ⁿ)`. -/
theorem smooth_rho (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ D.rho (unitPolydisc n) := by
  unfold rho rhoSum
  refine ContDiffOn.sum fun k hk => ?_
  rw [mem_indexSetI] at hk
  exact (D.smooth_rk k hk.1 hk.2).pow 2

theorem rho_nonneg (D : LWData S K a δ P) (w : Cn n) : 0 ≤ D.rho w :=
  rhoSum_nonneg D.p S.d D.rk w

theorem rho_eq_zero_of_I_empty (D : LWData S K a δ P) (h : S.d ≤ D.p + 1) (w : Cn n) :
    D.rho w = 0 :=
  rhoSum_of_empty h D.rk w

/-- Existential form of `(LW5)`: if some `k ∈ I` satisfies `|r_k(w')| ≥ c_D δ^4`, then
`ψ(w') ∈ P`. -/
theorem drop_of_exists (D : LWData S K a δ P) {w' : Cn n} (hw' : w' ∈ unitPolydisc n)
    (hb : D.ψ w' ∈ frontier S.Ω) (hdist : ‖D.ψ w' - a‖ < Real.rpow δ ((1 : ℝ) / 2))
    {k : Fin n} (hk1 : D.p + 1 ≤ k.val) (hk2 : k.val < S.d)
    (hrk : K.c_D * δ ^ 4 ≤ |D.rk k w'|) :
    D.ψ w' ∈ P := by
  have hc_pos : 0 < K.c_D * δ ^ 4 := mul_pos K.c_D_pos (pow_pos D.δ_pos 4)
  apply D.drop w' hw' hb hdist
  exact (le_maxAbsRk_iff_exists hc_pos).mpr ⟨k, mem_indexSetI.mpr ⟨hk1, hk2⟩, hrk⟩

/-- Enlarging the drop set `P ⊆ P' ⊆ bΩ` preserves `LWData`. -/
def mono_P (D : LWData S K a δ P) {P' : Set (Cn n)} (hPP' : P ⊆ P')
    (hP' : P' ⊆ frontier S.Ω) : LWData S K a δ P' :=
  { D with
    P_sub_frontier := hP'
    drop := fun w' hw' hb hdist hmax => hPP' (D.drop w' hw' hb hdist hmax) }

/-- Relaxing the constant class along `LWClass.Dominates K K'` preserves `LWData`. -/
def mono_class (D : LWData S K a δ P) {K' : LWClass} (hdom : LWClass.Dominates K K') :
    LWData S K' a δ P :=
  { D with
    M_lower := fun j =>
      (mul_le_mul_of_nonneg_right hdom.c_N_ge (Real.rpow_nonneg D.δ_pos.le _)).trans (D.M_lower j)
    M_upper := fun j => (D.M_upper j).trans hdom.C_N_le
    dz_ψ_le := fun i j w hw => (D.dz_ψ_le i j w hw).trans
      (mul_le_mul_of_nonneg_right hdom.C_N_le (D.M_pos j).le)
    det_ge := fun w hw =>
      (mul_le_mul_of_nonneg_right hdom.c_N_ge
        (Finset.prod_nonneg fun j _ => (D.M_pos j).le)).trans (D.det_ge w hw)
    wirt_r₁_le := fun α β h1 h3 w hw => (D.wirt_r₁_le α β h1 h3 w hw).trans hdom.C_N_le
    wirt_rk_le := fun k hk1 hk2 α β h1 h3 w hw =>
      (D.wirt_rk_le k hk1 hk2 α β h1 h3 w hw).trans hdom.C_N_le
    drop := fun w' hw' hb hdist hmax =>
      D.drop w' hw' hb hdist
        ((mul_le_mul_of_nonneg_right hdom.c_D_le (pow_nonneg D.δ_pos.le 4)).trans hmax) }

/-! ### Explicit order-1, 2, 3 `dz` / `dzbar` bounds on `𝔻ⁿ` (for `c87:aux:W8-taylor`) -/

private theorem midxAbs_add_eq (α₁ α₂ : Fin n → ℕ) :
    midxAbs (α₁ + α₂) = midxAbs α₁ + midxAbs α₂ := by
  simp [midxAbs, Finset.sum_add_distrib]

private theorem norm_iterated_wirt_le_of_bound {f : Cn n → ℝ} {C : ℝ}
    (hsm : ContDiffOn ℝ ∞ f (unitPolydisc n))
    (hb : ∀ (α β : Fin n → ℕ), 1 ≤ midxAbs α + midxAbs β → midxAbs α + midxAbs β ≤ 3 →
      ∀ w ∈ unitPolydisc n, ‖wirt α β (cplx f) w‖ ≤ C)
    {w : Cn n} (hw : w ∈ unitPolydisc n) :
    (∀ a : Fin n, ‖dz a (cplx f) w‖ ≤ C) ∧
    (∀ a : Fin n, ‖dzbar a (cplx f) w‖ ≤ C) ∧
    (∀ a b : Fin n, ‖dz a (dzbar b (cplx f)) w‖ ≤ C) ∧
    (∀ c a : Fin n, ‖dz c (dz a (cplx f)) w‖ ≤ C) ∧
    (∀ c a : Fin n, ‖dzbar c (dz a (cplx f)) w‖ ≤ C) ∧
    (∀ c a b : Fin n, ‖dz c (dz a (dzbar b (cplx f))) w‖ ≤ C) ∧
    (∀ c a b : Fin n, ‖dzbar c (dz a (dzbar b (cplx f))) w‖ ≤ C) := by
  have hfc : ContDiffOn ℝ ∞ (cplx f) (unitPolydisc n) := hsm.cplx
  have h1 : ∀ a : Fin n, ‖dz a (cplx f) w‖ ≤ C := by
    intro a
    rw [← wirt_unitMidx_left a (cplx f)]
    exact hb (unitMidx a) 0 (by simp) (by simp) w hw
  have h1bar : ∀ a : Fin n, ‖dzbar a (cplx f) w‖ ≤ C := by
    intro a
    rw [dzbar_cplx a f w, RCLike.norm_conj]
    exact h1 a
  have h2ab : ∀ a b : Fin n, dz a (dzbar b (cplx f)) = wirt (unitMidx a) (unitMidx b) (cplx f) := by
    intro a b
    rw [wirt_single_bar_eq, wirt_unitMidx_left]
  refine ⟨h1, h1bar, fun a b => ?_, fun c a => ?_, fun c a => ?_, fun c a b => ?_, fun c a b => ?_⟩
  · rw [h2ab a b]
    exact hb (unitMidx a) (unitMidx b) (by simp) (by simp) w hw
  · have hc1 : midxAbs (Pi.single c 1) = 1 := midxAbs_unitMidx c
    rw [← wirt_unitMidx_left a (cplx f),
      dz_wirt_on c (unitMidx a) 0 hfc isOpen_unitPolydisc (by simp) hw]
    exact hb (unitMidx a + Pi.single c 1) 0
      (by rw [midxAbs_add_eq, hc1]; simp)
      (by rw [midxAbs_add_eq, hc1]; simp) w hw
  · have hc1 : midxAbs (Pi.single c 1) = 1 := midxAbs_unitMidx c
    rw [← wirt_unitMidx_left a (cplx f),
      dzbar_wirt_on c (unitMidx a) 0 hfc isOpen_unitPolydisc (by simp) hw]
    exact hb (unitMidx a) (0 + Pi.single c 1)
      (by simp [hc1]) (by simp [hc1]) w hw
  · have hc1 : midxAbs (Pi.single c 1) = 1 := midxAbs_unitMidx c
    rw [h2ab a b,
      dz_wirt_on c (unitMidx a) (unitMidx b) hfc isOpen_unitPolydisc (by simp) hw]
    exact hb (unitMidx a + Pi.single c 1) (unitMidx b)
      (by rw [midxAbs_add_eq, hc1]; simp)
      (by rw [midxAbs_add_eq, hc1]; simp) w hw
  · have hc1 : midxAbs (Pi.single c 1) = 1 := midxAbs_unitMidx c
    rw [h2ab a b,
      dzbar_wirt_on c (unitMidx a) (unitMidx b) hfc isOpen_unitPolydisc (by simp) hw]
    exact hb (unitMidx a) (unitMidx b + Pi.single c 1)
      (by rw [midxAbs_add_eq, hc1]; simp)
      (by rw [midxAbs_add_eq, hc1]; simp) w hw

theorem norm_dz_r₁_le (D : LWData S K a δ P) (a₀ : Fin n) {w : Cn n}
    (hw : w ∈ unitPolydisc n) : ‖dz a₀ (cplx D.r₁) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound D.smooth_r₁ D.wirt_r₁_le hw).1 a₀

theorem norm_dzbar_r₁_le (D : LWData S K a δ P) (a₀ : Fin n) {w : Cn n}
    (hw : w ∈ unitPolydisc n) : ‖dzbar a₀ (cplx D.r₁) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound D.smooth_r₁ D.wirt_r₁_le hw).2.1 a₀

theorem norm_dz_dzbar_r₁_le (D : LWData S K a δ P) (a₀ b₀ : Fin n) {w : Cn n}
    (hw : w ∈ unitPolydisc n) : ‖dz a₀ (dzbar b₀ (cplx D.r₁)) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound D.smooth_r₁ D.wirt_r₁_le hw).2.2.1 a₀ b₀

theorem norm_dz_dz_dzbar_r₁_le (D : LWData S K a δ P) (c₀ a₀ b₀ : Fin n) {w : Cn n}
    (hw : w ∈ unitPolydisc n) : ‖dz c₀ (dz a₀ (dzbar b₀ (cplx D.r₁))) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound D.smooth_r₁ D.wirt_r₁_le hw).2.2.2.2.2.1 c₀ a₀ b₀

theorem norm_dzbar_dz_dzbar_r₁_le (D : LWData S K a δ P) (c₀ a₀ b₀ : Fin n) {w : Cn n}
    (hw : w ∈ unitPolydisc n) : ‖dzbar c₀ (dz a₀ (dzbar b₀ (cplx D.r₁))) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound D.smooth_r₁ D.wirt_r₁_le hw).2.2.2.2.2.2 c₀ a₀ b₀

theorem norm_dz_rk_le (D : LWData S K a δ P) {k : Fin n} (hk1 : D.p + 1 ≤ k.val)
    (hk2 : k.val < S.d) (a₀ : Fin n) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    ‖dz a₀ (cplx (D.rk k)) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound (D.smooth_rk k hk1 hk2) (D.wirt_rk_le k hk1 hk2) hw).1 a₀

theorem norm_dz_dzbar_rk_le (D : LWData S K a δ P) {k : Fin n} (hk1 : D.p + 1 ≤ k.val)
    (hk2 : k.val < S.d) (a₀ b₀ : Fin n) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    ‖dz a₀ (dzbar b₀ (cplx (D.rk k))) w‖ ≤ K.C_N :=
  (norm_iterated_wirt_le_of_bound (D.smooth_rk k hk1 hk2) (D.wirt_rk_le k hk1 hk2) hw).2.2.1 a₀ b₀

end LWData

end Catlin.C87.W8
