import Catlin.C87.W6a.Setting

/-!
# Catlin.C87.W6a.PlaneChart

Grassmannian graph chart `a ↦ S_a ∈ Gr(n - q + 1, n)`, coordinate projections `π(z) = z'` and
`z''`, kernel subspace `L_q = {z' = 0}`, complement `Q = span(e_1, …, e_{q-1})`, and projective
ratio coordinates `κ(z) = z / z_q = (t(z), 1, u(z))` (blueprint definition `c87:def:W6-plane-chart`;
Catlin 1987, p. 142).

* `Nq n q = (q - 1) * (n + 1 - q)`: parameter dimension (`0` when `q ≤ 1` or `q > n + 1`).
* `planeSubspace a` (`Submodule ℂ (Cn n)`) and `Catlin.C87.W6.planeChart hq a : Gr (n + 1 - q) n`.
* `projFirst q` (`π(z) = z'`), `projRest q` (`z''`), `combineCoords`, `coordSubspaceQ`,
  `coordKernelLq` (`L_q = {z' = 0}`), `kappa`, `kappaT`, `kappaU`, `joinTU`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- Parameter space complex dimension `N_q := (q - 1)(n - q + 1)` (`0` if `q ≤ 1` or `q > n + 1`). -/
abbrev Nq (n q : ℕ) : ℕ := (q - 1) * (n + 1 - q)

/-- Read entry `a_{i,j}` (`0 ≤ i < q - 1`, `0 ≤ j < n + 1 - q`, corresponding to blueprint indices
`1 ≤ i ≤ q - 1` and `q ≤ j ≤ n`) from `a ∈ ℂ^{N_q}`. -/
def planeCoeff {n q : ℕ} (a : Cn (Nq n q)) (i : Fin (q - 1)) (j : Fin (n + 1 - q)) : ℂ :=
  a (finProdFinEquiv (i, j))

/-- Assemble `a ∈ ℂ^{N_q}` from a matrix `M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ`. -/
def planeParamOfMatrix {n q : ℕ} (M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ) : Cn (Nq n q) :=
  Cn.mk fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem planeCoeff_planeParamOfMatrix {n q : ℕ}
    (M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ) (i : Fin (q - 1)) (j : Fin (n + 1 - q)) :
    planeCoeff (planeParamOfMatrix M) i j = M i j := by
  simp only [planeCoeff, planeParamOfMatrix, Cn.mk_apply, Equiv.symm_apply_apply]

/-- Graph linear map `ℂ^{n - q + 1} →ₗ[ℂ] ℂⁿ` sending `w` to `(∑_j a_{ij} w_j, w)` when `q ≤ n`
(`0` if `q > n`). -/
noncomputable def planeEmbed {n q : ℕ} (a : Cn (Nq n q)) : Cn (n + 1 - q) →ₗ[ℂ] Cn n where
  toFun w :=
    if hqn : q ≤ n then
      Cn.mk fun k : Fin n =>
        if hk : k.val < q - 1 then
          ∑ j : Fin (n + 1 - q), planeCoeff a ⟨k.val, hk⟩ j * w j
        else
          w ⟨k.val - (q - 1), by omega⟩
    else 0
  map_add' w₁ w₂ := by
    by_cases hqn : q ≤ n
    · apply Cn.ext
      intro k
      simp only [hqn, ↓reduceDIte, Cn.mk_apply, PiLp.add_apply]
      split_ifs with hk
      · simp [mul_add, Finset.sum_add_distrib]
      · rfl
    · simp [hqn]
  map_smul' c w := by
    by_cases hqn : q ≤ n
    · apply Cn.ext
      intro k
      simp only [hqn, ↓reduceDIte, Cn.mk_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs with hk
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rfl
    · simp [hqn]

theorem planeEmbed_injective {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q)) :
    Function.Injective (planeEmbed a) := by
  intro w₁ w₂ h
  apply Cn.ext
  intro j
  have hk := congrArg (fun z : Cn n => z ⟨q - 1 + j.val, by omega⟩) h
  have hlt : ¬ (q - 1 + j.val < q - 1) := by omega
  have hsub : q - 1 + j.val - (q - 1) = j.val := by omega
  simpa [planeEmbed, hqn, hlt, hsub] using hk

/-- Underlying complex subspace `S_a ≤ ℂⁿ` of `planeChart` (`⊥` if `q = 0` or `q > n`). -/
noncomputable def planeSubspace {n q : ℕ} (a : Cn (Nq n q)) : Submodule ℂ (Cn n) :=
  if 1 ≤ q ∧ q ≤ n then LinearMap.range (planeEmbed a) else ⊥

theorem mem_planeSubspace_iff {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q))
    (z : Cn n) :
    z ∈ planeSubspace a ↔
      ∀ i : Fin (q - 1), z ⟨i.val, by omega⟩ =
        ∑ j : Fin (n + 1 - q), planeCoeff a i j * z ⟨q - 1 + j.val, by omega⟩ := by
  have hps : planeSubspace a = LinearMap.range (planeEmbed a) := by
    simp [planeSubspace, hq1, hqn]
  rw [hps, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩ i
    have hi : i.val < q - 1 := i.isLt
    simp only [planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply, hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ¬ (q - 1 + j.val < q - 1) := by omega
    have hsub : q - 1 + j.val - (q - 1) = j.val := by omega
    simp [hj, hsub]
  · intro hz
    refine ⟨Cn.mk fun j : Fin (n + 1 - q) => z ⟨q - 1 + j.val, by omega⟩, ?_⟩
    apply Cn.ext
    intro k
    simp only [planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply]
    split_ifs with hk
    · exact (hz ⟨k.val, hk⟩).symm
    · have hidx : (⟨q - 1 + (k.val - (q - 1)), by omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp only; omega
      exact congrArg (fun idx : Fin n => z idx) hidx

theorem finrank_planeSubspace {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q)) :
    Module.finrank ℂ (planeSubspace a) = n + 1 - q := by
  have hps : planeSubspace a = LinearMap.range (planeEmbed a) := by
    simp [planeSubspace, hq1, hqn]
  rw [hps, LinearMap.finrank_range_of_inj (planeEmbed_injective hq1 hqn a)]
  simp [Cn]

/-- [c87:def:W6-plane-chart] Grassmannian graph chart `χ : a ↦ S_a ∈ Gr(n - q + 1, n)` for `1 ≤ q`:
for `1 ≤ q ≤ n`, `S_a = {z ∈ ℂⁿ : z_i = ∑_{j=q}^n a_{ij} z_j, 1 ≤ i ≤ q - 1}` (returning `⊥ ∈ Gr 0 n`
when `q > n`, where `n + 1 - q = 0`). -/
noncomputable def planeChart {n q : ℕ} (hq : 1 ≤ q) (a : Cn (Nq n q)) : Gr (n + 1 - q) n :=
  if hqn : q ≤ n then
    ⟨planeSubspace a, finrank_planeSubspace hq hqn a⟩
  else
    { subspace := ⊥
      finrank_eq := by
        have h0 : n + 1 - q = 0 := by omega
        simp [h0] }

/-! ### Coordinate projections `z'`, `z''`, subspaces `Q`, `L_q`, and ratio map `κ` -/

/-- Projection `π : ℂⁿ →L[ℂ] ℂ^q` onto the first `q` coordinates `z' = (z_1, …, z_q)` (padded with
`0` if `i ≥ n`). -/
noncomputable def projFirst (q : ℕ) {n : ℕ} : Cn n →L[ℂ] Cn q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun i : Fin q => if h : i.val < n then z ⟨i.val, h⟩ else 0
      map_add' := fun _ _ => by
        apply Cn.ext; intro i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by
        apply Cn.ext; intro i; simp only [PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> simp }

/-- Projection `ℂⁿ →L[ℂ] ℂ^{n - q}` onto the last `n - q` coordinates `z'' = (z_{q+1}, …, z_n)`. -/
noncomputable def projRest (q : ℕ) {n : ℕ} : Cn n →L[ℂ] Cn (n - q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun j : Fin (n - q) => z ⟨q + j.val, by omega⟩
      map_add' := fun _ _ => by apply Cn.ext; intro j; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro j; simp }

/-- Combine `z' ∈ ℂ^q` and `z'' ∈ ℂ^{n - q}` into `(z', z'') ∈ ℂⁿ` (reads the first `n` entries of
`z'` if `q > n`). -/
def combineCoords {n q : ℕ} (z' : Cn q) (z'' : Cn (n - q)) : Cn n :=
  Cn.mk fun k : Fin n =>
    if hk : k.val < q then z' ⟨k.val, hk⟩ else z'' ⟨k.val - q, by omega⟩

/-- Coordinate subspace `Q = span(e_1, …, e_{q-1}) = {z ∈ ℂⁿ : z_k = 0 for all k ≥ q - 1}`
(0-based). -/
def coordSubspaceQ (n q : ℕ) : Submodule ℂ (Cn n) where
  carrier := {z : Cn n | ∀ k : Fin n, q - 1 ≤ k.val → z k = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx k hk := by simp [hx k hk]

/-- Kernel coordinate subspace `L_q = {z ∈ ℂⁿ : π(z) = z' = 0}` (`c87:def:W6-admissible`). -/
noncomputable def coordKernelLq (n q : ℕ) : Submodule ℂ (Cn n) :=
  LinearMap.ker (projFirst q (n := n)).toLinearMap

/-- Projective ratio map `κ(z) := z / z_q` (`0` when `q = 0`, `q > n`, or `z_q = 0`). -/
noncomputable def kappa {n : ℕ} (q : ℕ) (z : Cn n) : Cn n :=
  if h : 1 ≤ q ∧ q ≤ n then (z ⟨q - 1, by omega⟩)⁻¹ • z else 0

/-- First `q - 1` ratio coordinates `t(z) = (z_1 / z_q, …, z_{q-1} / z_q) ∈ ℂ^{q - 1}` (`0` if
`q = 0` or `q > n`). -/
noncomputable def kappaT {n : ℕ} (q : ℕ) (z : Cn n) : Cn (q - 1) :=
  if h : 1 ≤ q ∧ q ≤ n then
    Cn.mk fun i : Fin (q - 1) => z ⟨i.val, by omega⟩ / z ⟨q - 1, by omega⟩
  else 0

/-- Last `n - q` ratio coordinates `u(z) = (z_{q+1} / z_q, …, z_n / z_q) ∈ ℂ^{n - q}` (`0` if
`q = 0`). -/
noncomputable def kappaU {n : ℕ} (q : ℕ) (z : Cn n) : Cn (n - q) :=
  if h : 1 ≤ q ∧ q ≤ n then
    Cn.mk fun j : Fin (n - q) => z ⟨q + j.val, by omega⟩ / z ⟨q - 1, by omega⟩
  else 0

/-- Assemble `(t, s, u) ∈ ℂ^{q-1} × ℂ × ℂ^{n-q}` into a vector of `ℂⁿ` (`1 ≤ q ≤ n`; `0` otherwise). -/
def joinTU {n q : ℕ} (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) : Cn n :=
  if h : 1 ≤ q ∧ q ≤ n then
    Cn.mk fun k : Fin n =>
      if hk1 : k.val < q - 1 then t ⟨k.val, hk1⟩
      else if hk2 : k.val = q - 1 then s
      else u ⟨k.val - q, by omega⟩
  else 0

section API

@[simp] theorem coe_planeChart_of_le {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q)) :
    ((planeChart hq1 a : Gr (n + 1 - q) n) : Submodule ℂ (Cn n)) = planeSubspace a := by
  simp [planeChart, hqn]

@[simp] theorem mem_planeChart_iff {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (a : Cn (Nq n q))
    (z : Cn n) :
    z ∈ planeChart hq1 a ↔
      ∀ i : Fin (q - 1), z ⟨i.val, by omega⟩ =
        ∑ j : Fin (n + 1 - q), planeCoeff a i j * z ⟨q - 1 + j.val, by omega⟩ := by
  change z ∈ (planeChart hq1 a).subspace ↔ _
  simp [planeChart, hqn, mem_planeSubspace_iff hq1 hqn]

/-- For `q = 1` (`1 ≤ n`), `N_1 = 0` and `S_a = ℂⁿ` (`planeChart = Gr.top n`). -/
@[simp] theorem planeSubspace_one {n : ℕ} (hn : 1 ≤ n) (a : Cn (Nq n 1)) :
    planeSubspace a = ⊤ := by
  ext z
  rw [mem_planeSubspace_iff le_rfl hn]
  simp only [Submodule.mem_top, iff_true]
  intro i
  exact Fin.elim0 i

/-- Every chart plane `S_a` (`1 ≤ q ≤ n`) satisfies `S_a ∩ Q = {0}`. -/
theorem planeSubspace_inf_coordSubspaceQ {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (a : Cn (Nq n q)) : planeSubspace a ⊓ coordSubspaceQ n q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z ⟨hzS, hzQ⟩
  rw [SetLike.mem_coe, mem_planeSubspace_iff hq1 hqn] at hzS
  apply Cn.ext
  intro k
  by_cases hk : k.val < q - 1
  · have hzk := hzS ⟨k.val, hk⟩
    have hzero_tail : ∀ j : Fin (n + 1 - q), z ⟨q - 1 + j.val, by omega⟩ = 0 := fun j =>
      hzQ ⟨q - 1 + j.val, by omega⟩ (Nat.le_add_right (q - 1) j.val)
    simp only [hzero_tail, mul_zero, Finset.sum_const_zero] at hzk
    simpa using hzk
  · exact hzQ k (by omega)

@[simp] theorem mem_coordKernelLq_iff {n q : ℕ} (z : Cn n) :
    z ∈ coordKernelLq n q ↔ ∀ k : Fin n, k.val < q → z k = 0 := by
  simp only [coordKernelLq, LinearMap.mem_ker]
  constructor
  · intro hz k hk
    have hi := congrArg (fun w : Cn q => w ⟨k.val, hk⟩) hz
    simpa [projFirst, k.isLt] using hi
  · intro hz
    apply Cn.ext
    intro i
    change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = 0
    split_ifs with hi
    · exact hz ⟨i.val, hi⟩ i.isLt
    · rfl

/-- For `q = n`, `L_n = {0}` (`⊥`). -/
@[simp] theorem coordKernelLq_self (n : ℕ) : coordKernelLq n n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  rw [mem_coordKernelLq_iff] at hz
  apply Cn.ext
  intro k
  exact hz k k.isLt

@[simp] theorem combineCoords_proj {n q : ℕ} (z : Cn n) :
    combineCoords (projFirst q z) (projRest q z) = z := by
  apply Cn.ext
  intro k
  simp only [combineCoords, Cn.mk_apply]
  split_ifs with hk
  · have hlt : k.val < n := k.isLt
    simp [projFirst, hlt]
  · have hadd : q + (k.val - q) = k.val := by omega
    simp [projRest, hadd]

/-- When `1 ≤ q ≤ n` and `z_q ≠ 0`, `κ(z) = (t(z), 1, u(z))`. -/
theorem kappa_eq_joinTU {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) {z : Cn n}
    (hzq : z ⟨q - 1, by omega⟩ ≠ 0) :
    kappa q z = joinTU (kappaT q z) 1 (kappaU q z) := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  apply Cn.ext
  intro k
  have hL : kappa q z k = (z ⟨q - 1, by omega⟩)⁻¹ * z k := by
    simp [kappa, hcond]
  rw [hL]
  have hR : joinTU (kappaT q z) 1 (kappaU q z) k =
      if hk1 : k.val < q - 1 then kappaT q z ⟨k.val, hk1⟩
      else if hk2 : k.val = q - 1 then 1
      else kappaU q z ⟨k.val - q, by omega⟩ := by
    simp [joinTU, hcond]
  rw [hR]
  split_ifs with hk1 hk2
  · simp [kappaT, hcond, div_eq_inv_mul]
  · have hkeq : k = ⟨q - 1, by omega⟩ := Fin.ext hk2
    rw [hkeq, inv_mul_cancel₀ hzq]
  · have hidx : (⟨q + (k.val - q), by omega⟩ : Fin n) = k := by
      apply Fin.ext; dsimp only; omega
    simp [kappaU, hcond, hidx, div_eq_inv_mul]

end API

end Catlin.C87.W6
