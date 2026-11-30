import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W3a.OrbitM

/-!
# Catlin.C84.W3c.MapPhi

The polynomial automorphism `Φ : ℂⁿ → ℂⁿ` (`Catlin.C84.W3.mapPhi`, blueprint `c84:aux:W3-def-Phi`,
Catlin 1984 (7.7), p. 565) and its companion objects `Φ⁻¹`, `ℬ'_{n-1} = Φ^* ℬ_{n-1}`, `ρ_k`,
`L'_k`, `L'_n = (dΦ⁻¹) L_n`, `M' = Φ⁻¹(M)`, `V = {w : w_j = 0 (j ∉ J)}`, `R = ℂ e_{j_1}`, and
`T = M' ∩ R`.

## Index & Weight Conventions
* Complex coordinates `z_1, …, z_n` on `ℂⁿ = Cn n` are `0`-indexed by `Fin n`.
* Real coordinates `x_1, …, x_{2n}` on `ℝ^{2n} = ℂⁿ` (`z_j = x_{2j-1} + i x_{2j}`) are `0`-indexed
  by `Fin (2 * n)` via `evenCoordIdx j = 2 * j.val` (`Re z_j`) and `oddCoordIdx j = 2 * j.val + 1`
  (`Im z_j`).
* From `I = orbitIdx μ L_n ⊆ Fin (2 * n)`, the complex hull index set `J = orbitIdxJ μ L_n ⊆ Fin n`
  consists of those `j : Fin n` with `oddCoordIdx j ∈ I` (`2j ∈ I` in 1-based notation, matching
  `c84:aux:W3-J`: `I = {2j_1, …, 2j_{m-2}, 2n-1, 2n}` and `J = {j_1, …, j_{m-2}, n}`), and
  `J' = orbitIdxJPrime μ L_n = J \ {n - 1}`.
* Unbundled weight arguments `μ : Fin n → ℝ` are reciprocal weights `μ_j = 1 / λ_j` (e.g.
  `Λ.recip` for `Λ : Weight n`), matching `Core.wt`, `Hclass`, `Kmaps`, and `OrbitM`.

## Total / Junk-Value Design
* For any `J : Finset (Fin n)` and polynomial family `ftilde : Fin n → Poly (Fin n)`, `shearPhi J ftilde`
  evaluates `ftilde j` on `projSubspace J w` (`w_J`), so `shearPhiInv J ftilde` is unconditionally a
  two-sided inverse of `shearPhi J ftilde` on `ℂⁿ` with no hypotheses on `ftilde`.
* `PhiData D μ L_n` bundles a family of holomorphic polynomials `f̃_j ∈ ℋ(1/λ_j; λ_J)` (`j ∉ J`)
  satisfying `f̃_j|_N = f_j|_N` (whose existence under the codimension-one `m ≥ 3` hypotheses is
  `c84:lem:7.5` + `c84:aux:W3-CR`, bridged via `PhiData.ofSubspaceHolomorphicExt`).
* When `PhiData D μ L_n` is empty (e.g. degenerate inputs or `n = 0`), `mapPhiPoly D μ L_n` defaults
  to `0`, so `mapPhi D μ L_n = id`, `mapPhiInv D μ L_n = id`, and `mapPhi D μ L_n ∈ Kmaps μ` holds
  unconditionally for every `D`, `μ`, and `L_n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

variable {n : ℕ}

/-! ## 1. Real coordinate slots and the index sets `J`, `J'`, and `j_1` (`c84:aux:W3-J`) -/

/-- Even real coordinate index `2 * j.val` (`Re z_j`, 1-based `2j - 1`) in `Fin (2 * n)`. -/
def evenCoordIdx (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

/-- Odd real coordinate index `2 * j.val + 1` (`Im z_j`, 1-based `2j`) in `Fin (2 * n)`. -/
def oddCoordIdx (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

@[simp] theorem realCoord_evenCoordIdx (j : Fin n) (z : Cn n) :
    realCoord (evenCoordIdx j) z = (z j).re :=
  realCoord_even j z

@[simp] theorem realCoord_oddCoordIdx (j : Fin n) (z : Cn n) :
    realCoord (oddCoordIdx j) z = (z j).im :=
  realCoord_odd j z

@[simp] theorem doubledRecip_evenCoordIdx (μ : Fin n → ℝ) (j : Fin n) :
    doubledRecip μ (evenCoordIdx j) = μ j :=
  doubledRecip_even μ j

@[simp] theorem doubledRecip_oddCoordIdx (μ : Fin n → ℝ) (j : Fin n) :
    doubledRecip μ (oddCoordIdx j) = μ j :=
  doubledRecip_odd μ j

/-- Complex coordinate index set `J ⊆ Fin n` extracted from a real index set `I ⊆ Fin (2 * n)`:
`j ∈ J` iff `oddCoordIdx j ∈ I` (`2j ∈ I` in 1-based coordinates, `c84:aux:W3-J`). -/
def hullIdxOf (I : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => oddCoordIdx j ∈ I

@[simp] theorem mem_hullIdxOf_iff {I : Finset (Fin (2 * n))} {j : Fin n} :
    j ∈ hullIdxOf I ↔ oddCoordIdx j ∈ I := by
  simp [hullIdxOf]

/-- Complex coordinate index set `J = {j_1, …, j_{m-2}, n} ⊆ Fin n` of the orbit manifold
(`c84:aux:W3-J`, `c84:aux:W3-def-Phi`). -/
noncomputable def orbitIdxJ (μ : Fin n → ℝ) (L_n : VField n) : Finset (Fin n) :=
  hullIdxOf (orbitIdx μ L_n)

/-- Punctured index set `J' = J \ {n} ⊆ Fin n` (`0`-based `J.erase ⟨n - 1, _⟩`, `c84:aux:W3-J`). -/
noncomputable def orbitIdxJPrime (μ : Fin n → ℝ) (L_n : VField n) : Finset (Fin n) :=
  if hn : 0 < n then (orbitIdxJ μ L_n).erase ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ else ∅

theorem mem_orbitIdxJ_iff {μ : Fin n → ℝ} {L_n : VField n} {j : Fin n} :
    j ∈ orbitIdxJ μ L_n ↔ oddCoordIdx j ∈ orbitIdx μ L_n :=
  mem_hullIdxOf_iff

/-- Unconditional membership of the last complex coordinate `n` (`0`-based `n - 1`) in `J`. -/
theorem mem_orbitIdxJ_last (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∈ orbitIdxJ μ L_n := by
  rw [mem_orbitIdxJ_iff]
  have heq : oddCoordIdx (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) =
      ⟨2 * n - 1, by omega⟩ :=
    Fin.ext (by simp [oddCoordIdx]; omega)
  rw [heq]
  exact mem_orbitIdx_last hn μ L_n

theorem orbitIdxJ_nonempty (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    (orbitIdxJ μ L_n).Nonempty :=
  ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, mem_orbitIdxJ_last hn μ L_n⟩

@[simp] theorem orbitIdxJ_dim_zero (μ : Fin 0 → ℝ) (L_n : VField 0) :
    orbitIdxJ μ L_n = ∅ := by
  ext j
  exact Fin.elim0 j

@[simp] theorem orbitIdxJPrime_dim_zero (μ : Fin 0 → ℝ) (L_n : VField 0) :
    orbitIdxJPrime μ L_n = ∅ := rfl

theorem mem_orbitIdxJPrime_iff {μ : Fin n → ℝ} {L_n : VField n} {j : Fin n} :
    j ∈ orbitIdxJPrime μ L_n ↔ j ∈ orbitIdxJ μ L_n ∧ j.val < n - 1 := by
  have hjlt := j.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hjlt
  simp only [orbitIdxJPrime, hn, ↓reduceDIte, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨hmem, ?_⟩
    have hval_ne : j.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
    omega
  · rintro ⟨hmem, hlt⟩
    refine ⟨fun heq => ?_, hmem⟩
    have := congrArg Fin.val heq
    simp at this
    omega

theorem card_orbitIdxJPrime_add_one (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    (orbitIdxJPrime μ L_n).card + 1 = (orbitIdxJ μ L_n).card := by
  simp only [orbitIdxJPrime, hn, ↓reduceDIte]
  exact Finset.card_erase_add_one (mem_orbitIdxJ_last hn μ L_n)

/-- Least index `j_1 := min J : Fin n` (`c84:aux:W3-J`, `c84:aux:W3-def-Phi`). -/
noncomputable def orbitFirstIdx (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) : Fin n :=
  (orbitIdxJ μ L_n).min' (orbitIdxJ_nonempty hn μ L_n)

theorem orbitFirstIdx_mem (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    orbitFirstIdx hn μ L_n ∈ orbitIdxJ μ L_n :=
  Finset.min'_mem _ _

theorem orbitFirstIdx_le (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) {j : Fin n}
    (hj : j ∈ orbitIdxJ μ L_n) :
    orbitFirstIdx hn μ L_n ≤ j :=
  Finset.min'_le _ j hj

theorem orbitFirstIdx_mem_orbitIdxJPrime_of_nonempty (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n)
    (hJ' : (orbitIdxJPrime μ L_n).Nonempty) :
    orbitFirstIdx hn μ L_n ∈ orbitIdxJPrime μ L_n := by
  obtain ⟨j, hj⟩ := hJ'
  obtain ⟨hjJ, hjlt⟩ := mem_orbitIdxJPrime_iff.mp hj
  have hle : (orbitFirstIdx hn μ L_n).val ≤ j.val := orbitFirstIdx_le hn μ L_n hjJ
  exact mem_orbitIdxJPrime_iff.mpr ⟨orbitFirstIdx_mem hn μ L_n, lt_of_le_of_lt hle hjlt⟩

/-! ## 2. Coordinate subspace `V ≅ ℂ^J`, axis `R`, and polynomial lift (`c84:lem:7.5`) -/

/-- Coordinate projection `w ↦ w_J` on `ℂⁿ` setting coordinates outside `J` to `0`. -/
noncomputable def projSubspace (J : Finset (Fin n)) (w : Cn n) : Cn n :=
  Cn.mk fun j => if j ∈ J then w j else 0

@[simp] theorem projSubspace_apply (J : Finset (Fin n)) (w : Cn n) (j : Fin n) :
    projSubspace J w j = if j ∈ J then w j else 0 := rfl

@[simp] theorem projSubspace_zero (J : Finset (Fin n)) :
    projSubspace J (0 : Cn n) = 0 := by
  apply Cn.ext
  intro j
  simp [projSubspace]

@[simp] theorem projSubspace_idem (J : Finset (Fin n)) (w : Cn n) :
    projSubspace J (projSubspace J w) = projSubspace J w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J <;> simp [projSubspace, hj]

theorem projSubspace_eq_projCoords (J : Finset (Fin n)) [DecidablePred (· ∈ (↑J : Set (Fin n)))]
    (w : Cn n) :
    projSubspace J w = W2.projCoords (↑J : Set (Fin n)) w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J <;> simp [projSubspace, W2.projCoords, hj]

/-- Continuous `ℂ`-linear map realizing `projSubspace J`. -/
noncomputable def projSubspaceCLM (J : Finset (Fin n)) : Cn n →L[ℂ] Cn n :=
  ∑ j ∈ J, (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).smulRight (Cn.e j)

@[simp] theorem projSubspaceCLM_apply (J : Finset (Fin n)) (w : Cn n) :
    projSubspaceCLM J w = projSubspace J w := by
  apply Cn.ext
  intro k
  rw [projSubspaceCLM, sum_apply]
  rw [show (∑ j ∈ J, ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).smulRight (Cn.e j)) w).ofLp k =
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ)
        (∑ j ∈ J, ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).smulRight (Cn.e j)) w) from rfl,
    map_sum]
  have hterm : ∀ j : Fin n,
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ)
        (((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).smulRight (Cn.e j)) w) =
        if k = j then w j else 0 := by
    intro j
    change (((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ) w) • (Cn.e j : Cn n)).ofLp k = _
    change (w j * (Cn.e j : Cn n) k) = _
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  by_cases hk : k ∈ J <;> simp [projSubspace, hk]

theorem differentiable_projSubspace (J : Finset (Fin n)) :
    Differentiable ℂ (projSubspace J) := by
  have heq : projSubspace J = ⇑(projSubspaceCLM J) :=
    funext fun w => (projSubspaceCLM_apply J w).symm
  rw [heq]
  exact (projSubspaceCLM J).differentiable

/-- Coordinate subspace `V := {w ∈ ℂⁿ : w_j = 0 for j ∉ J}` (`c84:aux:W3-def-Phi`). -/
def coordSubspace (J : Finset (Fin n)) : Set (Cn n) :=
  {w : Cn n | ∀ j ∉ J, w j = 0}

/-- `coordSubspace J` as a `ℂ`-submodule of `ℂⁿ`. -/
def coordSubmodule (J : Finset (Fin n)) : Submodule ℂ (Cn n) where
  carrier := coordSubspace J
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  smul_mem' := fun c a ha j hj => by simp [ha j hj]

@[simp] theorem mem_coordSubspace_iff {J : Finset (Fin n)} {w : Cn n} :
    w ∈ coordSubspace J ↔ ∀ j ∉ J, w j = 0 := Iff.rfl

theorem zero_mem_coordSubspace (J : Finset (Fin n)) : (0 : Cn n) ∈ coordSubspace J :=
  fun _ _ => rfl

theorem projSubspace_mem_coordSubspace (J : Finset (Fin n)) (w : Cn n) :
    projSubspace J w ∈ coordSubspace J := by
  intro j hj
  simp [projSubspace, hj]

theorem projSubspace_eq_self_of_mem {J : Finset (Fin n)} {w : Cn n} (hw : w ∈ coordSubspace J) :
    projSubspace J w = w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J
  · simp [projSubspace, hj]
  · simp [projSubspace, hj, hw j hj]

/-- Restriction `π_J : ℂⁿ →L[ℂ] ℂ^{|J|}` ordering `J` in increasing order (so `n - 1` is last when
`n - 1 ∈ J`, matching `c84:lem:7.5` and `c84:aux:W3-V-in-boundary`). -/
noncomputable def restrictSubspace (J : Finset (Fin n)) : Cn n →L[ℂ] Cn J.card :=
  ∑ r : Fin J.card,
    (EuclideanSpace.proj (J.orderEmbOfFin rfl r) : Cn n →L[ℂ] ℂ).smulRight (Cn.e r)

@[simp] theorem restrictSubspace_apply (J : Finset (Fin n)) (w : Cn n) (r : Fin J.card) :
    restrictSubspace J w r = w (J.orderEmbOfFin rfl r) := by
  rw [restrictSubspace, sum_apply]
  rw [show (∑ s : Fin J.card,
        ((EuclideanSpace.proj (J.orderEmbOfFin rfl s) : Cn n →L[ℂ] ℂ).smulRight (Cn.e s)) w).ofLp r =
      (EuclideanSpace.proj r : Cn J.card →L[ℂ] ℂ)
        (∑ s : Fin J.card,
          ((EuclideanSpace.proj (J.orderEmbOfFin rfl s) : Cn n →L[ℂ] ℂ).smulRight (Cn.e s)) w) from rfl,
    map_sum]
  have hterm : ∀ s : Fin J.card,
      (EuclideanSpace.proj r : Cn J.card →L[ℂ] ℂ)
        (((EuclideanSpace.proj (J.orderEmbOfFin rfl s) : Cn n →L[ℂ] ℂ).smulRight (Cn.e s)) w) =
        if r = s then w (J.orderEmbOfFin rfl s) else 0 := by
    intro s
    change (w (J.orderEmbOfFin rfl s) * (Cn.e s : Cn J.card) r) = _
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  simp

/-- Canonical isometric embedding `ℂ^{|J|} →L[ℂ] ℂⁿ` onto `coordSubspace J`. -/
noncomputable def embedSubspace (J : Finset (Fin n)) : Cn J.card →L[ℂ] Cn n :=
  ∑ r : Fin J.card,
    (EuclideanSpace.proj r : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (J.orderEmbOfFin rfl r))

@[simp] theorem embedSubspace_apply_orderEmb (J : Finset (Fin n)) (u : Cn J.card)
    (r : Fin J.card) :
    embedSubspace J u (J.orderEmbOfFin rfl r) = u r := by
  let emb := J.orderEmbOfFin rfl
  rw [embedSubspace, sum_apply]
  rw [show (∑ s : Fin J.card,
        ((EuclideanSpace.proj s : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (emb s))) u).ofLp (emb r) =
      (EuclideanSpace.proj (emb r) : Cn n →L[ℂ] ℂ)
        (∑ s : Fin J.card,
          ((EuclideanSpace.proj s : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (emb s))) u) from rfl,
    map_sum]
  have hterm : ∀ s : Fin J.card,
      (EuclideanSpace.proj (emb r) : Cn n →L[ℂ] ℂ)
        (((EuclideanSpace.proj s : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (emb s))) u) =
        if s = r then u r else 0 := by
    intro s
    change (u s * (Cn.e (emb s) : Cn n) (emb r)) = _
    by_cases hsr : s = r
    · subst hsr; simp
    · have hne : emb r ≠ emb s := fun heq => hsr (emb.injective heq).symm
      simp [hsr, hne]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  simp

theorem embedSubspace_apply_of_notMem (J : Finset (Fin n)) (u : Cn J.card) {j : Fin n}
    (hj : j ∉ J) :
    embedSubspace J u j = 0 := by
  let emb := J.orderEmbOfFin rfl
  rw [embedSubspace, sum_apply]
  rw [show (∑ s : Fin J.card,
        ((EuclideanSpace.proj s : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (emb s))) u).ofLp j =
      (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)
        (∑ s : Fin J.card,
          ((EuclideanSpace.proj s : Cn J.card →L[ℂ] ℂ).smulRight (Cn.e (emb s))) u) from rfl,
    map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hmem : emb s ∈ J := Finset.orderEmbOfFin_mem J rfl s
  have hne : j ≠ emb s := fun heq => hj (heq ▸ hmem)
  change u s * (Cn.e (emb s) : Cn n) j = 0
  simp [hne]

theorem embedSubspace_mem_coordSubspace (J : Finset (Fin n)) (u : Cn J.card) :
    embedSubspace J u ∈ coordSubspace J :=
  fun _ hj => embedSubspace_apply_of_notMem J u hj

@[simp] theorem restrictSubspace_embedSubspace (J : Finset (Fin n)) (u : Cn J.card) :
    restrictSubspace J (embedSubspace J u) = u := by
  apply Cn.ext
  intro r
  simp

@[simp] theorem embedSubspace_restrictSubspace (J : Finset (Fin n)) (w : Cn n) :
    embedSubspace J (restrictSubspace J w) = projSubspace J w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J
  · have hmem : j ∈ Set.range (J.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨r, rfl⟩
    simp [projSubspace, Finset.orderEmbOfFin_mem]
  · simp [projSubspace, hj, embedSubspace_apply_of_notMem J _ hj]

theorem range_embedSubspace_eq_coordSubspace (J : Finset (Fin n)) :
    Set.range (embedSubspace J) = coordSubspace J := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact embedSubspace_mem_coordSubspace J u
  · intro hw
    exact ⟨restrictSubspace J w,
      (embedSubspace_restrictSubspace J w).trans (projSubspace_eq_self_of_mem hw)⟩

/-- Lift a formal polynomial `P ∈ Poly (Fin J.card)` on `ℂ^{|J|}` to `Poly (Fin n)` in the
variables `(z_j, z̄_j)_{j ∈ J}`. -/
noncomputable def liftPolySubspace (J : Finset (Fin n)) : Poly (Fin J.card) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.rename (Sum.map (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))

theorem toFn_liftPolySubspace (J : Finset (Fin n)) (P : Poly (Fin J.card)) (w : Cn n) :
    Poly.toFn (liftPolySubspace J P) w = Poly.toFn P (restrictSubspace J w) := by
  change MvPolynomial.eval (Sum.elim (fun j => w j) (fun j => conj (w j)))
      (MvPolynomial.rename (Sum.map (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) P) =
    MvPolynomial.eval (Sum.elim (fun r => restrictSubspace J w r)
      (fun r => conj (restrictSubspace J w r))) P
  rw [MvPolynomial.eval_rename]
  have hf : ((Sum.elim (fun j => w j) fun j => conj (w j)) ∘
      Sum.map (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
      Sum.elim (fun r => restrictSubspace J w r) (fun r => conj (restrictSubspace J w r)) := by
    funext s
    cases s <;> simp
  rw [hf]

private theorem exists_mapDomain_of_coeff_rename_ne_zero {ι₁ ι₂ : Type*}
    (f : ι₁ → ι₂) (P : MvPolynomial ι₁ ℂ) {d : ι₂ →₀ ℕ}
    (hd : (MvPolynomial.rename f P).coeff d ≠ 0) :
    ∃ e : ι₁ →₀ ℕ, Finsupp.mapDomain f e = d ∧ P.coeff e ≠ 0 := by
  classical
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at hd
  obtain ⟨e, he_mem, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at he_ne
  by_cases hmap : Finsupp.mapDomain f e = d
  · exact ⟨e, hmap, MvPolynomial.mem_support_iff.mp he_mem⟩
  · simp [hmap] at he_ne

private theorem mapDomain_apply_eq_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (e : ι₁ →₀ ℕ) (y : ι₂) :
    (Finsupp.mapDomain f e) y = ∑ u : ι₁, if f u = y then e u else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun a => Finsupp.single_zero (f a)),
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Finsupp.single_apply]

theorem liftPolySubspace_mem_Hclass {μ : Fin n → ℝ} {τ : ℝ} (J : Finset (Fin n))
    {P : Poly (Fin J.card)}
    (hP : P ∈ Hclass (fun r => μ (J.orderEmbOfFin rfl r)) τ) :
    liftPolySubspace J P ∈ Hclass μ τ := by
  let emb := J.orderEmbOfFin rfl
  let f : Fin J.card ⊕ Fin J.card → Fin n ⊕ Fin n := Sum.map emb emb
  intro d hd
  obtain ⟨e, rfl, he_ne⟩ := exists_mapDomain_of_coeff_rename_ne_zero f P hd
  have he_wt : Finsupp.weight (Sum.elim (fun r => μ (emb r)) (fun r => μ (emb r))) e = τ :=
    hP he_ne
  rw [← he_wt, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • Sum.elim μ μ i)
      (fun i => zero_smul ℕ (Sum.elim μ μ i))
      (fun i c₁ c₂ => add_smul c₁ c₂ (Sum.elim μ μ i))]
  refine Finsupp.sum_congr fun s _ => ?_
  cases s <;> rfl

theorem liftPolySubspace_isHolomorphic (J : Finset (Fin n)) {P : Poly (Fin J.card)}
    (hP : P.IsHolomorphic) :
    (liftPolySubspace J P).IsHolomorphic := by
  classical
  let emb := J.orderEmbOfFin rfl
  let f : Fin J.card ⊕ Fin J.card → Fin n ⊕ Fin n := Sum.map emb emb
  intro α β hne
  obtain ⟨e, he_map, he_coeff⟩ := exists_mapDomain_of_coeff_rename_ne_zero f P hne
  let α' : Fin J.card → ℕ := fun r => e (Sum.inl r)
  let β' : Fin J.card → ℕ := fun r => e (Sum.inr r)
  have he_eq : Poly.biIdx α' β' = e := Poly.biIdx_surj e
  have hβ'0 : β' = 0 := hP α' β' (by rwa [Poly.zcoeff, he_eq])
  funext j
  change β j = 0
  rw [← Poly.biIdx_inr α β j, ← he_map, mapDomain_apply_eq_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  cases u with
  | inl r => simp [f]
  | inr r =>
      have hr0 : e (Sum.inr r) = 0 := congrFun hβ'0 r
      simp [hr0]

theorem liftPolySubspace_dependsOnZ (J : Finset (Fin n)) (P : Poly (Fin J.card)) :
    W2.DependsOnZ (↑J : Set (Fin n)) (liftPolySubspace J P) := by
  classical
  let emb := J.orderEmbOfFin rfl
  let f : Fin J.card ⊕ Fin J.card → Fin n ⊕ Fin n := Sum.map emb emb
  intro α β hne i hiJ
  obtain ⟨e, he, _⟩ := exists_mapDomain_of_coeff_rename_ne_zero f P hne
  constructor
  · rw [← Poly.biIdx_inl α β i, ← he, mapDomain_apply_eq_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    cases u with
    | inl r =>
        have hne_i : emb r ≠ i := fun h => hiJ (h ▸ Finset.orderEmbOfFin_mem J rfl r)
        simp [f, hne_i]
    | inr r => simp [f]
  · rw [← Poly.biIdx_inr α β i, ← he, mapDomain_apply_eq_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    cases u with
    | inl r => simp [f]
    | inr r =>
        have hne_i : emb r ≠ i := fun h => hiJ (h ▸ Finset.orderEmbOfFin_mem J rfl r)
        simp [f, hne_i]

/-- Coordinate complex line `R = ℂ e_{j_1} = {w ∈ ℂⁿ : ∀ j ≠ j_1, w j = 0}` (`c84:aux:W3-def-Phi`). -/
def coordAxis (j₁ : Fin n) : Set (Cn n) :=
  {w : Cn n | ∀ j : Fin n, j ≠ j₁ → w j = 0}

@[simp] theorem mem_coordAxis_iff {j₁ : Fin n} {w : Cn n} :
    w ∈ coordAxis j₁ ↔ ∀ j : Fin n, j ≠ j₁ → w j = 0 := Iff.rfl

theorem zero_mem_coordAxis (j₁ : Fin n) : (0 : Cn n) ∈ coordAxis j₁ :=
  fun _ _ => rfl

theorem smul_e_mem_coordAxis (j₁ : Fin n) (θ : ℂ) :
    θ • (Cn.e j₁ : Cn n) ∈ coordAxis j₁ := by
  intro j hj
  simp [hj]

theorem coordAxis_eq_range (j₁ : Fin n) :
    coordAxis j₁ = Set.range (fun θ : ℂ => θ • (Cn.e j₁ : Cn n)) := by
  ext w
  constructor
  · intro hw
    refine ⟨w j₁, ?_⟩
    apply Cn.ext
    intro j
    by_cases hjj₁ : j = j₁
    · subst hjj₁; simp
    · simp [hjj₁, hw j hjj₁]
  · rintro ⟨θ, rfl⟩
    exact smul_e_mem_coordAxis j₁ θ

theorem coordAxis_subset_coordSubspace {J : Finset (Fin n)} {j₁ : Fin n} (hj₁ : j₁ ∈ J) :
    coordAxis j₁ ⊆ coordSubspace J :=
  fun _ hw j hjJ => hw j (fun heq => hjJ (heq ▸ hj₁))

/-! ## 3. Graph map `f`, defining functions `s_j`, and CR manifold `N` (`c84:aux:W3-J`, `c84:aux:W3-graph`) -/

/-- Graph polynomial map `f : ℂⁿ → ℂⁿ` of `c84:aux:W3-J` (depending only on `w_J`):
`f_j(w) = w_j` for `j ∈ J`, and `f_j(w) = h_{2j-1}(w_J) + i h_{2j}(w_J)` for `j ∉ J`. -/
noncomputable def orbitGraphF (μ : Fin n → ℝ) (L_n : VField n) (w : Cn n) : Cn n :=
  let wJ := projSubspace (orbitIdxJ μ L_n) w
  Cn.mk fun j =>
    if j ∈ orbitIdxJ μ L_n then w j
    else
      (realPolyEval (orbitPoly μ L_n (evenCoordIdx j)) wJ : ℂ) +
        Complex.I * (realPolyEval (orbitPoly μ L_n (oddCoordIdx j)) wJ : ℂ)

@[simp] theorem orbitGraphF_of_mem {μ : Fin n → ℝ} {L_n : VField n} {j : Fin n}
    (hj : j ∈ orbitIdxJ μ L_n) (w : Cn n) :
    orbitGraphF μ L_n w j = w j := by
  simp [orbitGraphF, hj]

theorem orbitGraphF_of_notMem {μ : Fin n → ℝ} {L_n : VField n} {j : Fin n}
    (hj : j ∉ orbitIdxJ μ L_n) (w : Cn n) :
    orbitGraphF μ L_n w j =
      (realPolyEval (orbitPoly μ L_n (evenCoordIdx j)) (projSubspace (orbitIdxJ μ L_n) w) : ℂ) +
        Complex.I *
          (realPolyEval (orbitPoly μ L_n (oddCoordIdx j)) (projSubspace (orbitIdxJ μ L_n) w) : ℂ) := by
  simp [orbitGraphF, hj]

@[simp] theorem orbitGraphF_projSubspace (μ : Fin n → ℝ) (L_n : VField n) (w : Cn n) :
    orbitGraphF μ L_n (projSubspace (orbitIdxJ μ L_n) w) =
      Cn.mk fun j =>
        if j ∈ orbitIdxJ μ L_n then w j else orbitGraphF μ L_n w j := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ orbitIdxJ μ L_n
  · simp [orbitGraphF, projSubspace, hj]
  · simp [orbitGraphF, hj]

@[simp] theorem orbitGraphF_zero (μ : Fin n → ℝ) (L_n : VField n) :
    orbitGraphF μ L_n 0 = 0 := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ orbitIdxJ μ L_n
  · simp [orbitGraphF, hj]
  · have hev : realPolyEval (orbitPoly μ L_n (evenCoordIdx j)) 0 = 0 := by
      have h0 := congrArg (realCoord (evenCoordIdx j)) (orbitMap_zero μ L_n)
      simpa [orbitMap, realPolyEval] using h0
    have hod : realPolyEval (orbitPoly μ L_n (oddCoordIdx j)) 0 = 0 := by
      have h0 := congrArg (realCoord (oddCoordIdx j)) (orbitMap_zero μ L_n)
      simpa [orbitMap, realPolyEval] using h0
    simp [orbitGraphF, hj, hev, hod]

/-- Graph defining functions `s_j(w) := (r_j ∘ f)(w_J)` (`j ∈ J'`, `c84:aux:W3-graph`). -/
noncomputable def orbitDefS (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (j : Fin n) (w : Cn n) : ℝ :=
  D.r j (orbitGraphF μ L_n (projSubspace (orbitIdxJ μ L_n) w))

/-- Submanifold `N := {w ∈ V : ∀ j ∈ J', s_j(w) = 0} ⊆ V` (`c84:aux:W3-graph` (c)). -/
def orbitSubmanifoldN (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) : Set (Cn n) :=
  {w : Cn n | w ∈ coordSubspace (orbitIdxJ μ L_n) ∧
    ∀ j ∈ orbitIdxJPrime μ L_n, orbitDefS D μ L_n j w = 0}

/-! ## 4. General shear automorphisms `shearPhi` and `shearPhiInv` -/

/-- Polynomial shear map `Φ(w)_j = w_j` (`j ∈ J`), `Φ(w)_j = w_j + f̃_j(w_J)` (`j ∉ J`). -/
noncomputable def shearPhi (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (w : Cn n) : Cn n :=
  Cn.mk fun j =>
    if j ∈ J then w j else w j + Poly.toFn (ftilde j) (projSubspace J w)

/-- Explicit inverse shear map `Φ⁻¹(w)_j = w_j` (`j ∈ J`), `Φ⁻¹(w)_j = w_j - f̃_j(w_J)` (`j ∉ J`). -/
noncomputable def shearPhiInv (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (w : Cn n) : Cn n :=
  Cn.mk fun j =>
    if j ∈ J then w j else w j - Poly.toFn (ftilde j) (projSubspace J w)

@[simp] theorem shearPhi_of_mem {J : Finset (Fin n)} (ftilde : Fin n → Poly (Fin n))
    {j : Fin n} (hj : j ∈ J) (w : Cn n) :
    shearPhi J ftilde w j = w j := by
  simp [shearPhi, hj]

theorem shearPhi_of_notMem {J : Finset (Fin n)} (ftilde : Fin n → Poly (Fin n))
    {j : Fin n} (hj : j ∉ J) (w : Cn n) :
    shearPhi J ftilde w j = w j + Poly.toFn (ftilde j) (projSubspace J w) := by
  simp [shearPhi, hj]

@[simp] theorem shearPhiInv_of_mem {J : Finset (Fin n)} (ftilde : Fin n → Poly (Fin n))
    {j : Fin n} (hj : j ∈ J) (w : Cn n) :
    shearPhiInv J ftilde w j = w j := by
  simp [shearPhiInv, hj]

theorem shearPhiInv_of_notMem {J : Finset (Fin n)} (ftilde : Fin n → Poly (Fin n))
    {j : Fin n} (hj : j ∉ J) (w : Cn n) :
    shearPhiInv J ftilde w j = w j - Poly.toFn (ftilde j) (projSubspace J w) := by
  simp [shearPhiInv, hj]

@[simp] theorem projSubspace_shearPhi (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (w : Cn n) :
    projSubspace J (shearPhi J ftilde w) = projSubspace J w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J <;> simp [projSubspace, shearPhi, hj]

@[simp] theorem projSubspace_shearPhiInv (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (w : Cn n) :
    projSubspace J (shearPhiInv J ftilde w) = projSubspace J w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J <;> simp [projSubspace, shearPhiInv, hj]

@[simp] theorem shearPhiInv_shearPhi (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (w : Cn n) :
    shearPhiInv J ftilde (shearPhi J ftilde w) = w := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J
  · simp [hj]
  · rw [shearPhiInv_of_notMem ftilde hj, projSubspace_shearPhi, shearPhi_of_notMem ftilde hj]
    ring

@[simp] theorem shearPhi_shearPhiInv (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n))
    (z : Cn n) :
    shearPhi J ftilde (shearPhiInv J ftilde z) = z := by
  apply Cn.ext
  intro j
  by_cases hj : j ∈ J
  · simp [hj]
  · rw [shearPhi_of_notMem ftilde hj, projSubspace_shearPhiInv, shearPhiInv_of_notMem ftilde hj]
    ring

theorem bijective_shearPhi (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n)) :
    Function.Bijective (shearPhi J ftilde) :=
  ⟨Function.LeftInverse.injective (shearPhiInv_shearPhi J ftilde),
   Function.RightInverse.surjective (shearPhi_shearPhiInv J ftilde)⟩

theorem bijective_shearPhiInv (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n)) :
    Function.Bijective (shearPhiInv J ftilde) :=
  ⟨Function.LeftInverse.injective (shearPhi_shearPhiInv J ftilde),
   Function.RightInverse.surjective (shearPhiInv_shearPhi J ftilde)⟩

theorem kmapInvCn_shearPhi (J : Finset (Fin n)) (ftilde : Fin n → Poly (Fin n)) :
    kmapInvCn (shearPhi J ftilde) = shearPhiInv J ftilde := by
  funext z
  have h1 := kmapInvCn_apply_self (bijective_shearPhi J ftilde) (shearPhiInv J ftilde z)
  rwa [shearPhi_shearPhiInv] at h1

@[simp] theorem shearPhi_zero_poly (J : Finset (Fin n)) :
    shearPhi J (0 : Fin n → Poly (Fin n)) = id := by
  funext w
  apply Cn.ext
  intro j
  simp [shearPhi, Poly.toFn, Poly.zeval]

@[simp] theorem shearPhiInv_zero_poly (J : Finset (Fin n)) :
    shearPhiInv J (0 : Fin n → Poly (Fin n)) = id := by
  funext w
  apply Cn.ext
  intro j
  simp [shearPhiInv, Poly.toFn, Poly.zeval]

theorem differentiable_shearPhi {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic) :
    Differentiable ℂ (shearPhi J ftilde) := by
  intro w
  rw [differentiableAt_complex_cn_iff]
  intro j
  by_cases hj : j ∈ J
  · simp only [shearPhi_of_mem ftilde hj]
    exact (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt
  · have heq : (fun u => shearPhi J ftilde u j) =
        fun u => u j + Poly.toFn (ftilde j) (projSubspace J u) :=
      funext fun u => shearPhi_of_notMem ftilde hj u
    rw [heq]
    exact ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt).add
      (((hhol j hj).differentiable_toFn _).comp w (differentiable_projSubspace J w))

theorem differentiable_shearPhiInv {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic) :
    Differentiable ℂ (shearPhiInv J ftilde) := by
  intro w
  rw [differentiableAt_complex_cn_iff]
  intro j
  by_cases hj : j ∈ J
  · simp only [shearPhiInv_of_mem ftilde hj]
    exact (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt
  · have heq : (fun u => shearPhiInv J ftilde u j) =
        fun u => u j - Poly.toFn (ftilde j) (projSubspace J u) :=
      funext fun u => shearPhiInv_of_notMem ftilde hj u
    rw [heq]
    exact ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt).sub
      (((hhol j hj).differentiable_toFn _).comp w (differentiable_projSubspace J w))

theorem isBiholomorphOn_shearPhi {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic) :
    IsBiholomorphOn (shearPhi J ftilde) Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, (differentiable_shearPhi hhol).differentiableOn,
    Set.mapsTo_univ _ _, shearPhiInv J ftilde,
    (differentiable_shearPhiInv hhol).differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => shearPhiInv_shearPhi J ftilde w,
    fun z _ => shearPhi_shearPhiInv J ftilde z⟩

theorem isBiholomorphOn_shearPhiInv {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic) :
    IsBiholomorphOn (shearPhiInv J ftilde) Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, (differentiable_shearPhiInv hhol).differentiableOn,
    Set.mapsTo_univ _ _, shearPhi J ftilde,
    (differentiable_shearPhi hhol).differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => shearPhi_shearPhiInv J ftilde w,
    fun z _ => shearPhiInv_shearPhi J ftilde z⟩

private theorem isHolomorphic_poly_z (k : Fin n) : (Poly.z k : Poly (Fin n)).IsHolomorphic := by
  classical
  intro α β hc
  have hX1 : (Poly.z k : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.z k : Poly (Fin n)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) := by
    simpa using hX1
  rw [hX] at hc
  simp only [Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  by_cases heq : Finsupp.single (Sum.inl k) 1 = Poly.biIdx α β
  · ext j
    have hj := congrArg (fun d => d (Sum.inr j)) heq
    simpa [Finsupp.single_apply, Poly.biIdx_inr] using hj.symm
  · simp [heq] at hc

private theorem isHolomorphic_add_poly {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  intro α β hc
  have hadd : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p α β = 0
  · exact hq α β fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp α β h1

private theorem isHolomorphic_neg_poly {p : Poly (Fin n)} (hp : p.IsHolomorphic) :
    (-p).IsHolomorphic := by
  intro α β hc
  apply hp α β
  intro h0
  apply hc
  simpa [Poly.zcoeff] using h0

/-- Membership `shearPhi J ftilde ∈ Kmaps μ` for any holomorphic `Hclass` family `ftilde`
depending only on `J`-variables (`c84:aux:W3-def-Phi`). -/
theorem shearPhi_mem_Kmaps {μ : Fin n → ℝ} {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhomog : ∀ j ∉ J, ftilde j ∈ Hclass μ (μ j))
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic)
    (hdep : ∀ j ∉ J, W2.DependsOnZ (↑J : Set (Fin n)) (ftilde j)) :
    shearPhi J ftilde ∈ Kmaps μ := by
  classical
  have hBi := isBiholomorphOn_shearPhi hhol
  have hDiff0 : DifferentiableAt ℂ (shearPhi J ftilde) 0 := differentiable_shearPhi hhol 0
  have hUnit : IsUnit (holJacMatrix (shearPhi J ftilde) 0) :=
    (bijective_fderiv_complex_iff_isUnit_holJacMatrix hDiff0).mp
      (hBi.bijective_fderiv (Set.mem_univ 0))
  refine ⟨fun k => ?_, hUnit⟩
  have hzk_hom : (Poly.z k : Poly (Fin n)) ∈ Hclass μ (μ k) := by
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))
  by_cases hk : k ∈ J
  · refine ⟨Poly.z k, hzk_hom, isHolomorphic_poly_z k, ?_⟩
    funext w
    simp [hk, Poly.toFn]
  · refine ⟨Poly.z k + ftilde k, Hclass.add hzk_hom (hhomog k hk),
      isHolomorphic_add_poly (isHolomorphic_poly_z k) (hhol k hk), ?_⟩
    funext w
    have hproj_eq : Poly.toFn (ftilde k) (projSubspace J w) = Poly.toFn (ftilde k) w := by
      rw [projSubspace_eq_projCoords]
      exact (hdep k hk).toFn_projCoords w
    rw [shearPhi_of_notMem ftilde hk, hproj_eq]
    simp [Poly.toFn]

/-- Membership `shearPhiInv J ftilde ∈ Kmaps μ` for the explicit inverse automorphism. -/
theorem shearPhiInv_mem_Kmaps {μ : Fin n → ℝ} {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhomog : ∀ j ∉ J, ftilde j ∈ Hclass μ (μ j))
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic)
    (hdep : ∀ j ∉ J, W2.DependsOnZ (↑J : Set (Fin n)) (ftilde j)) :
    shearPhiInv J ftilde ∈ Kmaps μ := by
  have heq : shearPhiInv J ftilde = shearPhi J (fun j => -ftilde j) := by
    funext w
    apply Cn.ext
    intro j
    by_cases hj : j ∈ J
    · simp [hj]
    · simp [shearPhiInv_of_notMem ftilde hj, shearPhi_of_notMem _ hj, Poly.toFn, Poly.zeval,
        sub_eq_add_neg]
  rw [heq]
  refine shearPhi_mem_Kmaps (fun j hj => ?_) (fun j hj => isHolomorphic_neg_poly (hhol j hj))
    (fun j hj α β hc => hdep j hj α β (by simpa [Poly.zcoeff] using hc))
  simpa using Hclass.smul (-1 : ℂ) (hhomog j hj)

theorem shearPhi_zero {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhomog : ∀ j ∉ J, ftilde j ∈ Hclass μ (μ j))
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic)
    (hdep : ∀ j ∉ J, W2.DependsOnZ (↑J : Set (Fin n)) (ftilde j)) :
    shearPhi J ftilde 0 = 0 :=
  Kmaps.map_zero hμ (shearPhi_mem_Kmaps hhomog hhol hdep)

theorem shearPhiInv_zero {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    {J : Finset (Fin n)} {ftilde : Fin n → Poly (Fin n)}
    (hhomog : ∀ j ∉ J, ftilde j ∈ Hclass μ (μ j))
    (hhol : ∀ j ∉ J, (ftilde j).IsHolomorphic)
    (hdep : ∀ j ∉ J, W2.DependsOnZ (↑J : Set (Fin n)) (ftilde j)) :
    shearPhiInv J ftilde 0 = 0 :=
  Kmaps.map_zero hμ (shearPhiInv_mem_Kmaps hhomog hhol hdep)

/-! ## 5. Witness `PhiData`, total `mapPhi` (`c84:aux:W3-def-Phi`), and companion objects -/

/-- Witness structure for the holomorphic polynomial extensions `f̃_j ∈ ℋ(1/λ_j; λ_J)` (`j ∉ J`)
of `c84:aux:W3-def-Phi` (supplied under the codimension-one `m ≥ 3` hypotheses by `c84:lem:7.5`
and `c84:aux:W3-CR`). -/
structure PhiData (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) where
  /-- Polynomials `f̃_j ∈ ℂ[w, w̄]` (`0` on `J`; holomorphic and depending only on `w_J` for `j ∉ J`). -/
  ftilde : Fin n → Poly (Fin n)
  /-- Normalization on `J`: `ftilde j = 0` for `j ∈ J`. -/
  ftilde_zero_on_J : ∀ j ∈ orbitIdxJ μ L_n, ftilde j = 0
  /-- Weighted homogeneity `f̃_j ∈ ℋ(1/λ_j; Λ)` for `j ∉ J`. -/
  ftilde_homog : ∀ j ∉ orbitIdxJ μ L_n, ftilde j ∈ Hclass μ (μ j)
  /-- Holomorphy of `f̃_j` (`j ∉ J`). -/
  ftilde_holo : ∀ j ∉ orbitIdxJ μ L_n, (ftilde j).IsHolomorphic
  /-- Variable restriction: `f̃_j` depends only on coordinates `w_i` with `i ∈ J`. -/
  ftilde_dep : ∀ j ∉ orbitIdxJ μ L_n, W2.DependsOnZ (↑(orbitIdxJ μ L_n) : Set (Fin n)) (ftilde j)
  /-- Extension agreement `f̃_j|_N = f_j|_N` along `N ⊆ V`. -/
  ftilde_eq_on_N : ∀ j ∉ orbitIdxJ μ L_n, ∀ w ∈ orbitSubmanifoldN D μ L_n,
    Poly.toFn (ftilde j) w = orbitGraphF μ L_n w j

namespace PhiData

/-- Bridge from `c84:lem:7.5` (stated on `ℂ^{|J|}`): given for every `j ∉ J` a holomorphic
polynomial `P_j ∈ ℋ(1/λ_j; λ_J)` on `ℂ^{|J|}` agreeing with `f_j` on `N`, construct a
`PhiData D μ L_n` witness. -/
noncomputable def ofSubspaceHolomorphicExt {D : BoundaryData n} {μ : Fin n → ℝ} {L_n : VField n}
    (hext : ∀ j ∉ orbitIdxJ μ L_n,
      ∃ P : Poly (Fin (orbitIdxJ μ L_n).card),
        P ∈ Hclass (fun r => μ ((orbitIdxJ μ L_n).orderEmbOfFin rfl r)) (μ j) ∧
        P.IsHolomorphic ∧
        ∀ u : Cn (orbitIdxJ μ L_n).card,
          embedSubspace (orbitIdxJ μ L_n) u ∈ orbitSubmanifoldN D μ L_n →
          Poly.toFn P u = orbitGraphF μ L_n (embedSubspace (orbitIdxJ μ L_n) u) j) :
    PhiData D μ L_n := by
  classical
  refine
    { ftilde := fun j =>
        if hj : j ∈ orbitIdxJ μ L_n then 0
        else liftPolySubspace (orbitIdxJ μ L_n) (Classical.choose (hext j hj))
      ftilde_zero_on_J := fun j hj => by simp [hj]
      ftilde_homog := fun j hj => by
        simp only [hj, ↓reduceDIte]
        exact liftPolySubspace_mem_Hclass (orbitIdxJ μ L_n) (Classical.choose_spec (hext j hj)).1
      ftilde_holo := fun j hj => by
        simp only [hj, ↓reduceDIte]
        exact liftPolySubspace_isHolomorphic (orbitIdxJ μ L_n)
          (Classical.choose_spec (hext j hj)).2.1
      ftilde_dep := fun j hj => by
        simp only [hj, ↓reduceDIte]
        exact liftPolySubspace_dependsOnZ (orbitIdxJ μ L_n) _
      ftilde_eq_on_N := fun j hj w hw => by
        simp only [hj, ↓reduceDIte, toFn_liftPolySubspace]
        have hw_emb :
            embedSubspace (orbitIdxJ μ L_n) (restrictSubspace (orbitIdxJ μ L_n) w) = w :=
          (embedSubspace_restrictSubspace (orbitIdxJ μ L_n) w).trans
            (projSubspace_eq_self_of_mem hw.1)
        have hspec := (Classical.choose_spec (hext j hj)).2.2
          (restrictSubspace (orbitIdxJ μ L_n) w) (hw_emb.symm ▸ hw)
        rwa [hw_emb] at hspec }

end PhiData

open Classical in
/-- Selected holomorphic extension polynomials `f̃_j` (`j ∉ J`, `0` on `J` or when `PhiData` is
empty) for `c84:aux:W3-def-Phi`. -/
noncomputable def mapPhiPoly (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (j : Fin n) : Poly (Fin n) :=
  if h : Nonempty (PhiData D μ L_n) then (Classical.choice h).ftilde j else 0

/-- [c84:aux:W3-def-Phi] The weighted polynomial automorphism `Φ : ℂⁿ → ℂⁿ` of Catlin 1984 (7.7),
p. 565, defined by `Φ_j(w) = w_j` (`j ∈ J`) and `Φ_j(w) = w_j + f̃_j(w_J)` (`j ∉ J`), where
`f̃_j ∈ ℋ(1/λ_j; λ_J)` is the holomorphic polynomial extension of `f_j|_N` from Lemma 7.5. -/
noncomputable def mapPhi (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) : Cn n → Cn n :=
  shearPhi (orbitIdxJ μ L_n) (mapPhiPoly D μ L_n)

/-- Explicit polynomial inverse `Φ⁻¹ : ℂⁿ → ℂⁿ` (`w_j ↦ w_j - f̃_j(w_J)` for `j ∉ J`,
`c84:aux:W3-def-Phi`). -/
noncomputable def mapPhiInv (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) : Cn n → Cn n :=
  shearPhiInv (orbitIdxJ μ L_n) (mapPhiPoly D μ L_n)

/-- Pulled-back boundary-system data `ℬ'_{n-1} := Φ^* ℬ_{n-1} = {ρ_1, ρ_{p+2}, …, ρ_{n-1};
L'_2, …, L'_{n-1}}` (`c84:aux:W3-def-Phi`). -/
noncomputable def bPrimeData (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    BoundaryData n :=
  D.pullback (mapPhi D μ L_n)

/-- Pulled-back defining functions `ρ_k := r_k ∘ Φ` (`c84:aux:W3-def-Phi`). -/
noncomputable def rhoFn (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    Fin n → Cn n → ℝ :=
  (bPrimeData D μ L_n).r

/-- Pulled-back codimension-one `(1,0)` field `L'_n := (dΦ⁻¹) L_n` (`c84:aux:W3-def-Phi`). -/
noncomputable def fieldLnPrime (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) : VField n :=
  VField.pullback (mapPhi D μ L_n) L_n

/-- Combined family `(L'_k)_{k : Fin n}` placing `L'_2, …, L'_{n-1}` at `1 ≤ k.val < n - 1` and
`L'_n` at `k.val = n - 1` (`c84:aux:W3-def-Phi`, `c84:lem:7.6`, `c84:aux:W3-def-mu`). -/
noncomputable def fieldLPrime (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (k : Fin n) : VField n :=
  if k.val + 1 = n then fieldLnPrime D μ L_n else (bPrimeData D μ L_n).L k

/-- Pulled-back orbit manifold `M' := Φ⁻¹(M) ⊆ ℂⁿ` (`c84:aux:W3-def-Phi`). -/
noncomputable def orbitMPrime (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    Set (Cn n) :=
  (mapPhi D μ L_n) ⁻¹' (orbitM μ L_n)

/-- Complex hull coordinate subspace `V := {w ∈ ℂⁿ : w_j = 0 for j ∉ J}` (`c84:aux:W3-def-Phi`). -/
noncomputable def subspaceV (μ : Fin n → ℝ) (L_n : VField n) : Set (Cn n) :=
  coordSubspace (orbitIdxJ μ L_n)

/-- The `w_{j_1}`-axis `R := ℂ e_{j_1} ⊆ ℂⁿ` (`c84:aux:W3-def-Phi`; `{0}` when `n = 0`). -/
noncomputable def axisR (μ : Fin n → ℝ) (L_n : VField n) : Set (Cn n) :=
  if hn : 0 < n then coordAxis (orbitFirstIdx hn μ L_n) else {(0 : Cn n)}

/-- Intersection `T := M' ∩ R` (`c84:aux:W3-def-Phi`). -/
noncomputable def curveT (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) : Set (Cn n) :=
  orbitMPrime D μ L_n ∩ axisR μ L_n

/-! ## 6. Unconditional and witnessed API for `mapPhi` and its companion objects -/

section MapPhiAPI

theorem mapPhi_def (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    mapPhi D μ L_n = shearPhi (orbitIdxJ μ L_n) (mapPhiPoly D μ L_n) := rfl

theorem mapPhiPoly_zero_on_J (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∈ orbitIdxJ μ L_n) :
    mapPhiPoly D μ L_n j = 0 := by
  classical
  by_cases h : Nonempty (PhiData D μ L_n)
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    exact (Classical.choice h).ftilde_zero_on_J j hj
  · simp [mapPhiPoly, h]

theorem mapPhiPoly_mem_Hclass (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n) :
    mapPhiPoly D μ L_n j ∈ Hclass μ (μ j) := by
  classical
  by_cases h : Nonempty (PhiData D μ L_n)
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    exact (Classical.choice h).ftilde_homog j hj
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    exact zero_mem_Hclass μ (μ j)

theorem mapPhiPoly_isHolomorphic (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n) :
    (mapPhiPoly D μ L_n j).IsHolomorphic := by
  classical
  by_cases h : Nonempty (PhiData D μ L_n)
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    exact (Classical.choice h).ftilde_holo j hj
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    intro α β hc
    simp [Poly.zcoeff] at hc

theorem mapPhiPoly_dependsOnZ (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n) :
    W2.DependsOnZ (↑(orbitIdxJ μ L_n) : Set (Fin n)) (mapPhiPoly D μ L_n j) := by
  classical
  by_cases h : Nonempty (PhiData D μ L_n)
  · simp only [mapPhiPoly, h, ↓reduceDIte]
    exact (Classical.choice h).ftilde_dep j hj
  · simp [mapPhiPoly, h]

@[simp] theorem mapPhi_of_mem (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∈ orbitIdxJ μ L_n) (w : Cn n) :
    mapPhi D μ L_n w j = w j :=
  shearPhi_of_mem _ hj w

theorem mapPhi_last (hn : 0 < n) (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (w : Cn n) :
    mapPhi D μ L_n w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ =
      w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
  mapPhi_of_mem D μ L_n (mem_orbitIdxJ_last hn μ L_n) w

theorem mapPhi_of_notMem (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n) (w : Cn n) :
    mapPhi D μ L_n w j =
      w j + Poly.toFn (mapPhiPoly D μ L_n j) (projSubspace (orbitIdxJ μ L_n) w) :=
  shearPhi_of_notMem _ hj w

@[simp] theorem mapPhiInv_mapPhi (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (w : Cn n) :
    mapPhiInv D μ L_n (mapPhi D μ L_n w) = w :=
  shearPhiInv_shearPhi _ _ w

@[simp] theorem mapPhi_mapPhiInv (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (z : Cn n) :
    mapPhi D μ L_n (mapPhiInv D μ L_n z) = z :=
  shearPhi_shearPhiInv _ _ z

theorem bijective_mapPhi (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    Function.Bijective (mapPhi D μ L_n) :=
  bijective_shearPhi _ _

theorem kmapInvCn_mapPhi (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    kmapInvCn (mapPhi D μ L_n) = mapPhiInv D μ L_n :=
  kmapInvCn_shearPhi _ _

/-- Unconditional membership `mapPhi D μ L_n ∈ Kmaps μ` (`Φ ∈ 𝒦(Λ)`). -/
theorem mapPhi_mem_Kmaps (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    mapPhi D μ L_n ∈ Kmaps μ :=
  shearPhi_mem_Kmaps
    (fun _ hj => mapPhiPoly_mem_Hclass D μ L_n hj)
    (fun _ hj => mapPhiPoly_isHolomorphic D μ L_n hj)
    (fun _ hj => mapPhiPoly_dependsOnZ D μ L_n hj)

/-- Unconditional membership `mapPhiInv D μ L_n ∈ Kmaps μ` (`Φ⁻¹ ∈ 𝒦(Λ)`). -/
theorem mapPhiInv_mem_Kmaps (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    mapPhiInv D μ L_n ∈ Kmaps μ :=
  shearPhiInv_mem_Kmaps
    (fun _ hj => mapPhiPoly_mem_Hclass D μ L_n hj)
    (fun _ hj => mapPhiPoly_isHolomorphic D μ L_n hj)
    (fun _ hj => mapPhiPoly_dependsOnZ D μ L_n hj)

theorem isBiholomorphOn_mapPhi (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    IsBiholomorphOn (mapPhi D μ L_n) Set.univ Set.univ :=
  isBiholomorphOn_shearPhi (fun _ hj => mapPhiPoly_isHolomorphic D μ L_n hj)

theorem isBiholomorphOn_mapPhiInv (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    IsBiholomorphOn (mapPhiInv D μ L_n) Set.univ Set.univ :=
  isBiholomorphOn_shearPhiInv (fun _ hj => mapPhiPoly_isHolomorphic D μ L_n hj)

theorem mapPhi_zero (D : BoundaryData n) {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (L_n : VField n) :
    mapPhi D μ L_n 0 = 0 :=
  Kmaps.map_zero hμ (mapPhi_mem_Kmaps D μ L_n)

theorem mapPhiInv_zero (D : BoundaryData n) {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (L_n : VField n) :
    mapPhiInv D μ L_n 0 = 0 :=
  Kmaps.map_zero hμ (mapPhiInv_mem_Kmaps D μ L_n)

@[simp] theorem mapPhi_dim_zero (D : BoundaryData 0) (μ : Fin 0 → ℝ) (L_n : VField 0) (w : Cn 0) :
    mapPhi D μ L_n w = 0 :=
  Subsingleton.elim _ _

@[simp] theorem rhoFn_apply (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    (k : Fin n) (w : Cn n) :
    rhoFn D μ L_n k w = D.r k (mapPhi D μ L_n w) := rfl

theorem fieldLPrime_of_lt (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n)
    {k : Fin n} (hk : k.val + 1 < n) :
    fieldLPrime D μ L_n k = VField.pullback (mapPhi D μ L_n) (D.L k) := by
  have hne : k.val + 1 ≠ n := by omega
  simp [fieldLPrime, hne, bPrimeData]

theorem fieldLPrime_last (hn : 0 < n) (D : BoundaryData n) (μ : Fin n → ℝ) (L_n : VField n) :
    fieldLPrime D μ L_n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = fieldLnPrime D μ L_n := by
  have heq : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).val + 1 = n := by dsimp; omega
  simp [fieldLPrime, heq]

theorem zero_mem_orbitMPrime (D : BoundaryData n) {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (L_n : VField n) :
    (0 : Cn n) ∈ orbitMPrime D μ L_n := by
  show mapPhi D μ L_n 0 ∈ orbitM μ L_n
  rw [mapPhi_zero D hμ L_n]
  exact zero_mem_orbitM μ L_n

theorem zero_mem_subspaceV (μ : Fin n → ℝ) (L_n : VField n) :
    (0 : Cn n) ∈ subspaceV μ L_n :=
  zero_mem_coordSubspace _

theorem zero_mem_axisR (μ : Fin n → ℝ) (L_n : VField n) :
    (0 : Cn n) ∈ axisR μ L_n := by
  by_cases hn : 0 < n
  · simp only [axisR, hn, ↓reduceDIte]
    exact zero_mem_coordAxis _
  · simp [axisR, hn]

theorem zero_mem_curveT (D : BoundaryData n) {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (L_n : VField n) :
    (0 : Cn n) ∈ curveT D μ L_n :=
  ⟨zero_mem_orbitMPrime D hμ L_n, zero_mem_axisR μ L_n⟩

theorem axisR_subset_subspaceV (μ : Fin n → ℝ) (L_n : VField n) :
    axisR μ L_n ⊆ subspaceV μ L_n := by
  by_cases hn : 0 < n
  · simp only [axisR, hn, ↓reduceDIte, subspaceV]
    exact coordAxis_subset_coordSubspace (orbitFirstIdx_mem hn μ L_n)
  · simp only [axisR, hn, ↓reduceDIte, Set.singleton_subset_iff]
    exact zero_mem_subspaceV μ L_n

/-- Witnessed agreement `f̃_j|_N = f_j|_N` for `mapPhiPoly D μ L_n`. -/
theorem mapPhiPoly_eq_on_N {D : BoundaryData n} {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (PhiData D μ L_n)) {j : Fin n} (hj : j ∉ orbitIdxJ μ L_n)
    {w : Cn n} (hw : w ∈ orbitSubmanifoldN D μ L_n) :
    Poly.toFn (mapPhiPoly D μ L_n j) w = orbitGraphF μ L_n w j := by
  classical
  simp only [mapPhiPoly, h, ↓reduceDIte]
  exact (Classical.choice h).ftilde_eq_on_N j hj w hw

/-- Key geometric identity of `c84:aux:W3-Bprime` (b): given `h : Nonempty (PhiData D μ L_n)` and
the graph characterization `M = {z : z_J ∈ N ∧ ∀ j ∉ J, z_j = f_j(z_J)}` of `c84:aux:W3-graph` (c),
`M' = Φ⁻¹(M)` coincides with `N = {w ∈ V : w_J ∈ N}`. -/
theorem orbitMPrime_eq_orbitSubmanifoldN {D : BoundaryData n} {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (PhiData D μ L_n))
    (hM_graph : orbitM μ L_n =
      {z : Cn n | projSubspace (orbitIdxJ μ L_n) z ∈ orbitSubmanifoldN D μ L_n ∧
        ∀ j ∉ orbitIdxJ μ L_n, z j = orbitGraphF μ L_n z j}) :
    orbitMPrime D μ L_n = orbitSubmanifoldN D μ L_n := by
  ext w
  show mapPhi D μ L_n w ∈ orbitM μ L_n ↔ w ∈ orbitSubmanifoldN D μ L_n
  rw [hM_graph]
  change (projSubspace (orbitIdxJ μ L_n) (mapPhi D μ L_n w) ∈ orbitSubmanifoldN D μ L_n ∧
      ∀ j ∉ orbitIdxJ μ L_n, mapPhi D μ L_n w j = orbitGraphF μ L_n (mapPhi D μ L_n w) j) ↔
    w ∈ orbitSubmanifoldN D μ L_n
  have hproj : projSubspace (orbitIdxJ μ L_n) (mapPhi D μ L_n w) =
      projSubspace (orbitIdxJ μ L_n) w :=
    projSubspace_shearPhi (orbitIdxJ μ L_n) _ w
  have hf_eq : ∀ j ∉ orbitIdxJ μ L_n,
      orbitGraphF μ L_n (mapPhi D μ L_n w) j = orbitGraphF μ L_n w j := by
    intro j hj
    rw [orbitGraphF_of_notMem hj, orbitGraphF_of_notMem hj, hproj]
  rw [hproj]
  constructor
  · rintro ⟨hwN, hcoords⟩
    have hwV : w ∈ coordSubspace (orbitIdxJ μ L_n) := by
      intro j hj
      have h1 := hcoords j hj
      rw [mapPhi_of_notMem D μ L_n hj, hf_eq j hj] at h1
      have h2 := mapPhiPoly_eq_on_N h hj hwN
      have hf_wJ : orbitGraphF μ L_n (projSubspace (orbitIdxJ μ L_n) w) j =
          orbitGraphF μ L_n w j := by
        rw [orbitGraphF_of_notMem hj, orbitGraphF_of_notMem hj, projSubspace_idem]
      rw [h2, hf_wJ] at h1
      linear_combination h1
    rwa [projSubspace_eq_self_of_mem hwV] at hwN
  · intro hwN
    have hwV : w ∈ coordSubspace (orbitIdxJ μ L_n) := hwN.1
    have hw_proj : projSubspace (orbitIdxJ μ L_n) w = w := projSubspace_eq_self_of_mem hwV
    refine ⟨hw_proj.symm ▸ hwN, fun j hj => ?_⟩
    rw [mapPhi_of_notMem D μ L_n hj, hw_proj, hwV j hj, zero_add,
      mapPhiPoly_eq_on_N h hj hwN, hf_eq j hj]

end MapPhiAPI

end Catlin.C84.W3
