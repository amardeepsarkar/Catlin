import Catlin.C83.W9a.Standing

/-!
# Catlin.C83.W9b.FamilyStanding

Chapter `W9b` coordinate splittings, canonical smooth cutoff `χ₀` (`constCChi`), geometric family
constants `(c_m, M_0, r_*, c_1, C_1', A, b, β_0, c', r_1, K_S, R_S)`, shells `(S_σ, S^{in}_σ)`, and
standing family hypothesis `Catlin.C83.W9.familyStanding` (Convention 20.4, blueprint
`c83:aux:W9-family`).

## Main declarations

* Coordinate splittings of `z ∈ ℂⁿ` (`W9b` chapter preamble):
  - `projPrime q z` (`z' ∈ ℂ^q`), `projDoublePrime q z` (`z'' ∈ ℂ^{n-q}`), `joinSplit w' w''`,
    `mapPrime q g` (`g'`), and `mapDoublePrime q g` (`g''`);
  - `projTan z` (`z_tan ∈ ℂ^{n-1}`) and `joinTan z' ζ` (`(z_tan, ζ) ∈ ℂⁿ`).
* Canonical smooth cutoff `chi0` (`χ₀(s) = 1 - Real.smoothTransition s ∈ C^∞(ℝ)`) and derivative
  constant `constCChi` (`C_χ = 1 + sup |χ₀'| ≥ 1`), with proved bounds `0 ≤ χ₀ ≤ 1`, `χ₀ = 1` on
  `(-∞, 0]`, `χ₀ = 0` on `[1, ∞)`, and `|χ₀'(s)| ≤ C_χ` (`W9b` chapter preamble, used in
  `c83:aux:W9-holo-h`, `c83:aux:W9-F-def`, `c83:aux:W9-F-lem`, `c83:aux:W9-cutoff-chain`).
* Explicit constants `tangencyTau` (`τ(σ)`), `constCm` (`c_m`), `topJacMatrix` (`A_σ`), `constM0`,
  `constRStar`, `constC1`, `constC1Prime`, `constA`, `constB`, `constBeta0`, `constCPrime`,
  `constR1`, `constKS`, `constRS`, and shell open sets `shellOuter` (`S_σ`) / `shellInner`
  (`S^{in}_σ`), depending only on `(n, q, C₀, c₀, C₁, c_*, C_r)`.
* Primary blueprint node `Catlin.C83.W9.familyStanding n p q` (`[c83:aux:W9-family]`, alias
  `FamilyStanding`), extending `standing n p q` with a normalized family at `z₀ = 0` of contact
  order `η > 1`, `1 ≤ q ≤ n - 1` (`2 ≤ n`), thresholds `σ₀, σ₂ > 0`, and selected sub-index set
  `SigmaPrime ⊆ S_idx` (`0 ∈ closure SigmaPrime`) where `‖det A_σ‖ ≥ c_m`, plus smart constructors
  `familyStanding.mkOfMinor` and `familyStanding.mkOfMinorSeq` (proving existence of `σ₂` with zero
  `sorry`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Coordinate splittings `(z', z'')`, `(z_tan, z_n)` and fixed cutoff `χ₀`, `C_χ` -/

section CoordinateSplittings

variable {n q : ℕ}

/-- First `q` complex coordinates `z' = (z_1, …, z_q) ∈ ℂ^q` of `z ∈ ℂⁿ` (`0`-extended for indices
`k ≥ n` when `q > n`). -/
def projPrime (q : ℕ) {n : ℕ} (z : Cn n) : Cn q :=
  Cn.mk fun k => if hk : k.val < n then z ⟨k.val, hk⟩ else 0

/-- Complementary `n - q` complex coordinates `z'' = (z_{q+1}, …, z_n) ∈ ℂ^{n-q}` of `z ∈ ℂⁿ`. -/
def projDoublePrime (q : ℕ) {n : ℕ} (z : Cn n) : Cn (n - q) :=
  Cn.mk fun k => z ⟨q + k.val, by omega⟩

/-- Recombine `(w', w'') ∈ ℂ^q × ℂ^{n-q}` into `(w', w'') ∈ ℂⁿ`. -/
def joinSplit {n q : ℕ} (w' : Cn q) (w'' : Cn (n - q)) : Cn n :=
  Cn.mk fun j => if hj : j.val < q then w' ⟨j.val, hj⟩ else w'' ⟨j.val - q, by omega⟩

/-- First `q` components `g'(x) = (g_1(x), …, g_q(x))` of a map `g : X → ℂⁿ`. -/
def mapPrime (q : ℕ) {X : Type*} {n : ℕ} (g : X → Cn n) (x : X) : Cn q :=
  projPrime q (g x)

/-- Complementary `n - q` components `g''(x) = (g_{q+1}(x), …, g_n(x))` of a map `g : X → ℂⁿ`. -/
def mapDoublePrime (q : ℕ) {X : Type*} {n : ℕ} (g : X → Cn n) (x : X) : Cn (n - q) :=
  projDoublePrime q (g x)

/-- Tangential complex coordinates `z_tan = (z_1, …, z_{n-1}) ∈ ℂ^{n-1}` of `z ∈ ℂⁿ`. -/
def projTan {n : ℕ} (z : Cn n) : Cn (n - 1) :=
  Cn.mk fun j => z ⟨j.val, by omega⟩

/-- Recombine `(z_tan, ζ) ∈ ℂ^{n-1} × ℂ` into `ℂⁿ` (`c83:aux:W9-tube`, `c83:aux:W9-holo-h`). -/
def joinTan {n : ℕ} (z' : Cn (n - 1)) (ζ : ℂ) : Cn n :=
  Cn.mk fun j => if hj : j.val < n - 1 then z' ⟨j.val, hj⟩ else ζ

@[simp] theorem projPrime_apply_of_le (hq : q ≤ n) (z : Cn n) (k : Fin q) :
    projPrime q z k = z (Fin.castLE hq k) := by
  have hk : k.val < n := lt_of_lt_of_le k.isLt hq
  change (if h : k.val < n then z ⟨k.val, h⟩ else 0) = z ⟨k.val, hk⟩
  split_ifs
  rfl

@[simp] theorem projDoublePrime_apply (z : Cn n) (k : Fin (n - q)) :
    projDoublePrime q z k = z ⟨q + k.val, by omega⟩ := rfl

@[simp] theorem projPrime_zero (q n : ℕ) : projPrime q (0 : Cn n) = 0 := by
  apply Cn.ext
  intro k
  simp [projPrime]

@[simp] theorem projDoublePrime_zero (q n : ℕ) : projDoublePrime q (0 : Cn n) = 0 := by
  apply Cn.ext
  intro k
  rfl

theorem projPrime_add (q : ℕ) (z w : Cn n) :
    projPrime q (z + w) = projPrime q z + projPrime q w := by
  apply Cn.ext
  intro k
  by_cases hk : k.val < n <;> simp [projPrime, hk]

theorem projPrime_sub (q : ℕ) (z w : Cn n) :
    projPrime q (z - w) = projPrime q z - projPrime q w := by
  apply Cn.ext
  intro k
  by_cases hk : k.val < n <;> simp [projPrime, hk]

theorem projDoublePrime_add (q : ℕ) (z w : Cn n) :
    projDoublePrime q (z + w) = projDoublePrime q z + projDoublePrime q w := by
  apply Cn.ext
  intro k
  rfl

theorem projDoublePrime_sub (q : ℕ) (z w : Cn n) :
    projDoublePrime q (z - w) = projDoublePrime q z - projDoublePrime q w := by
  apply Cn.ext
  intro k
  rfl

@[simp] theorem joinSplit_projPrime_projDoublePrime (z : Cn n) :
    joinSplit (projPrime q z) (projDoublePrime q z) = z := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < q
  · simp [joinSplit, hj, projPrime]
  · have hsum : q + (j.val - q) = j.val := by omega
    simp [joinSplit, hj, projDoublePrime, hsum]

@[simp] theorem projPrime_joinSplit (hq : q ≤ n) (w' : Cn q) (w'' : Cn (n - q)) :
    projPrime q (joinSplit w' w'') = w' := by
  apply Cn.ext
  intro k
  have hk : k.val < n := lt_of_lt_of_le k.isLt hq
  simp [projPrime, hk, joinSplit]

@[simp] theorem projDoublePrime_joinSplit (w' : Cn q) (w'' : Cn (n - q)) :
    projDoublePrime q (joinSplit w' w'') = w'' := by
  apply Cn.ext
  intro k
  simp [projDoublePrime, joinSplit]

@[simp] theorem projTan_eq_projPrime (z : Cn n) :
    projTan z = projPrime (n - 1) z := by
  apply Cn.ext
  intro j
  have hj : j.val < n := by omega
  simp [projTan, projPrime, hj]

@[simp] theorem projTan_joinTan (z' : Cn (n - 1)) (ζ : ℂ) :
    projTan (joinTan z' ζ) = z' := by
  apply Cn.ext
  intro j
  simp [projTan, joinTan]

@[simp] theorem joinTan_normal (hn : 1 ≤ n) (z' : Cn (n - 1)) (ζ : ℂ) :
    joinTan z' ζ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ζ := by
  simp [joinTan]

@[simp] theorem joinTan_projTan (hn : 1 ≤ n) (z : Cn n) :
    joinTan (projTan z) (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = z := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < n - 1
  · simp [joinTan, hj, projTan]
  · have hj_lt : j.val < n := j.isLt
    have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hjeq
    simp [joinTan]

theorem contDiff_projPrime (q n : ℕ) : ContDiff ℝ ∞ (projPrime q : Cn n → Cn q) := by
  rw [contDiff_piLp (𝕜 := ℝ) 2]
  intro k
  by_cases hk : k.val < n
  · simpa [projPrime, hk] using
      ((EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val, hk⟩ : Fin n)).restrictScalars ℝ).contDiff
  · simpa [projPrime, hk] using contDiff_const

theorem contDiff_projDoublePrime (q n : ℕ) :
    ContDiff ℝ ∞ (projDoublePrime q : Cn n → Cn (n - q)) := by
  rw [contDiff_piLp (𝕜 := ℝ) 2]
  intro k
  exact ((EuclideanSpace.proj (𝕜 := ℂ) (⟨q + k.val, by omega⟩ : Fin n)).restrictScalars ℝ).contDiff

theorem contDiff_projTan (n : ℕ) : ContDiff ℝ ∞ (projTan : Cn n → Cn (n - 1)) := by
  rw [contDiff_piLp (𝕜 := ℝ) 2]
  intro j
  exact ((EuclideanSpace.proj (𝕜 := ℂ) (⟨j.val, by omega⟩ : Fin n)).restrictScalars ℝ).contDiff

/-- Orthogonal norm decomposition `‖z‖² = ‖z'‖² + ‖z''‖²` when `q ≤ n`. -/
theorem norm_sq_eq_projPrime_add_projDoublePrime (hq : q ≤ n) (z : Cn n) :
    ‖z‖ ^ 2 = ‖projPrime q z‖ ^ 2 + ‖projDoublePrime q z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let e : Fin q ⊕ Fin (n - q) ≃ Fin n :=
    (finSumFinEquiv (m := q) (n := n - q)).trans (finCongr (Nat.add_sub_of_le hq))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < n := lt_of_lt_of_le k.isLt hq
    have hek : e (Sum.inl k) = ⟨k.val, hk⟩ := Fin.ext (by simp [e])
    simp [hek, projPrime, hk]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hek : e (Sum.inr k) = ⟨q + k.val, by omega⟩ := Fin.ext (by simp [e])
    simp [hek, projDoublePrime]

theorem norm_projPrime_le (z : Cn n) : ‖projPrime q z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  by_cases hq : q ≤ n
  · have h := norm_sq_eq_projPrime_add_projDoublePrime hq z
    linarith [sq_nonneg ‖projDoublePrime q z‖]
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsub : (Finset.univ.filter (fun k : Fin q => k.val < n)).sum
        (fun k => ‖projPrime q z k‖ ^ 2) = ∑ j : Fin n, ‖z j‖ ^ 2 := by
      refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun k hk => by
          have hkn : k.val < n := (Finset.mem_filter.mp hk).2
          simp [projPrime, hkn])
    have hsplit : (∑ k : Fin q, ‖projPrime q z k‖ ^ 2) =
        (Finset.univ.filter (fun k : Fin q => k.val < n)).sum (fun k => ‖projPrime q z k‖ ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin q => k.val < n)]
      have hzero : (Finset.univ.filter (fun k : Fin q => ¬ k.val < n)).sum
          (fun k => ‖projPrime q z k‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : ¬ k.val < n := (Finset.mem_filter.mp hk).2
        simp [projPrime, hnk]
      rw [hzero, add_zero]
    rw [hsplit, hsub]

theorem norm_projDoublePrime_le (z : Cn n) : ‖projDoublePrime q z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  by_cases hq : q ≤ n
  · have h := norm_sq_eq_projPrime_add_projDoublePrime hq z
    linarith [sq_nonneg ‖projPrime q z‖]
  · have h0 : ‖projDoublePrime q z‖ ^ 2 = 0 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)
    rw [h0]
    exact sq_nonneg ‖z‖

theorem norm_le_projPrime_add_projDoublePrime (hq : q ≤ n) (z : Cn n) :
    ‖z‖ ≤ ‖projPrime q z‖ + ‖projDoublePrime q z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have h := norm_sq_eq_projPrime_add_projDoublePrime hq z
  have hmul : 0 ≤ 2 * (‖projPrime q z‖ * ‖projDoublePrime q z‖) :=
    mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hexp : (‖projPrime q z‖ + ‖projDoublePrime q z‖) ^ 2 =
      ‖projPrime q z‖ ^ 2 + ‖projDoublePrime q z‖ ^ 2 +
        2 * (‖projPrime q z‖ * ‖projDoublePrime q z‖) := by ring
  linarith

theorem norm_sub_le_projPrime_add_projDoublePrime (hq : q ≤ n) (z w : Cn n) :
    ‖z - w‖ ≤ ‖projPrime q z - projPrime q w‖ + ‖projDoublePrime q z - projDoublePrime q w‖ := by
  rw [← projPrime_sub, ← projDoublePrime_sub]
  exact norm_le_projPrime_add_projDoublePrime hq (z - w)

end CoordinateSplittings

section CutoffChi0

/-- Predicate for a smooth nonincreasing cutoff `χ ∈ C^∞(ℝ)` with `0 ≤ χ ≤ 1`, `χ = 1` on
`(-∞, 0]`, and `χ = 0` on `[1, ∞)` (`W9b` chapter preamble). -/
structure IsCutoffChi0 (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ s : ℝ, 0 ≤ χ s
  le_one : ∀ s : ℝ, χ s ≤ 1
  eq_one_of_nonpos : ∀ s : ℝ, s ≤ 0 → χ s = 1
  eq_zero_of_one_le : ∀ s : ℝ, 1 ≤ s → χ s = 0

/-- Canonical fixed cutoff `χ₀(s) = 1 - Real.smoothTransition s ∈ C^∞(ℝ)` of Chapter `W9b`,
satisfying `0 ≤ χ₀ ≤ 1`, `χ₀ = 1` on `(-∞, 0]`, and `χ₀ = 0` on `[1, ∞)`. -/
noncomputable def chi0 (s : ℝ) : ℝ :=
  1 - Real.smoothTransition s

/-- Derivative constant `1 + sup_{s ∈ ℝ} |χ'(s)|` associated to a cutoff `χ : ℝ → ℝ`. -/
noncomputable def cutoffConstCChi (χ : ℝ → ℝ) : ℝ :=
  1 + sSup ((fun s : ℝ => |deriv χ s|) '' Set.univ)

/-- Canonical cutoff derivative constant `C_χ := 1 + sup_{s ∈ ℝ} |χ₀'(s)|` (`W9b` preamble). -/
noncomputable def constCChi : ℝ :=
  cutoffConstCChi chi0

theorem contDiff_chi0 : ContDiff ℝ ∞ chi0 :=
  contDiff_const.sub (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))

theorem antitone_chi0 : Antitone chi0 := fun x y hxy => by
  unfold chi0
  linarith [Real.smoothTransition.monotone hxy]

theorem chi0_nonneg (s : ℝ) : 0 ≤ chi0 s := by
  unfold chi0
  linarith [Real.smoothTransition.le_one s]

theorem chi0_le_one (s : ℝ) : chi0 s ≤ 1 := by
  unfold chi0
  linarith [Real.smoothTransition.nonneg s]

theorem chi0_eq_one_of_nonpos {s : ℝ} (hs : s ≤ 0) : chi0 s = 1 := by
  unfold chi0
  rw [Real.smoothTransition.zero_of_nonpos hs, sub_zero]

theorem chi0_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : chi0 s = 0 := by
  unfold chi0
  rw [Real.smoothTransition.one_of_one_le hs, sub_self]

theorem isCutoffChi0_chi0 : IsCutoffChi0 chi0 where
  smooth := contDiff_chi0
  nonneg := chi0_nonneg
  le_one := chi0_le_one
  eq_one_of_nonpos := fun _ hs => chi0_eq_one_of_nonpos hs
  eq_zero_of_one_le := fun _ hs => chi0_eq_zero_of_one_le hs

theorem IsCutoffChi0.deriv_eq_zero_of_lt_zero {χ : ℝ → ℝ} (hχ : IsCutoffChi0 χ)
    {s : ℝ} (hs : s < 0) : deriv χ s = 0 := by
  have hev : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact hχ.eq_one_of_nonpos t ( le_of_lt ht )
  rw [hev.deriv_eq, deriv_const]

theorem IsCutoffChi0.deriv_eq_zero_of_one_lt {χ : ℝ → ℝ} (hχ : IsCutoffChi0 χ)
    {s : ℝ} (hs : 1 < s) : deriv χ s = 0 := by
  have hev : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact hχ.eq_zero_of_one_le t (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_chi0_eq_zero_of_lt_zero {s : ℝ} (hs : s < 0) : deriv chi0 s = 0 :=
  isCutoffChi0_chi0.deriv_eq_zero_of_lt_zero hs

theorem deriv_chi0_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) : deriv chi0 s = 0 :=
  isCutoffChi0_chi0.deriv_eq_zero_of_one_lt hs

theorem IsCutoffChi0.bddAbove_abs_deriv {χ : ℝ → ℝ} (hχ : IsCutoffChi0 χ) :
    BddAbove ((fun s : ℝ => |deriv χ s|) '' Set.univ) := by
  have hcont : Continuous fun s : ℝ => |deriv χ s| :=
    (hχ.smooth.continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcont).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  dsimp only
  by_cases hs0 : s < 0
  · rw [hχ.deriv_eq_zero_of_lt_zero hs0, abs_zero]
    exact le_max_right M 0
  · by_cases hs1 : 1 < s
    · rw [hχ.deriv_eq_zero_of_one_lt hs1, abs_zero]
      exact le_max_right M 0
    · have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
      exact (hM ⟨s, hmem, rfl⟩).trans (le_max_left M 0)

theorem one_le_cutoffConstCChi (χ : ℝ → ℝ) : 1 ≤ cutoffConstCChi χ := by
  unfold cutoffConstCChi
  have hnn : 0 ≤ sSup ((fun s : ℝ => |deriv χ s|) '' Set.univ) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨s, _, rfl⟩
    exact abs_nonneg _
  linarith

theorem one_le_constCChi : 1 ≤ constCChi :=
  one_le_cutoffConstCChi chi0

theorem constCChi_pos : 0 < constCChi :=
  lt_of_lt_of_le zero_lt_one one_le_constCChi

theorem IsCutoffChi0.abs_deriv_le_sub_one {χ : ℝ → ℝ} (hχ : IsCutoffChi0 χ) (s : ℝ) :
    |deriv χ s| ≤ cutoffConstCChi χ - 1 := by
  have hle : |deriv χ s| ≤ sSup ((fun t : ℝ => |deriv χ t|) '' Set.univ) :=
    le_csSup hχ.bddAbove_abs_deriv ⟨s, Set.mem_univ s, rfl⟩
  unfold cutoffConstCChi
  linarith

theorem abs_deriv_chi0_le_sub_one (s : ℝ) : |deriv chi0 s| ≤ constCChi - 1 :=
  isCutoffChi0_chi0.abs_deriv_le_sub_one s

theorem abs_deriv_chi0_le_constCChi (s : ℝ) : |deriv chi0 s| ≤ constCChi :=
  (abs_deriv_chi0_le_sub_one s).trans (by linarith)

end CutoffChi0

/-! ## 2. Explicit family constants, top `q × q` Jacobian `A_σ`, and shells `S_σ`, `S^{in}_σ` -/

section FamilyConstantsAndShells

variable {n q : ℕ}

/-- Asymptotic normal-derivative bound `τ(σ) = (4 / c_*) (4 C₁ σ^{η-1} + (1/4) M_r C₀² σ +
(n - 1) M_r C₀ ‖w_σ‖)` (`c83:aux:W9-tangency`, `c83:aux:W9-minor-selection` Step 3). -/
noncomputable def tangencyTau (n : ℕ) (cStar Mr C₀ C₁ η wNorm σ : ℝ) : ℝ :=
  (4 / cStar) *
    (4 * C₁ * σ ^ (η - 1) + (1 / 4 : ℝ) * Mr * C₀ ^ 2 * σ +
      ((n - 1 : ℕ) : ℝ) * Mr * C₀ * wNorm)

/-- Tangential minor lower bound `c_m = c₀ (2 \binom{n-1}{q})^{-1/2}`
(`c83:aux:W9-minor-selection`, `c83:aux:W9-family`). -/
noncomputable def constCm (n q : ℕ) (c₀ : ℝ) : ℝ :=
  c₀ * (2 * ((n - 1).choose q : ℝ)) ^ (-(1 / 2 : ℝ))

/-- Top `q × q` complex Jacobian matrix `A_σ = (∂g_{σ,i} / ∂x_k (0))_{i,k < q}`
(`c83:aux:W9-family`, `c83:aux:W9-straightening`). -/
noncomputable def topJacMatrix {n q : ℕ} (g : Cn q → Cn n) : Matrix (Fin q) (Fin q) ℂ :=
  holJacMatrix (mapPrime q g) 0

/-- `M_0 = q C₀^{q-1} / c_m` (`c83:aux:W9-family`). -/
noncomputable def constM0 (q : ℕ) (C₀ cm : ℝ) : ℝ :=
  (q : ℝ) * C₀ ^ (q - 1) / cm

/-- `r_* = min(1/4, 1 / (4 M_0 C₀))` (`c83:aux:W9-family`). -/
noncomputable def constRStar (M0 C₀ : ℝ) : ℝ :=
  min (1 / 4) (1 / (4 * M0 * C₀))

/-- `c_1 = r_* / (6 M_0)` (`c83:aux:W9-family`). -/
noncomputable def constC1 (rStar M0 : ℝ) : ℝ :=
  rStar / (6 * M0)

/-- `C_1' = 2 M_0 C₀` (`c83:aux:W9-family`). -/
def constC1Prime (M0 C₀ : ℝ) : ℝ :=
  2 * M0 * C₀

/-- `A = 8 (C₁ + 1) / c_*` (`c83:aux:W9-family`). -/
noncomputable def constA (C₁ cStar : ℝ) : ℝ :=
  8 * (C₁ + 1) / cStar

/-- `b = (C₁ + 1) / C_r` (`c83:aux:W9-family`). -/
noncomputable def constB (C₁ Cr : ℝ) : ℝ :=
  (C₁ + 1) / Cr

/-- `β_0 = b / (2 (1 + C_1'))` (`c83:aux:W9-family`). -/
noncomputable def constBeta0 (b C1Prime : ℝ) : ℝ :=
  b / (2 * (1 + C1Prime))

/-- `c' = c_1 / 2` (`c83:aux:W9-family`). -/
noncomputable def constCPrime (c1 : ℝ) : ℝ :=
  c1 / 2

/-- `r_1 = c' / √q` (`c83:aux:W9-family`). -/
noncomputable def constR1 (q : ℕ) (cPrime : ℝ) : ℝ :=
  cPrime / Real.sqrt (q : ℝ)

/-- `K_S = 2 C_1' c' + 2` (`c83:aux:W9-family`). -/
def constKS (C1Prime cPrime : ℝ) : ℝ :=
  2 * C1Prime * cPrime + 2

/-- `R_S = (5 / 2) c' + K_S` (`c83:aux:W9-family`). -/
noncomputable def constRS (cPrime KS : ℝ) : ℝ :=
  (5 / 2 : ℝ) * cPrime + KS

/-- Outer shell `S_σ = {z : (3/2) c' σ < ‖z' - w'‖ < (5/2) c' σ ∧ ‖z'' - w''‖ < K_S σ}`
(`c83:aux:W9-tube` (4)). -/
def shellOuter (q : ℕ) (w : Cn n) (cPrime KS σ : ℝ) : Set (Cn n) :=
  {z : Cn n |
    (3 / 2 : ℝ) * cPrime * σ < ‖projPrime q z - projPrime q w‖ ∧
      ‖projPrime q z - projPrime q w‖ < (5 / 2 : ℝ) * cPrime * σ ∧
      ‖projDoublePrime q z - projDoublePrime q w‖ < KS * σ}

/-- Inner shell `S^{in}_σ = {z : (7/4) c' σ < ‖z' - w'‖ < (9/4) c' σ ∧ ‖z'' - w''‖ < (K_S - 1/2) σ}`
(`c83:aux:W9-tube` (4)). -/
def shellInner (q : ℕ) (w : Cn n) (cPrime KS σ : ℝ) : Set (Cn n) :=
  {z : Cn n |
    (7 / 4 : ℝ) * cPrime * σ < ‖projPrime q z - projPrime q w‖ ∧
      ‖projPrime q z - projPrime q w‖ < (9 / 4 : ℝ) * cPrime * σ ∧
      ‖projDoublePrime q z - projDoublePrime q w‖ < (KS - 1 / 2 : ℝ) * σ}

theorem constCm_eq_div_sqrt (n q : ℕ) (c₀ : ℝ) :
    constCm n q c₀ = c₀ / Real.sqrt (2 * ((n - 1).choose q : ℝ)) := by
  have hnn : 0 ≤ 2 * ((n - 1).choose q : ℝ) := by positivity
  unfold constCm
  rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem constCm_pos {n q : ℕ} (hq : q ≤ n - 1) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 < constCm n q c₀ := by
  have hch : 0 < (n - 1).choose q := Nat.choose_pos hq
  have hbase : 0 < 2 * ((n - 1).choose q : ℝ) := by
    have hcast : (0 : ℝ) < ((n - 1).choose q : ℝ) := Nat.cast_pos.mpr hch
    linarith
  rw [constCm_eq_div_sqrt]
  exact div_pos hc₀ (Real.sqrt_pos.mpr hbase)

theorem constCm_eq_zero_of_gt {n q : ℕ} (hq : n - 1 < q) (c₀ : ℝ) :
    constCm n q c₀ = 0 := by
  rw [constCm_eq_div_sqrt, Nat.choose_eq_zero_of_lt hq]
  simp

theorem topJacMatrix_eq_holJacSubmatrix (hq : q ≤ n) (g : Cn q → Cn n) :
    topJacMatrix g = C87.holJacSubmatrix g 0 (Fin.castLE hq) := by
  ext i k
  change dz k (fun y => projPrime q (g y) i) 0 = dz k (fun y => g y (Fin.castLE hq i)) 0
  have hfn : (fun y => projPrime q (g y) i) = fun y => g y (Fin.castLE hq i) :=
    funext fun y => projPrime_apply_of_le hq (g y) i
  rw [hfn]

theorem det_topJacMatrix_eq_holJacMinor (hq : q ≤ n) (g : Cn q → Cn n) :
    (topJacMatrix g).det = C87.holJacMinor g 0 (Fin.castLE hq) := by
  rw [topJacMatrix_eq_holJacSubmatrix hq]
  rfl

theorem constM0_pos {q : ℕ} (hq : 1 ≤ q) {C₀ cm : ℝ} (hC₀ : 0 < C₀) (hcm : 0 < cm) :
    0 < constM0 q C₀ cm := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold constM0
  positivity

theorem constRStar_pos {M0 C₀ : ℝ} (hM0 : 0 < M0) (hC₀ : 0 < C₀) :
    0 < constRStar M0 C₀ :=
  lt_min (by norm_num) (by positivity)

theorem constRStar_le_quarter (M0 C₀ : ℝ) : constRStar M0 C₀ ≤ 1 / 4 :=
  min_le_left _ _

theorem constRStar_le_right (M0 C₀ : ℝ) : constRStar M0 C₀ ≤ 1 / (4 * M0 * C₀) :=
  min_le_right _ _

theorem two_mul_constM0_mul_constC0_mul_constRStar_le {M0 C₀ : ℝ}
    (hM0 : 0 < M0) (hC₀ : 0 < C₀) :
    M0 * (2 * C₀ * constRStar M0 C₀) ≤ 1 / 2 := by
  calc M0 * (2 * C₀ * constRStar M0 C₀)
      = (2 * M0 * C₀) * constRStar M0 C₀ := by ring
    _ ≤ (2 * M0 * C₀) * (1 / (4 * M0 * C₀)) :=
        mul_le_mul_of_nonneg_left (constRStar_le_right M0 C₀) (by positivity)
    _ = 1 / 2 := by field_simp [hM0.ne', hC₀.ne']; ring

theorem constC1_pos {rStar M0 : ℝ} (hr : 0 < rStar) (hM0 : 0 < M0) :
    0 < constC1 rStar M0 := by
  unfold constC1
  positivity

theorem three_mul_constC1 (rStar M0 : ℝ) :
    3 * constC1 rStar M0 = rStar / (2 * M0) := by
  unfold constC1
  ring

theorem constC1Prime_pos {M0 C₀ : ℝ} (hM0 : 0 < M0) (hC₀ : 0 < C₀) :
    0 < constC1Prime M0 C₀ := by
  unfold constC1Prime
  positivity

theorem constA_pos {C₁ cStar : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < cStar) :
    0 < constA C₁ cStar := by
  unfold constA
  positivity

theorem half_cStar_mul_constA {C₁ cStar : ℝ} (hc : cStar ≠ 0) :
    (cStar / 2) * constA C₁ cStar = 4 * (C₁ + 1) := by
  unfold constA
  field_simp [hc]
  ring

theorem constB_pos {C₁ Cr : ℝ} (hC₁ : 0 ≤ C₁) (hCr : 0 < Cr) :
    0 < constB C₁ Cr := by
  unfold constB
  positivity

theorem Cr_mul_constB {C₁ Cr : ℝ} (hCr : Cr ≠ 0) :
    Cr * constB C₁ Cr = C₁ + 1 := by
  unfold constB
  field_simp [hCr]

theorem constBeta0_pos {b C1Prime : ℝ} (hb : 0 < b) (hC1' : 0 ≤ C1Prime) :
    0 < constBeta0 b C1Prime := by
  unfold constBeta0
  positivity

theorem one_add_mul_constBeta0 {b C1Prime : ℝ} (hC1' : 0 ≤ C1Prime) :
    (1 + C1Prime) * constBeta0 b C1Prime = b / 2 := by
  have hpos : 1 + C1Prime ≠ 0 := by linarith
  unfold constBeta0
  field_simp [hpos]

theorem constCPrime_pos {c1 : ℝ} (hc1 : 0 < c1) : 0 < constCPrime c1 :=
  half_pos hc1

theorem two_mul_constCPrime (c1 : ℝ) : 2 * constCPrime c1 = c1 := by
  unfold constCPrime
  ring

theorem constR1_pos {q : ℕ} (hq : 1 ≤ q) {cPrime : ℝ} (hc' : 0 < cPrime) :
    0 < constR1 q cPrime := by
  have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  exact div_pos hc' hsq

theorem sqrt_mul_constR1 {q : ℕ} (hq : 1 ≤ q) (cPrime : ℝ) :
    Real.sqrt (q : ℝ) * constR1 q cPrime = cPrime := by
  have hsq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  unfold constR1
  exact mul_div_cancel₀ cPrime hsq

theorem two_le_constKS {C1Prime cPrime : ℝ} (h1 : 0 ≤ C1Prime) (h2 : 0 ≤ cPrime) :
    2 ≤ constKS C1Prime cPrime := by
  unfold constKS
  nlinarith

theorem constKS_pos {C1Prime cPrime : ℝ} (h1 : 0 ≤ C1Prime) (h2 : 0 ≤ cPrime) :
    0 < constKS C1Prime cPrime :=
  lt_of_lt_of_le two_pos (two_le_constKS h1 h2)

theorem one_add_two_mul_lt_constKS_sub_half (C1Prime cPrime : ℝ) :
    1 + 2 * C1Prime * cPrime < constKS C1Prime cPrime - 1 / 2 := by
  unfold constKS
  linarith

theorem two_lt_constRS {cPrime KS : ℝ} (hc' : 0 < cPrime) (hKS : 2 ≤ KS) :
    2 < constRS cPrime KS := by
  unfold constRS
  linarith

theorem constRS_pos {cPrime KS : ℝ} (hc' : 0 < cPrime) (hKS : 2 ≤ KS) :
    0 < constRS cPrime KS :=
  lt_trans two_pos (two_lt_constRS hc' hKS)

theorem isOpen_shellOuter (q : ℕ) (w : Cn n) (cPrime KS σ : ℝ) :
    IsOpen (shellOuter q w cPrime KS σ) := by
  have hc1 : Continuous fun z : Cn n => ‖projPrime q z - projPrime q w‖ :=
    ((contDiff_projPrime q n).continuous.sub continuous_const).norm
  have hc2 : Continuous fun z : Cn n => ‖projDoublePrime q z - projDoublePrime q w‖ :=
    ((contDiff_projDoublePrime q n).continuous.sub continuous_const).norm
  exact (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))

theorem isOpen_shellInner (q : ℕ) (w : Cn n) (cPrime KS σ : ℝ) :
    IsOpen (shellInner q w cPrime KS σ) := by
  have hc1 : Continuous fun z : Cn n => ‖projPrime q z - projPrime q w‖ :=
    ((contDiff_projPrime q n).continuous.sub continuous_const).norm
  have hc2 : Continuous fun z : Cn n => ‖projDoublePrime q z - projDoublePrime q w‖ :=
    ((contDiff_projDoublePrime q n).continuous.sub continuous_const).norm
  exact (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))

theorem shellInner_subset_shellOuter (q : ℕ) (w : Cn n) {cPrime KS σ : ℝ}
    (hc' : 0 < cPrime) (hσ : 0 < σ) :
    shellInner q w cPrime KS σ ⊆ shellOuter q w cPrime KS σ := by
  rintro z ⟨h1, h2, h3⟩
  have hpos : 0 < cPrime * σ := mul_pos hc' hσ
  refine ⟨by linarith, by linarith, by linarith⟩

theorem shellOuter_subset_ball (hq : q ≤ n) (w : Cn n) (cPrime KS σ : ℝ) :
    shellOuter q w cPrime KS σ ⊆ Metric.ball w (constRS cPrime KS * σ) := by
  rintro z ⟨_, h2, h3⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖z - w‖
      ≤ ‖projPrime q z - projPrime q w‖ + ‖projDoublePrime q z - projDoublePrime q w‖ :=
        norm_sub_le_projPrime_add_projDoublePrime hq z w
    _ < (5 / 2 : ℝ) * cPrime * σ + KS * σ := add_lt_add h2 h3
    _ = constRS cPrime KS * σ := by unfold constRS; ring

theorem shellOuter_eq_empty_of_nonpos (q : ℕ) (w : Cn n) {cPrime KS σ : ℝ}
    (hc' : 0 ≤ cPrime) (hσ : σ ≤ 0) :
    shellOuter q w cPrime KS σ = ∅ := by
  ext z
  simp only [shellOuter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h2, _⟩
  have hle : (5 / 2 : ℝ) * cPrime * σ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hσ
  linarith [norm_nonneg (projPrime q z - projPrime q w)]

theorem shellInner_eq_empty_of_nonpos (q : ℕ) (w : Cn n) {cPrime KS σ : ℝ}
    (hc' : 0 ≤ cPrime) (hσ : σ ≤ 0) :
    shellInner q w cPrime KS σ = ∅ := by
  ext z
  simp only [shellInner, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h2, _⟩
  have hle : (9 / 4 : ℝ) * cPrime * σ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hσ
  linarith [norm_nonneg (projPrime q z - projPrime q w)]

end FamilyConstantsAndShells

/-! ## 3. Primary node `familyStanding` (`c83:aux:W9-family`) and constructors -/

/-- Existence of the Step 3 threshold `σ₂ > 0` of `c83:aux:W9-minor-selection` for any
`NormalizedFamily` at `0` with `η > 1`: for `σ ∈ S_idx` with `σ ≤ σ₂`, `σ ≤ σ₀`,
`‖g_σ(0)‖ + C₀ σ < R₀`, and `\binom{n-1}{q-1} C₀^{2q-2} τ(σ)² ≤ c₀² / 2`. -/
theorem exists_sigma2_of_normalizedFamily {n q : ℕ} {Vr : Set (Cn n)} {r : Cn n → ℝ}
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η σ₀ cStar Mr R0 : ℝ}
    (hfam : NormalizedFamily 0 Vr r q S_idx gFam C₀ c₀ C₁ η)
    (hη : 1 < η) (hσ₀ : 0 < σ₀) (_hcStar : 0 < cStar) (_hMr : 0 < Mr) (hR0 : 0 < R0) :
    ∃ σ₂ : ℝ, 0 < σ₂ ∧
      ∀ σ ∈ S_idx, σ ≤ σ₂ →
        σ ≤ σ₀ ∧
          ‖gFam σ 0‖ + C₀ * σ < R0 ∧
          ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) *
            (tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ) ^ 2 ≤ c₀ ^ 2 / 2 := by
  have hη_sub : 0 < η - 1 := sub_pos.mpr hη
  have ht_id : Filter.Tendsto (fun σ : ℝ => σ) (𝓝[S_idx] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht_rpow : Filter.Tendsto (fun σ : ℝ => σ ^ (η - 1)) (𝓝[S_idx] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun σ : ℝ => σ ^ (η - 1)) 0 :=
      Real.continuousAt_rpow_const 0 (η - 1) (Or.inr hη_sub.le)
    simpa [Real.zero_rpow hη_sub.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht_w : Filter.Tendsto (fun σ : ℝ => ‖gFam σ 0‖) (𝓝[S_idx] 0) (𝓝 0) := by
    simpa using hfam.approaches.norm
  have ht_tau : Filter.Tendsto
      (fun σ : ℝ => tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ) (𝓝[S_idx] 0) (𝓝 0) := by
    unfold tangencyTau
    have hsum := ((ht_rpow.const_mul (4 * C₁)).add
      (ht_id.const_mul ((1 / 4 : ℝ) * Mr * C₀ ^ 2))).add
      (ht_w.const_mul (((n - 1 : ℕ) : ℝ) * Mr * C₀))
    simpa using hsum.const_mul (4 / cStar)
  have ht_ball : Filter.Tendsto (fun σ : ℝ => ‖gFam σ 0‖ + C₀ * σ) (𝓝[S_idx] 0) (𝓝 0) := by
    simpa using ht_w.add (ht_id.const_mul C₀)
  have ht_minor : Filter.Tendsto
      (fun σ : ℝ => ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) *
        (tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ) ^ 2)
      (𝓝[S_idx] 0) (𝓝 0) := by
    simpa using (ht_tau.pow 2).const_mul (((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2))
  have hev1 : ∀ᶠ σ in 𝓝[S_idx] 0, ‖gFam σ 0‖ + C₀ * σ < R0 :=
    ht_ball.eventually (isOpen_Iio.mem_nhds hR0)
  have hev2 : ∀ᶠ σ in 𝓝[S_idx] 0,
      ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) *
        (tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ) ^ 2 < c₀ ^ 2 / 2 :=
    ht_minor.eventually (isOpen_Iio.mem_nhds (half_pos (pow_pos hfam.c₀_pos 2)))
  obtain ⟨r_b, hr_b_pos, hr_b⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev1.and hev2))
  refine ⟨min σ₀ (r_b / 2), lt_min hσ₀ (half_pos hr_b_pos), fun σ hσ hle => ?_⟩
  have hσ_pos : 0 < σ := hfam.σ_pos hσ
  have hle_rb : σ ≤ r_b / 2 := hle.trans (min_le_right σ₀ (r_b / 2))
  have hmem_ball : σ ∈ Metric.ball (0 : ℝ) r_b := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ_pos]
    linarith
  obtain ⟨hb1, hb2⟩ := hr_b hmem_ball hσ
  exact ⟨hle.trans (min_le_left _ _), hb1, hb2.le⟩

private noncomputable def chosenSigma2 {n p q : ℕ} (st : standing n p q)
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (normFam : NormalizedFamily 0 st.S.Vr st.S.r q S_idx gFam C₀ c₀ C₁ η)
    (one_lt_η : 1 < η) : ℝ :=
  (exists_sigma2_of_normalizedFamily normFam one_lt_η normFam.σ₀_pos
    st.cStar_pos st.Mr_pos st.R0_pos).choose

/-- [c83:aux:W9-family] Standing assumptions on the normalized family `{g_σ}_{σ ∈ S_idx}` at
`z₀ = 0` with `η > 1`, `1 ≤ q ≤ n - 1` (`n ≥ 2`), thresholds `σ₀, σ₂ > 0`, selected sub-index set
`SigmaPrime ⊆ S_idx` (`0 ∈ closure SigmaPrime`) where `A_σ = (∂g_{σ,i} / ∂x_k (0))_{i,k < q}` has
`‖det A_σ‖ ≥ c_m`, and derived constants `(M_0, r_*, c_1, C_1', A, b, β_0, c', r_1, K_S, R_S)`
(Convention 20.4). -/
structure familyStanding (n p q : ℕ) where
  /-- Standing domain, normalized coordinates at `z₀ = 0`, standard admissible system, and
  subelliptic estimate (`c83:aux:W9-standing`). -/
  st : standing n p q
  /-- Strict codimension bound `q ≤ n - 1` (`1 ≤ q ≤ n - 1`, hence `2 ≤ n`;
  `c83:aux:W9-minor-selection` (1)). -/
  hq_le_pred : q ≤ n - 1
  /-- Parameter index set `Σ ⊆ (0, 1]` of the normalized family. -/
  S_idx : Set ℝ
  /-- Family of holomorphic embeddings `g_σ : B^q_σ(0) → ℂⁿ`. -/
  gFam : ℝ → Cn q → Cn n
  /-- Derivative operator-norm constant `C₀ > 0` (`(F1)`). -/
  C₀ : ℝ
  /-- Jacobian minor lower bound `c₀ > 0` (`(F2)`). -/
  c₀ : ℝ
  /-- Contact constant `C₁ > 0` (`(F4)`). -/
  C₁ : ℝ
  /-- Contact exponent `η > 1`. -/
  η : ℝ
  /-- Normalized family hypothesis at `z₀ = 0` (`c83:def:normalized-family`). -/
  normFam : NormalizedFamily 0 st.S.Vr st.S.r q S_idx gFam C₀ c₀ C₁ η
  /-- Strict contact inequality `η > 1`. -/
  one_lt_η : 1 < η
  /-- Explicit threshold `σ₀ > 0` witnessing `(F4)` (`c83:def:normalized-family`,
  `c83:aux:W9-small`). -/
  σ₀ : ℝ
  σ₀_pos : 0 < σ₀
  contact_σ₀ :
    ∀ σ ∈ S_idx, σ ≤ σ₀ →
      C87.manifoldImage gFam σ ⊆ st.S.Vr ∧
        ∀ x ∈ Metric.ball (0 : Cn q) σ, |st.S.r (gFam σ x)| ≤ C₁ * σ ^ η
  /-- Explicit threshold `σ₂ > 0` from `c83:aux:W9-minor-selection` Step 3 (`c83:aux:W9-small`). -/
  σ₂ : ℝ
  σ₂_pos : 0 < σ₂
  σ₂_spec :
    ∀ σ ∈ S_idx, σ ≤ σ₂ →
      σ ≤ σ₀ ∧
        ‖gFam σ 0‖ + C₀ * σ < st.R0 ∧
        ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) *
          (tangencyTau n st.cStar st.Mr C₀ C₁ η ‖gFam σ 0‖ σ) ^ 2 ≤ c₀ ^ 2 / 2
  /-- Selected parameter set `Σ' ⊆ Σ` with `0 ∈ closure Σ'` (`c83:aux:W9-minor-selection` (2),
  `c83:aux:W9-family`). -/
  SigmaPrime : Set ℝ
  SigmaPrime_sub : SigmaPrime ⊆ S_idx
  zero_mem_closure_SigmaPrime : (0 : ℝ) ∈ closure SigmaPrime
  /-- After permuting `z_1, …, z_{n-1}` so `I_* = {1, …, q}`, `‖det A_σ‖ ≥ c_m` on `Σ'`. -/
  det_top_ge :
    ∀ σ ∈ SigmaPrime, constCm n q c₀ ≤ ‖(topJacMatrix (gFam σ)).det‖

/-- UpperCamelCase alias for `Catlin.C83.W9.familyStanding`. -/
abbrev FamilyStanding := familyStanding

namespace familyStanding

variable {n p q : ℕ} (fs : familyStanding n p q)

/-- Construct a `familyStanding` from `st : standing n p q`, `q ≤ n - 1`, `normFam`, `1 < η`,
and a sub-index set `SigmaPrime ⊆ S_idx` (`0 ∈ closure SigmaPrime`) where `‖det A_σ‖ ≥ c_m`,
automatically populating `σ₀ := normFam.σ₀` and `σ₂ > 0` via `exists_sigma2_of_normalizedFamily`
(`c83:thm:3` Step 6). -/
noncomputable def mkOfMinor (st : standing n p q) (hq_le_pred : q ≤ n - 1)
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (normFam : NormalizedFamily 0 st.S.Vr st.S.r q S_idx gFam C₀ c₀ C₁ η)
    (one_lt_η : 1 < η)
    (SigmaPrime : Set ℝ) (hsub : SigmaPrime ⊆ S_idx) (hcl : (0 : ℝ) ∈ closure SigmaPrime)
    (hdet : ∀ σ ∈ SigmaPrime, constCm n q c₀ ≤ ‖(topJacMatrix (gFam σ)).det‖) :
    familyStanding n p q where
  st := st
  hq_le_pred := hq_le_pred
  S_idx := S_idx
  gFam := gFam
  C₀ := C₀
  c₀ := c₀
  C₁ := C₁
  η := η
  normFam := normFam
  one_lt_η := one_lt_η
  σ₀ := normFam.σ₀
  σ₀_pos := normFam.σ₀_pos
  contact_σ₀ := normFam.contact.choose_spec.2
  σ₂ := chosenSigma2 st normFam one_lt_η
  σ₂_pos := (exists_sigma2_of_normalizedFamily normFam one_lt_η normFam.σ₀_pos
    st.cStar_pos st.Mr_pos st.R0_pos).choose_spec.1
  σ₂_spec := (exists_sigma2_of_normalizedFamily normFam one_lt_η normFam.σ₀_pos
    st.cStar_pos st.Mr_pos st.R0_pos).choose_spec.2
  SigmaPrime := SigmaPrime
  SigmaPrime_sub := hsub
  zero_mem_closure_SigmaPrime := hcl
  det_top_ge := hdet

/-- Sequence-based constructor for `familyStanding` given `σSeq : ℕ → ℝ` in `S_idx` tending to `0`
with `‖det A_{σSeq ν}‖ ≥ c_m` (`c83:aux:W9-minor-selection` (2)). -/
noncomputable def mkOfMinorSeq (st : standing n p q) (hq_le_pred : q ≤ n - 1)
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (normFam : NormalizedFamily 0 st.S.Vr st.S.r q S_idx gFam C₀ c₀ C₁ η)
    (one_lt_η : 1 < η)
    (σSeq : ℕ → ℝ) (hmem : ∀ ν : ℕ, σSeq ν ∈ S_idx)
    (htendsto : Filter.Tendsto σSeq Filter.atTop (𝓝 0))
    (hdet : ∀ ν : ℕ, constCm n q c₀ ≤ ‖(topJacMatrix (gFam (σSeq ν))).det‖) :
    familyStanding n p q :=
  mkOfMinor st hq_le_pred normFam one_lt_η (Set.range σSeq)
    (by rintro _ ⟨ν, rfl⟩; exact hmem ν)
    (mem_closure_iff_seq_limit.mpr ⟨σSeq, fun ν => ⟨ν, rfl⟩, htendsto⟩)
    (by rintro _ ⟨ν, rfl⟩; exact hdet ν)

/-- Center point `w_σ = g_σ(0) ∈ ℂⁿ` (`c83:aux:W9-family`). -/
def wSigma (σ : ℝ) : Cn n :=
  fs.gFam σ 0

/-- First `q` coordinates `w'_σ ∈ ℂ^q` of `w_σ = g_σ(0)` (`c83:aux:W9-family`). -/
def wPrime (σ : ℝ) : Cn q :=
  projPrime q (fs.wSigma σ)

/-- Complementary `n - q` coordinates `w''_σ ∈ ℂ^{n-q}` of `w_σ = g_σ(0)` (`c83:aux:W9-family`). -/
def wDoublePrime (σ : ℝ) : Cn (n - q) :=
  projDoublePrime q (fs.wSigma σ)

/-- Contact scale `δ = δ_σ = σ^η` (`c83:aux:W9-family`). -/
noncomputable def delta (σ : ℝ) : ℝ :=
  σ ^ fs.η

/-- Top `q × q` Jacobian matrix `A_σ = (∂g_{σ,i} / ∂x_k (0))_{i,k < q}` (`c83:aux:W9-family`). -/
noncomputable def ASigma (σ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  topJacMatrix (fs.gFam σ)

/-- `c_m = c₀ (2 \binom{n-1}{q})^{-1/2}`. -/
noncomputable def cm : ℝ := constCm n q fs.c₀

/-- `M_0 = q C₀^{q-1} / c_m`. -/
noncomputable def M0 : ℝ := constM0 q fs.C₀ fs.cm

/-- `r_* = min(1/4, 1 / (4 M_0 C₀))`. -/
noncomputable def rStar : ℝ := constRStar fs.M0 fs.C₀

/-- `c_1 = r_* / (6 M_0)`. -/
noncomputable def c1 : ℝ := constC1 fs.rStar fs.M0

/-- `C_1' = 2 M_0 C₀`. -/
noncomputable def C1Prime : ℝ := constC1Prime fs.M0 fs.C₀

/-- `A = 8 (C₁ + 1) / c_*`. -/
noncomputable def A : ℝ := constA fs.C₁ fs.st.cStar

/-- `b = (C₁ + 1) / C_r`. -/
noncomputable def b : ℝ := constB fs.C₁ fs.st.Cr

/-- `β_0 = b / (2 (1 + C_1'))`. -/
noncomputable def beta0 : ℝ := constBeta0 fs.b fs.C1Prime

/-- `c' = c_1 / 2`. -/
noncomputable def cPrime : ℝ := constCPrime fs.c1

/-- `r_1 = c' / √q`. -/
noncomputable def r1 : ℝ := constR1 q fs.cPrime

/-- `K_S = 2 C_1' c' + 2`. -/
noncomputable def KS : ℝ := constKS fs.C1Prime fs.cPrime

/-- `R_S = (5 / 2) c' + K_S`. -/
noncomputable def RS : ℝ := constRS fs.cPrime fs.KS

/-- Outer shell `S_σ` around `w_σ` (`c83:aux:W9-tube` (4)). -/
def shellS (σ : ℝ) : Set (Cn n) :=
  shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ

/-- Inner shell `S^{in}_σ` around `w_σ` (`c83:aux:W9-tube` (4)). -/
def shellSIn (σ : ℝ) : Set (Cn n) :=
  shellInner q (fs.wSigma σ) fs.cPrime fs.KS σ

theorem two_le_n (fs : familyStanding n p q) : 2 ≤ n := by
  have h1 : 1 ≤ q := fs.st.hq_pos
  have h2 : q ≤ n - 1 := fs.hq_le_pred
  omega

theorem hq_lt_n (fs : familyStanding n p q) : q < n := by
  have h1 : 1 ≤ q := fs.st.hq_pos
  have h2 : q ≤ n - 1 := fs.hq_le_pred
  omega

theorem pos_n_sub_q (fs : familyStanding n p q) : 1 ≤ n - q := by
  have := fs.hq_lt_n
  omega

theorem C₀_pos : 0 < fs.C₀ := fs.normFam.C₀_pos
theorem c₀_pos : 0 < fs.c₀ := fs.normFam.c₀_pos
theorem C₁_pos : 0 < fs.C₁ := fs.normFam.C₁_pos
theorem η_pos : 0 < fs.η := fs.normFam.η_pos

theorem cm_pos : 0 < fs.cm := constCm_pos fs.hq_le_pred fs.c₀_pos
theorem M0_pos : 0 < fs.M0 := constM0_pos fs.st.hq_pos fs.C₀_pos fs.cm_pos
theorem rStar_pos : 0 < fs.rStar := constRStar_pos fs.M0_pos fs.C₀_pos
theorem c1_pos : 0 < fs.c1 := constC1_pos fs.rStar_pos fs.M0_pos
theorem C1Prime_pos : 0 < fs.C1Prime := constC1Prime_pos fs.M0_pos fs.C₀_pos
theorem A_pos : 0 < fs.A := constA_pos fs.C₁_pos.le fs.st.cStar_pos
theorem b_pos : 0 < fs.b := constB_pos fs.C₁_pos.le fs.st.Cr_pos
theorem beta0_pos : 0 < fs.beta0 := constBeta0_pos fs.b_pos fs.C1Prime_pos.le
theorem cPrime_pos : 0 < fs.cPrime := constCPrime_pos fs.c1_pos
theorem r1_pos : 0 < fs.r1 := constR1_pos fs.st.hq_pos fs.cPrime_pos
theorem two_le_KS : 2 ≤ fs.KS := two_le_constKS fs.C1Prime_pos.le fs.cPrime_pos.le
theorem KS_pos : 0 < fs.KS := constKS_pos fs.C1Prime_pos.le fs.cPrime_pos.le
theorem two_lt_RS : 2 < fs.RS := two_lt_constRS fs.cPrime_pos fs.two_le_KS
theorem RS_pos : 0 < fs.RS := constRS_pos fs.cPrime_pos fs.two_le_KS

@[simp] theorem joinSplit_wPrime_wDoublePrime (σ : ℝ) :
    joinSplit (fs.wPrime σ) (fs.wDoublePrime σ) = fs.wSigma σ :=
  joinSplit_projPrime_projDoublePrime (fs.wSigma σ)

theorem settingNormalizedFamily :
    fs.st.S.NormalizedFamily q fs.S_idx fs.gFam fs.C₀ fs.c₀ fs.C₁ fs.η := by
  simpa [Setting.NormalizedFamily, fs.st.normalized.z₀_eq_zero] using fs.normFam

/-- Restricted family `{g_σ}_{σ ∈ Σ'}` is again a `NormalizedFamily` (`c83:def:normalized-family`). -/
theorem normFam_SigmaPrime :
    NormalizedFamily 0 fs.st.S.Vr fs.st.S.r q fs.SigmaPrime fs.gFam fs.C₀ fs.c₀ fs.C₁ fs.η :=
  fs.normFam.mono_index fs.SigmaPrime_sub fs.zero_mem_closure_SigmaPrime

theorem σ_pos_of_mem_SigmaPrime {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) : 0 < σ :=
  fs.normFam.σ_pos (fs.SigmaPrime_sub hσ)

theorem σ_le_one_of_mem_SigmaPrime {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) : σ ≤ 1 :=
  fs.normFam.σ_le_one (fs.SigmaPrime_sub hσ)

theorem delta_pos_of_pos {σ : ℝ} (hσ : 0 < σ) : 0 < fs.delta σ :=
  Real.rpow_pos_of_pos hσ fs.η

theorem delta_pos_of_mem_SigmaPrime {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) : 0 < fs.delta σ :=
  fs.delta_pos_of_pos (fs.σ_pos_of_mem_SigmaPrime hσ)

theorem det_ASigma_ge {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) :
    fs.cm ≤ ‖(fs.ASigma σ).det‖ :=
  fs.det_top_ge σ hσ

theorem det_ASigma_ne_zero {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) :
    (fs.ASigma σ).det ≠ 0 := by
  intro h0
  have hge := fs.det_ASigma_ge hσ
  rw [h0, norm_zero] at hge
  linarith [fs.cm_pos]

theorem isUnit_det_ASigma {σ : ℝ} (hσ : σ ∈ fs.SigmaPrime) :
    IsUnit (fs.ASigma σ).det :=
  (fs.det_ASigma_ne_zero hσ).isUnit

theorem approaches_SigmaPrime :
    Filter.Tendsto fs.wSigma (𝓝[fs.SigmaPrime] (0 : ℝ)) (𝓝 0) :=
  fs.normFam_SigmaPrime.approaches

/-- Lowering the subelliptic order `ε' ∈ (0, st.ε]` preserves `familyStanding` (`c83:thm:3` Step 2). -/
def mono_eps {ε' : ℝ} (hε'0 : 0 < ε') (hε' : ε' ≤ fs.st.ε) : familyStanding n p q where
  st := fs.st.mono_eps hε'0 hε'
  hq_le_pred := fs.hq_le_pred
  S_idx := fs.S_idx
  gFam := fs.gFam
  C₀ := fs.C₀
  c₀ := fs.c₀
  C₁ := fs.C₁
  η := fs.η
  normFam := fs.normFam
  one_lt_η := fs.one_lt_η
  σ₀ := fs.σ₀
  σ₀_pos := fs.σ₀_pos
  contact_σ₀ := fs.contact_σ₀
  σ₂ := fs.σ₂
  σ₂_pos := fs.σ₂_pos
  σ₂_spec := fs.σ₂_spec
  SigmaPrime := fs.SigmaPrime
  SigmaPrime_sub := fs.SigmaPrime_sub
  zero_mem_closure_SigmaPrime := fs.zero_mem_closure_SigmaPrime
  det_top_ge := fs.det_top_ge

end familyStanding

/-! ## 4. Degenerate-case emptiness checks -/

section DegenerateCases

theorem isEmpty_familyStanding_dim_zero (p q : ℕ) : IsEmpty (familyStanding 0 p q) :=
  ⟨fun fs => (isEmpty_standing_dim_zero p q).false fs.st⟩

theorem isEmpty_familyStanding_dim_one (p q : ℕ) : IsEmpty (familyStanding 1 p q) :=
  ⟨fun fs => by have := fs.two_le_n; omega⟩

theorem isEmpty_familyStanding_zero_q (n p : ℕ) : IsEmpty (familyStanding n p 0) :=
  ⟨fun fs => (isEmpty_standing_zero_q n p).false fs.st⟩

theorem isEmpty_familyStanding_top_q (n p : ℕ) : IsEmpty (familyStanding n p n) :=
  ⟨fun fs => Nat.lt_irrefl n fs.hq_lt_n⟩

theorem isEmpty_familyStanding_q_ge {n p q : ℕ} (hq : n ≤ q) : IsEmpty (familyStanding n p q) :=
  ⟨fun fs => Nat.not_lt_of_ge hq fs.hq_lt_n⟩

theorem isEmpty_familyStanding_p_gt {n p q : ℕ} (hp : n < p) : IsEmpty (familyStanding n p q) :=
  ⟨fun fs => (isEmpty_standing_p_gt hp).false fs.st⟩

end DegenerateCases

end Catlin.C83.W9
