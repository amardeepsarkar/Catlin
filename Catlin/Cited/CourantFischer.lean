import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.Hermitian
import Catlin.Standard.Algebra.SpectralHermitianAux
import Catlin.Standard.Algebra.CourantFischer

/-!
# Courant–Fischer min–max theorem (`found:courant-fischer`)

Formalizes the foundational leaf `found:courant-fischer` (Chapter W8,
`blueprint/src/chapters/W8_foundations.tex:72`, Horn–Johnson, *Matrix Analysis*, Theorem 4.2.6)
as `Catlin.Cited.courantFischer`, derived from `Catlin.Standard.Algebra.CourantFischer` and
`Catlin.Standard.Algebra.SpectralHermitianAux` with zero `sorry` and no extra axioms.

Provides:
* `courantFischer` (`[found:courant-fischer]`): for Hermitian `A ∈ ℂ^{n × n}` and `1 ≤ k ≤ n`,
  both the `⨆` / `⨅` variational equalities and genuine `IsGreatest` / `IsLeast` attainment for
  `β_k = max_{dim S = n - k + 1} min_{c ∈ S, ‖c‖ = 1} Re(c* A c)` and
  `β_1 = min_{‖c‖ = 1} Re(c* A c)`, together with the explicit Rayleigh sum identity
  `c* A c = ∑_{j,l} A_{jl} conj(c_j) c_l` and realness `(c* A c).im = 0`.
* `courantFischer_minMax`: dual `min_{dim T = k} max_{c ∈ T, ‖c‖ = 1}` and `β_n = max_{‖c‖ = 1}`
  characterizations.
* `courantFischer_sesq`: full Courant–Fischer max–min theorem in Catlin's first-slot-linear
  sesquilinear convention `Re(∑_{j,l} A_{jl} s_j conj(s_l))` (obtained via `A.map conj = A.transpose`,
  matching the parenthetical remark in `found:courant-fischer`).
* Direct subspace lower-bound and `Catlin.sumSmallestEig` transfer corollaries (including pullback
  along linear equivalences `e : Cn n ≃ₗ[ℂ] E`) for `Catlin.C87.W8.HqElementary`
  (`c87:aux:W8-Hq-elementary`) and `Catlin.C87.W8.cfTransfer` (`c87:aux:W8-CF-transfer`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-! ### Main leaf declaration -/

/-- [found:courant-fischer] Courant–Fischer min–max theorem: for a Hermitian matrix
`A ∈ ℂ^{n × n}` with ascending real eigenvalues `β = Standard.Algebra.sortedEigenvalues hA`
(`β₀ ≤ ⋯ ≤ β_{n-1}`, corresponding to 1-based `β_1 ≤ ⋯ ≤ β_n`) and `1 ≤ k ≤ n`,
`β_k = max_{dim S = n - k + 1} min_{c ∈ S, ‖c‖ = 1} Re(c* A c)` and
`β_1 = min_{‖c‖ = 1} Re(c* A c)`, where `S` ranges over complex linear subspaces
`Submodule ℂ (Cn n)` of `ℂⁿ`, `c* A c = dotProduct (star c.ofLp) (A.mulVec c.ofLp) =
∑ j, ∑ l, A j l * conj (c j) * c l` is real (`im = 0`), and both the subspace maximum and the
unit-sphere minima are attained (`IsGreatest` / `IsLeast`).
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), Thm. 4.2.6. -/
theorem courantFischer {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let β := Standard.Algebra.sortedEigenvalues hA
    let rayleigh : Cn n → ℝ := fun c => (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re
    (∀ c : Cn n,
      dotProduct (star c.ofLp) (A.mulVec c.ofLp) =
        ∑ j : Fin n, ∑ l : Fin n, A j l * conj (c j) * c l ∧
      (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).im = 0) ∧
    (β ⟨k - 1, by omega⟩ =
        ⨆ S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1},
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleigh c.1 ∧
      (∀ S : Submodule ℂ (Cn n), Module.finrank ℂ S = n - k + 1 →
        IsLeast (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleigh c.1)
          (⨅ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleigh c.1)) ∧
      IsGreatest
        (Set.range fun S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1} =>
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleigh c.1)
        (β ⟨k - 1, by omega⟩)) ∧
    (β ⟨0, by omega⟩ = ⨅ c : {c : Cn n // ‖c‖ = 1}, rayleigh c.1 ∧
      IsLeast (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleigh c.1)
        (β ⟨0, by omega⟩)) :=
  ⟨fun c => ⟨Standard.Algebra.dotProduct_star_mulVec_eq_sum A c,
      Standard.Algebra.dotProduct_star_mulVec_im_eq_zero hA c⟩,
    Standard.Algebra.courantFischer_maxMin hA hk1 hkn⟩

/-! ### Companion corollaries: dual min–max, Catlin sesquilinear form, and W8 transfers -/

/-- Dual Courant–Fischer min–max characterization (`1 ≤ k ≤ n`):
`β_k = min_{dim T = k} max_{c ∈ T, ‖c‖ = 1} Re(c* A c)` and
`β_n = max_{‖c‖ = 1} Re(c* A c)` with both `⨅` / `⨆` and `IsLeast` / `IsGreatest` attainment. -/
theorem courantFischer_minMax {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let β := Standard.Algebra.sortedEigenvalues hA
    let rayleigh : Cn n → ℝ := fun c => (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re
    (β ⟨k - 1, by omega⟩ =
        ⨅ T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k},
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleigh c.1 ∧
      (∀ T : Submodule ℂ (Cn n), Module.finrank ℂ T = k →
        IsGreatest (Set.range fun c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1} => rayleigh c.1)
          (⨆ c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1}, rayleigh c.1)) ∧
      IsLeast
        (Set.range fun T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k} =>
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleigh c.1)
        (β ⟨k - 1, by omega⟩)) ∧
    (β ⟨n - 1, by omega⟩ = ⨆ c : {c : Cn n // ‖c‖ = 1}, rayleigh c.1 ∧
      IsGreatest (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleigh c.1)
        (β ⟨n - 1, by omega⟩)) :=
  Standard.Algebra.courantFischer_minMax hA hk1 hkn

/-- Courant–Fischer max–min theorem in Catlin's first-slot-linear sesquilinear convention
`sesq s = (∑ j, ∑ l, A j l * s j * conj (s l)).re` (obtained by applying `courantFischer` to
`A.map conj = A.transpose`, which is Hermitian with identical `sortedEigenvalues`). -/
theorem courantFischer_sesq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let β := Standard.Algebra.sortedEigenvalues hA
    let sesq : Cn n → ℝ := fun s => (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re
    (β ⟨k - 1, by omega⟩ =
        ⨆ S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1},
          ⨅ s : {s : Cn n // s ∈ S.1 ∧ ‖s‖ = 1}, sesq s.1 ∧
      (∀ S : Submodule ℂ (Cn n), Module.finrank ℂ S = n - k + 1 →
        IsLeast (Set.range fun s : {s : Cn n // s ∈ S ∧ ‖s‖ = 1} => sesq s.1)
          (⨅ s : {s : Cn n // s ∈ S ∧ ‖s‖ = 1}, sesq s.1)) ∧
      IsGreatest
        (Set.range fun S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1} =>
          ⨅ s : {s : Cn n // s ∈ S.1 ∧ ‖s‖ = 1}, sesq s.1)
        (β ⟨k - 1, by omega⟩)) ∧
    (β ⟨0, by omega⟩ = ⨅ s : {s : Cn n // ‖s‖ = 1}, sesq s.1 ∧
      IsLeast (Set.range fun s : {s : Cn n // ‖s‖ = 1} => sesq s.1)
        (β ⟨0, by omega⟩)) := by
  have hAc := Standard.Algebra.isHermitian_map_conj_of_isHermitian hA
  have hcf := Standard.Algebra.courantFischer_maxMin hAc hk1 hkn
  have heig : Standard.Algebra.sortedEigenvalues hAc = Standard.Algebra.sortedEigenvalues hA :=
    Standard.Algebra.sortedEigenvalues_map_conj_eq hA
  have hform : ∀ s : Cn n, Standard.Algebra.rayleighForm (A.map conj) s =
      (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re :=
    fun s => (Standard.Algebra.sesqForm_eq_rayleighForm_map_conj hA s).symm
  simp_rw [heig, hform] at hcf
  exact hcf

/-- Dimension-intersection witness (Rayleigh form): on any subspace `S` with
`finrank ℂ S = n - k + 1` (`1 ≤ k ≤ n`), some unit vector `c ∈ S` satisfies
`Re(c* A c) ≤ β_k`. -/
theorem courantFischer_exists_unit_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1) :
    ∃ c : Cn n, c ∈ S ∧ ‖c‖ = 1 ∧
      (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re ≤
        Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  Standard.Algebra.courantFischer_exists_unit_le hA hk1 hkn hS

/-- Dimension-intersection witness (Catlin sesquilinear form): on any subspace `S` with
`finrank ℂ S = n - k + 1` (`1 ≤ k ≤ n`), some unit vector `s ∈ S` satisfies
`(∑ j, ∑ l, A j l * s j * conj (s l)).re ≤ β_k`. -/
theorem courantFischer_sesq_exists_unit_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1) :
    ∃ s : Cn n, s ∈ S ∧ ‖s‖ = 1 ∧
      (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re ≤
        Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
  have hAc := Standard.Algebra.isHermitian_map_conj_of_isHermitian hA
  obtain ⟨s, hsS, hs_norm, hle⟩ := Standard.Algebra.courantFischer_exists_unit_le hAc hk1 hkn hS
  rw [Standard.Algebra.sortedEigenvalues_map_conj_eq hA,
    ← Standard.Algebra.sesqForm_eq_rayleighForm_map_conj hA] at hle
  exact ⟨s, hsS, hs_norm, hle⟩

/-- Rayleigh lower bound on a subspace of complex dimension `n - k + 1` (`1 ≤ k ≤ n`) implies
`a ≤ β_k` (unit-sphere hypothesis). -/
theorem courantFischer_subspace_le_unit {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ c ∈ S, ‖c‖ = 1 → a ≤ (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re) :
    a ≤ Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  Standard.Algebra.le_sortedEigenvalues_of_unit_rayleighForm hA hk1 hkn hS ha

/-- Rayleigh lower bound on a subspace of complex dimension `n - k + 1` (`1 ≤ k ≤ n`) implies
`a ≤ β_k` (homogeneous hypothesis `a * ‖c‖^2 ≤ Re(c* A c)`). -/
theorem courantFischer_subspace_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ c ∈ S, a * ‖c‖ ^ 2 ≤ (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re) :
    a ≤ Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  Standard.Algebra.le_sortedEigenvalues_of_rayleighForm_subspace hA hk1 hkn hS ha

/-- Catlin sesquilinear lower bound on a subspace of complex dimension `n - k + 1` (`1 ≤ k ≤ n`)
implies `a ≤ β_k` (unit-sphere hypothesis). -/
theorem courantFischer_sesq_subspace_le_unit {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ}
    (ha : ∀ s ∈ S, ‖s‖ = 1 → a ≤ (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re) :
    a ≤ Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  Standard.Algebra.le_sortedEigenvalues_of_unit_sesqForm hA hk1 hkn hS ha

/-- Catlin sesquilinear lower bound on a subspace of complex dimension `n - k + 1` (`1 ≤ k ≤ n`)
implies `a ≤ β_k` (homogeneous hypothesis `a * ‖s‖^2 ≤ Re(∑ A_{jl} s_j conj(s_l))`). -/
theorem courantFischer_sesq_subspace_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ}
    (ha : ∀ s ∈ S, a * ‖s‖ ^ 2 ≤ (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re) :
    a ≤ Standard.Algebra.sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  Standard.Algebra.le_sortedEigenvalues_of_sesqForm_subspace hA hk1 hkn hS ha

/-- Global homogeneous Rayleigh lower bound `∀ c, m * ‖c‖^2 ≤ Re(c* A c)` implies
`(q : ℝ) * m ≤ Catlin.sumSmallestEig A q` for all `0 ≤ q ≤ n` (including `q = 0` and `n = 0`). -/
theorem courantFischer_sumSmallestEig_ge {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hqn : q ≤ n) {m : ℝ}
    (hm : ∀ c : Cn n, m * ‖c‖ ^ 2 ≤ (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re) :
    (q : ℝ) * m ≤ Catlin.sumSmallestEig A q :=
  Standard.Algebra.mul_le_sumSmallestEig_of_rayleighForm hA hqn hm

/-- Global homogeneous Catlin sesquilinear lower bound `∀ s, m * ‖s‖^2 ≤ Re(∑ A_{jl} s_j conj(s_l))`
implies `(q : ℝ) * m ≤ Catlin.sumSmallestEig A q` for all `0 ≤ q ≤ n` (including `q = 0` and
`n = 0`; used in Step 5 of `Catlin.C87.W8.HqElementary`). -/
theorem courantFischer_sesq_sumSmallestEig_ge {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hqn : q ≤ n) {m : ℝ}
    (hm : ∀ s : Cn n, m * ‖s‖ ^ 2 ≤ (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re) :
    (q : ℝ) * m ≤ Catlin.sumSmallestEig A q :=
  Standard.Algebra.mul_le_sumSmallestEig_of_sesqForm hA hqn hm

/-- Global Catlin sesquilinear lower bound transported along an arbitrary surjective function or
linear equivalence `e : Cn n → E` (`0 ≤ q ≤ n`, Step 2–5 of `Catlin.C87.W8.HqElementary`). -/
theorem courantFischer_sumSmallestEig_via_map {n q : ℕ} {E : Type*}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hqn : q ≤ n)
    (e : Cn n → E) {N Q : E → ℝ}
    (hN : ∀ c : Cn n, N (e c) = ‖c‖ ^ 2)
    (hQ : ∀ c : Cn n, Q (e c) = (∑ j : Fin n, ∑ l : Fin n, A j l * c j * conj (c l)).re)
    {m : ℝ} (hall_lower : ∀ s : E, m * N s ≤ Q s) :
    (q : ℝ) * m ≤ Catlin.sumSmallestEig A q :=
  Standard.Algebra.mul_le_sumSmallestEig_of_sesqForm hA hqn fun c => by
    have h := hall_lower (e c)
    rwa [hN c, hQ c] at h

/-- Courant–Fischer eigenvalue-sum transfer (Rayleigh form): for `1 ≤ q ≤ n` and
`finrank ℂ S = n - q + 1`, `a * ‖c‖^2 ≤ Re(c* A c)` on `S` and `-b * ‖c‖^2 ≤ Re(c* A c)` on `Cn n`
imply `a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q`. -/
theorem courantFischer_transfer_sumSmallestEig {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - q + 1)
    {a b : ℝ}
    (ha : ∀ c ∈ S, a * ‖c‖ ^ 2 ≤ (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re)
    (hb : ∀ c : Cn n, -b * ‖c‖ ^ 2 ≤ (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re) :
    a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q := by
  have h := Standard.Algebra.transfer_sumSmallestEig_of_rayleighForm hA hq1 hqn hS ha hb
  linarith

/-- Courant–Fischer eigenvalue-sum transfer (Catlin sesquilinear form): for `1 ≤ q ≤ n` and
`finrank ℂ S = n - q + 1`, `a * ‖s‖^2 ≤ Re(∑ A_{jl} s_j conj(s_l))` on `S` and
`-b * ‖s‖^2 ≤ Re(∑ A_{jl} s_j conj(s_l))` on `Cn n` imply
`a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q` (Steps 4–6 of `Catlin.C87.W8.cfTransfer`). -/
theorem courantFischer_sesq_transfer_sumSmallestEig {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - q + 1)
    {a b : ℝ}
    (ha : ∀ s ∈ S, a * ‖s‖ ^ 2 ≤ (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re)
    (hb : ∀ s : Cn n, -b * ‖s‖ ^ 2 ≤ (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re) :
    a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q := by
  have h := Standard.Algebra.transfer_sumSmallestEig_of_sesqForm hA hq1 hqn hS ha hb
  linarith

/-- Metric/frame-ready Courant–Fischer transfer along an arbitrary `ℂ`-linear equivalence
`e : Cn n ≃ₗ[ℂ] E` (`N (e c) = ‖c‖^2`, `Q (e c) = Re(∑ A_{jl} c_j conj(c_l))`), directly matching
Steps 1–6 of `Catlin.C87.W8.cfTransfer`. -/
theorem courantFischer_transfer_via_equiv {n q : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (e : Cn n ≃ₗ[ℂ] E) {N Q : E → ℝ}
    (hN : ∀ c : Cn n, N (e c) = ‖c‖ ^ 2)
    (hQ : ∀ c : Cn n, Q (e c) = (∑ j : Fin n, ∑ l : Fin n, A j l * c j * conj (c l)).re)
    {W : Submodule ℂ E} (hW : Module.finrank ℂ W = n - q + 1)
    {a b : ℝ} (hW_lower : ∀ s ∈ W, a * N s ≤ Q s)
    (hall_lower : ∀ s : E, -b * N s ≤ Q s) :
    a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q :=
  Standard.Algebra.transfer_sumSmallestEig_via_equiv hA hq1 hqn e hN hQ hW hW_lower hall_lower

end Catlin.Cited
