import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass

/-!
# Catlin.C84.W1a.HomogeneousSystem

The class `𝒜_{p,n-v}(Λ)` (`AclassSystem` / `InAclassSystem`, Catlin's hypothesis (4.2)) and the
class `ℋ_{p,n-v}(Λ)` (`HomogeneousSystem` / `HomogeneousSystemOn`) of boundary systems homogeneous
relative to `Λ` (blueprint `c84:def:homog-system`, Catlin 1984, p. 545 and p. 548).

* Note on parameters: the codimension is `n − v`, where `n` is the ambient dimension and `v`
  (`p + 1 ≤ v ≤ n`) is the index parameter of `BoundarySystem n U 0 p v`.
* On `U = Set.univ` (`ℂⁿ`), `HomogeneousSystem p v Λ` consists of polynomial boundary systems on
  all of `ℂⁿ` (`c84:prop:4.4`, `c84:def:normalized`, `c84:thm:6.1`, `c84:aux:W4-conv-notation` (5));
  for a general open neighbourhood `U ∋ 0`, `HomogeneousSystemOn U p v Λ` expresses that `r_k` and
  `L_i` agree on `U` with polynomials in the corresponding `ℋ`-classes (`HclassFnOn U`).
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- Standing base-weight condition of `c84:def:homog-system`: `λ_1 = 1` (`0`) and
`λ_2 = ⋯ = λ_{p+1} = 2` (`1 ≤ j.val ≤ p`). -/
def HasBaseWeights (p : ℕ) (Λ : Weight n) : Prop :=
  (∀ hn : 0 < n, Λ ⟨0, hn⟩ = 1) ∧
  ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ j = 2

/-- Membership of a boundary system `B` about `0` in `𝒜_{p,n-v}(Λ)` (`c84:def:homog-system` (1),
Catlin (4.2)): `HasBaseWeights p Λ` and `r_k ∈ 𝒜(1/λ_k; Λ)` for `k ∈ {1, p+2, …, v}`. -/
def InAclassSystem {U : Set (Cn n)} {p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n U 0 p v) : Prop :=
  HasBaseWeights p Λ ∧
  cplx (B.r ⟨0, B.hn⟩) ∈ Aclass Λ.recip (Λ.recip ⟨0, B.hn⟩) ∧
  ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)

/-- The set `𝒜_{p,n-v}(Λ)` of boundary systems on `U` about `0` satisfying Catlin (4.2). -/
def AclassSystem (U : Set (Cn n)) (p v : ℕ) (Λ : Weight n) :
    Set (BoundarySystem n U 0 p v) :=
  {B | InAclassSystem Λ B}

/-- `B` is homogeneous relative to `Λ` on `U` (`c84:def:homog-system` (2)): `r_k` (`k = 1` and
`p+2 ≤ k ≤ v`) agrees on `U` with a polynomial in `ℋ(1/λ_k; Λ)` and each `L_i` (`2 ≤ i ≤ v`) has
coefficients agreeing on `U` with polynomials in `ℋ(1/λ_j − 1/λ_i; Λ)`. -/
def IsHomogRelativeTo {U : Set (Cn n)} {p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n U 0 p v) : Prop :=
  cplx (B.r ⟨0, B.hn⟩) ∈ HclassFnOn U Λ.recip (Λ.recip ⟨0, B.hn⟩) ∧
  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    cplx (B.r k) ∈ HclassFnOn U Λ.recip (Λ.recip k)) ∧
  (∀ i : Fin n, 1 ≤ i.val → i.val < v → ∀ j : Fin n,
    (B.L i).coeff j ∈ HclassFnOn U Λ.recip (Λ.recip j - Λ.recip i))

/-- The set `ℋ_{p,n-v}(Λ)` on an arbitrary open set `U ∋ 0`: homogeneous elements of
`𝒜_{p,n-v}(Λ)` on `U`. -/
def HomogeneousSystemOn (U : Set (Cn n)) (p v : ℕ) (Λ : Weight n) :
    Set (BoundarySystem n U 0 p v) :=
  {B | InAclassSystem Λ B ∧ IsHomogRelativeTo Λ B}

/-- [c84:def:homog-system] The set `ℋ_{p,n-v}(Λ)` of homogeneous boundary systems of rank `p` and
codimension `n − v` on `ℂⁿ` (`Set.univ`) about the origin relative to `Λ`: boundary systems in
`𝒜_{p,n-v}(Λ)` whose defining functions `r_k` lie in `ℋ(1/λ_k; Λ)` and whose special fields `L_i`
lie in `ℋ^{\mathrm{vf}}(1/λ_i; Λ)`. -/
def HomogeneousSystem (p v : ℕ) (Λ : Weight n) :
    Set (BoundarySystem n Set.univ 0 p v) :=
  HomogeneousSystemOn Set.univ p v Λ

section API

theorem homogeneousSystemOn_subset_aclassSystem (U : Set (Cn n)) (p v : ℕ) (Λ : Weight n) :
    HomogeneousSystemOn U p v Λ ⊆ AclassSystem U p v Λ :=
  fun _ h => h.1

theorem homogeneousSystem_subset_aclassSystem (p v : ℕ) (Λ : Weight n) :
    HomogeneousSystem p v Λ ⊆ AclassSystem (Set.univ : Set (Cn n)) p v Λ :=
  fun _ h => h.1

theorem isHomogRelativeTo_univ_iff {p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) :
    IsHomogRelativeTo Λ B ↔
      cplx (B.r ⟨0, B.hn⟩) ∈ HclassFn Λ.recip (Λ.recip ⟨0, B.hn⟩) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx (B.r k) ∈ HclassFn Λ.recip (Λ.recip k)) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val < v → B.L i ∈ HclassVF10 Λ.recip (Λ.recip i)) := by
  simp only [IsHomogRelativeTo, HclassFnOn_univ, HclassVF10, Set.mem_ofPred_eq]

end API

end Catlin.C84
