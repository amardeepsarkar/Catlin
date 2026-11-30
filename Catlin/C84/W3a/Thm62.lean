import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.MasterInduction

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:thm:6.2] Catlin's Theorem 6.2 (Catlin 1984, p. 551): if a normalized plurisubharmonic
homogeneous boundary system `ℬ_v ∈ ℋ_{p, n-v}(Λ)` (`p + 1 ≤ v ≤ n - 1`) for a finite standard
weight `Λ ∈ Γ_{n, v+1}` satisfies `𝒞^v(0) = (λ_1, …, λ_v)` and `ℒ ∂r_1(0) = 0` for every
homogeneous `(v + 1)`-admissible ordered list `ℒ`, then `r_k(0, …, 0, z_{v+1}, …, z_n) = 0` for
all `(z_{v+1}, …, z_n) ∈ ℂ^{n-v}` and `k ∈ {1, p + 2, …, v}`. -/
theorem thm62 {n p v : ℕ} (hv : v < n)
    (B : BoundarySystem n Set.univ 0 p v)
    (Λ : Weight n)
    (hGamma : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (hHomog : B ∈ HomogeneousSystem p v Λ)
    (hNorm : Normalized p v B.toBoundaryData)
    (hComm : commutatorMultitypeV B = Λ.prefixTuple v)
    (hLists : W4.AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData)
    (hPsh : IsPshOn Set.univ B.r1) :
    ∀ k : Fin n, W4.IsActiveSystemIdx p v k →
      ∀ z : Cn n, B.r k (W4.tailProj v z) = 0 := by
  -- Step 1: Extract `(6.2)_v` (`W4.Level62 p v`) from the master simultaneous induction (`c84:thm:induction`).
  have step1 : W4.Level62 p v :=
    (W4.masterInduction p v).thm62 B.hpv le_rfl
  -- Step 2: Assemble the Theorem 6.1/6.2 hypothesis package `W4.Thm61Hyp p v Λ B`.
  have step2 : W4.Thm61Hyp p v Λ B :=
    { hv := hv
      inGammaNV := hGamma
      isStandard := hStd
      isHomog := hHomog
      isNormalized := hNorm
      isPsh := hPsh
      commutator_eq := hComm
      lists_vanish := hLists }
  -- Step 3: Apply `(6.2)_v` to deduce vanishing on the tail subspace `A_{v+1}` (`W4.Thm62Concl`).
  have step3 : W4.Thm62Concl p v B.toBoundaryData :=
    step1 Λ B step2
  -- Step 4: Translate vanishing on `tailSubspace n v` into vanishing on `W4.tailProj v z`.
  have step4 : ∀ k : Fin n, W4.IsActiveSystemIdx p v k →
      ∀ z : Cn n, B.r k (W4.tailProj v z) = 0 :=
    W4.thm62Concl_iff_tailProj.mp step3
  exact step4

end Catlin.C84
