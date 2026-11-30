import Mathlib
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.Prop32
import Catlin.C84.W1b.TangentialCoeff
import Catlin.C84.W1b.VclassCalculus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem vclass10_of_isSectionT {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hWv : HypWv Λ B)
    (η : Fin n) (g : GermConvention n U 0)
    (hpη : p + 1 ≤ η.val) (hηv : η.val ≤ v)
    (hg : B.toBoundaryData.IsSectionT U p η.val B.hn 0 g) :
    g.field ∈ Vclass10 Λ.recip (Λ.recip η) := by
  obtain ⟨Bη, hBη⟩ := (BoundarySystem.trunc B hpη hηv).1
  have hWη : HypWv Λ Bη := hWv.prefix_of_toBoundaryData_eq hηv hBη
  have hgη : Bη.toBoundaryData.IsSectionT U p η.val Bη.hn 0 g := by
    rw [BoundaryData.IsSectionT, hBη]
    exact hg
  exact (prop32 Λ Bη η.isLt hWη g hgη).2

/-- [c84:aux:W1-letter-weights] Every germ in `𝒯_η` and its conjugate lie in `𝒱(1/λ_η; Λ)` under `(W_v)`. -/
theorem letterWeights {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hWv : HypWv Λ B) :
    (∀ (η : Fin n) (g : GermConvention n U 0),
      ((η.val = 1 ∧ IsSectionT2 B.r1 g) ∨
        (p + 1 ≤ η.val ∧ η.val ≤ v ∧
          B.toBoundaryData.IsSectionT U p η.val B.hn 0 g)) →
      CVField.ofHol g.field ∈ Vclass Λ.recip (Λ.recip η) ∧
      CVField.ofBar g.field ∈ Vclass Λ.recip (Λ.recip η)) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val < v →
      CVField.ofHol (B.L j) ∈ Vclass Λ.recip (Λ.recip j) ∧
      CVField.ofBar (B.L j) ∈ Vclass Λ.recip (Λ.recip j)) := by
  -- Step 1: η = 2 (η.val = 1), p ≥ 1: λ_2 = 2; apply tangentialCoeff.
  have step1 : ∀ (η : Fin n) (g : GermConvention n U 0),
      1 ≤ p → η.val = 1 → IsSectionT2 B.r1 g →
      g.field ∈ Vclass10 Λ.recip (Λ.recip η) := by
    intro η g hp hη1 hg2
    have htang : g.field.apply (cplx B.r1) =ᶠ[nhds 0] 0 :=
      Filter.eventuallyEq_of_mem (g.isOpen_nhd.mem_nhds g.mem_nhd) fun w hw => hg2 w hw
    have hmem : g.field ∈ Vclass10 Λ.recip (1 / 2) :=
      ((tangentialCoeff (hn := B.hn) Λ B.r1 hWv.r1_mem_one (B.r1_def.dr_ne 0 B.hz₀)
        (hWv.hypW.apply_zero B.hn) (fun _ hj => hWv.hypW.two_le_of_one_le hj)).2
        g.field g.smoothNear htang).1
    have hrec : Λ.recip η = 1 / 2 := by
      rw [hWv.hypW.recip_of_between (by omega) (by omega)]
      norm_num
    rwa [hrec]
  -- Step 2: η = 2 (η.val = 1), p = 0: T_2(0) = T_{p+2}(B_{p+1})_0; apply prop32 to B_1.
  have step2 : ∀ (η : Fin n) (g : GermConvention n U 0),
      p = 0 → η.val = 1 → IsSectionT2 B.r1 g →
      g.field ∈ Vclass10 Λ.recip (Λ.recip η) := by
    intro η g hp hη1 hg2
    have hpη : p + 1 ≤ η.val := by omega
    have hηv : η.val ≤ v := by have := B.hpv; omega
    have hgT : B.toBoundaryData.IsSectionT U p η.val B.hn 0 g :=
      ⟨hg2, fun j hj1 hjp => by omega, fun k hk1 hkη => by omega⟩
    exact vclass10_of_isSectionT Λ B hWv η g hpη hηv hgT
  -- Step 3: η ∈ [p + 2, min(v + 1, n)] (p + 1 ≤ η.val ≤ v): apply BoundarySystem.trunc and prop32.
  have step3 : ∀ (η : Fin n) (g : GermConvention n U 0),
      p + 1 ≤ η.val → η.val ≤ v → B.toBoundaryData.IsSectionT U p η.val B.hn 0 g →
      g.field ∈ Vclass10 Λ.recip (Λ.recip η) :=
    fun η g hpη hηv hgT => vclass10_of_isSectionT Λ B hWv η g hpη hηv hgT
  -- Step 4: Conjugates via Vclass.calculus(e), and special fields L_j via (BS1) and (BS2)(a).
  have step4 :
      (∀ (η : Fin n) (L : VField n),
        L ∈ Vclass10 Λ.recip (Λ.recip η) →
        CVField.ofHol L ∈ Vclass Λ.recip (Λ.recip η) ∧
        CVField.ofBar L ∈ Vclass Λ.recip (Λ.recip η)) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val < v →
        CVField.ofHol (B.L j) ∈ Vclass Λ.recip (Λ.recip j) ∧
        CVField.ofBar (B.L j) ∈ Vclass Λ.recip (Λ.recip j)) := by
    have hboth : ∀ (η : Fin n) (L : VField n),
        L ∈ Vclass10 Λ.recip (Λ.recip η) →
        CVField.ofHol L ∈ Vclass Λ.recip (Λ.recip η) ∧
        CVField.ofBar L ∈ Vclass Λ.recip (Λ.recip η) := by
      intro η L hL
      have hhol : CVField.ofHol L ∈ Vclass Λ.recip (Λ.recip η) :=
        ofHol_mem_Vclass_iff.mpr hL
      have hbar : CVField.ofBar L ∈ Vclass Λ.recip (Λ.recip η) :=
        ((Vclass.calculus Λ).1.2.2.2.2.1 (Λ.recip η)).2.2.2.1 (CVField.ofHol L) hhol
      exact ⟨hhol, hbar⟩
    refine ⟨hboth, fun j hj1 hjv => ?_⟩
    let g : GermConvention n U 0 :=
      GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L j) (B.Lj_smooth j hj1 hjv)
    by_cases hjp : j.val ≤ p
    · let η₁ : Fin n := ⟨1, Nat.lt_of_le_of_lt hj1 j.isLt⟩
      have hL1 : B.L j ∈ Vclass10 Λ.recip (Λ.recip η₁) :=
        step1 η₁ g (le_trans hj1 hjp) rfl (B.bs1_tang j hj1 hjp)
      rw [← hWv.hypW.recip_eq_recip_one hj1 hjp] at hL1
      exact hboth j (B.L j) hL1
    · have hjp' : p + 1 ≤ j.val := by omega
      have hLj : B.L j ∈ Vclass10 Λ.recip (Λ.recip j) :=
        step3 j g hjp' (Nat.le_of_lt hjv) (B.bs2_a j hjp' hjv)
      exact hboth j (B.L j) hLj
  refine ⟨fun η g hg => step4.1 η g.field ?_, step4.2⟩
  rcases hg with ⟨hη1, hg2⟩ | ⟨hpη, hηv, hgT⟩
  · by_cases hp : p = 0
    · exact step2 η g hp hη1 hg2
    · exact step1 η g (Nat.one_le_iff_ne_zero.mpr hp) hη1 hg2
  · exact step3 η g hpη hηv hgT


end Catlin.C84
