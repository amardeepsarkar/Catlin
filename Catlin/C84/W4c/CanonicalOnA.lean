import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4b.CanonicalFields
import Catlin.C84.W4c.Eq81eq82
import Catlin.C84.W4d.Model10

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-Lc-on-A] Under `(6.2)_η` and the standing hypotheses of Theorem 6.1 at level `η`, for each tail index `j ∈ {η + 1, …, n}` the head coefficients of the canonical `(1,0)` field `L^c_j` vanish along `A = A_{η+1}`, i.e. `L^c_j(z) = ∂_{z_j}` for all `z ∈ A` (Catlin 1984, p. 573, lines 1–9). -/
theorem canonicalOnA {n p η : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p η}
    (h : Thm61Hyp p η Λ B) (h62 : Level62 p η) :
    ∀ j : Fin n, η ≤ j.val → ∀ z ∈ tailSubspace n η,
      (∀ i : Fin n, i.val < η → canonicalField B.toBoundaryData p η B.hvn j z i = 0) ∧
      canonicalField B.toBoundaryData p η B.hvn j z = Cn.e j := by
  intro j hj z hz
  have h81 := eq81eq82 h h62
  have step1 :
      (∀ k : Fin n, IsActiveSystemIdx p η k → dz j (cplx (B.r k)) z = 0) ∧
      (∀ m : Fin n, IsSpecialIdx p m →
        CVField.ddbar (cplx B.r1) (CVField.ofHol (VField.coord j)) (CVField.ofBar (B.L m)) z = 0) := by
    refine ⟨h81.2.2.1 z hz j hj, fun m hm => ?_⟩
    rw [CVField.ddbar_ofHol_ofBar]
    exact h81.2.2.2 z hz j hj m hm
  have step2 : canonicalField B.toBoundaryData p η B.hvn j z = Cn.e j :=
    (canonicalFields h.hv Λ h.isStandard h.inGammaNV B h.isHomog h.isNormalized).2.2.2
      j hj z step1.1 step1.2
  refine ⟨fun i hi => ?_, step2⟩
  have hij : i ≠ j := fun heq => by subst heq; omega
  simp [step2, Cn.e_apply, hij]

end Catlin.C84.W4
