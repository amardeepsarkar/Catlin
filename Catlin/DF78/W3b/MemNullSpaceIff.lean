import Catlin.DF78.W3b.NullSpace
import Catlin.Cited.PsdKernel

set_option autoImplicit false

open scoped ContDiff ComplexOrder
open Catlin

namespace Catlin.DF78

/-- [df78:aux:W3-null-diag] Diagonal characterization and sesquilinear vanishing of the Levi-null space of a smooth plurisubharmonic function. -/
theorem memNullSpaceIff {N : ℕ} {U : Set (Cn N)} {r : Cn N → ℝ} {z : Cn N}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U) (hpsh : Catlin.C84.IsPshOn U r) (hz : z ∈ U)
    (A : Cn N) :
    (A ∈ nullSpace r z ↔ dAt (cplx r) z A = 0 ∧ leviAt (cplx r) z A A = 0) ∧
      (A ∈ nullSpace r z → ∀ B : Cn N,
        leviAt (cplx r) z A B = 0 ∧ leviAt (cplx r) z B A = 0) := by
  have _ := hr
  set H : Matrix (Fin N) (Fin N) ℂ := (complexHessian r z).transpose
  have step1 : A ∈ nullSpace r z ↔
      dAt (cplx r) z A = 0 ∧ H.mulVec (fun a => A a) = 0 := by
    rw [mem_nullSpace_iff, funext_iff]
    refine and_congr_right' (forall_congr' fun b => ?_)
    rw [complexHessian_transpose_mulVec, Pi.zero_apply]
  have step2 : H.PosSemidef ∧
      ∀ X Y : Cn N, leviAt (cplx r) z X Y =
        dotProduct (star fun b => Y b) (H.mulVec fun a => X a) := by
    have hpsd : (complexHessian r z).PosSemidef :=
      ((isPshOn_iff_complexHessian_posSemidef hU).mp hpsh).2 z hz
    exact ⟨(posSemidef_transpose_iff (complexHessian r z)).mpr hpsd,
      fun X Y => leviAt_eq_dotProduct_complexHessian r z X Y⟩
  have step3 : dotProduct (star fun a => A a) (H.mulVec fun a => A a) = 0 ↔
      H.mulVec (fun a => A a) = 0 :=
    ⟨Catlin.Cited.psdKernel.1 step2.1, fun h0 => by rw [h0, dotProduct_zero]⟩
  have step4 : (A ∈ nullSpace r z ↔ dAt (cplx r) z A = 0 ∧ leviAt (cplx r) z A A = 0) ∧
      (A ∈ nullSpace r z → ∀ B : Cn N,
        leviAt (cplx r) z A B = 0 ∧ leviAt (cplx r) z B A = 0) := by
    have hiff : A ∈ nullSpace r z ↔ dAt (cplx r) z A = 0 ∧ leviAt (cplx r) z A A = 0 := by
      rw [step1, step2.2 A A, step3]
    refine ⟨hiff, fun hA B => ?_⟩
    have hdiag : dotProduct (star fun a => A a) (H.mulVec fun a => A a) = 0 := by
      rw [← step2.2 A A]
      exact (hiff.mp hA).2
    rw [step2.2 A B, step2.2 B A]
    exact Catlin.Cited.psdKernel_dotProduct_zero_both step2.1 hdiag (fun b => B b)
  exact step4

end Catlin.DF78
