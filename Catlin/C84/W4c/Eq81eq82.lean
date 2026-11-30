import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4b.PshNull

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem fderiv_eq_zero_of_vanish_tailSubspace {n m : ℕ}
    {f : Cn n → ℂ} (hf : ∀ u ∈ tailSubspace n m, f u = 0)
    {w : Cn n} (hw : w ∈ tailSubspace n m)
    {v : Cn n} (hv : v ∈ tailSubspace n m) :
    fderiv ℝ f w v = 0 := by
  by_cases hdf : DifferentiableAt ℝ f w
  · have hγ : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hcomp : HasDerivAt (fun t : ℝ => f (w + t • v)) (fderiv ℝ f w v) 0 := by
      have hw0 : w + (0 : ℝ) • v = w := by simp
      have hf' : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • v) := by
        simpa only [hw0] using hdf.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 hγ
    have hfun : (fun t : ℝ => f (w + t • v)) = fun _ : ℝ => (0 : ℂ) := by
      ext t
      refine hf (w + t • v) fun i hi => ?_
      simp [PiLp.add_apply, PiLp.smul_apply, hw i hi, hv i hi]
    have hzero_deriv : HasDerivAt (fun t : ℝ => f (w + t • v)) 0 0 := by
      rw [hfun]
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
    exact hcomp.unique hzero_deriv
  · simp [fderiv_zero_of_not_differentiableAt hdf]

private theorem dz_eq_zero_of_vanish_tailSubspace {n m : ℕ}
    {f : Cn n → ℂ} (hf : ∀ u ∈ tailSubspace n m, f u = 0)
    {w : Cn n} (hw : w ∈ tailSubspace n m)
    {j : Fin n} (hj : m ≤ j.val) :
    dz j f w = 0 := by
  have he : (Cn.e j : Cn n) ∈ tailSubspace n m := fun i hi => by
    have hij : i ≠ j := fun h => by subst h; omega
    simp [hij]
  have hIe : Complex.I • (Cn.e j : Cn n) ∈ tailSubspace n m := fun i hi => by
    have hij : i ≠ j := fun h => by subst h; omega
    simp [hij]
  simp only [dz, dzDir]
  rw [fderiv_eq_zero_of_vanish_tailSubspace hf hw he,
    fderiv_eq_zero_of_vanish_tailSubspace hf hw hIe]
  ring

private theorem leviForm_e_left {n : ℕ} (ρ : Cn n → ℝ) (z : Cn n) (j : Fin n) (ξ : Cn n) :
    LeviForm ρ z (Cn.e j) ξ = ∑ k : Fin n, dz j (dzbar k (cplx ρ)) z * conj (ξ k) := by
  rw [LeviForm_def, Finset.sum_eq_single j]
  · simp
  · intro a _ haj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [haj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- [c84:aux:W4-81-82] Under `(6.2)_η` and the standing hypotheses of Theorem 6.1 at level `η`, every `r_k` (`k ∈ {1, p + 2, …, η}`) vanishes on `A = A_{η+1}`, `∂∂̄r_1(∂_{z_j}, Ȳ)(z) = 0` on `A` for `j > η` and every `(1,0)` vector `Y`, and in particular `∂_{z_j} r_k(z) = 0` and `∂∂̄r_1(∂_{z_j}, L̄_m)(z) = 0` on `A` for `j > η` and special `m` (Catlin 1984, (8.1)–(8.2)). -/
theorem eq81eq82 {n p η : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p η}
    (h : Thm61Hyp p η Λ B) (h62 : Level62 p η) :
    (∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B.r k z = 0) ∧
    (∀ z ∈ tailSubspace n η, ∀ j : Fin n, η ≤ j.val →
      ∀ Y : Cn n, LeviForm B.r1 z (Cn.e j) Y = 0) ∧
    (∀ z ∈ tailSubspace n η, ∀ j : Fin n, η ≤ j.val →
      ∀ k : Fin n, IsActiveSystemIdx p η k → dz j (cplx (B.r k)) z = 0) ∧
    (∀ z ∈ tailSubspace n η, ∀ j : Fin n, η ≤ j.val →
      ∀ m : Fin n, IsSpecialIdx p m → LeviForm B.r1 z (Cn.e j) (B.L m z) = 0) := by
  have step1 :
      ∀ z ∈ tailSubspace n η, ∀ k : Fin n, IsActiveSystemIdx p η k → B.r k z = 0 :=
    fun z hz k hk => h62 Λ B h k hk z hz
  have step2 :
      ∀ z ∈ tailSubspace n η, ∀ j : Fin n, η ≤ j.val →
        ∀ Y : Cn n, LeviForm B.r1 z (Cn.e j) Y = 0 := by
    have hnull := pshNull h.hv isOpen_univ h.isPsh
      (fun z hz => step1 z hz.2 ⟨0, B.hn⟩ (zero_isActiveSystemIdx B.hn p η))
    intro z hz j hj Y
    rw [leviForm_e_left]
    exact (hnull z ⟨Set.mem_univ z, hz⟩ j hj).1 Y
  have step3 :
      ∀ z ∈ tailSubspace n η, ∀ j : Fin n, η ≤ j.val →
        ∀ k : Fin n, IsActiveSystemIdx p η k → dz j (cplx (B.r k)) z = 0 := by
    intro z hz j hj k hk
    have hcplx : ∀ u ∈ tailSubspace n η, cplx (B.r k) u = 0 := fun u hu => by
      simp [cplx, step1 u hu k hk]
    exact dz_eq_zero_of_vanish_tailSubspace hcplx hz hj
  exact ⟨step1, step2, step3, fun z hz j hj m _ => step2 z hz j hj (B.L m z)⟩

end Catlin.C84.W4
