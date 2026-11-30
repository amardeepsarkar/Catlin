import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W4a.Notation
import Catlin.Cited.Hermitian
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem fderiv_eq_zero_of_vanish_tailSubspace {n m : ℕ}
    {V : Set (Cn n)} (hV : IsOpen V) {f : Cn n → ℂ}
    (hf : ∀ u ∈ V ∩ tailSubspace n m, f u = 0)
    {w : Cn n} (hw : w ∈ V ∩ tailSubspace n m)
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
    have hevV : ∀ᶠ t : ℝ in nhds 0, w + t • v ∈ V :=
      hγ.continuousAt.eventually (hV.mem_nhds (by simpa using hw.1))
    have hev0 : (fun t : ℝ => f (w + t • v)) =ᶠ[nhds 0] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [hevV] with t htV
      refine hf (w + t • v) ⟨htV, fun i hi => ?_⟩
      simp [PiLp.add_apply, PiLp.smul_apply, hw.2 i hi, hv i hi]
    have hzero_deriv : HasDerivAt (fun t : ℝ => f (w + t • v)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev0
    exact hcomp.unique hzero_deriv
  · simp [fderiv_zero_of_not_differentiableAt hdf]

private theorem e_mem_tailSubspace {n m : ℕ} {j : Fin n} (hj : m ≤ j.val) :
    (Cn.e j : Cn n) ∈ tailSubspace n m := by
  intro i hi
  have hij : i ≠ j := fun h => by subst h; omega
  simp [hij]

private theorem I_smul_e_mem_tailSubspace {n m : ℕ} {j : Fin n} (hj : m ≤ j.val) :
    Complex.I • (Cn.e j : Cn n) ∈ tailSubspace n m := by
  intro i hi
  have hij : i ≠ j := fun h => by subst h; omega
  simp [hij]

private theorem dz_eq_zero_of_vanish_tailSubspace {n m : ℕ}
    {V : Set (Cn n)} (hV : IsOpen V) {f : Cn n → ℂ}
    (hf : ∀ u ∈ V ∩ tailSubspace n m, f u = 0)
    {w : Cn n} (hw : w ∈ V ∩ tailSubspace n m)
    {j : Fin n} (hj : m ≤ j.val) :
    dz j f w = 0 := by
  simp only [dz, dzDir]
  rw [fderiv_eq_zero_of_vanish_tailSubspace hV hf hw (e_mem_tailSubspace hj),
    fderiv_eq_zero_of_vanish_tailSubspace hV hf hw (I_smul_e_mem_tailSubspace hj)]
  ring

private theorem dzbar_eq_zero_of_vanish_tailSubspace {n m : ℕ}
    {V : Set (Cn n)} (hV : IsOpen V) {f : Cn n → ℂ}
    (hf : ∀ u ∈ V ∩ tailSubspace n m, f u = 0)
    {w : Cn n} (hw : w ∈ V ∩ tailSubspace n m)
    {j : Fin n} (hj : m ≤ j.val) :
    dzbar j f w = 0 := by
  simp only [dzbar, dzbarDir]
  rw [fderiv_eq_zero_of_vanish_tailSubspace hV hf hw (e_mem_tailSubspace hj),
    fderiv_eq_zero_of_vanish_tailSubspace hV hf hw (I_smul_e_mem_tailSubspace hj)]
  ring

private theorem leviForm_symm {n : ℕ} {ρ : Cn n → ℝ} {z : Cn n}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) z) (x y : Cn n) :
    LeviForm ρ z y x = conj (LeviForm ρ z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx ρ)) z) = dz b (dzbar a (cplx ρ)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx ρ) w)) = dz b (cplx ρ) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hρ b a]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private theorem leviForm_e_left {n : ℕ} (ρ : Cn n → ℝ) (z : Cn n) (j : Fin n) (ξ : Cn n) :
    LeviForm ρ z (Cn.e j) ξ = ∑ k : Fin n, dz j (dzbar k (cplx ρ)) z * conj (ξ k) := by
  rw [LeviForm_def, Finset.sum_eq_single j]
  · simp
  · intro a _ haj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [haj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem leviForm_e_diag {n : ℕ} (ρ : Cn n → ℝ) (z : Cn n) (j : Fin n) :
    LeviForm ρ z (Cn.e j) (Cn.e j) = dz j (dzbar j (cplx ρ)) z := by
  rw [leviForm_e_left, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- [c84:aux:W4-psh-null] Coordinate directions tangent to a zero coordinate subspace
`S = {z ∈ V : z_1 = ⋯ = z_m = 0}` of a `C²` plurisubharmonic function `ρ` on open `V ⊆ ℂⁿ` lie in
the kernel of the complex Hessian `∂∂̄ρ(z)` along `S`. -/
theorem pshNull {n m : ℕ} (hm : m < n)
    {V : Set (Cn n)} (hV : IsOpen V)
    {ρ : Cn n → ℝ} (hpsh : IsPshOn V ρ)
    (hzero : ∀ z ∈ V ∩ tailSubspace n m, ρ z = 0) :
    ∀ z ∈ V ∩ tailSubspace n m, ∀ j : Fin n, m ≤ j.val →
      (∀ ξ : Cn n, ∑ k : Fin n, dz j (dzbar k (cplx ρ)) z * conj (ξ k) = 0) ∧
      (∀ Y : VField n,
        CVField.ddbar (cplx ρ) (CVField.ofHol (VField.coord j)) (CVField.ofBar Y) z = 0) := by
  have _ := hm
  intro z hz j hj
  -- Step 1: ρ vanishes along z + t e_j near t = 0, hence ρ_{j j̄}(z) = 0.
  have step1 : dz j (dzbar j (cplx ρ)) z = 0 := by
    have hcplx : ∀ u ∈ V ∩ tailSubspace n m, cplx ρ u = 0 := fun u hu => by
      simp [cplx, hzero u hu]
    have hdzbar : ∀ u ∈ V ∩ tailSubspace n m, dzbar j (cplx ρ) u = 0 := fun u hu =>
      dzbar_eq_zero_of_vanish_tailSubspace hV hcplx hu hj
    exact dz_eq_zero_of_vanish_tailSubspace hV hdzbar hz hj
  -- Step 2: LeviForm ρ z is Hermitian PSD with diagonal entry 0 at e_j, so e_j ∈ ker h.
  have step2 : ∀ ξ : Cn n, ∑ k : Fin n, dz j (dzbar k (cplx ρ)) z * conj (ξ k) = 0 := by
    have hρ2 : ContDiffAt ℝ 2 (cplx ρ) z :=
      hpsh.1.cplx.contDiffAt (hV.mem_nhds hz.1)
    let h : Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ :=
      Catlin.Standard.Algebra.mkHermitianForm
        (LeviForm ρ z)
        (LeviForm_add_left ρ z)
        (LeviForm_smul_left ρ z)
        (leviForm_symm hρ2)
    have hdiag : h (Cn.e j) (Cn.e j) = 0 := by
      change LeviForm ρ z (Cn.e j) (Cn.e j) = 0
      rw [leviForm_e_diag, step1]
    have hker : Cn.e j ∈ LinearMap.ker h :=
      Catlin.Cited.hermitian_b h (leviForm_symm hρ2) (hpsh.2 z hz.1) hdiag
    intro ξ
    have hξ : h (Cn.e j) ξ = 0 :=
      (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff h (Cn.e j)).mp hker ξ
    rw [← leviForm_e_left]
    exact hξ
  refine ⟨step2, fun Y => ?_⟩
  rw [CVField.ddbar_ofHol_ofBar]
  change LeviForm ρ z (Cn.e j) (Y z) = 0
  rw [leviForm_e_left]
  exact step2 (Y z)

end Catlin.C84.W4
