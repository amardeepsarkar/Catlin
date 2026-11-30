import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W4b.Hcalculus
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem map_toFn_eq_of {n m : ℕ} (M : Matrix (Fin m) (Fin m) (Poly (Fin n))) (z : Cn n) :
    M.map (fun p => Poly.toFn p z) = Matrix.of fun r i => Poly.toFn (M r i) z := by
  ext r i
  rfl

private theorem toFn_smul_apply {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (c • p) z = c * Poly.toFn p z := by
  simp [Poly.toFn, Poly.zeval, MvPolynomial.smul_eq_C_mul]

/-- [c84:aux:W4-det-weight] Weight homogeneity of determinants, adjugates, and pointwise inverses of
matrices with entries in `ℋ(u_r - v_i; Λ)`. -/
theorem detWeight {n m : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    (hm : 1 ≤ m) (u v : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) (Poly (Fin n)))
    (hM : ∀ r i : Fin m, M r i ∈ Hclass Λ.recip (u r - v i)) :
    M.det ∈ Hclass Λ.recip ((∑ r : Fin m, u r) - ∑ i : Fin m, v i) ∧
    (∀ i r : Fin m,
      M.adjugate i r ∈ Hclass Λ.recip
        ((∑ r' ∈ Finset.univ.erase r, u r') - ∑ i' ∈ Finset.univ.erase i, v i')) ∧
    ((∑ r : Fin m, u r) = (∑ i : Fin m, v i) →
      (M.map (fun p => Poly.toFn p 0)).det ≠ 0 →
      (∀ z : Cn n,
        (M.map (fun p => Poly.toFn p z)).det = (M.map (fun p => Poly.toFn p 0)).det ∧
        (M.map (fun p => Poly.toFn p z)).det ≠ 0) ∧
      (∀ z : Cn n, IsUnit (M.map (fun p => Poly.toFn p z))) ∧
      (∀ i r : Fin m,
        (fun z : Cn n => (M.map (fun p => Poly.toFn p z))⁻¹ i r) ∈
          HclassFn Λ.recip (v i - u r))) := by
  let _ := hm
  -- Step 1: det M ∈ Hclass(∑ u_r - ∑ v_i; Λ) by the Leibniz expansion
  have step1 : M.det ∈ Hclass Λ.recip ((∑ r : Fin m, u r) - ∑ i : Fin m, v i) :=
    Catlin.Cited.detLeibniz_isHomog_det hM
  -- Step 2: adj(M)_{ir} ∈ Hclass(∑_{r' ≠ r} u_{r'} - ∑_{i' ≠ i} v_{i'}; Λ)
  have step2 : ∀ i r : Fin m,
      M.adjugate i r ∈ Hclass Λ.recip
        ((∑ r' ∈ Finset.univ.erase r, u r') - ∑ i' ∈ Finset.univ.erase i, v i') :=
    fun i r => Catlin.Cited.detLeibniz_isHomog_adjugate hM i r
  -- Step 3: When ∑ u = ∑ v and det M(0) ≠ 0, det M ∈ Hclass(0; Λ) = ℂ is constant ≠ 0 and M(z) is a unit
  have step3 :
      (∑ r : Fin m, u r) = (∑ i : Fin m, v i) →
        (M.map (fun p => Poly.toFn p 0)).det ≠ 0 →
        (∀ z : Cn n,
          (M.map (fun p => Poly.toFn p z)).det = (M.map (fun p => Poly.toFn p 0)).det ∧
          (M.map (fun p => Poly.toFn p z)).det ≠ 0) ∧
        (∀ z : Cn n, IsUnit (M.map (fun p => Poly.toFn p z))) := by
    intro hsum hdet0
    have hdet_mem0 : M.det ∈ Hclass Λ.recip 0 := by
      simpa [hsum, sub_self] using step1
    have hfn_mem0 : Poly.toFn M.det ∈ HclassFn Λ.recip 0 := ⟨M.det, hdet_mem0, rfl⟩
    rw [(Hcalculus Λ hfin).1.2.2.2] at hfn_mem0
    rcases hfn_mem0 with ⟨c, hc⟩
    have hconst : ∀ z : Cn n,
        (M.map (fun p => Poly.toFn p z)).det = (M.map (fun p => Poly.toFn p 0)).det := by
      intro z
      rw [map_toFn_eq_of M z, ← Catlin.Cited.detLeibniz_toFn_det,
        map_toFn_eq_of M 0, ← Catlin.Cited.detLeibniz_toFn_det, ← hc]
    refine ⟨fun z => ⟨hconst z, (hconst z).symm ▸ hdet0⟩, fun z => ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr ((hconst z).symm ▸ hdet0)
  -- Step 4: M(z)⁻¹ = (det M(0))⁻¹ • adj(M)(z), so (M⁻¹)_{ir} ∈ HclassFn(v_i - u_r; Λ)
  have step4 :
      (∑ r : Fin m, u r) = (∑ i : Fin m, v i) →
        (M.map (fun p => Poly.toFn p 0)).det ≠ 0 →
        ∀ i r : Fin m,
          (fun z : Cn n => (M.map (fun p => Poly.toFn p z))⁻¹ i r) ∈
            HclassFn Λ.recip (v i - u r) := by
    intro hsum hdet0 i r
    have herase :
        (∑ r' ∈ Finset.univ.erase r, u r') - ∑ i' ∈ Finset.univ.erase i, v i' = v i - u r := by
      have hr : (∑ r' ∈ Finset.univ.erase r, u r') + u r = ∑ r' : Fin m, u r' :=
        Finset.sum_erase_add Finset.univ u (Finset.mem_univ r)
      have hi : (∑ i' ∈ Finset.univ.erase i, v i') + v i = ∑ i' : Fin m, v i' :=
        Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
      linarith
    have hadj_mem : M.adjugate i r ∈ Hclass Λ.recip (v i - u r) := herase ▸ step2 i r
    refine ⟨((M.map (fun p => Poly.toFn p 0)).det)⁻¹ • M.adjugate i r,
      Hclass.smul _ hadj_mem, ?_⟩
    funext z
    rw [toFn_smul_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      ((step3 hsum hdet0).1 z).1, map_toFn_eq_of M z, ← Catlin.Cited.detLeibniz_toFn_adjugate]
  exact ⟨step1, step2, fun hsum hdet0 =>
    ⟨(step3 hsum hdet0).1, (step3 hsum hdet0).2, step4 hsum hdet0⟩⟩

end Catlin.C84.W4
