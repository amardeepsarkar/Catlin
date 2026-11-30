import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31
import Catlin.C84.W1b.LambdaTriangularProps
import Catlin.C84.W1b.AdaptedCoords
import Catlin.C84.W1b.WeightedFrame

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

@[simp]
private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem frame_apply_lt {n v : ℕ}
    (e : Fin n → Fin n → Cn n → ℂ) {i l : Fin n} (hi : v ≤ i.val) (hl : l.val < v)
    (z : Cn n) :
    (Cn.e i + ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v), e i m z • Cn.e m) l =
      e i l z := by
  have hli : l ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hl_mem : l ∈ Finset.univ.filter (fun m : Fin n => m.val < v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  simp only [PiLp.add_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul,
    Cn.e_apply, hli, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hml
    simp [hml.symm]
  · intro hnot
    exact False.elim (hnot hl_mem)

private theorem aclass_finset_sum {n : ℕ} {ι : Type*} (Λ : Weight n) (t : ℝ)
    (s : Finset ι) (f : ι → Cn n → ℂ) (hf : ∀ i ∈ s, f i ∈ Aclass Λ.recip t) :
    (fun z => ∑ i ∈ s, f i z) ∈ Aclass Λ.recip t := by
  classical
  have hbasic := (Aclass.basic Λ).1 t
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z : Cn n => ∑ i ∈ (∅ : Finset ι), f i z) = 0 := by
      funext z
      simp
    rw [h0]
    exact hbasic.1
  | insert a s ha ih =>
    have hfn : (fun z => ∑ i ∈ insert a s, f i z) = f a + (fun z => ∑ i ∈ s, f i z) := by
      funext z
      simp [Finset.sum_insert ha, Pi.add_apply]
    rw [hfn]
    exact hbasic.2.1 (f a) (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- [c84:prop:3.2] Every germ in 𝒯_{v+1}(ℬ_v)_0 under (W_v) has weight shift 1/λ_{v+1} (Catlin 1984, Proposition 3.2). -/
theorem prop32 {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hv : v < n) (hWv : HypWv Λ B)
    (g : GermConvention n U 0) (hg : B.toBoundaryData.IsSectionT U p v B.hn 0 g) :
    (∀ l : Fin n, g.field.coeff l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip ⟨v, hv⟩)) ∧
    g.field ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) := by
  -- Step 1: Choose A and ψ = ψ_A via adaptedCoords so B' satisfies (W_v) and (N).
  have step1 :
      ∃ (A : Matrix (Fin n) (Fin n) ℂ) (B' : BoundarySystem n (psiMap A⁻¹ ⁻¹' U) 0 p v),
        IsUnit A ∧
        LambdaTriangular Λ A ∧
        HypWv Λ B' ∧
        (∃ c₀ : ℂ, ∀ ξ : Cn n, dAt (cplx B'.r1) 0 ξ = c₀ * ξ ⟨0, B'.hn⟩) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ ξ : Cn n, dAt (cplx (B'.r k)) 0 ξ = ξ k) ∧
        (∃ g' : GermConvention n (psiMap A⁻¹ ⁻¹' U) 0,
          g'.field = VField.pullback (psiMap A⁻¹) g.field ∧
          B'.toBoundaryData.IsSectionT (psiMap A⁻¹ ⁻¹' U) p v B'.hn 0 g') ∧
        VField.pullback (psiMap A) (VField.pullback (psiMap A⁻¹) g.field) = g.field := by
    have hadapt := adaptedCoords Λ B hv hWv
    obtain ⟨A, hA_unit, hA_tri, hA_rows, -⟩ := hadapt.1
    obtain ⟨B', _, hWv', ⟨c₀, _, hc₀⟩, hNk', hTrans, -⟩ :=
      hadapt.2.2 A hA_unit hA_tri hA_rows
    have hTv := hTrans v B.hpv le_rfl
    obtain ⟨g', _, hg'_field, hg'_sec⟩ := hTv.1 g hg
    exact ⟨A, B', hA_unit, hA_tri, hWv', ⟨c₀, hc₀⟩, hNk',
      ⟨g', hg'_field, hg'_sec⟩, (hTv.2.2 g.field).1⟩
  obtain ⟨A, B', hA_unit, hA_tri, hWv', hN1', hNk', ⟨g', hg'_field, hg'_sec⟩, hpull_inv⟩ := step1
  -- Step 2: Expand L' = g'.field in the weighted frame Z^v_i near 0 via weightedFrame.
  have step2 :
      ∃ e : Fin n → Fin n → Cn n → ℂ,
        (∀ i : Fin n, v ≤ i.val →
          ∀ l : Fin n, l.val < v → e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i)) ∧
        (g'.field =ᶠ[nhds 0] fun z =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val),
            g'.field.coeff i z •
              (Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v),
                e i l z • Cn.e l)) ∧
        (∀ i : Fin n, SmoothNear (g'.field.coeff i) 0) := by
    obtain ⟨_, e, _, _, _, hZ_props, hspan⟩ :=
      (weightedFrame Λ B' hv hWv' hN1' hNk' v B.hpv le_rfl).1
    refine ⟨e, fun i hi l hl => (hZ_props i hi).2.2 l hl, hspan g' hg'_sec, fun i => ?_⟩
    exact SmoothNear.of_contDiffOn
      ((VField.contDiffOn_iff_coeff g'.field g'.nhd).mp g'.smooth_field i)
      g'.isOpen_nhd g'.mem_nhd
  obtain ⟨e, he_mem, hg'_exp, hg'_smooth⟩ := step2
  -- Step 3: Bound every ∂_{w_l}-coefficient of L' to show L' ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩).
  have step3 : g'.field ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) := by
    intro l
    by_cases hl : l.val < v
    · let S := Finset.univ.filter (fun i : Fin n => v ≤ i.val)
      have hev : (fun z => ∑ i ∈ S, g'.field.coeff i z * e i l z) =ᶠ[nhds 0] g'.field.coeff l := by
        refine hg'_exp.symm.mono fun z hz => ?_
        have hz_l := congrArg (fun w : Cn n => w l) hz
        simp only [cn_sum_apply, PiLp.smul_apply, smul_eq_mul] at hz_l
        calc (∑ i ∈ S, g'.field.coeff i z * e i l z)
            = ∑ i ∈ S, g'.field.coeff i z *
                (Cn.e i + ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v),
                  e i m z • Cn.e m) l := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [frame_apply_lt e (Finset.mem_filter.mp hi).2 hl z]
          _ = g'.field z l := hz_l
          _ = g'.field.coeff l z := rfl
      have hsum_mem :
          (fun z => ∑ i ∈ S, g'.field.coeff i z * e i l z) ∈
            Aclass Λ.recip (Λ.recip l - Λ.recip ⟨v, hv⟩) := by
        refine aclass_finset_sum Λ (Λ.recip l - Λ.recip ⟨v, hv⟩) S
          (fun i z => g'.field.coeff i z * e i l z) fun i hi => ?_
        have hi_ge : v ≤ i.val := (Finset.mem_filter.mp hi).2
        have hvi : (⟨v, hv⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr hi_ge
        have hrec_le : Λ.recip i ≤ Λ.recip ⟨v, hv⟩ := Λ.antitone_recip hvi
        have he_il : e i l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i) :=
          he_mem i hi_ge l hl
        have hprod : e i l * g'.field.coeff i ∈ Aclass Λ.recip (Λ.recip l - Λ.recip i) :=
          ((lem31 Λ).2.2.2.2.2.2 (g'.field.coeff i) (hg'_smooth i)).2
            (Λ.recip l - Λ.recip i) (e i l) he_il
        have hprod' : (fun z => g'.field.coeff i z * e i l z) ∈
            Aclass Λ.recip (Λ.recip l - Λ.recip i) := by
          have hcomm : (fun z => g'.field.coeff i z * e i l z) = e i l * g'.field.coeff i := by
            funext z
            exact mul_comm _ _
          rwa [hcomm]
        exact Aclass.mono (by linarith) hprod'
      exact Aclass.congr_of_eventuallyEq hev (hg'_smooth l) hsum_mem
    · have hl_ge : v ≤ l.val := Nat.le_of_not_lt hl
      have hvl : (⟨v, hv⟩ : Fin n) ≤ l := Fin.le_iff_val_le_val.mpr hl_ge
      have hrec_le : Λ.recip l ≤ Λ.recip ⟨v, hv⟩ := Λ.antitone_recip hvl
      exact mem_Aclass_of_nonpos Λ.recip_nonneg (by linarith) (hg'_smooth l)
  -- Step 4: Pull back L' along ψ_A using Λ-triangularity of A⁻¹ to conclude L ∈ Vclass10.
  have step4 : g.field ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) := by
    have hProps := LambdaTriangular.props Λ
    have hAinv_tri : LambdaTriangular Λ A⁻¹ := (hProps.1.2.2 A hA_unit).1 hA_tri
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hAinv_unit : IsUnit A⁻¹ := ⟨⟨A⁻¹, A, hAinvA, hAAinv⟩, rfl⟩
    have hAinv_det : IsUnit A⁻¹.det := (Matrix.isUnit_iff_isUnit_det A⁻¹).mp hAinv_unit
    have hAinv_inv : (A⁻¹)⁻¹ = A := by
      calc (A⁻¹)⁻¹ = (A * A⁻¹) * (A⁻¹)⁻¹ := by rw [hAAinv, one_mul]
        _ = A * (A⁻¹ * (A⁻¹)⁻¹) := Matrix.mul_assoc A A⁻¹ (A⁻¹)⁻¹
        _ = A := by rw [Matrix.mul_nonsing_inv A⁻¹ hAinv_det, mul_one]
    have hpull_mem :
        VField.pullback (psiMap (A⁻¹)⁻¹) g'.field ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) :=
      (hProps.2.2 A⁻¹ hAinv_unit).2.1 hAinv_tri (Λ.recip ⟨v, hv⟩) g'.field step3
    rw [hAinv_inv, hg'_field, hpull_inv] at hpull_mem
    exact hpull_mem
  exact ⟨fun l => step4 l, step4⟩

end Catlin.C84
