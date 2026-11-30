import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem z_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.z k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.z] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))

private theorem zbar_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.zbar k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.zbar] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr k))

private theorem hclass_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  have hsub : p - q = p + (-1 : ℂ) • q := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact Hclass.add hp (Hclass.smul (-1 : ℂ) hq)

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem slice_zero_mem_HclassFn {n N : ℕ} (Ls : ParamWeight n) {t : ℝ}
    {f : Cn n × Cn N → ℂ} (hf : f ∈ Ls.hclassFn N t) :
    paramSlice f 0 ∈ HclassFn Ls.recip t := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨Poly.slice p 0, (monomialCalculus Ls p 0 t 0).2.2.2.2.2.1 hp, (Poly.toFn_slice p 0).symm⟩

private theorem dependsOnZFrom_of_hclass_noPure {n : ℕ} {μ : Fin n → ℝ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_anti : Antitone μ) (k : Fin n)
    {g : Poly (Fin n)} (hg_hom : g ∈ Hclass μ (μ k)) (hg_np : WithoutPureTerms g) :
    DependsOnZFrom (k.val + 1) g := by
  classical
  intro α β hc j hj_not
  have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (by change ¬ k.val + 1 ≤ j.val at hj_not; omega)
  have hμ_kj : μ k ≤ μ j := hμ_anti hjk
  have hwt : wt μ α β = μ k := (mem_Hclass_iff.mp hg_hom) α β hc
  have hnp := (withoutPureTerms_iff g).mp hg_np α β hc
  by_contra h_not_zero
  have hj_deg : 1 ≤ α j + β j := by omega
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hβ0 : β = 0 := hnp.2 hα0
    exact h_not_zero ⟨congrFun hα0 j, congrFun hβ0 j⟩
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hα0 : α = 0 := hnp.1 hβ0
    exact h_not_zero ⟨congrFun hα0 j, congrFun hβ0 j⟩
  have hnonneg : ∀ i : Fin n, 0 ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
    fun i => mul_nonneg (by positivity) (le_of_lt (hμ_pos i))
  by_cases hj2 : 2 ≤ α j + β j
  · have hsingle : ((α j : ℝ) + (β j : ℝ)) * μ j ≤ wt μ α β :=
      Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
    have h2le : (2 : ℝ) ≤ (α j : ℝ) + (β j : ℝ) := by exact_mod_cast hj2
    have h2μ : 2 * μ j ≤ ((α j : ℝ) + (β j : ℝ)) * μ j :=
      mul_le_mul_of_nonneg_right h2le (le_of_lt (hμ_pos j))
    linarith [hμ_pos j]
  · have hex : ∃ m : Fin n, m ≠ j ∧ 1 ≤ α m + β m := by
      have hj0 : α j = 0 ∨ β j = 0 := by omega
      rcases hj0 with hαj | hβj
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp hα_ne
        have hmj : m ≠ j := fun h => hm (by simpa [h] using hαj)
        have hm1 : 1 ≤ α m + β m := by
          change α m ≠ 0 at hm
          omega
        exact ⟨m, hmj, hm1⟩
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp hβ_ne
        have hmj : m ≠ j := fun h => hm (by simpa [h] using hβj)
        have hm1 : 1 ≤ α m + β m := by
          change β m ≠ 0 at hm
          omega
        exact ⟨m, hmj, hm1⟩
    obtain ⟨m, hmj, hm_deg⟩ := hex
    have hpair_le :
        ∑ i ∈ ({j, m} : Finset (Fin n)), ((α i : ℝ) + (β i : ℝ)) * μ i ≤ wt μ α β :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnonneg i)
    rw [Finset.sum_pair hmj.symm] at hpair_le
    have hj1 : (1 : ℝ) ≤ (α j : ℝ) + (β j : ℝ) := by exact_mod_cast hj_deg
    have hm1 : (1 : ℝ) ≤ (α m : ℝ) + (β m : ℝ) := by exact_mod_cast hm_deg
    have hjμ : μ j ≤ ((α j : ℝ) + (β j : ℝ)) * μ j := by
      simpa using mul_le_mul_of_nonneg_right hj1 (le_of_lt (hμ_pos j))
    have hmμ : μ m ≤ ((α m : ℝ) + (β m : ℝ)) * μ m := by
      simpa using mul_le_mul_of_nonneg_right hm1 (le_of_lt (hμ_pos m))
    linarith [hμ_pos m]

/-- [c84:aux:W2-slice-normalized] If `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` is normalized as in `(6.1)`–`(6.2)` for a
standard finite weight `Λ ∈ Γ_n` (`ε > 0`) and `r_1(·, 0)` is plurisubharmonic, then `ℬ_v(0)` lies
in `NormalizedSystem p v Λ`. -/
theorem sliceNormalized {n N p v : ℕ} {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    {ε : ℝ} (hε : 0 < ε)
    {F : ParamFamily n N p v}
    (hF : F ∈ (ParamWeight.ofWeight hstd.isFinite hε).homogFamily N p v)
    (hnorm : F.IsNormalized)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1) :
    F.slice 0 ∈ NormalizedSystem p v Λ := by
  let Ls := ParamWeight.ofWeight hstd.isFinite hε
  have hLs_recip : Ls.recip = Λ.recip := ParamWeight.recip_ofWeight hstd.isFinite hε
  obtain ⟨hr1_F, hrk_F, hLk_F⟩ := hF
  obtain ⟨W⟩ := hnorm
  have hr1_slice : cplx ((F.slice 0).r ⟨0, (F.slice 0).hn⟩) ∈
      HclassFn Λ.recip (Λ.recip ⟨0, (F.slice 0).hn⟩) := by
    have h := slice_zero_mem_HclassFn Ls hr1_F
    rw [hLs_recip] at h
    exact h
  have hrk_slice : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      cplx ((F.slice 0).r k) ∈ HclassFn Λ.recip (Λ.recip k) := by
    intro k hk1 hkv
    have h := slice_zero_mem_HclassFn Ls (hrk_F k hk1 hkv)
    rw [hLs_recip] at h
    exact h
  have hLk_slice : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
      (F.slice 0).L k ∈ HclassVF10 Λ.recip (Λ.recip k) := by
    intro k hk1 hkv j
    have h := slice_zero_mem_HclassFn Ls (hLk_F k hk1 hkv j)
    rw [hLs_recip] at h
    exact h
  have step1 : F.slice 0 ∈ HomogeneousSystem p v Λ :=
    ⟨⟨hstd.hasBaseWeights, HclassFn_subset_Aclass _ _ hr1_slice,
        fun k hk1 hkv => HclassFn_subset_Aclass _ _ (hrk_slice k hk1 hkv)⟩,
      (isHomogRelativeTo_univ_iff Λ (F.slice 0)).mpr ⟨hr1_slice, hrk_slice, hLk_slice⟩⟩
  have step2 : ∀ i : Fin n, i.val < v → WithoutPureTerms (Poly.slice (W.f i) 0) :=
    fun i hi => (W.noPure i hi).slice_zero
  have step3 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      DependsOnZFrom (k.val + 1) (Poly.slice (W.f k) 0) := by
    intro k hk1 hkv
    obtain ⟨P, hP_hom, hP_fn⟩ := hrk_slice k hk1 hkv
    have hfn_eq : Poly.toFn P =
        Poly.toFn (Poly.z k + Poly.zbar k + Poly.slice (W.f k) 0) := by
      funext z
      rw [← congrFun hP_fn z]
      have heq : cplx ((F.slice 0).r k) z =
          ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (Poly.slice (W.f k) 0) z := by
        simp only [cplx_apply, ParamFamily.slice_r, Poly.toFn_slice]
        exact W.eq_rk k hk1 hkv z 0
      rw [heq]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
    have hP_eq : P = Poly.z k + Poly.zbar k + Poly.slice (W.f k) 0 :=
      Poly.toFn_injective hfn_eq
    have hg_eq : Poly.slice (W.f k) 0 = P - (Poly.z k + Poly.zbar k) := by
      rw [hP_eq]
      abel
    have hg_hom : Poly.slice (W.f k) 0 ∈ Hclass Λ.recip (Λ.recip k) := by
      rw [hg_eq]
      exact hclass_sub hP_hom
        (Hclass.add (z_mem_Hclass Λ.recip k) (zbar_mem_Hclass Λ.recip k))
    exact dependsOnZFrom_of_hclass_noPure
      (Λ.isFinite_iff_recip_pos.mp hstd.isFinite) Λ.antitone_recip k hg_hom (step2 k hkv)
  refine ⟨hstd, step1, hpsh, ⟨{
    hpv := W.hpv
    hvn := W.hvn
    f := fun i => Poly.slice (W.f i) 0
    noPure := step2
    dep_base := fun i hi => (W.dep_base i hi).slice 0
    dep_rk := step3
    eq_rk := fun k hk1 hkv z => by
      simp only [cplx_apply, ParamFamily.slice_toBoundaryData, ParamData.sliceData_r,
        Poly.toFn_slice]
      exact W.eq_rk k hk1 hkv z 0
    eq_r1 := fun z => by
      simp only [cplx_apply, ParamFamily.slice_toBoundaryData, ParamData.sliceData_r,
        Poly.toFn_slice]
      exact W.eq_r1 z 0
  }⟩⟩

end Catlin.C84.W2
