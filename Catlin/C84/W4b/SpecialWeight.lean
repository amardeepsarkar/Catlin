import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W4b.Hcalculus

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem aclass_sum {n : ℕ} {ι : Type*} (Λ : Weight n) (t : ℝ)
    (s : Finset ι) (f : ι → Cn n → ℂ) (hf : ∀ i ∈ s, f i ∈ Aclass Λ.recip t) :
    (∑ i ∈ s, f i) ∈ Aclass Λ.recip t := by
  classical
  have hbasic := (Aclass.basic Λ).1 t
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hbasic.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hbasic.2.1 _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem aclass_mul {n : ℕ} (Λ : Weight n) {s t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ Aclass Λ.recip s) (hg : g ∈ Aclass Λ.recip t) :
    f * g ∈ Aclass Λ.recip (s + t) := by
  have hprod := (lem31 Λ).2.2.2.1 2 ![s, t] ![f, g] (by
    intro i
    fin_cases i
    · exact hf
    · exact hg)
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hprod

/-- [c84:aux:W4-special-weight] Every smooth `(1,0)` vector field near `0` tangent to `r_1 ∈ 𝒜(1; Λ)`
(with `λ_1 = 1`, `λ_j ≥ 2` for `j ≥ 2`, and `∂_{z_1} r_1(0) ≠ 0`) lies in `𝒱^{1,0}(1/2; Λ)`. -/
theorem specialWeight {n : ℕ} {hn : 0 < n} (Λ : Weight n)
    (h1 : Λ ⟨0, hn⟩ = 1)
    (h2 : ∀ j : Fin n, 1 ≤ j.val → (2 : WithTop ℝ) ≤ Λ j)
    {r₁ : Cn n → ℝ} (hr₁ : cplx r₁ ∈ Aclass Λ.recip 1)
    (hdz₁ : dz ⟨0, hn⟩ (cplx r₁) 0 ≠ 0)
    {X : VField n} (hX : SmoothNear X 0)
    (htang : X.apply (cplx r₁) =ᶠ[nhds 0] 0) :
    X ∈ Vclass10 Λ.recip (1 / 2) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hbasic := Aclass.basic Λ
  have hlem31 := lem31 Λ
  have hXcoeff : ∀ j : Fin n, SmoothNear (X.coeff j) 0 := by
    obtain ⟨UX, hUXopen, h0UX, hXcd⟩ := hX
    exact fun j => ⟨UX, hUXopen, h0UX, (VField.contDiffOn_iff_coeff X UX).mp hXcd j⟩
  have hrecip_le : ∀ j : Fin n, 1 ≤ j.val → Λ.recip j ≤ 1 / 2 := by
    intro j hj
    have h12 : (1 : WithTop ℝ) ≤ (2 : WithTop ℝ) := by
      change ((1 : ℝ) : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by norm_num)
    have hw := (wtRecip_le_wtRecip_iff h12 (Λ.one_le j)).mpr (h2 j hj)
    rw [← Weight.recip_apply, wtRecip_ofNat] at hw
    linarith
  -- Step 1: For j ≥ 2 (1 ≤ j.val), 1 / λ_j - 1 / 2 ≤ 0, so a_j ∈ 𝒜(1 / λ_j - 1 / 2; Λ)
  have step1 : ∀ j : Fin n, 1 ≤ j.val → X.coeff j ∈ Aclass Λ.recip (Λ.recip j - 1 / 2) := by
    intro j hj
    exact mem_Aclass_of_nonpos Λ.recip_nonneg (by linarith [hrecip_le j hj]) (hXcoeff j)
  -- Step 2: Near 0, a_1 = -∑_{j ≥ 2} a_j r_{1,j} / r_{1,1} ∈ 𝒜(1 / 2; Λ) = 𝒜(1 / λ_1 - 1 / 2; Λ)
  have step2 : X.coeff i₀ ∈ Aclass Λ.recip (Λ.recip i₀ - 1 / 2) := by
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 ≤ j.val)
    have hi₀_not_mem : i₀ ∉ S := by
      simp [S, i₀]
    have huniv_eq : (Finset.univ : Finset (Fin n)) = insert i₀ S := by
      ext j
      simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hj0 : j = i₀
      · exact Or.inl hj0
      · right
        have hjval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
    obtain ⟨U, hUopen, h0U, hgU⟩ := (hlem31.1 1 (cplx r₁) hr₁ i₀).1.1
    let U' : Set (Cn n) := U ∩ (dz i₀ (cplx r₁)) ⁻¹' ({0}ᶜ)
    have hU'open : IsOpen U' :=
      hgU.continuousOn.isOpen_inter_preimage hUopen isOpen_compl_singleton
    have h0U' : (0 : Cn n) ∈ U' := ⟨h0U, hdz₁⟩
    have hdz₁_ev : ∀ᶠ z in nhds 0, dz i₀ (cplx r₁) z ≠ 0 :=
      Filter.eventually_of_mem (hU'open.mem_nhds h0U') fun _ hz => hz.2
    let inv_r11 : Cn n → ℂ := fun z => (dz i₀ (cplx r₁) z)⁻¹
    have hinv_smooth : SmoothNear inv_r11 0 :=
      ⟨U', hU'open, h0U', (hgU.mono Set.inter_subset_left).inv fun _ hz => hz.2⟩
    let g : Cn n → ℂ :=
      (-1 : ℂ) • ∑ j ∈ S, X.coeff j * dz j (cplx r₁) * inv_r11
    have hg_ev : g =ᶠ[nhds 0] X.coeff i₀ := by
      filter_upwards [htang, hdz₁_ev] with z hz_tang hz_ne
      have happly : X.apply (cplx r₁) z =
          X.coeff i₀ z * dz i₀ (cplx r₁) z + ∑ j ∈ S, X.coeff j z * dz j (cplx r₁) z := by
        rw [VField.apply_def, huniv_eq, Finset.sum_insert hi₀_not_mem]
        rfl
      have hsum_eq : X.coeff i₀ z * dz i₀ (cplx r₁) z +
          ∑ j ∈ S, X.coeff j z * dz j (cplx r₁) z = 0 := by
        rw [← happly]
        exact hz_tang
      apply mul_right_cancel₀ hz_ne
      have hg_val : g z =
          -(∑ j ∈ S, X.coeff j z * dz j (cplx r₁) z * (dz i₀ (cplx r₁) z)⁻¹) := by
        simp only [g, inv_r11, neg_one_smul, Pi.neg_apply, Finset.sum_apply, Pi.mul_apply]
      rw [hg_val, neg_mul, Finset.sum_mul]
      have hcancel :
          ∑ j ∈ S, X.coeff j z * dz j (cplx r₁) z * (dz i₀ (cplx r₁) z)⁻¹ * dz i₀ (cplx r₁) z =
            ∑ j ∈ S, X.coeff j z * dz j (cplx r₁) z := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (X.coeff j z * dz j (cplx r₁) z), inv_mul_cancel₀ hz_ne, mul_one]
      rw [hcancel]
      linear_combination -hsum_eq
    have hinv0 : inv_r11 ∈ Aclass Λ.recip 0 :=
      mem_Aclass_of_nonpos Λ.recip_nonneg le_rfl hinv_smooth
    have hsum_mem :
        (∑ j ∈ S, X.coeff j * dz j (cplx r₁) * inv_r11) ∈ Aclass Λ.recip (1 / 2) := by
      refine aclass_sum Λ (1 / 2) S _ fun j hj => ?_
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have haj0 : X.coeff j ∈ Aclass Λ.recip 0 :=
        mem_Aclass_of_nonpos Λ.recip_nonneg le_rfl (hXcoeff j)
      have hr1j : dz j (cplx r₁) ∈ Aclass Λ.recip (1 - Λ.recip j) :=
        (hlem31.1 1 (cplx r₁) hr₁ j).1
      have hr1j_half : dz j (cplx r₁) ∈ Aclass Λ.recip (1 / 2) :=
        Aclass.mono (by linarith [hrecip_le j hj1]) hr1j
      have hprod := aclass_mul Λ (aclass_mul Λ haj0 hr1j_half) hinv0
      have hwt : (0 + 1 / 2) + 0 = (1 / 2 : ℝ) := by ring
      rwa [hwt] at hprod
    have hg_mem : g ∈ Aclass Λ.recip (1 / 2) :=
      (hbasic.1 (1 / 2)).2.2.1 (-1 : ℂ) _ hsum_mem
    have ha1_half : X.coeff i₀ ∈ Aclass Λ.recip (1 / 2) :=
      Aclass.congr_of_eventuallyEq hg_ev (hXcoeff i₀) hg_mem
    have hrecip0 : Λ.recip i₀ - 1 / 2 = 1 / 2 := by
      rw [Weight.recip_apply, h1, wtRecip_one]
      norm_num
    rwa [hrecip0]
  intro j
  by_cases hj0 : j = i₀
  · exact hj0 ▸ step2
  · have hj1 : 1 ≤ j.val := by
      have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      omega
    exact step1 j hj1

end Catlin.C84.W4
