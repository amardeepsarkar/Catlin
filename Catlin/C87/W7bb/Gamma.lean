import Catlin.C87.W7bb.AdmissibleMap
import Catlin.Cited.Cramer

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.Cited

namespace Catlin.C87.W7b

private def tailFinEquivLt {n v : ℕ} (hvn : v < n) :
    {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} ≃ Fin (n - v) where
  toFun i := ⟨i.1.val - v, by
    have hi : v ≤ i.1.val := i.2
    omega⟩
  invFun k := ⟨⟨v + k.val, by omega⟩, by
    change v ≤ v + k.val
    omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi : v ≤ i.1.val := i.2
    dsimp
    omega
  right_inv k := by
    apply Fin.ext
    dsimp
    omega

private def gammaPerm {n v : ℕ} (hvn : v < n)
    (s₀ : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}) :
    Equiv.Perm {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} where
  toFun j :=
    if hj : j.1.val = v then s₀
    else ⟨⟨if j.1.val ≤ s₀.1.val then j.1.val - 1 else j.1.val, by
      have hj_le : v ≤ j.1.val := j.2
      by_cases hjs : j.1.val ≤ s₀.1.val
      · simp only [hjs, ↓reduceIte]; omega
      · simp only [hjs, ↓reduceIte]; exact j.1.isLt⟩, by
      have hj_le : v ≤ j.1.val := j.2
      change v ≤ _
      by_cases hjs : j.1.val ≤ s₀.1.val
      · simp only [hjs, ↓reduceIte]; omega
      · simp only [hjs, ↓reduceIte]; exact hj_le⟩
  invFun i :=
    if hi : i = s₀ then ⟨⟨v, hvn⟩, le_rfl⟩
    else if his : i.1.val < s₀.1.val then
      ⟨⟨i.1.val + 1, by
        have hs₀_lt : s₀.1.val < n := s₀.1.isLt
        omega⟩, by
        have hi_le : v ≤ i.1.val := i.2
        change v ≤ i.1.val + 1
        omega⟩
    else i
  left_inv j := by
    by_cases hj : j.1.val = v
    · simp only [hj, ↓reduceDIte]
      apply Subtype.ext; apply Fin.ext; exact hj.symm
    · simp only [hj, ↓reduceDIte]
      have hj_le : v ≤ j.1.val := j.2
      have hs₀_le : v ≤ s₀.1.val := s₀.2
      by_cases hjs : j.1.val ≤ s₀.1.val
      · have hne : (⟨⟨j.1.val - 1, by omega⟩, by change v ≤ j.1.val - 1; omega⟩ :
            {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}) ≠ s₀ := by
          intro heq
          have hval := congrArg (fun x => x.1.val) heq
          dsimp at hval
          omega
        have hlt : j.1.val - 1 < s₀.1.val := by omega
        simp only [hjs, ↓reduceIte, hne, ↓reduceDIte, hlt]
        apply Subtype.ext; apply Fin.ext; dsimp; omega
      · have hne : (⟨⟨j.1.val, j.1.isLt⟩, hj_le⟩ :
            {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}) ≠ s₀ := by
          intro heq
          have hval := congrArg (fun x => x.1.val) heq
          dsimp at hval
          omega
        have hnotlt : ¬ (j.1.val < s₀.1.val) := by omega
        simp only [hjs, ↓reduceIte, hne, ↓reduceDIte, hnotlt]
  right_inv i := by
    by_cases hi : i = s₀
    · simp [hi]
    · have hi_ne_val : i.1.val ≠ s₀.1.val := fun h =>
        hi (Subtype.ext (Fin.ext h))
      have hi_le : v ≤ i.1.val := i.2
      have hs₀_le : v ≤ s₀.1.val := s₀.2
      by_cases his : i.1.val < s₀.1.val
      · have hne_v : i.1.val + 1 ≠ v := by omega
        have hle_s₀ : i.1.val + 1 ≤ s₀.1.val := by omega
        simp only [hi, ↓reduceDIte, his, hne_v, hle_s₀, ↓reduceIte]
        apply Subtype.ext; apply Fin.ext; rfl
      · have hne_v : i.1.val ≠ v := by omega
        have hnle_s₀ : ¬ (i.1.val ≤ s₀.1.val) := by omega
        simp only [hi, ↓reduceDIte, his, hne_v, hnle_s₀, ↓reduceIte]

private lemma tailLinear_linearMap {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) :
    ∃ L : Cn n →L[ℂ] Cn n, ∀ ζ : Cn n, tailLinear k A ζ = L ζ := by
  let L0 : Cn n →ₗ[ℂ] Cn n :=
    { toFun := tailLinear k A
      map_add' := fun x y => by
        apply Cn.ext; intro j
        by_cases hj : k ≤ j
        · simp [tailLinear, hj, mul_add, Finset.sum_add_distrib]
        · simp [tailLinear, hj]
      map_smul' := fun c x => by
        apply Cn.ext; intro j
        by_cases hj : k ≤ j
        · simp only [tailLinear, Cn.mk_apply, hj, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
        · simp [tailLinear, hj] }
  exact ⟨L0.toContinuousLinearMap, fun _ => rfl⟩

/-- [c87:aux:W7b-Gamma] Block-linear admissible map `Γ` mapping `e_{v+1}` to a unit tail vector `(0, θ)` with `|det A| ≥ n^{-1/2}`, `|A_{ij}| ≤ 1`, and `|(A⁻¹)_{ij}| ≤ (n - 1)! √n`. -/
theorem Gamma {n v : ℕ} (hvn : v < n) {θ : Cn n}
    (hθ_head : ∀ j : Fin n, j.val < v → θ j = 0) (hθ_norm : ‖θ‖ = 1) :
    (∃ s₀ : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i},
      ∀ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ≤ ‖θ s₀.1‖) ∧
    ∀ (s₀ : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}),
      (∀ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ≤ ‖θ s₀.1‖) →
      let A : Matrix {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}
          {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} ℂ :=
        fun i j =>
          if j.1.val = v then θ i.1
          else if i.1.val = (if j.1.val ≤ s₀.1.val then j.1.val - 1 else j.1.val) then 1
          else 0
      let Γ : Cn n → Cn n := tailLinear ⟨v, hvn⟩ A
      (∃ L_Γ : Cn n →L[ℂ] Cn n, ∀ ζ : Cn n, Γ ζ = L_Γ ζ) ∧
      AdmissibleMap ⟨v, hvn⟩ Γ ∧
      fderiv ℂ Γ 0 (Cn.e ⟨v, hvn⟩) = θ ∧
      Γ (Cn.e ⟨v, hvn⟩) = θ ∧
      (∀ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, A s ⟨⟨v, hvn⟩, le_rfl⟩ = θ s.1) ∧
      ‖A.det‖ = ‖θ s₀.1‖ ∧
      (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ ≤ ‖θ s₀.1‖ ∧
      (Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ ∧
      (∀ i j, ‖A i j‖ ≤ 1) ∧
      (∃ AInv : Matrix {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}
          {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} ℂ,
        A * AInv = 1 ∧
        AInv * A = 1 ∧
        ∀ i j, ‖AInv i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ)) ∧
      (s₀.1.val = v →
        ∀ i j : {m : Fin n // (⟨v, hvn⟩ : Fin n) ≤ m},
          v < j.1.val → A i j = if i = j then 1 else 0) := by
  let v₀ : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} := ⟨⟨v, hvn⟩, le_rfl⟩
  have hmax_exists :
      ∃ s₀ : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i},
        ∀ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ≤ ‖θ s₀.1‖ := by
    have hne : (Finset.univ : Finset {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}).Nonempty :=
      ⟨v₀, Finset.mem_univ v₀⟩
    obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_max_image
      (fun s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} => ‖θ s.1‖) hne
    exact ⟨s₀, fun s => hs₀ s (Finset.mem_univ s)⟩
  refine ⟨hmax_exists, fun s₀ hs₀ => ?_⟩
  intro A Γ
  have hcol_v : ∀ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, A s v₀ = θ s.1 := fun s => by
    simp [A, v₀]
  have hΓ_e : Γ (Cn.e ⟨v, hvn⟩) = θ := by
    apply Cn.ext
    intro j
    by_cases hj : (⟨v, hvn⟩ : Fin n) ≤ j
    · simp only [Γ, tailLinear, Cn.mk_apply, hj, ↓reduceDIte]
      have hsum : (∑ m : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i},
          A ⟨j, hj⟩ m * (Cn.e ⟨v, hvn⟩ : Cn n) m.1) = A ⟨j, hj⟩ v₀ := by
        rw [Finset.sum_eq_single v₀]
        · simp [v₀]
        · intro m _ hm
          have hm_ne : m.1 ≠ ⟨v, hvn⟩ := fun h => hm (Subtype.ext h)
          simp [hm_ne]
        · intro hv₀
          exact absurd (Finset.mem_univ v₀) hv₀
      rw [hsum, hcol_v ⟨j, hj⟩]
    · have hj_lt : j.val < v := not_le.mp hj
      have hj_ne : j ≠ ⟨v, hvn⟩ := fun h => hj_lt.ne (congrArg Fin.val h)
      simp [Γ, tailLinear, hj, hj_ne, hθ_head j hj_lt]
  have hL_Γ : ∃ L_Γ : Cn n →L[ℂ] Cn n, ∀ ζ : Cn n, Γ ζ = L_Γ ζ :=
    tailLinear_linearMap ⟨v, hvn⟩ A
  have hfderiv : fderiv ℂ Γ 0 (Cn.e ⟨v, hvn⟩) = θ := by
    obtain ⟨L_Γ, hL_eq⟩ := hL_Γ
    have hΓ_eq : Γ = fun ζ => L_Γ ζ := funext hL_eq
    rw [hΓ_eq, L_Γ.fderiv, ← hL_eq, hΓ_e]
  -- Step 1: Expanding det A along rows ≠ s₀ (each containing one 1 from the e-columns) leaves ±θ_{s₀}
  have hstep1_det : ‖A.det‖ = ‖θ s₀.1‖ := by
    let σ := gammaPerm hvn s₀
    have hσ_v₀ : σ v₀ = s₀ := by
      simp [σ, gammaPerm, v₀]
    have hA_ne : ∀ {i j : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}},
        j ≠ v₀ → A i j = if i = σ j then 1 else 0 := by
      intro i j hj
      have hj_val : j.1.val ≠ v := fun h => hj (Subtype.ext (Fin.ext h))
      have hval_eq : (σ j).1.val = if j.1.val ≤ s₀.1.val then j.1.val - 1 else j.1.val := by
        simp [σ, gammaPerm, hj_val]
      have hiff : i.1.val = (σ j).1.val ↔ i = σ j :=
        ⟨fun h => Subtype.ext (Fin.ext h), fun h => congrArg (fun x => x.1.val) h⟩
      dsimp only [A]
      simp only [hj_val, ↓reduceIte, ← hval_eq, hiff]
    have hprod_σ : (∏ j, A (σ j) j) = θ s₀.1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => A (σ j) j) (Finset.mem_univ v₀)]
      have hprod_one : (∏ j ∈ Finset.univ.erase v₀, A (σ j) j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [hA_ne (Finset.ne_of_mem_erase hj)]
        simp
      rw [hprod_one, mul_one, hσ_v₀, hcol_v s₀]
    have hprod_ne : ∀ π : Equiv.Perm {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i},
        π ≠ σ → (∏ j, A (π j) j) = 0 := by
      intro π hπ
      have hex : ∃ j, j ≠ v₀ ∧ π j ≠ σ j := by
        by_contra hall
        push Not at hall
        apply hπ
        refine Equiv.ext fun j => ?_
        by_cases hj : j = v₀
        · subst hj
          by_contra hne
          obtain ⟨k, hk⟩ := σ.surjective (π v₀)
          have hkv₀ : k ≠ v₀ := by
            intro h
            rw [h] at hk
            exact hne hk.symm
          have hπk : π k = σ k := hall k hkv₀
          exact hkv₀ (π.injective (hπk.trans hk))
        · exact hall j hj
      obtain ⟨j, hjv₀, hjne⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hA_ne hjv₀]
      simp [hjne]
    have hdet : A.det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * θ s₀.1 := by
      rw [Matrix.det_apply']
      rw [Finset.sum_eq_single σ]
      · rw [hprod_σ]
      · intro π _ hπ
        rw [hprod_ne π hπ, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ σ) hmem
    rw [hdet, norm_mul]
    have hsign_norm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign_norm, one_mul]
  -- Step 2: |θ_{s₀}|² ≥ (n - v)⁻¹ ∑ |θ_s|² ≥ n⁻¹
  have hcard : Fintype.card {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} = n - v := by
    rw [Fintype.card_congr (tailFinEquivLt hvn), Fintype.card_fin]
  have hstep2_max :
      (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ ≤ ‖θ s₀.1‖ ∧
      (Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ := by
    have hnorm_sq : ∑ j : Fin n, ‖θ j‖ ^ 2 = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, hθ_norm, one_pow]
    have hsum_split :
        (∑ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ^ 2) = 1 := by
      have hfilt := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun j => (⟨v, hvn⟩ : Fin n) ≤ j) (fun j => ‖θ j‖ ^ 2)
      have hhead_zero :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ ((⟨v, hvn⟩ : Fin n) ≤ j)),
            ‖θ j‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
        simp [hθ_head j hj]
      have htail_eq :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => (⟨v, hvn⟩ : Fin n) ≤ j), ‖θ j‖ ^ 2) =
            ∑ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
        · intro s _; simp [s.2]
        · intro s₁ _ s₂ _ h; exact Subtype.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [← htail_eq, ← hnorm_sq, ← hfilt, hhead_zero, add_zero]
    have hsum_le :
        (1 : ℝ) ≤ ((n - v : ℕ) : ℝ) * ‖θ s₀.1‖ ^ 2 := by
      calc (1 : ℝ)
        _ = ∑ s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s.1‖ ^ 2 := hsum_split.symm
        _ ≤ ∑ _s : {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}, ‖θ s₀.1‖ ^ 2 := by
            refine Finset.sum_le_sum fun s _ => ?_
            nlinarith [hs₀ s, norm_nonneg (θ s.1), norm_nonneg (θ s₀.1)]
        _ = ((Fintype.card {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} : ℕ) : ℝ) * ‖θ s₀.1‖ ^ 2 := by
            simp
        _ = ((n - v : ℕ) : ℝ) * ‖θ s₀.1‖ ^ 2 := by rw [hcard]
    have hnv_pos : (0 : ℝ) < ((n - v : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hvn
    have hsq_lb : ((n - v : ℕ) : ℝ)⁻¹ ≤ ‖θ s₀.1‖ ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hnv_pos]
      linarith
    have h1 : (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ ≤ ‖θ s₀.1‖ := by
      calc (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹
        _ = Real.sqrt (((n - v : ℕ) : ℝ)⁻¹) := (Real.sqrt_inv _).symm
        _ ≤ Real.sqrt (‖θ s₀.1‖ ^ 2) := Real.sqrt_le_sqrt hsq_lb
        _ = ‖θ s₀.1‖ := Real.sqrt_sq (norm_nonneg _)
    have hnv_le_n : ((n - v : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n v
    have hsqrt_nv_pos : 0 < Real.sqrt ((n - v : ℕ) : ℝ) := Real.sqrt_pos.mpr hnv_pos
    have h2 : (Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt ((n - v : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ hsqrt_nv_pos (Real.sqrt_le_sqrt hnv_le_n)
    exact ⟨h1, h2⟩
  have hA_entries : ∀ i j, ‖A i j‖ ≤ 1 := by
    intro i j
    by_cases hj : j.1.val = v
    · simp only [A, hj, ↓reduceIte]
      exact (cramer_cn_coord_norm_le θ i.1).trans hθ_norm.le
    · simp only [A, hj, ↓reduceIte]
      split_ifs <;> simp
  -- Step 3: Bounds on A⁻¹ via Cramer (cramer_norm_inv_apply_le_factorial_mul_sqrt)
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hvn
  have hcard_le : Fintype.card {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} ≤ n := by
    rw [hcard]; exact Nat.sub_le n v
  have hdet_lb : (Real.sqrt (n : ℝ))⁻¹ ≤ ‖A.det‖ := by
    rw [hstep1_det]
    exact hstep2_max.2.trans hstep2_max.1
  obtain ⟨hdet_ne, hinv_bound⟩ :=
    cramer_norm_inv_apply_le_factorial_mul_sqrt A hcard_le hn_pos hA_entries hdet_lb
  obtain ⟨hA_unit, _, _, hmul_inv, hinv_mul⟩ := cramer_of_det_ne_zero hdet_ne
  have hstep3_inv :
      ∃ AInv : Matrix {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i}
          {i : Fin n // (⟨v, hvn⟩ : Fin n) ≤ i} ℂ,
        A * AInv = 1 ∧
        AInv * A = 1 ∧
        ∀ i j, ‖AInv i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ) :=
    ⟨A⁻¹, hmul_inv, hinv_mul, hinv_bound⟩
  have hAdm : AdmissibleMap ⟨v, hvn⟩ Γ :=
    AdmissibleMap.tailLinear_of_isUnit ⟨v, hvn⟩ hA_unit
  have hs0_v :
      s₀.1.val = v →
        ∀ i j : {m : Fin n // (⟨v, hvn⟩ : Fin n) ≤ m},
          v < j.1.val → A i j = if i = j then 1 else 0 := by
    intro hs₀v i j hvj
    have hj_ne : j.1.val ≠ v := hvj.ne'
    have hnot_le : ¬ (j.1.val ≤ s₀.1.val) := by omega
    have hiff : i.1.val = j.1.val ↔ i = j :=
      ⟨fun h => Subtype.ext (Fin.ext h), fun h => congrArg (fun x => x.1.val) h⟩
    dsimp only [A]
    simp only [hj_ne, hnot_le, ↓reduceIte, hiff]
  exact ⟨hL_Γ, hAdm, hfderiv, hΓ_e, hcol_v, hstep1_det, hstep2_max.1, hstep2_max.2,
    hA_entries, hstep3_inv, hs0_v⟩

end Catlin.C87.W7b
