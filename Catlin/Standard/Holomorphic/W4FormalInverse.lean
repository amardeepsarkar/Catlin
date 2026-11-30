import Mathlib

/-!
# Catlin.Standard.Holomorphic.W4FormalInverse

Formal inverse function theorem for multivariate formal power series maps
`σ → MvPowerSeries σ R` over any commutative ring `R` and finite variable type `σ`, proved by
degree-by-degree fixed-point recursion (`truncTotal` stabilization).

Provides the shared engine for `Catlin.Cited.W4FormalInverse` (`found:W4-formal-inverse`) and
formal-limit helpers for `Catlin.C84.W4e.Main3`.
-/

set_option autoImplicit false

namespace Catlin.Standard.Holomorphic

open MvPowerSeries

section BasicOps

variable {σ τ ρ υ R : Type*}

/-- Identity formal map `(X_s)_s` in `σ → MvPowerSeries σ R`. -/
noncomputable def formalMapId (σ R : Type*) [CommRing R] :
    σ → MvPowerSeries σ R :=
  fun k => MvPowerSeries.X k

/-- Composition `(Φ ∘ Ψ)_k = Φ_k(Ψ)` of formal power series maps. -/
noncomputable def formalMapComp [CommRing R]
    (Φ : σ → MvPowerSeries τ R) (Ψ : τ → MvPowerSeries ρ R) :
    σ → MvPowerSeries ρ R :=
  fun k => MvPowerSeries.subst Ψ (Φ k)

/-- Linear part `(∂Φ_k / ∂w_j)(0)` of a formal map `Φ : σ → MvPowerSeries τ R` as a matrix. -/
noncomputable def formalJacobian [DecidableEq τ] [CommRing R]
    (Φ : σ → MvPowerSeries τ R) : Matrix σ τ R :=
  Matrix.of fun k j => MvPowerSeries.coeff (Finsupp.single j 1) (Φ k)

@[simp] theorem formalJacobian_apply [DecidableEq τ] [CommRing R]
    (Φ : σ → MvPowerSeries τ R) (k : σ) (j : τ) :
    formalJacobian Φ k j = MvPowerSeries.coeff (Finsupp.single j 1) (Φ k) :=
  rfl

@[simp] theorem constantCoeff_formalMapId [CommRing R] (k : σ) :
    MvPowerSeries.constantCoeff (formalMapId σ R k) = 0 := by
  simp [formalMapId]

theorem constantCoeff_formalMapComp [Finite τ] [CommRing R]
    {Φ : σ → MvPowerSeries τ R} {Ψ : τ → MvPowerSeries ρ R}
    (hΦ : ∀ k, MvPowerSeries.constantCoeff (Φ k) = 0)
    (hΨ : ∀ j, MvPowerSeries.constantCoeff (Ψ j) = 0) (k : σ) :
    MvPowerSeries.constantCoeff (formalMapComp Φ Ψ k) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ) hΨ (hΦ k)

@[simp] theorem formalMapComp_id_left [Finite σ] [CommRing R]
    {Ψ : σ → MvPowerSeries ρ R}
    (hΨ : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) :
    formalMapComp (formalMapId σ R) Ψ = Ψ :=
  funext fun k =>
    MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ) k

@[simp] theorem formalMapComp_id_right [CommRing R]
    (Φ : σ → MvPowerSeries τ R) :
    formalMapComp Φ (formalMapId τ R) = Φ := by
  funext k
  change MvPowerSeries.subst (MvPowerSeries.X : τ → MvPowerSeries τ R) (Φ k) = Φ k
  rw [MvPowerSeries.subst_self, id]

theorem mvPowerSeries_subst_assoc [Finite σ] [Finite τ] [CommRing R]
    (f : MvPowerSeries σ R)
    {Ψ : σ → MvPowerSeries τ R} {Χ : τ → MvPowerSeries ρ R}
    (hΨ : ∀ j, MvPowerSeries.constantCoeff (Ψ j) = 0)
    (hΧ : ∀ k, MvPowerSeries.constantCoeff (Χ k) = 0) :
    MvPowerSeries.subst Χ (MvPowerSeries.subst Ψ f) =
      MvPowerSeries.subst (fun j => MvPowerSeries.subst Χ (Ψ j)) f :=
  MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hΧ) f

theorem formalMapComp_assoc [Finite τ] [Finite ρ] [CommRing R]
    (Φ : σ → MvPowerSeries τ R)
    {Ψ : τ → MvPowerSeries ρ R} {Χ : ρ → MvPowerSeries υ R}
    (hΨ : ∀ j, MvPowerSeries.constantCoeff (Ψ j) = 0)
    (hΧ : ∀ m, MvPowerSeries.constantCoeff (Χ m) = 0) :
    formalMapComp (formalMapComp Φ Ψ) Χ = formalMapComp Φ (formalMapComp Ψ Χ) :=
  funext fun k => mvPowerSeries_subst_assoc (Φ k) hΨ hΧ

@[simp] theorem formalJacobian_id [Fintype σ] [DecidableEq σ] [CommRing R] :
    formalJacobian (formalMapId σ R) = 1 := by
  ext k j
  simp [formalJacobian, formalMapId, MvPowerSeries.coeff_index_single_X, Matrix.one_apply, eq_comm]

private theorem degree_pos_of_ne_zero {ι : Type*} {d : ι →₀ ℕ} (hd : d ≠ 0) :
    0 < d.degree := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd (Finsupp.ext hc)
  have hle : d i ≤ ∑ s ∈ d.support, d s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  change 0 < ∑ s ∈ d.support, d s
  omega

private theorem eq_zero_of_degree_eq_zero {ι : Type*} {d : ι →₀ ℕ} (hd : d.degree = 0) :
    d = 0 := by
  by_contra hne
  have := degree_pos_of_ne_zero hne
  omega

theorem formalJacobian_comp [Fintype τ] [DecidableEq τ] [DecidableEq ρ] [CommRing R]
    {Φ : σ → MvPowerSeries τ R} {Ψ : τ → MvPowerSeries ρ R}
    (hΨ : ∀ i, MvPowerSeries.constantCoeff (Ψ i) = 0) :
    formalJacobian (formalMapComp Φ Ψ) = formalJacobian Φ * formalJacobian Ψ := by
  classical
  have hsub : MvPowerSeries.HasSubst Ψ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ
  ext k j
  simp only [formalJacobian_apply, formalMapComp, Matrix.mul_apply]
  rw [MvPowerSeries.coeff_subst hsub]
  have hsingle : ∀ i : τ,
      ((Finsupp.single i 1 : τ →₀ ℕ).prod fun s e => (Ψ s) ^ e) = Ψ i := by
    intro i
    simp
  have h0 : MvPowerSeries.coeff (Finsupp.single j 1)
      ((0 : τ →₀ ℕ).prod fun s e => (Ψ s) ^ e) = 0 := by
    rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one]
    simp [Finsupp.single_eq_zero]
  have hge2 : ∀ d : τ →₀ ℕ, 2 ≤ d.degree →
      MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => (Ψ s) ^ e) = 0 := by
    intro d hd
    refine MvPowerSeries.coeff_of_lt_order ?_
    have hdeg : (Finsupp.single j 1 : ρ →₀ ℕ).degree = 1 := Finsupp.degree_single j 1
    rw [hdeg]
    refine lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) ?_
    have hpow : ∀ s ∈ d.support, (d s : ℕ∞) ≤ ((Ψ s) ^ d s).order := fun s _ =>
      MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (d s) (hΨ s)
    have hsum_le : (d.degree : ℕ∞) ≤ ∑ s ∈ d.support, ((Ψ s) ^ d s).order := by
      have hdeg_eq : (d.degree : ℕ∞) = ∑ s ∈ d.support, (d s : ℕ∞) := by
        change ((∑ s ∈ d.support, d s : ℕ) : ℕ∞) = ∑ s ∈ d.support, (d s : ℕ∞)
        rw [Nat.cast_sum]
      rw [hdeg_eq]
      exact Finset.sum_le_sum hpow
    exact le_trans (by exact_mod_cast hd)
      (le_trans hsum_le (MvPowerSeries.le_order_prod _ d.support))
  have hterm : ∀ d : τ →₀ ℕ,
      (∀ i : τ, d ≠ Finsupp.single i 1) →
      MvPowerSeries.coeff d (Φ k) •
        MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => (Ψ s) ^ e) = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [h0, smul_zero]
    · have hpos : 0 < d.degree := degree_pos_of_ne_zero hd0
      have hne1 : d.degree ≠ 1 := by
        intro h1
        obtain ⟨i, hi⟩ : ∃ i : τ, d i ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hd0 (Finsupp.ext hc)
        have hle : Finsupp.single i 1 ≤ d := fun s => by
          by_cases hsi : s = i
          · subst hsi; simp; omega
          · simp [Finsupp.single_eq_of_ne hsi]
        have hsub0 : d - Finsupp.single i 1 = 0 := by
          have hd_sub : (d - Finsupp.single i 1).degree = 0 := by
            have := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
            simp only [map_add, Finsupp.degree_single] at this
            omega
          exact eq_zero_of_degree_eq_zero hd_sub
        exact hd i (by rw [← add_tsub_cancel_of_le hle, hsub0, add_zero])
      have h2 : 2 ≤ d.degree := by omega
      rw [hge2 d h2, smul_zero]
  rw [finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun i : τ => Finsupp.single i 1)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsingle i, smul_eq_mul]
    · intro i₁ _ i₂ _ h
      exact Finsupp.single_left_inj Nat.one_ne_zero |>.mp h
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_image]
    by_contra hnot
    apply hd
    apply hterm
    intro i hi
    exact hnot ⟨i, Finset.mem_univ i, hi.symm⟩

end BasicOps

section TruncationHelpers

variable {σ τ R : Type*}

private theorem exists_single_of_degree_eq_one [DecidableEq σ] {d : σ →₀ ℕ}
    (hd : d.degree = 1) : ∃ s : σ, d = Finsupp.single s 1 := by
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp at hd
  obtain ⟨s, hs⟩ : ∃ s : σ, d s ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd0 (Finsupp.ext hc)
  refine ⟨s, ?_⟩
  have hle : Finsupp.single s 1 ≤ d := fun i => by
    by_cases hsi : i = s
    · subst hsi; simp; omega
    · simp [Finsupp.single_eq_of_ne hsi]
  have hdeg_sub : (d - Finsupp.single s 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    simp only [map_add, Finsupp.degree_single] at this
    omega
  have hsub0 : d - Finsupp.single s 1 = 0 := eq_zero_of_degree_eq_zero hdeg_sub
  rw [← add_tsub_cancel_of_le hle, hsub0, add_zero]

theorem coeff_eq_of_truncTotal_eq [Finite σ] [CommRing R] {m : ℕ}
    {p q : MvPowerSeries σ R} (h : MvPowerSeries.truncTotal m p = MvPowerSeries.truncTotal m q)
    {e : σ →₀ ℕ} (he : e.degree < m) :
    MvPowerSeries.coeff e p = MvPowerSeries.coeff e q := by
  have hc := congrArg (fun r : MvPolynomial σ R => r.coeff e) h
  simpa [MvPowerSeries.coeff_truncTotal, he] using hc

theorem truncTotal_eq_of_le [Finite σ] [CommRing R] {k m : ℕ} (hkm : k ≤ m)
    {p q : MvPowerSeries σ R}
    (h : MvPowerSeries.truncTotal m p = MvPowerSeries.truncTotal m q) :
    MvPowerSeries.truncTotal k p = MvPowerSeries.truncTotal k q := by
  ext e
  by_cases he : e.degree < k
  · simp only [MvPowerSeries.coeff_truncTotal, he]
    exact coeff_eq_of_truncTotal_eq h (lt_of_lt_of_le he hkm)
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

theorem truncTotal_mul_succ_eq_of_truncTotal_eq [Finite σ] [DecidableEq σ] [CommRing R]
    {n : ℕ} {u₁ u₂ v₁ v₂ : MvPowerSeries σ R}
    (hu₁ : MvPowerSeries.constantCoeff u₁ = 0)
    (hu₂ : MvPowerSeries.constantCoeff u₂ = 0)
    (hv₁ : MvPowerSeries.constantCoeff v₁ = 0)
    (hv₂ : MvPowerSeries.constantCoeff v₂ = 0)
    (h₁ : MvPowerSeries.truncTotal n u₁ = MvPowerSeries.truncTotal n v₁)
    (h₂ : MvPowerSeries.truncTotal n u₂ = MvPowerSeries.truncTotal n v₂) :
    MvPowerSeries.truncTotal (n + 1) (u₁ * u₂) = MvPowerSeries.truncTotal (n + 1) (v₁ * v₂) := by
  classical
  ext e
  by_cases he : e.degree < n + 1
  · simp only [MvPowerSeries.coeff_truncTotal, he, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hsum : xy.1 + xy.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have hdeg : xy.1.degree + xy.2.degree = e.degree := by
      simpa [map_add] using congrArg Finsupp.degree hsum
    by_cases hx0 : xy.1 = 0
    · simp only [hx0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu₁, hv₁, zero_mul]
    · by_cases hy0 : xy.2 = 0
      · simp only [hy0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu₂, hv₂, mul_zero]
      · have hxpos : 0 < xy.1.degree := degree_pos_of_ne_zero hx0
        have hypos : 0 < xy.2.degree := degree_pos_of_ne_zero hy0
        have hxlt : xy.1.degree < n := by omega
        have hylt : xy.2.degree < n := by omega
        rw [coeff_eq_of_truncTotal_eq h₁ hxlt, coeff_eq_of_truncTotal_eq h₂ hylt]
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

theorem truncTotal_finsuppProd_succ_eq_of_truncTotal_eq
    [DecidableEq σ] [Finite τ] [DecidableEq τ] [CommRing R]
    {n : ℕ} {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    (htr : ∀ i, MvPowerSeries.truncTotal n (a i) = MvPowerSeries.truncTotal n (b i)) :
    ∀ {m : ℕ}, 2 ≤ m → ∀ d : σ →₀ ℕ, d.degree = m →
      MvPowerSeries.truncTotal (n + 1) (d.prod fun s k => (a s) ^ k) =
        MvPowerSeries.truncTotal (n + 1) (d.prod fun s k => (b s) ^ k) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro d hdm
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      simp at hdm
      omega
    obtain ⟨s, hs⟩ : ∃ s : σ, d s ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hd0 (Finsupp.ext hc)
    let d' : σ →₀ ℕ := d - Finsupp.single s 1
    have hle : Finsupp.single s 1 ≤ d := fun i => by
      by_cases hsi : i = s
      · subst hsi; simp; omega
      · simp [Finsupp.single_eq_of_ne hsi]
    have hadd : Finsupp.single s 1 + d' = d := add_tsub_cancel_of_le hle
    have hdeg' : d'.degree + 1 = m := by
      have := congrArg Finsupp.degree hadd
      simp only [map_add, Finsupp.degree_single, hdm] at this
      omega
    have hd'0 : d' ≠ 0 := by
      intro h0
      rw [h0] at hdeg'
      simp at hdeg'
      omega
    have hprod_a : (d.prod fun s k => (a s) ^ k) =
        a s * (d'.prod fun s k => (a s) ^ k) := by
      conv_lhs => rw [← hadd]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp
    have hprod_b : (d.prod fun s k => (b s) ^ k) =
        b s * (d'.prod fun s k => (b s) ^ k) := by
      conv_lhs => rw [← hadd]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp
    have hc_prod_a : MvPowerSeries.constantCoeff (d'.prod fun s k => (a s) ^ k) = 0 := by
      obtain ⟨s', hs'⟩ : ∃ s' : σ, d' s' ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hd'0 (Finsupp.ext hc)
      rw [map_finsuppProd]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs') (by simp [ha s', zero_pow hs'])
    have hc_prod_b : MvPowerSeries.constantCoeff (d'.prod fun s k => (b s) ^ k) = 0 := by
      obtain ⟨s', hs'⟩ : ∃ s' : σ, d' s' ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hd'0 (Finsupp.ext hc)
      rw [map_finsuppProd]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs') (by simp [hb s', zero_pow hs'])
    have htr_d' : MvPowerSeries.truncTotal n (d'.prod fun s k => (a s) ^ k) =
        MvPowerSeries.truncTotal n (d'.prod fun s k => (b s) ^ k) := by
      by_cases h1 : d'.degree = 1
      · obtain ⟨s', hs'⟩ := exists_single_of_degree_eq_one h1
        rw [hs']
        simpa [Finsupp.prod_single_index (pow_zero _), pow_one] using htr s'
      · have hm' : 2 ≤ d'.degree := by omega
        exact truncTotal_eq_of_le (Nat.le_succ n)
          (ih d'.degree (by omega) hm' d' rfl)
    rw [hprod_a, hprod_b]
    exact truncTotal_mul_succ_eq_of_truncTotal_eq (ha s) hc_prod_a (hb s) hc_prod_b
      (htr s) htr_d'

theorem truncTotal_subst_succ_eq_of_two_le_order
    [Finite σ] [DecidableEq σ] [Finite τ] [DecidableEq τ] [CommRing R]
    {n : ℕ} {f : MvPowerSeries σ R}
    (hf : ∀ d : σ →₀ ℕ, d.degree < 2 → MvPowerSeries.coeff d f = 0)
    {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    (htr : ∀ i, MvPowerSeries.truncTotal n (a i) = MvPowerSeries.truncTotal n (b i)) :
    MvPowerSeries.truncTotal (n + 1) (f.subst a) =
      MvPowerSeries.truncTotal (n + 1) (f.subst b) := by
  have has : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  have hbs : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb
  ext e
  by_cases he : e.degree < n + 1
  · simp only [MvPowerSeries.coeff_truncTotal, he,
      MvPowerSeries.coeff_subst has, MvPowerSeries.coeff_subst hbs]
    refine finsum_congr fun d => ?_
    by_cases hd2 : d.degree < 2
    · rw [hf d hd2, zero_smul, zero_smul]
    · have h2 : 2 ≤ d.degree := not_lt.mp hd2
      have hprod := truncTotal_finsuppProd_succ_eq_of_truncTotal_eq ha hb htr h2 d rfl
      rw [coeff_eq_of_truncTotal_eq hprod he]
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

end TruncationHelpers

section StabilizingLimit

variable {σ R : Type*} [Finite σ] [CommRing R]

/-- Formal limit of a sequence of power series whose `truncTotal (N + 1)` truncations stabilize
for every degree bound `N`. -/
noncomputable def formalLimit (S : ℕ → MvPowerSeries σ R)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀)) :
    MvPowerSeries σ R :=
  fun e => MvPowerSeries.coeff e (S (Classical.choose (hstab e.degree)))

theorem truncTotal_formalLimit_eq (S : ℕ → MvPowerSeries σ R)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀))
    {N i₀ : ℕ}
    (hi₀ : ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀)) :
    MvPowerSeries.truncTotal (N + 1) (formalLimit S hstab) =
      MvPowerSeries.truncTotal (N + 1) (S i₀) := by
  ext e
  by_cases he : e.degree < N + 1
  · simp only [MvPowerSeries.coeff_truncTotal, he]
    change MvPowerSeries.coeff e (S (Classical.choose (hstab e.degree))) =
      MvPowerSeries.coeff e (S i₀)
    let j₀ := Classical.choose (hstab e.degree)
    let M := max i₀ j₀
    have hj : ∀ i ≥ j₀,
        MvPowerSeries.truncTotal (e.degree + 1) (S i) =
          MvPowerSeries.truncTotal (e.degree + 1) (S j₀) :=
      Classical.choose_spec (hstab e.degree)
    have hMi : MvPowerSeries.truncTotal (N + 1) (S M) = MvPowerSeries.truncTotal (N + 1) (S i₀) :=
      hi₀ M (le_max_left _ _)
    have hMj : MvPowerSeries.truncTotal (e.degree + 1) (S M) =
        MvPowerSeries.truncTotal (e.degree + 1) (S j₀) :=
      hj M (le_max_right _ _)
    rw [← coeff_eq_of_truncTotal_eq hMj (Nat.lt_succ_self _),
      coeff_eq_of_truncTotal_eq hMi he]
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

theorem constantCoeff_formalLimit (S : ℕ → MvPowerSeries σ R)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀))
    (h0 : ∀ i, MvPowerSeries.constantCoeff (S i) = 0) :
    MvPowerSeries.constantCoeff (formalLimit S hstab) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff (0 : σ →₀ ℕ) (S (Classical.choose (hstab (0 : σ →₀ ℕ).degree))) = 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h0 _

theorem coeff_formalLimit_eq_of_stabilized (S : ℕ → MvPowerSeries σ R)
    (hstab : ∀ N : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀))
    {N i₀ : ℕ}
    (hi₀ : ∀ i ≥ i₀,
      MvPowerSeries.truncTotal (N + 1) (S i) = MvPowerSeries.truncTotal (N + 1) (S i₀))
    {e : σ →₀ ℕ} (he : e.degree ≤ N) :
    MvPowerSeries.coeff e (formalLimit S hstab) = MvPowerSeries.coeff e (S i₀) :=
  coeff_eq_of_truncTotal_eq (truncTotal_formalLimit_eq S hstab hi₀) (Nat.lt_succ_of_le he)

end StabilizingLimit

section FormalInverse

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

private noncomputable def remPart (Ψ : σ → MvPowerSeries σ R) (k : σ) :
    MvPowerSeries σ R :=
  Ψ k - ∑ j : σ, formalJacobian Ψ k j • MvPowerSeries.X j

private theorem coeff_remPart_lt_two (Ψ : σ → MvPowerSeries σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) (k : σ)
    (d : σ →₀ ℕ) (hd : d.degree < 2) :
    MvPowerSeries.coeff d (remPart Ψ k) = 0 := by
  simp only [remPart, map_sub, map_sum, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X,
    mul_ite, mul_one, mul_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have hne : ∀ j : σ, (0 : σ →₀ ℕ) ≠ Finsupp.single j 1 := fun j h => by
      have := congrArg Finsupp.degree h
      simp at this
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0 k, hne]
  · have hpos : 0 < d.degree := degree_pos_of_ne_zero hd0
    have hdeg1 : d.degree = 1 := by omega
    obtain ⟨j₀, rfl⟩ := exists_single_of_degree_eq_one hdeg1
    rw [Finset.sum_eq_single j₀]
    · simp [formalJacobian_apply]
    · intro j _ hj
      simp [Finsupp.single_left_inj Nat.one_ne_zero |>.ne.mpr hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

private noncomputable def approxSeq (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R) :
    ℕ → (σ → MvPowerSeries σ R)
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      (∑ k : σ, B i k • MvPowerSeries.X k) -
        ∑ k : σ, B i k •
          ((MvPowerSeries.truncTotal (n + 2)
            ((remPart Ψ k).subst (approxSeq Ψ B n))).toMvPowerSeries)

private theorem constantCoeff_approxSeq (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) :
    ∀ n i, MvPowerSeries.constantCoeff (approxSeq Ψ B n i) = 0
  | 0, _ => by simp [approxSeq]
  | n + 1, i => by
    have ih := constantCoeff_approxSeq Ψ B hΨ0 n
    have hrem0 : ∀ k, MvPowerSeries.constantCoeff (remPart Ψ k) = 0 := fun k => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact coeff_remPart_lt_two Ψ hΨ0 k 0 (by simp)
    have hsub : MvPowerSeries.HasSubst (approxSeq Ψ B n) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero ih
    have hc_subst : ∀ k, MvPowerSeries.constantCoeff ((remPart Ψ k).subst (approxSeq Ψ B n)) = 0 :=
      fun k => MvPowerSeries.constantCoeff_subst_eq_zero hsub ih (hrem0 k)
    simp only [approxSeq, map_sub, map_sum, MvPowerSeries.constantCoeff_smul,
      MvPowerSeries.constantCoeff_X, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, MvPowerSeries.constantCoeff_truncTotal_eq_ite]
    simp [hc_subst k]

private theorem truncTotal_approxSeq_succ (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) :
    ∀ n i,
      MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B (n + 1) i) =
        MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B n i)
  | 0, i => by
    ext e
    by_cases he : e.degree < 1
    · have he0 : e = 0 := eq_zero_of_degree_eq_zero (by omega)
      subst he0
      simp only [MvPowerSeries.coeff_truncTotal, he,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_approxSeq Ψ B hΨ0 1 i, constantCoeff_approxSeq Ψ B hΨ0 0 i]
    · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]
  | n + 1, i => by
    have ih : ∀ k,
        MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B (n + 1) k) =
          MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B n k) :=
      truncTotal_approxSeq_succ Ψ B hΨ0 n
    have hrem_subst : ∀ k,
        MvPowerSeries.truncTotal (n + 2) ((remPart Ψ k).subst (approxSeq Ψ B (n + 1))) =
          MvPowerSeries.truncTotal (n + 2) ((remPart Ψ k).subst (approxSeq Ψ B n)) := fun k =>
      truncTotal_subst_succ_eq_of_two_le_order
        (coeff_remPart_lt_two Ψ hΨ0 k)
        (constantCoeff_approxSeq Ψ B hΨ0 (n + 1))
        (constantCoeff_approxSeq Ψ B hΨ0 n)
        ih
    ext e
    by_cases he : e.degree < n + 2
    · simp only [MvPowerSeries.coeff_truncTotal, he]
      change MvPowerSeries.coeff e (approxSeq Ψ B (n + 2) i) =
        MvPowerSeries.coeff e (approxSeq Ψ B (n + 1) i)
      simp only [approxSeq, map_sub, map_sum, MvPowerSeries.coeff_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
        MvPowerSeries.coeff_truncTotal _ (by omega : e.degree < n + 3),
        MvPowerSeries.coeff_truncTotal _ he]
      exact coeff_eq_of_truncTotal_eq (hrem_subst k) he
    · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

private theorem truncTotal_approxSeq_stabilize (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0)
    {n m : ℕ} (hnm : n ≤ m) (i : σ) :
    MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B m i) =
      MvPowerSeries.truncTotal (n + 1) (approxSeq Ψ B n i) := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hnk : n ≤ k := by omega
      have hk1 : MvPowerSeries.truncTotal (k + 1) (approxSeq Ψ B (k + 1) i) =
          MvPowerSeries.truncTotal (k + 1) (approxSeq Ψ B k i) :=
        truncTotal_approxSeq_succ Ψ B hΨ0 k i
      have hnk1 : n + 1 ≤ k + 1 := by omega
      rw [truncTotal_eq_of_le hnk1 hk1, ih hnk]

/-- Right formal inverse constructed degree-by-degree from `Ψ` and the inverse matrix
`B = (formalJacobian Ψ)⁻¹`. -/
noncomputable def formalInvCandidate (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R) :
    σ → MvPowerSeries σ R :=
  fun i e => MvPowerSeries.coeff e (approxSeq Ψ B e.degree i)

theorem constantCoeff_formalInvCandidate (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) (i : σ) :
    MvPowerSeries.constantCoeff (formalInvCandidate Ψ B i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff (0 : σ →₀ ℕ) (approxSeq Ψ B (0 : σ →₀ ℕ).degree i) = 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_approxSeq Ψ B hΨ0 _ i

private theorem truncTotal_formalInvCandidate (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0) (N : ℕ) (i : σ) :
    MvPowerSeries.truncTotal (N + 1) (formalInvCandidate Ψ B i) =
      MvPowerSeries.truncTotal (N + 1) (approxSeq Ψ B N i) := by
  ext e
  by_cases he : e.degree < N + 1
  · simp only [MvPowerSeries.coeff_truncTotal, he]
    change MvPowerSeries.coeff e (approxSeq Ψ B e.degree i) =
      MvPowerSeries.coeff e (approxSeq Ψ B N i)
    have hstab := truncTotal_approxSeq_stabilize Ψ B hΨ0 (by omega : e.degree ≤ N) i
    exact (coeff_eq_of_truncTotal_eq hstab (Nat.lt_succ_self _)).symm
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero, not_lt.mp he]

private theorem formalMapComp_formalInvCandidate
    (Ψ : σ → MvPowerSeries σ R) (B : Matrix σ σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0)
    (hAB : formalJacobian Ψ * B = 1) :
    formalMapComp Ψ (formalInvCandidate Ψ B) = formalMapId σ R := by
  let Φ := formalInvCandidate Ψ B
  have hΦ0 : ∀ i, MvPowerSeries.constantCoeff (Φ i) = 0 :=
    constantCoeff_formalInvCandidate Ψ B hΨ0
  have hhas : MvPowerSeries.HasSubst Φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0
  funext k
  ext e
  let N := e.degree
  have hΦ_tr : ∀ j, MvPowerSeries.truncTotal (N + 1) (Φ j) =
      MvPowerSeries.truncTotal (N + 1) (approxSeq Ψ B N j) :=
    fun j => truncTotal_formalInvCandidate Ψ B hΨ0 N j
  have hΦ_succ : ∀ i, MvPowerSeries.truncTotal (N + 1) (Φ i) =
      MvPowerSeries.truncTotal (N + 1) (approxSeq Ψ B (N + 1) i) := fun i => by
    rw [hΦ_tr i, truncTotal_approxSeq_succ Ψ B hΨ0 N i]
  have hrem_eq : ∀ m,
      MvPowerSeries.truncTotal (N + 2) ((remPart Ψ m).subst Φ) =
        MvPowerSeries.truncTotal (N + 2) ((remPart Ψ m).subst (approxSeq Ψ B N)) := fun m =>
    truncTotal_subst_succ_eq_of_two_le_order
      (coeff_remPart_lt_two Ψ hΨ0 m)
      hΦ0
      (constantCoeff_approxSeq Ψ B hΨ0 N)
      hΦ_tr
  have hΦ_coeff : ∀ i, MvPowerSeries.coeff e (Φ i) =
      (∑ m : σ, B i m * MvPowerSeries.coeff e (MvPowerSeries.X m)) -
        ∑ m : σ, B i m * MvPowerSeries.coeff e ((remPart Ψ m).subst Φ) := by
    intro i
    have he1 : e.degree < N + 1 := Nat.lt_succ_self N
    rw [coeff_eq_of_truncTotal_eq (hΦ_succ i) he1]
    simp only [approxSeq, map_sub, map_sum, MvPowerSeries.coeff_smul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ (by omega : e.degree < N + 2)]
    exact (coeff_eq_of_truncTotal_eq (hrem_eq m) (by omega : e.degree < N + 2)).symm
  have hΨ_decomp : Ψ k = (∑ i : σ, formalJacobian Ψ k i • MvPowerSeries.X i) + remPart Ψ k := by
    simp [remPart]
  change MvPowerSeries.coeff e (MvPowerSeries.subst Φ (Ψ k)) =
    MvPowerSeries.coeff e (MvPowerSeries.X k)
  conv_lhs => rw [hΨ_decomp]
  rw [MvPowerSeries.subst_add hhas, map_add]
  have hlin : MvPowerSeries.coeff e
      (MvPowerSeries.subst (R := R) Φ
        (∑ i : σ, formalJacobian Ψ k i • (MvPowerSeries.X i : MvPowerSeries σ R))) =
      ∑ i : σ, formalJacobian Ψ k i * MvPowerSeries.coeff e (Φ i) := by
    rw [← MvPowerSeries.substAlgHom_apply hhas, map_sum, map_sum]
    simp only [map_smul, MvPowerSeries.substAlgHom_X, smul_eq_mul]
  rw [hlin]
  simp_rw [hΦ_coeff, mul_sub, Finset.sum_sub_distrib]
  have hcontract : ∀ (c : σ → R),
      (∑ i : σ, formalJacobian Ψ k i * ∑ m : σ, B i m * c m) = c k := fun c => by
    calc (∑ i : σ, formalJacobian Ψ k i * ∑ m : σ, B i m * c m)
      _ = ∑ i : σ, ∑ m : σ, formalJacobian Ψ k i * (B i m * c m) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ m : σ, (∑ i : σ, formalJacobian Ψ k i * B i m) * c m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ m : σ, (if k = m then (1 : R) else 0) * c m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hkm : (∑ i : σ, formalJacobian Ψ k i * B i m) = if k = m then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix σ σ R => M k m) hAB
          rw [hkm]
      _ = c k := by simp
  rw [hcontract, hcontract, sub_add_cancel]

private theorem exists_right_formalInverse
    (Ψ : σ → MvPowerSeries σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0)
    (hΨunit : IsUnit (formalJacobian Ψ)) :
    ∃ Φ : σ → MvPowerSeries σ R,
      (∀ k, MvPowerSeries.constantCoeff (Φ k) = 0) ∧
      formalMapComp Ψ Φ = formalMapId σ R ∧
      formalJacobian Φ = (formalJacobian Ψ)⁻¹ := by
  have hdet : IsUnit (formalJacobian Ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΨunit
  have hAB : formalJacobian Ψ * (formalJacobian Ψ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hBA : (formalJacobian Ψ)⁻¹ * formalJacobian Ψ = 1 := Matrix.nonsing_inv_mul _ hdet
  refine ⟨formalInvCandidate Ψ (formalJacobian Ψ)⁻¹,
    constantCoeff_formalInvCandidate Ψ _ hΨ0,
    formalMapComp_formalInvCandidate Ψ _ hΨ0 hAB, ?_⟩
  have hJac_mul : formalJacobian Ψ *
      formalJacobian (formalInvCandidate Ψ (formalJacobian Ψ)⁻¹) = 1 := by
    rw [← formalJacobian_comp (constantCoeff_formalInvCandidate Ψ _ hΨ0),
      formalMapComp_formalInvCandidate Ψ _ hΨ0 hAB, formalJacobian_id]
  calc formalJacobian (formalInvCandidate Ψ (formalJacobian Ψ)⁻¹)
      = 1 * formalJacobian (formalInvCandidate Ψ (formalJacobian Ψ)⁻¹) := (Matrix.one_mul _).symm
    _ = ((formalJacobian Ψ)⁻¹ * formalJacobian Ψ) *
          formalJacobian (formalInvCandidate Ψ (formalJacobian Ψ)⁻¹) := by rw [hBA]
    _ = (formalJacobian Ψ)⁻¹ *
          (formalJacobian Ψ * formalJacobian (formalInvCandidate Ψ (formalJacobian Ψ)⁻¹)) :=
        Matrix.mul_assoc _ _ _
    _ = (formalJacobian Ψ)⁻¹ * 1 := by rw [hJac_mul]
    _ = (formalJacobian Ψ)⁻¹ := Matrix.mul_one _

/-- **Multivariate Formal Inverse Function Theorem** over any commutative ring `R` and finite
variable type `σ`: given `Ψ : σ → MvPowerSeries σ R` with zero constant term and invertible
Jacobian `formalJacobian Ψ`, there exists a unique `Φ : σ → MvPowerSeries σ R` with zero
constant term such that `Ψ ∘ Φ = id` and `Φ ∘ Ψ = id`; moreover `formalJacobian Φ = (formalJacobian Ψ)⁻¹`. -/
theorem formalInverse_exists
    (Ψ : σ → MvPowerSeries σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0)
    (hΨunit : IsUnit (formalJacobian Ψ)) :
    ∃ Φ : σ → MvPowerSeries σ R,
      (∀ k, MvPowerSeries.constantCoeff (Φ k) = 0) ∧
      formalMapComp Ψ Φ = formalMapId σ R ∧
      formalMapComp Φ Ψ = formalMapId σ R ∧
      formalJacobian Φ = (formalJacobian Ψ)⁻¹ ∧
      (∀ Φ' : σ → MvPowerSeries σ R,
        (∀ k, MvPowerSeries.constantCoeff (Φ' k) = 0) →
        formalMapComp Ψ Φ' = formalMapId σ R →
        Φ' = Φ) ∧
      (∀ Φ' : σ → MvPowerSeries σ R,
        (∀ k, MvPowerSeries.constantCoeff (Φ' k) = 0) →
        formalMapComp Φ' Ψ = formalMapId σ R →
        Φ' = Φ) := by
  have hdet : IsUnit (formalJacobian Ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΨunit
  have hAB : formalJacobian Ψ * (formalJacobian Ψ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hBA : (formalJacobian Ψ)⁻¹ * formalJacobian Ψ = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨Φ, hΦ0, hRight, hJac_eq⟩ := exists_right_formalInverse Ψ hΨ0 hΨunit
  have hΦunit : IsUnit (formalJacobian Φ) :=
    isUnit_iff_exists.mpr ⟨formalJacobian Ψ,
      by rw [hJac_eq, hBA], by rw [hJac_eq, hAB]⟩
  obtain ⟨Ψ', hΨ'0, hΦΨ', _⟩ := exists_right_formalInverse Φ hΦ0 hΦunit
  have hΨ'eq : Ψ' = Ψ := by
    calc Ψ' = formalMapComp (formalMapId σ R) Ψ' := (formalMapComp_id_left hΨ'0).symm
      _ = formalMapComp (formalMapComp Ψ Φ) Ψ' := by rw [hRight]
      _ = formalMapComp Ψ (formalMapComp Φ Ψ') := formalMapComp_assoc Ψ hΦ0 hΨ'0
      _ = formalMapComp Ψ (formalMapId σ R) := by rw [hΦΨ']
      _ = Ψ := formalMapComp_id_right Ψ
  have hLeft : formalMapComp Φ Ψ = formalMapId σ R := by
    rw [← hΨ'eq]
    exact hΦΨ'
  refine ⟨Φ, hΦ0, hRight, hLeft, hJac_eq, ?_, ?_⟩
  · intro Φ' hΦ'0 hR'
    calc Φ' = formalMapComp (formalMapId σ R) Φ' := (formalMapComp_id_left hΦ'0).symm
      _ = formalMapComp (formalMapComp Φ Ψ) Φ' := by rw [hLeft]
      _ = formalMapComp Φ (formalMapComp Ψ Φ') := formalMapComp_assoc Φ hΨ0 hΦ'0
      _ = formalMapComp Φ (formalMapId σ R) := by rw [hR']
      _ = Φ := formalMapComp_id_right Φ
  · intro Φ' hΦ'0 hL'
    calc Φ' = formalMapComp Φ' (formalMapId σ R) := (formalMapComp_id_right Φ').symm
      _ = formalMapComp Φ' (formalMapComp Ψ Φ) := by rw [hRight]
      _ = formalMapComp (formalMapComp Φ' Ψ) Φ := (formalMapComp_assoc Φ' hΨ0 hΦ0).symm
      _ = formalMapComp (formalMapId σ R) Φ := by rw [hL']
      _ = Φ := formalMapComp_id_left hΦ0

theorem formalInverse_existsUnique
    (Ψ : σ → MvPowerSeries σ R)
    (hΨ0 : ∀ k, MvPowerSeries.constantCoeff (Ψ k) = 0)
    (hΨunit : IsUnit (formalJacobian Ψ)) :
    ∃! Φ : σ → MvPowerSeries σ R,
      (∀ k, MvPowerSeries.constantCoeff (Φ k) = 0) ∧
      formalMapComp Ψ Φ = formalMapId σ R ∧
      formalMapComp Φ Ψ = formalMapId σ R := by
  obtain ⟨Φ, hΦ0, hRight, hLeft, _, hUniqR, _⟩ := formalInverse_exists Ψ hΨ0 hΨunit
  exact ⟨Φ, ⟨hΦ0, hRight, hLeft⟩, fun Φ' hΦ' => hUniqR Φ' hΦ'.1 hΦ'.2.1⟩

end FormalInverse

end Catlin.Standard.Holomorphic
