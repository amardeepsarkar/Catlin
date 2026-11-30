import Catlin.C87.W7bb.CTnorm
import Catlin.C87.W7bb.AdmissibleMap
import Catlin.C87.W7bb.FormalInverse
import Catlin.C87.W7bb.Shear

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.C87 Catlin.Standard.Calculus

namespace Catlin.C87.W7b

/-! ### Helper lemmas for pure-jet normalization -/

private lemma midxAbs_add_eq {n : ℕ} (α β : Fin n → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private lemma midxAbs_ne_zero_pos {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    1 ≤ midxAbs α := by
  by_contra hlt
  have h0 : midxAbs α = 0 := by omega
  apply hα
  funext j
  have hj : α j ≤ midxAbs α :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change α j = 0
  omega

private lemma biIdx_zero_zero {n : ℕ} : Poly.biIdx (0 : Fin n → ℕ) 0 = 0 := by
  ext s; cases s <;> rfl

private lemma isHolomorphic_C_poly {n : ℕ} (c : ℂ) : Poly.IsHolomorphic (MvPolynomial.C c : Poly (Fin n)) := by
  intro α β hc
  rw [Poly.zcoeff, MvPolynomial.coeff_C] at hc
  split_ifs at hc with h
  · funext i
    have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simpa [Poly.biIdx_inr] using hi.symm
  · exact absurd rfl hc

private lemma isHolomorphic_z_poly {n : ℕ} (i : Fin n) : (Poly.z i : Poly (Fin n)).IsHolomorphic := by
  intro α β hc
  rw [Poly.zcoeff, Poly.z, MvPolynomial.coeff_X] at hc
  split_ifs at hc with h
  · funext j
    have hj := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr j)) h
    simpa [Poly.biIdx_inr, Finsupp.single_apply] using hj.symm
  · exact absurd rfl hc

private lemma isHolomorphic_add_poly {n : ℕ} {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  intro α β hc
  rw [Poly.zcoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hc
  by_contra hβ
  apply hc
  have h1 : p.coeff (Poly.biIdx α β) = 0 := by
    by_contra h; exact hβ (hp α β h)
  have h2 : q.coeff (Poly.biIdx α β) = 0 := by
    by_contra h; exact hβ (hq α β h)
  rw [h1, h2, add_zero]

private lemma isHolomorphic_mul_poly {n : ℕ} {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p * q).IsHolomorphic := by
  intro α β hc
  rw [Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hx_add : x.1 + x.2 = Poly.biIdx α β := Finset.HasAntidiagonal.mem_antidiagonal.mp hx_mem
  have h1β : ∀ i : Fin n, x.1 (Sum.inr i) = 0 := fun i => by
    have h1 := hp (fun j => x.1 (Sum.inl j)) (fun j => x.1 (Sum.inr j)) (by
      rw [Poly.zcoeff, Poly.biIdx_surj x.1]; exact left_ne_zero_of_mul hx_ne)
    exact congrFun h1 i
  have h2β : ∀ i : Fin n, x.2 (Sum.inr i) = 0 := fun i => by
    have h2 := hq (fun j => x.2 (Sum.inl j)) (fun j => x.2 (Sum.inr j)) (by
      rw [Poly.zcoeff, Poly.biIdx_surj x.2]; exact right_ne_zero_of_mul hx_ne)
    exact congrFun h2 i
  funext i
  have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hx_add
  simpa [Poly.biIdx_inr, h1β i, h2β i] using hi.symm

private lemma norm_wirt_zero_le_fullCTnormScalar {n T : ℕ} {g : Cn n → ℂ}
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ T) :
    ‖wirt α β g 0‖ ≤ fullCTnormScalar T {0} g := by
  have hmem : (α, β) ∈ biMidxLe n T := mem_biMidxLe.mpr hαβ
  have hsup : Real.toNNReal (sSup ((fun z => ‖wirt α β g z‖) '' ({0} : Set (Cn n)))) ≤
      (biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 g z‖) '' ({0} : Set (Cn n)))) :=
    Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 g z‖) '' ({0} : Set (Cn n))))) hmem
  have hcoe : (Real.toNNReal (sSup ((fun z => ‖wirt α β g z‖) '' ({0} : Set (Cn n)))) : ℝ) ≤
      fullCTnormScalar T {0} g :=
    NNReal.coe_le_coe.mpr hsup
  rw [Set.image_singleton, csSup_singleton, Real.coe_toNNReal _ (norm_nonneg _)] at hcoe
  exact hcoe

private lemma coeff_iterate_pderiv {σ : Type*} [DecidableEq σ] (x : σ) :
    ∀ (r : ℕ) (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ),
      ((MvPolynomial.pderiv x)^[r] p).coeff d =
        p.coeff (d + Finsupp.single x r) * (((d x + r).descFactorial r : ℕ) : ℂ)
  | 0, p, d => by simp
  | r + 1, p, d => by
    rw [Function.iterate_succ_apply, coeff_iterate_pderiv x r (MvPolynomial.pderiv x p) d,
      MvPolynomial.coeff_pderiv]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    have hadd : d + Finsupp.single x r + Finsupp.single x 1 = d + Finsupp.single x (r + 1) := by
      ext y
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hdesc : (d x + (r + 1)).descFactorial (r + 1) =
        (d x + r + 1) * (d x + r).descFactorial r := by
      have h1 : d x + (r + 1) = (d x + r) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
    rw [hadd, hdesc]
    push_cast
    ring

private lemma coeff_foldr_iterate_pderiv_inl {n : ℕ} :
    ∀ (l : _root_.List (Fin n)) (_hl : l.Nodup) (ν : Fin n → ℕ) (p : Poly (Fin n))
      (d : (Fin n ⊕ Fin n) →₀ ℕ),
      (l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[ν j] q) p).coeff d =
        p.coeff (d + ∑ j ∈ l.toFinset, Finsupp.single (Sum.inl j) (ν j)) *
          ∏ j ∈ l.toFinset, (((d (Sum.inl j) + ν j).descFactorial (ν j) : ℕ) : ℂ)
  | [], _, ν, p, d => by simp
  | a :: l', hl, ν, p, d => by
    rw [_root_.List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    have ha_fin : a ∉ l'.toFinset := by simpa [_root_.List.mem_toFinset] using ha
    simp only [_root_.List.foldr_cons, _root_.List.toFinset_cons]
    rw [coeff_iterate_pderiv (Sum.inl a) (ν a) _ d,
      coeff_foldr_iterate_pderiv_inl l' hl' ν p (d + Finsupp.single (Sum.inl a) (ν a))]
    have hsum : d + Finsupp.single (Sum.inl a) (ν a) +
        ∑ j ∈ l'.toFinset, Finsupp.single (Sum.inl j) (ν j) =
        d + ∑ j ∈ insert a l'.toFinset, Finsupp.single (Sum.inl j) (ν j) := by
      rw [Finset.sum_insert ha_fin]
      abel
    have hprod : ∏ j ∈ l'.toFinset,
          (((((d + Finsupp.single (Sum.inl a) (ν a)) : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl j) + ν j).descFactorial (ν j) : ℕ) : ℂ) =
        ∏ j ∈ l'.toFinset, (((d (Sum.inl j) + ν j).descFactorial (ν j) : ℕ) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha_fin (h ▸ hj)
      simp [Finsupp.add_apply, hja]
    rw [hsum, hprod, Finset.prod_insert ha_fin]
    ring

private lemma zcoeff_wirtPoly_zero_right {n : ℕ} (p : Poly (Fin n)) (ν α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.wirtPoly ν 0 p) α β =
      Poly.zcoeff p (α + ν) β *
        ∏ j : Fin n, (((α j + ν j).descFactorial (ν j) : ℕ) : ℂ) := by
  have hinner : (_root_.List.finRange n).foldr
      (fun j q => (MvPolynomial.pderiv (Sum.inr j))^[(0 : Fin n → ℕ) j] q) p = p := by
    induction (_root_.List.finRange n) with
    | nil => rfl
    | cons a t ih =>
      rw [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply]
      exact ih
  rw [Poly.zcoeff, Poly.wirtPoly, hinner]
  rw [coeff_foldr_iterate_pderiv_inl (_root_.List.finRange n) (_root_.List.nodup_finRange n)
    ν p (Poly.biIdx α β)]
  have hto : (_root_.List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext j; simp
  rw [hto]
  have hbi : Poly.biIdx α β + ∑ j : Fin n, Finsupp.single (Sum.inl j) (ν j) =
      Poly.biIdx (α + ν) β := by
    ext s
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
    cases s with
    | inl i =>
      simp only [Poly.biIdx_inl, Pi.add_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    | inr i =>
      simp [Poly.biIdx_inr]
  rw [hbi]
  rfl

private lemma biIdx_zero_sum {n : ℕ} (α : Fin n → ℕ) :
    (Poly.biIdx α (0 : Fin n → ℕ)).sum (fun _ e => e) = midxAbs α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [midxAbs, Poly.biIdx_inl, Poly.biIdx_inr]

private lemma totalDegree_le_iff_deg {σ : Type*} (p : MvPolynomial σ ℂ) (T : ℕ) :
    p.totalDegree ≤ T ↔ ∀ d ∈ p.support, (d.sum fun _ e => e) ≤ T := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_le_iff

private noncomputable def K_poly_const (n T : ℕ) : ℝ :=
  ((midxLe (Fin n) T).card : ℝ) * ((T.factorial : ℝ) ^ n * (8 : ℝ) ^ T)

private lemma K_poly_const_pos (n T : ℕ) : 0 < K_poly_const n T := by
  unfold K_poly_const
  have hcard : 0 < (midxLe (Fin n) T).card :=
    Finset.card_pos.mpr ⟨0, mem_midxLe.mpr (by simp [midxAbs])⟩
  positivity

private lemma wirtPoly_zero_right_eq_zero_of_hol {n : ℕ} {T : ℕ} {p : Poly (Fin n)}
    (hp_hol : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ T)
    {ν : Fin n → ℕ} (hν : T < midxAbs ν) :
    wirt ν 0 (Poly.toFn p) = 0 := by
  rw [Poly.wirt_toFn]
  have hq0 : Poly.wirtPoly ν 0 p = 0 := by
    apply Poly.ext_coeff
    intro α β
    rw [zcoeff_wirtPoly_zero_right, Poly.zcoeff_zero]
    by_cases hβ : β = 0
    · subst hβ
      have hc0 : Poly.zcoeff p (α + ν) 0 = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        refine lt_of_le_of_lt hp_deg ?_
        have hsum : (Poly.biIdx (α + ν) (0 : Fin n → ℕ)).sum (fun _ e => e) = midxAbs (α + ν) :=
          biIdx_zero_sum (α + ν)
        change T < (Poly.biIdx (α + ν) (0 : Fin n → ℕ)).sum (fun _ e => e)
        rw [hsum, midxAbs_add_eq]
        omega
      simp [hc0]
    · have h0 : Poly.zcoeff p (α + ν) β = 0 := by
        by_contra hc
        exact hβ (hp_hol (α + ν) β hc)
      simp [h0]
  rw [hq0]
  funext z
  simp [Poly.toFn, Poly.zeval]

private lemma norm_wirt_holPoly_le_of_coeff_le {n T : ℕ} {p : Poly (Fin n)}
    (hp_hol : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ T)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ β : Fin n → ℕ, midxAbs β ≤ T → ‖Poly.zcoeff p β 0‖ ≤ K)
    {ν : Fin n → ℕ} (_hν : midxAbs ν ≤ T) {z : Cn n} (hz : z ∈ closedPolydiscR n 8) :
    ‖wirt ν 0 (Poly.toFn p) z‖ ≤ K_poly_const n T * K := by
  rw [Poly.wirt_toFn]
  let q := Poly.wirtPoly ν 0 p
  have hq_hol : q.IsHolomorphic := by
    intro α β hc
    rw [zcoeff_wirtPoly_zero_right] at hc
    exact hp_hol (α + ν) β (left_ne_zero_of_mul hc)
  have hq_deg : q.totalDegree ≤ T := by
    rw [totalDegree_le_iff_deg]
    intro d hd
    let α : Fin n → ℕ := fun i => d (Sum.inl i)
    let β : Fin n → ℕ := fun i => d (Sum.inr i)
    have hd_eq : Poly.biIdx α β = d := Poly.biIdx_surj d
    rw [← hd_eq] at hd ⊢
    have hc : Poly.zcoeff q α β ≠ 0 := by simpa [Poly.zcoeff] using hd
    have hβ : β = 0 := hq_hol α β hc
    rw [hβ] at hc ⊢
    rw [zcoeff_wirtPoly_zero_right] at hc
    have hp_ne : Poly.zcoeff p (α + ν) 0 ≠ 0 := left_ne_zero_of_mul hc
    have hmem : Poly.biIdx (α + ν) 0 ∈ p.support := MvPolynomial.mem_support_iff.mpr hp_ne
    have hle : midxAbs (α + ν) ≤ T := by
      have hdeg := ((totalDegree_le_iff_deg p T).mp hp_deg) _ hmem
      rwa [biIdx_zero_sum] at hdeg
    change (Poly.biIdx α (0 : Fin n → ℕ)).sum (fun _ e => e) ≤ T
    rw [biIdx_zero_sum]
    rw [midxAbs_add_eq] at hle
    omega
  have htoFn : Poly.toFn q z =
      ∑ α ∈ midxLe (Fin n) T, Poly.zcoeff q α 0 * ∏ j : Fin n, (z j) ^ (α j) := by
    rw [hq_hol.toFn_eq_sum_support]
    have hsub : q.support ⊆ (midxLe (Fin n) T).image (fun α => Poly.biIdx α 0) := by
      intro d hd
      let α : Fin n → ℕ := fun i => d (Sum.inl i)
      let β : Fin n → ℕ := fun i => d (Sum.inr i)
      have hd_eq : Poly.biIdx α β = d := Poly.biIdx_surj d
      rw [← hd_eq] at hd ⊢
      have hc : Poly.zcoeff q α β ≠ 0 := by simpa [Poly.zcoeff] using hd
      have hβ : β = 0 := hq_hol α β hc
      rw [hβ] at hd ⊢
      refine Finset.mem_image.mpr ⟨α, mem_midxLe.mpr ?_, rfl⟩
      have hdeg := ((totalDegree_le_iff_deg q T).mp hq_deg) _ hd
      change (Poly.biIdx α (0 : Fin n → ℕ)).sum (fun _ e => e) ≤ T at hdeg
      rwa [biIdx_zero_sum] at hdeg
    rw [Finset.sum_subset hsub (fun d _ hdn => by
      have hc0 : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hdn
      simp [hc0])]
    rw [Finset.sum_image (fun α₁ _ α₂ _ h => by
      funext i
      have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) h
      simpa [Poly.biIdx_inl] using hi)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [Poly.zcoeff, Poly.biIdx_inl]
  rw [htoFn]
  have hterm : ∀ α ∈ midxLe (Fin n) T,
      ‖Poly.zcoeff q α 0 * ∏ j : Fin n, (z j) ^ (α j)‖ ≤
        (T.factorial : ℝ) ^ n * (8 : ℝ) ^ T * K := by
    intro α hα
    rw [mem_midxLe] at hα
    rw [norm_mul, norm_prod]
    by_cases hp0 : Poly.zcoeff p (α + ν) 0 = 0
    · have hq0 : Poly.zcoeff q α 0 = 0 := by
        simp [q, zcoeff_wirtPoly_zero_right, hp0]
      rw [hq0, norm_zero, zero_mul]
      positivity
    · have hmem : Poly.biIdx (α + ν) 0 ∈ p.support := MvPolynomial.mem_support_iff.mpr hp0
      have hle_sum : midxAbs (α + ν) ≤ T := by
        have hdeg := ((totalDegree_le_iff_deg p T).mp hp_deg) _ hmem
        rwa [biIdx_zero_sum] at hdeg
      have hcoeff_le : ‖Poly.zcoeff p (α + ν) 0‖ ≤ K := hK (α + ν) hle_sum
      have hdesc_le : ‖∏ j : Fin n, (((α j + ν j).descFactorial (ν j) : ℕ) : ℂ)‖ ≤
          (T.factorial : ℝ) ^ n := by
        rw [norm_prod]
        calc ∏ j : Fin n, ‖(((α j + ν j).descFactorial (ν j) : ℕ) : ℂ)‖
            = ∏ j : Fin n, (((α j + ν j).descFactorial (ν j) : ℕ) : ℝ) := by
              refine Finset.prod_congr rfl fun j _ => by simp
          _ ≤ ∏ _j : Fin n, (T.factorial : ℝ) := by
              refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
              have hj_le : α j + ν j ≤ T := by
                have h1 : (α + ν) j ≤ midxAbs (α + ν) :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                exact le_trans h1 hle_sum
              have hdf : (α j + ν j).descFactorial (ν j) ≤ (α j + ν j).factorial := by
                have hfac := Nat.factorial_mul_descFactorial (Nat.le_add_left (ν j) (α j))
                have hle_mul := Nat.le_mul_of_pos_left ((α j + ν j).descFactorial (ν j))
                  (Nat.factorial_pos (α j + ν j - ν j))
                omega
              exact_mod_cast hdf.trans (Nat.factorial_le hj_le)
          _ = (T.factorial : ℝ) ^ n := by simp
      have hq_norm : ‖Poly.zcoeff q α 0‖ ≤ K * (T.factorial : ℝ) ^ n := by
        change ‖Poly.zcoeff (Poly.wirtPoly ν 0 p) α 0‖ ≤ _
        rw [zcoeff_wirtPoly_zero_right, norm_mul]
        exact mul_le_mul hcoeff_le hdesc_le (norm_nonneg _) hK0
      have hz_prod : (∏ j : Fin n, ‖z j ^ (α j)‖) ≤ (8 : ℝ) ^ T := by
        calc ∏ j : Fin n, ‖z j ^ (α j)‖
            = ∏ j : Fin n, ‖z j‖ ^ (α j) := by
              refine Finset.prod_congr rfl fun j _ => norm_pow _ _
          _ ≤ ∏ j : Fin n, (8 : ℝ) ^ (α j) := by
              refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (hz j) (α j)
          _ = (8 : ℝ) ^ (midxAbs α) := by
              simp [midxAbs, Finset.prod_pow_eq_pow_sum]
          _ ≤ (8 : ℝ) ^ T := by
              exact pow_le_pow_right₀ (by norm_num) hα
      calc ‖Poly.zcoeff q α 0‖ * ∏ j : Fin n, ‖z j ^ (α j)‖
          ≤ (K * (T.factorial : ℝ) ^ n) * (8 : ℝ) ^ T :=
            mul_le_mul hq_norm hz_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (by positivity)
        _ = (T.factorial : ℝ) ^ n * (8 : ℝ) ^ T * K := by ring
  calc ‖∑ α ∈ midxLe (Fin n) T, Poly.zcoeff q α 0 * ∏ j : Fin n, (z j) ^ (α j)‖
      ≤ ∑ α ∈ midxLe (Fin n) T, ‖Poly.zcoeff q α 0 * ∏ j : Fin n, (z j) ^ (α j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _α ∈ midxLe (Fin n) T, ((T.factorial : ℝ) ^ n * (8 : ℝ) ^ T * K) :=
        Finset.sum_le_sum hterm
    _ = K_poly_const n T * K := by
        unfold K_poly_const
        simp [mul_assoc]

/-! ### Tail coordinate embedding and MvPolynomial bridge -/

private def tailDim {n : ℕ} (k : Fin n) : ℕ := n - 1 - k.val

private lemma tailDim_le {n : ℕ} (k : Fin n) : tailDim k ≤ n := by
  simp [tailDim]; omega

private def tailEmb {n : ℕ} (k : Fin n) (r : Fin (tailDim k)) : Fin n :=
  ⟨k.val + 1 + r.val, by
    have hk := k.isLt
    have hr := r.isLt
    simp only [tailDim] at hr
    omega⟩

private lemma tailEmb_injective {n : ℕ} (k : Fin n) : Function.Injective (tailEmb k) := by
  intro r₁ r₂ h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [tailEmb] at this
  omega

private lemma k_lt_tailEmb {n : ℕ} (k : Fin n) (r : Fin (tailDim k)) : k < tailEmb k r := by
  rw [Fin.lt_def]
  simp only [tailEmb]
  omega

private def liftMidx {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ) : Fin n → ℕ :=
  fun i => if h : k < i then
    β ⟨i.val - (k.val + 1), by
      have hi := i.isLt
      have hk := Fin.lt_def.mp h
      simp [tailDim]
      omega⟩
  else 0

private def restrMidx {n : ℕ} (k : Fin n) (α : Fin n → ℕ) : Fin (tailDim k) → ℕ :=
  fun r => α (tailEmb k r)

private def augMidx {n : ℕ} (k : Fin n) (j : ℕ) (γ : Fin (tailDim k) → ℕ) : Fin n → ℕ :=
  Pi.single k j + liftMidx k γ

private lemma liftMidx_apply_le {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ)
    {i : Fin n} (hi : i ≤ k) : liftMidx k β i = 0 := by
  simp [liftMidx, not_lt.mpr hi]

private lemma liftMidx_apply_tailEmb {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ)
    (r : Fin (tailDim k)) : liftMidx k β (tailEmb k r) = β r := by
  have hlt : k < tailEmb k r := k_lt_tailEmb k r
  simp only [liftMidx, hlt, ↓reduceDIte]
  congr 1
  apply Fin.ext
  simp [tailEmb]

private lemma restrMidx_liftMidx {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ) :
    restrMidx k (liftMidx k β) = β :=
  funext fun r => liftMidx_apply_tailEmb k β r

private lemma liftMidx_restrMidx {n : ℕ} (k : Fin n) {α : Fin n → ℕ}
    (hα : ∀ i : Fin n, i ≤ k → α i = 0) :
    liftMidx k (restrMidx k α) = α := by
  funext i
  by_cases hi : k < i
  · simp only [liftMidx, hi, ↓reduceDIte, restrMidx]
    congr 1
    apply Fin.ext
    have hki : k.val < i.val := Fin.lt_def.mp hi
    simp only [tailEmb]
    omega
  · rw [liftMidx_apply_le k _ (not_lt.mp hi), hα i (not_lt.mp hi)]

private lemma midxAbs_liftMidx {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ) :
    midxAbs (liftMidx k β) = midxAbs β := by
  unfold midxAbs
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => k < i)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ k < i), liftMidx k β i = 0 :=
    Finset.sum_eq_zero fun i hi => liftMidx_apply_le k β (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [h0, add_zero]
  refine (Finset.sum_bij (fun r _ => tailEmb k r) ?_ ?_ ?_ ?_).symm
  · intro r _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_lt_tailEmb k r⟩
  · intro r₁ _ r₂ _ h
    exact tailEmb_injective k h
  · intro i hi
    have hki : k < i := (Finset.mem_filter.mp hi).2
    have hlt := Fin.lt_def.mp hki
    have hi_lt := i.isLt
    refine ⟨⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [tailEmb]
    omega
  · intro r _
    exact (liftMidx_apply_tailEmb k β r).symm

private lemma midxFact_liftMidx {n : ℕ} (k : Fin n) (β : Fin (tailDim k) → ℕ) :
    midxFact (liftMidx k β) = midxFact β := by
  unfold midxFact
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => k < i)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ k < i), (liftMidx k β i).factorial = 1 :=
    Finset.prod_eq_one fun i hi => by
      rw [liftMidx_apply_le k β (not_lt.mp (Finset.mem_filter.mp hi).2)]
      simp
  rw [h1, mul_one]
  refine (Finset.prod_bij (fun r _ => tailEmb k r) ?_ ?_ ?_ ?_).symm
  · intro r _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_lt_tailEmb k r⟩
  · intro r₁ _ r₂ _ h
    exact tailEmb_injective k h
  · intro i hi
    have hki : k < i := (Finset.mem_filter.mp hi).2
    have hlt := Fin.lt_def.mp hki
    have hi_lt := i.isLt
    refine ⟨⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [tailEmb]
    omega
  · intro r _
    rw [liftMidx_apply_tailEmb]

private lemma augMidx_apply_lt {n : ℕ} (k : Fin n) (j : ℕ) (γ : Fin (tailDim k) → ℕ)
    {i : Fin n} (hi : i < k) : augMidx k j γ i = 0 := by
  simp [augMidx, Pi.single_eq_of_ne hi.ne, liftMidx_apply_le k γ hi.le]

private lemma augMidx_apply_self {n : ℕ} (k : Fin n) (j : ℕ) (γ : Fin (tailDim k) → ℕ) :
    augMidx k j γ k = j := by
  simp [augMidx, liftMidx_apply_le k γ le_rfl]

private lemma augMidx_apply_tailEmb {n : ℕ} (k : Fin n) (j : ℕ) (γ : Fin (tailDim k) → ℕ)
    (r : Fin (tailDim k)) : augMidx k j γ (tailEmb k r) = γ r := by
  have hne : tailEmb k r ≠ k := (k_lt_tailEmb k r).ne'
  simp [augMidx, Pi.single_eq_of_ne hne, liftMidx_apply_tailEmb]

private lemma augMidx_zero_left {n : ℕ} (k : Fin n) (γ : Fin (tailDim k) → ℕ) :
    augMidx k 0 γ = liftMidx k γ := by
  funext i
  simp [augMidx]

private lemma augMidx_one_zero {n : ℕ} (k : Fin n) :
    augMidx k 1 (0 : Fin (tailDim k) → ℕ) = unitMidx k := by
  funext i
  simp only [augMidx, unitMidx, Pi.add_apply]
  have hl0 : liftMidx k (0 : Fin (tailDim k) → ℕ) = 0 := by
    funext j; simp [liftMidx]
  rw [hl0, Pi.zero_apply, add_zero]

private lemma augMidx_zero_zero {n : ℕ} (k : Fin n) :
    augMidx k 0 (0 : Fin (tailDim k) → ℕ) = 0 := by
  funext i
  simp [augMidx, liftMidx]

private lemma augMidx_injective {n : ℕ} (k : Fin n) :
    Function.Injective (fun p : ℕ × (Fin (tailDim k) → ℕ) => augMidx k p.1 p.2) := by
  rintro ⟨j₁, γ₁⟩ ⟨j₂, γ₂⟩ h
  have hj : j₁ = j₂ := by
    have := congrFun h k
    simpa [augMidx_apply_self] using this
  have hγ : γ₁ = γ₂ := by
    funext r
    have := congrFun h (tailEmb k r)
    simpa [augMidx_apply_tailEmb] using this
  simp [hj, hγ]

private lemma midxAbs_augMidx {n : ℕ} (k : Fin n) (j : ℕ) (γ : Fin (tailDim k) → ℕ) :
    midxAbs (augMidx k j γ) = j + midxAbs γ := by
  rw [augMidx, midxAbs_add_eq, midxAbs_liftMidx]
  simp [midxAbs]

private noncomputable def liftMvPoly {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) : Poly (Fin n) :=
  MvPolynomial.rename (fun r => Sum.inl (tailEmb k r)) q

private lemma liftMvPoly_inj_map {n : ℕ} (k : Fin n) :
    Function.Injective (fun r : Fin (tailDim k) => (Sum.inl (tailEmb k r) : Fin n ⊕ Fin n)) :=
  fun _ _ h => tailEmb_injective k (Sum.inl.inj h)

private lemma liftMvPoly_isHolomorphic {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) : (liftMvPoly k q).IsHolomorphic := by
  intro α β hc
  rw [Poly.zcoeff, liftMvPoly] at hc
  obtain ⟨d, hd, _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hc
  funext i
  have hnot : (Sum.inr i : Fin n ⊕ Fin n) ∉
      Set.range (fun r : Fin (tailDim k) => (Sum.inl (tailEmb k r) : Fin n ⊕ Fin n)) := by
    rintro ⟨r, hr⟩
    exact Sum.inl_ne_inr hr
  have hz := Finsupp.mapDomain_of_notMem_range d _ hnot
  rw [hd, Poly.biIdx_inr] at hz
  exact hz

private lemma liftMvPoly_totalDegree_le {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) :
    (liftMvPoly k q).totalDegree ≤ q.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ q

private lemma toFn_liftMvPoly {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) (z : Cn n) :
    Poly.toFn (liftMvPoly k q) z = MvPolynomial.eval (fun r => z (tailEmb k r)) q := by
  rw [Poly.toFn, Poly.zeval, liftMvPoly, MvPolynomial.eval_rename]
  rfl

private lemma toFn_C_mul_z_add_C_mul_lift {n : ℕ} (k : Fin n) (c₁ c₂ : ℂ)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) (w : Cn n) :
    Poly.toFn (MvPolynomial.C c₁ * Poly.z k + MvPolynomial.C c₂ * liftMvPoly k q) w =
      c₁ * w k + c₂ * Poly.toFn (liftMvPoly k q) w := by
  rw [Poly.toFn, Poly.zeval, map_add, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    Poly.z, MvPolynomial.eval_X, Sum.elim_inl]
  rfl

private lemma zcoeff_liftMvPoly_liftMidx {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) (β : Fin (tailDim k) → ℕ) :
    Poly.zcoeff (liftMvPoly k q) (liftMidx k β) 0 =
      q.coeff (Finsupp.equivFunOnFinite.symm β) := by
  rw [Poly.zcoeff, liftMvPoly]
  have hmap : Finsupp.mapDomain (fun r : Fin (tailDim k) => (Sum.inl (tailEmb k r) : Fin n ⊕ Fin n))
      (Finsupp.equivFunOnFinite.symm β) = Poly.biIdx (liftMidx k β) 0 := by
    ext s
    cases s with
    | inl i =>
      rw [Poly.biIdx_inl]
      by_cases hi : k < i
      · have hi_lt := i.isLt
        have hlt := Fin.lt_def.mp hi
        let r : Fin (tailDim k) := ⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩
        have hr : tailEmb k r = i := by
          apply Fin.ext; simp [tailEmb, r]; omega
        rw [← hr]
        rw [Finsupp.mapDomain_apply_of_injective (liftMvPoly_inj_map k)]
        rw [liftMidx_apply_tailEmb]
        rfl
      · rw [liftMidx_apply_le k β (not_lt.mp hi)]
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨r, hr⟩
        exact hi (Sum.inl.inj hr ▸ k_lt_tailEmb k r)
    | inr i =>
      rw [Poly.biIdx_inr]
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨r, hr⟩
      exact Sum.inl_ne_inr hr
  rw [← hmap]
  exact MvPolynomial.coeff_rename_mapDomain _ (liftMvPoly_inj_map k) q _

private lemma zcoeff_liftMvPoly_of_not_tail {n : ℕ} (k : Fin n)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) {α : Fin n → ℕ}
    (hα : ¬ ∀ i : Fin n, i ≤ k → α i = 0) :
    Poly.zcoeff (liftMvPoly k q) α 0 = 0 := by
  rw [Poly.zcoeff, liftMvPoly]
  refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun d hd => ?_
  exfalso
  apply hα
  intro i hik
  have hnot : (Sum.inl i : Fin n ⊕ Fin n) ∉
      Set.range (fun r : Fin (tailDim k) => (Sum.inl (tailEmb k r) : Fin n ⊕ Fin n)) := by
    rintro ⟨r, hr⟩
    exact (not_lt.mpr hik) (Sum.inl.inj hr ▸ k_lt_tailEmb k r)
  have hz := Finsupp.mapDomain_of_notMem_range d _ hnot
  rw [hd, Poly.biIdx_inl] at hz
  exact hz

private def tailSlice {n : ℕ} (k : Fin n) (z'' : Cn (tailDim k)) : Cn n :=
  Cn.mk fun i => if h : k < i then
    z'' ⟨i.val - (k.val + 1), by
      have hi := i.isLt
      have hk := Fin.lt_def.mp h
      simp [tailDim]
      omega⟩
  else 0

private lemma tailSlice_apply_le {n : ℕ} (k : Fin n) (z'' : Cn (tailDim k))
    {i : Fin n} (hi : i ≤ k) : tailSlice k z'' i = 0 := by
  simp [tailSlice, not_lt.mpr hi]

private lemma tailSlice_apply_tailEmb {n : ℕ} (k : Fin n) (z'' : Cn (tailDim k))
    (r : Fin (tailDim k)) : tailSlice k z'' (tailEmb k r) = z'' r := by
  have hlt : k < tailEmb k r := k_lt_tailEmb k r
  simp only [tailSlice, Cn.mk_apply, hlt, ↓reduceDIte]
  exact congrArg (WithLp.ofLp z'') (Fin.ext (by simp [tailEmb]))

private lemma exists_liftMvPoly_of_hol_tail {n T : ℕ} {k : Fin n} {h : Cn n → ℂ}
    (hh_poly : IsHolPolyFn h) (hh_zero : h 0 = 0)
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w)
    (hh_deg : ∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) :
    ∃ q : MvPolynomial (Fin (tailDim k)) ℂ,
      q.totalDegree ≤ T ∧
      MvPolynomial.constantCoeff q = 0 ∧
      h = Poly.toFn (liftMvPoly k q) := by
  obtain ⟨P, hP_hol, rfl⟩ := hh_poly
  let q : MvPolynomial (Fin (tailDim k)) ℂ :=
    ∑ β ∈ midxLe (Fin (tailDim k)) T,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (Poly.zcoeff P (liftMidx k β) 0)
  have hq_deg : q.totalDegree ≤ T := by
    rw [totalDegree_le_iff_deg]
    intro d hd
    obtain ⟨β, hβ, hd_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    rw [MvPolynomial.support_monomial] at hd_supp
    split_ifs at hd_supp
    · simp at hd_supp
    · rw [Finset.mem_singleton] at hd_supp
      subst hd_supp
      rw [mem_midxLe] at hβ
      have hsum : ((Finsupp.equivFunOnFinite.symm β : Fin (tailDim k) →₀ ℕ).sum fun _ e => e) =
          midxAbs β := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rfl
      rwa [hsum]
  have hq_const : MvPolynomial.constantCoeff q = 0 := by
    rw [MvPolynomial.constantCoeff_eq]
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have h0_mem : (0 : Fin (tailDim k) → ℕ) ∈ midxLe (Fin (tailDim k)) T :=
      mem_midxLe.mpr (by simp [midxAbs])
    rw [Finset.sum_eq_single (0 : Fin (tailDim k) → ℕ)]
    · have hsymm0 : (Finsupp.equivFunOnFinite.symm (0 : Fin (tailDim k) → ℕ) :
          Fin (tailDim k) →₀ ℕ) = 0 := by
        ext r; rfl
      have hl0 : liftMidx k (0 : Fin (tailDim k) → ℕ) = 0 := by
        funext i; simp [liftMidx]
      simp only [hsymm0, ↓reduceIte, hl0]
      have hz0 : Poly.zcoeff P 0 0 = Poly.toFn P 0 := by
        rw [Poly.toFn]
        change Poly.zcoeff P 0 0 = Poly.zeval P 0
        exact (Poly.zeval_zero_eq_zcoeff P).symm
      rw [hz0, hh_zero]
    · intro β _ hβ0
      have hne : Finsupp.equivFunOnFinite.symm β ≠ (0 : Fin (tailDim k) →₀ ℕ) := by
        intro h
        apply hβ0
        funext r
        exact congrArg (fun d : Fin (tailDim k) →₀ ℕ => d r) h
      simp [hne]
    · intro h; exact absurd h0_mem h
  have hP_eq : P = liftMvPoly k q := by
    apply Poly.ext_coeff
    intro α β
    by_cases hβ : β = 0
    · subst hβ
      by_cases hT_lt : T < midxAbs α
      · have hw : wirt α 0 (Poly.toFn P) 0 = 0 := congrFun (hh_deg α hT_lt) 0
        rw [Poly.wirt_toFn_zero] at hw
        have hfact : ((midxFact α : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (midxFact_pos α).ne')
            (Nat.cast_ne_zero.mpr (midxFact_pos 0).ne')
        have hP0 : Poly.zcoeff P α 0 = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero hfact hw
        have hq0 : Poly.zcoeff (liftMvPoly k q) α 0 = 0 := by
          apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          refine lt_of_le_of_lt ((liftMvPoly_totalDegree_le k q).trans hq_deg) ?_
          change T < (Poly.biIdx α (0 : Fin n → ℕ)).sum (fun _ e => e)
          rw [biIdx_zero_sum]
          exact hT_lt
        rw [hP0, hq0]
      · by_cases htail : ∀ i : Fin n, i ≤ k → α i = 0
        · let β' : Fin (tailDim k) → ℕ := restrMidx k α
          have hα_eq : α = liftMidx k β' := (liftMidx_restrMidx k htail).symm
          have hβ'_le : midxAbs β' ≤ T := by
            have := midxAbs_liftMidx k β'
            rw [← hα_eq] at this
            omega
          rw [hα_eq, zcoeff_liftMvPoly_liftMidx]
          simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single β']
          · simp
          · intro b _ hb
            have hne : Finsupp.equivFunOnFinite.symm b ≠ Finsupp.equivFunOnFinite.symm β' := by
              intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
            simp [hne]
          · intro h; exact absurd (mem_midxLe.mpr hβ'_le) h
        · have hnot_tail : ∃ i : Fin n, i ≤ k ∧ α i ≠ 0 := by
            push Not at htail
            exact htail
          obtain ⟨i, hik, hi_ne⟩ := hnot_tail
          have hind : ∀ (z : Cn n) (c : ℂ), Poly.toFn P (z + c • Cn.e i) = Poly.toFn P z := by
            intro z c
            apply hh_strict
            intro j hkj
            have hji : j ≠ i := (lt_of_le_of_lt hik hkj).ne'
            simp [hji]
          have hP0 : Poly.zcoeff P α 0 = 0 := by
            by_contra hc
            exact hi_ne (Poly.zcoeff_eq_zero_of_toFn_indep hind hc).1
          rw [hP0, zcoeff_liftMvPoly_of_not_tail k q htail]
    · have hP0 : Poly.zcoeff P α β = 0 := by
        by_contra hc; exact hβ (hP_hol α β hc)
      have hq0 : Poly.zcoeff (liftMvPoly k q) α β = 0 := by
        by_contra hc; exact hβ (liftMvPoly_isHolomorphic k q α β hc)
      rw [hP0, hq0]
  exact ⟨q, hq_deg, hq_const, congrArg Poly.toFn hP_eq⟩

private lemma of_liftMvPoly {n T : ℕ} {k : Fin n}
    {q : MvPolynomial (Fin (tailDim k)) ℂ} (hq_deg : q.totalDegree ≤ T)
    (hq_const : MvPolynomial.constantCoeff q = 0) :
    let h := Poly.toFn (liftMvPoly k q)
    IsHolPolyFn h ∧
    h 0 = 0 ∧
    (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) ∧
    (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) := by
  refine ⟨⟨liftMvPoly k q, liftMvPoly_isHolomorphic k q, rfl⟩, ?_, ?_, ?_⟩
  · rw [toFn_liftMvPoly]
    simpa [MvPolynomial.constantCoeff_eq, MvPolynomial.eval_zero] using hq_const
  · intro z w hzw
    rw [toFn_liftMvPoly, toFn_liftMvPoly]
    exact congrArg (fun f : Fin (tailDim k) → ℂ => MvPolynomial.eval f q)
      (funext fun r => hzw (tailEmb k r) (k_lt_tailEmb k r))
  · intro ν hν
    exact wirtPoly_zero_right_eq_zero_of_hol (liftMvPoly_isHolomorphic k q)
      ((liftMvPoly_totalDegree_le k q).trans hq_deg) hν

private lemma isBigO_mvPoly_high {m T : ℕ} (q : MvPolynomial (Fin m) ℂ)
    (hq : ∀ d ∈ q.support, T < d.sum (fun _ e => e)) :
    (fun z'' : Cn m => MvPolynomial.eval (fun r => z'' r) q) =O[nhds 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
  have hev : (fun z'' : Cn m => MvPolynomial.eval (fun r => z'' r) q) =
      ∑ d ∈ q.support, fun z'' : Cn m =>
        MvPolynomial.eval (fun r => z'' r) (MvPolynomial.monomial d (q.coeff d)) := by
    funext z''
    rw [Finset.sum_apply]
    conv_lhs => rw [MvPolynomial.as_sum q]
    exact map_sum _ _ _
  rw [hev]
  refine Asymptotics.IsBigO.sum fun d hd => ?_
  have hd_gt : T + 1 ≤ d.sum (fun _ e => e) := hq d hd
  refine Asymptotics.IsBigO.of_bound ‖q.coeff d‖ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Cn m) one_pos] with z'' hz''
  rw [Metric.mem_ball, dist_zero_right] at hz''
  have hz_le1 : ‖z''‖ ≤ 1 := hz''.le
  rw [MvPolynomial.eval_monomial, norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  calc ‖q.coeff d‖ * ‖d.prod fun r e => z'' r ^ e‖
      = ‖q.coeff d‖ * ∏ r : Fin m, ‖z'' r‖ ^ (d r) := by
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_prod]
        refine Finset.prod_congr rfl fun r _ => norm_pow _ _
    _ ≤ ‖q.coeff d‖ * ∏ r : Fin m, ‖z''‖ ^ (d r) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z'' r) (d r)
    _ = ‖q.coeff d‖ * ‖z''‖ ^ (d.sum fun _ e => e) := by
        congr 1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.prod_pow_eq_pow_sum]
    _ ≤ ‖q.coeff d‖ * ‖z''‖ ^ (T + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact pow_le_pow_of_le_one (norm_nonneg _) hz_le1 hd_gt

private lemma satisfiesPJ_comp_coordShear_iff {n T : ℕ} (hT : 1 ≤ T) {k : Fin n}
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    {a : ℂ} (ha_eq : a = dz k (cplx f) 0) (ha : a ≠ 0)
    (q : MvPolynomial (Fin (tailDim k)) ℂ) (hq_deg : q.totalDegree ≤ T)
    (hq_const : MvPolynomial.constantCoeff q = 0) :
    let h := Poly.toFn (liftMvPoly k q)
    let χ := coordShear k a⁻¹ h
    let F : ℕ → (Fin (tailDim k) → ℕ) → ℂ := fun j γ =>
      if j + midxAbs γ ≤ T then
        wirt (augMidx k j γ) 0 (cplx f) 0 / ((midxFact (augMidx k j γ) : ℂ))
      else 0
    SatisfiesPJ T k (f ∘ χ) ↔
      (fun z'' : Cn (tailDim k) =>
        a * MvPolynomial.eval (fun r => z'' r) q +
          ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)) =O[nhds 0]
        (fun z'' : Cn (tailDim k) => ‖z''‖ ^ (T + 1)) := by
  intro h χ F
  obtain ⟨hh_poly, hh_zero, hh_strict, _hh_deg⟩ := of_liftMvPoly hq_deg hq_const
  have hχ_adm : AdmissibleMap k χ :=
    (AdmissibleMap.coordShear k (inv_ne_zero ha) hh_poly hh_zero hh_strict).1
  let P_f : Poly (Fin n) := wirtTaylorPoly T (cplx f) 0
  let P_hol : Poly (Fin n) :=
    ∑ α ∈ midxLe (Fin n) T, MvPolynomial.monomial (Poly.biIdx α 0) (Poly.zcoeff P_f α 0)
  have hP_hol_hol : P_hol.IsHolomorphic := by
    intro α β hc
    rw [Poly.zcoeff] at hc
    simp only [P_hol, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
    obtain ⟨α', _, hα'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hbi : Poly.biIdx α' 0 = Poly.biIdx α β := by
      by_contra hne
      simp [hne] at hα'
    funext i
    have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hbi
    simpa [Poly.biIdx_inr] using hi.symm
  have hP_hol_zcoeff : ∀ α : Fin n → ℕ,
      Poly.zcoeff P_hol α 0 = if midxAbs α ≤ T then Poly.zcoeff P_f α 0 else 0 := by
    intro α
    rw [Poly.zcoeff]
    simp only [P_hol, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : midxAbs α ≤ T
    · simp only [hα, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · simp
      · intro α' _ hne
        have hbi : Poly.biIdx α' (0 : Fin n → ℕ) ≠ Poly.biIdx α 0 := by
          intro heq
          apply hne
          funext i
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) heq
          simpa [Poly.biIdx_inl] using hi
        simp [hbi]
      · intro h; exact absurd (mem_midxLe.mpr hα) h
    · simp only [hα, ↓reduceIte]
      refine Finset.sum_eq_zero fun α' hα' => ?_
      have hne : Poly.biIdx α' (0 : Fin n → ℕ) ≠ Poly.biIdx α 0 := by
        intro heq
        apply hα
        have hα_eq : α' = α := funext fun i => by
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) heq
          simpa [Poly.biIdx_inl] using hi
        rw [← hα_eq]
        exact mem_midxLe.mp hα'
      simp [hne]
  have hwirt_eq : ∀ α₀ : Fin n → ℕ, midxAbs α₀ ≤ T →
      wirt α₀ 0 (cplx (f ∘ χ)) 0 = wirt α₀ 0 (Poly.toFn P_hol ∘ χ) 0 := by
    intro α₀ hα₀
    have hshear := (shear T hχ_adm).2 T
    have htay : wirtTaylorPoly T (cplx (f ∘ χ)) 0 = wirtTaylorPoly T (Poly.toFn P_f ∘ χ) 0 :=
      hshear.1 hf
    have hc_eq := congrArg (fun p : Poly (Fin n) => Poly.zcoeff p α₀ 0) htay
    rw [zcoeff_wirtTaylorPoly, zcoeff_wirtTaylorPoly] at hc_eq
    have hord : midxAbs α₀ + midxAbs (0 : Fin n → ℕ) ≤ T := by simpa using hα₀
    simp only [hord, ↓reduceIte] at hc_eq
    have hfact_ne : ((midxFact α₀ : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) ≠ 0 := by
      simp [(midxFact_pos α₀).ne']
    have hw_Pf : wirt α₀ 0 (cplx (f ∘ χ)) 0 = wirt α₀ 0 (Poly.toFn P_f ∘ χ) 0 := by
      have hmul := congrArg (· * ((midxFact α₀ : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ))) hc_eq
      rwa [div_mul_cancel₀ _ hfact_ne, div_mul_cancel₀ _ hfact_ne] at hmul
    rw [hw_Pf]
    let P_rem : Poly (Fin n) := P_f - P_hol
    have hsplit : (Poly.toFn P_f ∘ χ) = (Poly.toFn P_hol ∘ χ) + (Poly.toFn P_rem ∘ χ) := by
      funext z
      simp [P_rem, Function.comp_apply, Poly.toFn, Poly.zeval]
    have hsm_hol : SmoothNear (Poly.toFn P_hol ∘ χ) 0 :=
      SmoothNear.of_contDiff ((Poly.contDiff_toFn_real P_hol).comp hχ_adm.contDiff) 0
    have hsm_rem : SmoothNear (Poly.toFn P_rem ∘ χ) 0 :=
      SmoothNear.of_contDiff ((Poly.contDiff_toFn_real P_rem).comp hχ_adm.contDiff) 0
    rw [hsplit, Catlin.wirt_add α₀ 0 hsm_hol hsm_rem]
    have hrem_zero : wirt α₀ 0 (Poly.toFn P_rem ∘ χ) 0 = 0 := by
      have hrem_sum : (Poly.toFn P_rem ∘ χ) = fun z =>
          ∑ d ∈ P_rem.support,
            P_rem.coeff d * (Poly.toFn (Poly.zmono (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))) ∘ χ) z := by
        funext z
        conv_lhs => rw [Function.comp_apply, MvPolynomial.as_sum P_rem, Poly.toFn, Poly.zeval, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hbi : Poly.biIdx (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) = d :=
          Poly.biIdx_surj d
        change MvPolynomial.eval _ (MvPolynomial.monomial d (P_rem.coeff d)) =
          P_rem.coeff d * MvPolynomial.eval _ (Poly.zmono _ _)
        rw [Poly.zmono, hbi, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
      rw [hrem_sum]
      rw [Catlin.wirt_sum_on α₀ 0 P_rem.support
        (F := fun d z => P_rem.coeff d *
          (Poly.toFn (Poly.zmono (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))) ∘ χ) z)
        (U := Set.univ) (k := ∞)
        (fun d _ => (contDiff_const.mul ((Poly.contDiff_toFn_real _).comp hχ_adm.contDiff)).contDiffOn)
        isOpen_univ (by simp) (Set.mem_univ 0)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Catlin.wirt_const_mul]
      dsimp only
      let αd : Fin n → ℕ := fun i => d (Sum.inl i)
      let βd : Fin n → ℕ := fun i => d (Sum.inr i)
      have hβd_ne : βd ≠ 0 := by
        intro hβ0
        have hd_eq : d = Poly.biIdx αd 0 := by
          have := (Poly.biIdx_surj d).symm
          simpa [αd, βd, hβ0] using this
        have hc0 : P_rem.coeff d = 0 := by
          rw [hd_eq]
          change Poly.zcoeff P_f αd 0 - Poly.zcoeff P_hol αd 0 = 0
          rw [hP_hol_zcoeff]
          by_cases hαd : midxAbs αd ≤ T
          · simp [hαd]
          · simp only [hαd, ↓reduceIte, sub_zero]
            apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
            refine lt_of_le_of_lt (totalDegree_wirtTaylorPoly_le T (cplx f) 0) ?_
            change T < (Poly.biIdx αd (0 : Fin n → ℕ)).sum (fun _ e => e)
            rw [biIdx_zero_sum]
            omega
        exact (MvPolynomial.mem_support_iff.mp hd) hc0
      have hβd_pos : 1 ≤ midxAbs βd := midxAbs_ne_zero_pos hβd_ne
      obtain ⟨Q, hQ_fn, hQ_deg⟩ := hshear.2 αd βd
      rw [← hQ_fn, Poly.wirt_toFn_zero]
      have hQ0 : Poly.zcoeff Q α₀ 0 = 0 := by
        by_contra hc
        have hle := (hQ_deg α₀ 0 hc).2.1
        have hzero : midxAbs (0 : Fin n → ℕ) = 0 := by unfold midxAbs; simp
        rw [hzero] at hle
        omega
      simp [hQ0]
    rw [hrem_zero, add_zero]
  have hP_hol_fn : IsHolPolyFn (Poly.toFn P_hol) := ⟨P_hol, hP_hol_hol, rfl⟩
  obtain ⟨Q_χ, hQ_χ_hol, hQ_χ_eq⟩ := hP_hol_fn.comp_holPolyMap hχ_adm.isHolPolyMap
  let G_poly : MvPolynomial (Fin (tailDim k)) ℂ :=
    (∑ d ∈ Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl (tailEmb k r))))
        (Q_χ.coeff d)) -
    MvPolynomial.C (cplx f 0)
  have hG_eval_Q : ∀ z'' : Cn (tailDim k),
      MvPolynomial.eval (fun r => z'' r) G_poly = Poly.toFn Q_χ (tailSlice k z'') - cplx f 0 := by
    intro z''
    simp only [G_poly, map_sub, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_monomial]
    congr 1
    rw [hQ_χ_hol.toFn_eq_sum_support, ← Finset.sum_filter_add_sum_filter_not Q_χ.support
      (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0)]
    have hdrop : ∑ d ∈ Q_χ.support.filter (fun d => ¬ ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
        Q_χ.coeff d * ∏ i : Fin n, (tailSlice k z'' i) ^ (d (Sum.inl i)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnot := (Finset.mem_filter.mp hd).2
      push Not at hnot
      obtain ⟨i, hik, hi_ne⟩ := hnot
      have hprod0 : (∏ j : Fin n, (tailSlice k z'' j) ^ (d (Sum.inl j))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [tailSlice_apply_le k z'' hik, zero_pow hi_ne]
      rw [hprod0, mul_zero]
    rw [hdrop, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have htail := (Finset.mem_filter.mp hd).2
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => k < i)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ k < i),
        (tailSlice k z'' i) ^ (d (Sum.inl i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [htail i (not_lt.mp (Finset.mem_filter.mp hi).2), pow_zero]
    rw [h1, mul_one]
    refine Finset.prod_bij (fun r _ => tailEmb k r) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_lt_tailEmb k r⟩
    · intro r₁ _ r₂ _ h; exact tailEmb_injective k h
    · intro i hi
      have hki := (Finset.mem_filter.mp hi).2
      have hlt := Fin.lt_def.mp hki
      have hi_lt := i.isLt
      refine ⟨⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; simp [tailEmb]; omega
    · intro r _
      rw [tailSlice_apply_tailEmb]
      rfl
  have hG_eval_RHS : ∀ z'' : Cn (tailDim k),
      MvPolynomial.eval (fun r => z'' r) G_poly =
        a * MvPolynomial.eval (fun r => z'' r) q +
          ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r) := by
    intro z''
    rw [hG_eval_Q, ← congrFun hQ_χ_eq (tailSlice k z''), Function.comp_apply]
    have hP_eval : Poly.toFn P_hol (χ (tailSlice k z'')) =
        ∑ α ∈ midxLe (Fin n) T,
          Poly.zcoeff P_f α 0 * ∏ i : Fin n, (χ (tailSlice k z'') i) ^ (α i) := by
      simp only [P_hol, Poly.toFn, Poly.zeval, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Poly.biIdx_inl, Poly.biIdx_inr, Pi.zero_apply,
        pow_zero, Finset.prod_const_one, mul_one]
    have hχ_slice_lt : ∀ i : Fin n, i < k → χ (tailSlice k z'') i = 0 := fun i hi => by
      rw [coordShear_apply_ne hi.ne, tailSlice_apply_le k z'' hi.le]
    have hχ_slice_k : χ (tailSlice k z'') k = MvPolynomial.eval (fun r => z'' r) q := by
      rw [coordShear_apply_self, tailSlice_apply_le k z'' le_rfl, mul_zero, zero_add]
      change h (tailSlice k z'') = _
      rw [show h = Poly.toFn (liftMvPoly k q) from rfl, toFn_liftMvPoly]
      exact congrArg (fun f : Fin (tailDim k) → ℂ => MvPolynomial.eval f q)
        (funext fun r => tailSlice_apply_tailEmb k z'' r)
    have hχ_slice_gt : ∀ r : Fin (tailDim k), χ (tailSlice k z'') (tailEmb k r) = z'' r :=
      fun r => by rw [coordShear_apply_ne (k_lt_tailEmb k r).ne', tailSlice_apply_tailEmb]
    rw [hP_eval, ← Finset.sum_filter_add_sum_filter_not (midxLe (Fin n) T) (fun α => ∀ i : Fin n, i < k → α i = 0)]
    have hdrop : ∑ α ∈ (midxLe (Fin n) T).filter (fun α => ¬ ∀ i : Fin n, i < k → α i = 0),
        Poly.zcoeff P_f α 0 * ∏ i : Fin n, (χ (tailSlice k z'') i) ^ (α i) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hnot := (Finset.mem_filter.mp hα).2
      push Not at hnot
      obtain ⟨i, hik, hi_ne⟩ := hnot
      have hprod0 : (∏ j : Fin n, (χ (tailSlice k z'') j) ^ (α j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hχ_slice_lt i hik, zero_pow hi_ne]
      rw [hprod0, mul_zero]
    rw [hdrop, add_zero]
    let S_pair := (Finset.Iic T ×ˢ midxLe (Fin (tailDim k)) T).filter (fun p => p.1 + midxAbs p.2 ≤ T)
    have hbij : ∑ α ∈ (midxLe (Fin n) T).filter (fun α => ∀ i : Fin n, i < k → α i = 0),
          Poly.zcoeff P_f α 0 * ∏ i : Fin n, (χ (tailSlice k z'') i) ^ (α i) =
        ∑ p ∈ S_pair, F p.1 p.2 * (MvPolynomial.eval (fun r => z'' r) q) ^ p.1 *
          ∏ r : Fin (tailDim k), (z'' r) ^ (p.2 r) := by
      refine (Finset.sum_bij (fun p _ => augMidx k p.1 p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        obtain ⟨_, hp_le⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨mem_midxLe.mpr ?_, fun i hi => augMidx_apply_lt k p.1 p.2 hi⟩
        rw [midxAbs_augMidx]
        exact hp_le
      · intro p₁ _ p₂ _ heq
        exact augMidx_injective k heq
      · intro α hα
        obtain ⟨hα_le, hα_lt⟩ := Finset.mem_filter.mp hα
        rw [mem_midxLe] at hα_le
        let p : ℕ × (Fin (tailDim k) → ℕ) := (α k, restrMidx k α)
        have hα_eq : augMidx k p.1 p.2 = α := by
          funext i
          rcases lt_trichotomy i k with hik | rfl | hki
          · rw [augMidx_apply_lt k _ _ hik, hα_lt i hik]
          · rw [augMidx_apply_self]
          · have hi_lt := i.isLt
            have hlt := Fin.lt_def.mp hki
            let r : Fin (tailDim k) := ⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩
            have hr : tailEmb k r = i := by apply Fin.ext; simp [tailEmb, r]; omega
            rw [← hr, augMidx_apply_tailEmb]
            rfl
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ?_, mem_midxLe.mpr ?_⟩, ?_⟩, hα_eq⟩
        · have h1 : α k ≤ midxAbs α :=
            Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          exact le_trans h1 hα_le
        · have := midxAbs_augMidx k p.1 p.2
          rw [hα_eq] at this
          omega
        · rw [← midxAbs_augMidx k p.1 p.2, hα_eq]
          exact hα_le
      · intro p hp
        have hp_le := (Finset.mem_filter.mp hp).2
        have hord : midxAbs (augMidx k p.1 p.2) + midxAbs (0 : Fin n → ℕ) ≤ T := by
          rw [midxAbs_augMidx]; simpa using hp_le
        have hPF : Poly.zcoeff P_f (augMidx k p.1 p.2) 0 = F p.1 p.2 := by
          simp only [P_f, F, zcoeff_wirtTaylorPoly, hord, hp_le, ↓reduceIte, midxFact_zero,
            Nat.cast_one, mul_one]
        rw [hPF, mul_assoc]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => i < k)]
        have hlt1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i < k),
            (χ (tailSlice k z'') i) ^ (augMidx k p.1 p.2 i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            rw [augMidx_apply_lt k p.1 p.2 (Finset.mem_filter.mp hi).2, pow_zero]
        rw [hlt1, one_mul]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_lt.mpr le_rfl⟩)]
        rw [augMidx_apply_self, hχ_slice_k, mul_comm]
        congr 1
        refine Finset.prod_bij (fun r _ => tailEmb k r) ?_ ?_ ?_ ?_
        · intro r _
          refine Finset.mem_erase.mpr ⟨(k_lt_tailEmb k r).ne',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (k_lt_tailEmb k r).le⟩⟩
        · intro r₁ _ r₂ _ h; exact tailEmb_injective k h
        · intro i hi
          obtain ⟨hine, hge⟩ := Finset.mem_erase.mp hi
          have hki : k < i := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hge).2) (Ne.symm hine)
          have hlt := Fin.lt_def.mp hki
          have hi_lt := i.isLt
          refine ⟨⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; simp [tailEmb]; omega
        · intro r _
          rw [augMidx_apply_tailEmb, hχ_slice_gt]
    rw [hbij]
    have hsum_pair : ∑ p ∈ S_pair, F p.1 p.2 * (MvPolynomial.eval (fun r => z'' r) q) ^ p.1 *
          ∏ r : Fin (tailDim k), (z'' r) ^ (p.2 r) =
        ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
          if j + midxAbs γ ≤ T then
            F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)
          else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter (p := fun p : ℕ × (Fin (tailDim k) → ℕ) => p.1 + midxAbs p.2 ≤ T)]
    rw [hsum_pair]
    have hF00 : F 0 0 = cplx f 0 := by
      simp [F, augMidx_zero_zero]
    have hF10 : F 1 0 = a := by
      simp [F, hT, augMidx_one_zero, ha_eq]
    have hsplit_00_10 :
        (∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
          if j + midxAbs γ ≤ T then
            F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)
          else 0) =
        F 0 0 + F 1 0 * MvPolynomial.eval (fun r => z'' r) q +
          ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r) := by
      let term : ℕ → (Fin (tailDim k) → ℕ) → ℂ := fun j γ =>
        if j + midxAbs γ ≤ T then
          F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
            ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)
        else 0
      have hγ0 : ∀ γ : Fin (tailDim k) → ℕ, midxAbs γ = 0 ↔ γ = 0 := fun γ => by
        constructor
        · intro h0; funext r
          have : γ r ≤ midxAbs γ :=
            Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          change γ r = 0; omega
        · rintro rfl; simp [midxAbs]
      have h0_mem_Iic : (0 : ℕ) ∈ Finset.Iic T := Finset.mem_Iic.mpr (Nat.zero_le T)
      have h1_mem_Iic : (1 : ℕ) ∈ Finset.Iic T := Finset.mem_Iic.mpr hT
      have h1_erase : (1 : ℕ) ∈ (Finset.Iic T).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, h1_mem_Iic⟩
      have h0_mem_midx : (0 : Fin (tailDim k) → ℕ) ∈ midxLe (Fin (tailDim k)) T :=
        mem_midxLe.mpr (by simp [midxAbs])
      have hterm00 : term 0 0 = F 0 0 := by simp [term]
      have hterm10 : term 1 0 = F 1 0 * MvPolynomial.eval (fun r => z'' r) q := by
        simp [term, hT]
      have hLHS :
          (∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if j + midxAbs γ ≤ T then
              F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
                ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)
            else 0) =
          F 0 0 + F 1 0 * MvPolynomial.eval (fun r => z'' r) q +
            ((∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 0 γ) +
              (∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 1 γ) +
              ∑ j ∈ ((Finset.Iic T).erase 0).erase 1,
                ∑ γ ∈ midxLe (Fin (tailDim k)) T, term j γ) := by
        change (∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T, term j γ) = _
        rw [← Finset.add_sum_erase (Finset.Iic T) _ h0_mem_Iic]
        rw [← Finset.add_sum_erase ((Finset.Iic T).erase 0) _ h1_erase]
        rw [← Finset.add_sum_erase (midxLe (Fin (tailDim k)) T) (term 0) h0_mem_midx]
        rw [← Finset.add_sum_erase (midxLe (Fin (tailDim k)) T) (term 1) h0_mem_midx]
        rw [hterm00, hterm10]
        ring
      have hRHS :
          (∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)) =
          (∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 0 γ) +
            (∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 1 γ) +
            ∑ j ∈ ((Finset.Iic T).erase 0).erase 1,
              ∑ γ ∈ midxLe (Fin (tailDim k)) T, term j γ := by
        have hterm_eq : ∀ j γ,
            (if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)) =
            if (j = 1 ∧ γ = 0) ∨ (j = 0 ∧ γ = 0) then 0 else term j γ := by
          intro j γ
          simp only [hγ0, term]
          by_cases hcond : (j = 1 ∧ γ = 0) ∨ (j = 0 ∧ γ = 0)
          · simp [hcond]
          · simp only [hcond, ↓reduceIte]
            by_cases hle : j + midxAbs γ ≤ T
            · simp [hle]
            · simp [hle, F]
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => hterm_eq j γ]
        rw [← Finset.add_sum_erase (Finset.Iic T) _ h0_mem_Iic]
        rw [← Finset.add_sum_erase ((Finset.Iic T).erase 0) _ h1_erase]
        rw [← Finset.add_sum_erase (midxLe (Fin (tailDim k)) T) _ h0_mem_midx]
        rw [← Finset.add_sum_erase (midxLe (Fin (tailDim k)) T) _ h0_mem_midx]
        have h0_c : ∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0,
            (if (0 = 1 ∧ γ = 0) ∨ (0 = 0 ∧ γ = 0) then (0 : ℂ) else term 0 γ) =
            ∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 0 γ :=
          Finset.sum_congr rfl fun γ hγ => by simp [(Finset.mem_erase.mp hγ).1]
        have h1_c : ∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0,
            (if (1 = 1 ∧ γ = 0) ∨ (1 = 0 ∧ γ = 0) then (0 : ℂ) else term 1 γ) =
            ∑ γ ∈ (midxLe (Fin (tailDim k)) T).erase 0, term 1 γ :=
          Finset.sum_congr rfl fun γ hγ => by simp [(Finset.mem_erase.mp hγ).1]
        have hrest_c : ∑ j ∈ ((Finset.Iic T).erase 0).erase 1,
            ∑ γ ∈ midxLe (Fin (tailDim k)) T,
              (if (j = 1 ∧ γ = 0) ∨ (j = 0 ∧ γ = 0) then (0 : ℂ) else term j γ) =
            ∑ j ∈ ((Finset.Iic T).erase 0).erase 1,
              ∑ γ ∈ midxLe (Fin (tailDim k)) T, term j γ := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun γ _ => ?_
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj1, hj0]
        rw [h0_c, h1_c, hrest_c]
        simp
        ring
      rw [hLHS, hRHS]
    rw [hsplit_00_10, hF00, hF10]
    ring
  have hQ_coeff_match : ∀ β : Fin (tailDim k) → ℕ,
      (∑ x ∈ Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
        if Finsupp.equivFunOnFinite.symm (fun r => x (Sum.inl (tailEmb k r))) =
            Finsupp.equivFunOnFinite.symm β then Q_χ.coeff x else 0) =
        Poly.zcoeff Q_χ (liftMidx k β) 0 := by
    intro β
    have hd_iff : ∀ d ∈ Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
        Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl (tailEmb k r))) =
          Finsupp.equivFunOnFinite.symm β ↔ d = Poly.biIdx (liftMidx k β) 0 := by
      intro d hd
      constructor
      · intro heq
        have hfun := congrArg Finsupp.equivFunOnFinite heq
        ext s
        cases s with
        | inl i =>
          by_cases hik : i ≤ k
          · rw [Poly.biIdx_inl, liftMidx_apply_le k β hik]
            exact (Finset.mem_filter.mp hd).2 i hik
          · have hki : k < i := not_le.mp hik
            have hi_lt := i.isLt
            have hlt := Fin.lt_def.mp hki
            let r : Fin (tailDim k) := ⟨i.val - (k.val + 1), by simp [tailDim]; omega⟩
            have hr : tailEmb k r = i := by apply Fin.ext; simp [tailEmb, r]; omega
            rw [← hr, Poly.biIdx_inl, liftMidx_apply_tailEmb]
            exact congrFun hfun r
        | inr i =>
          rw [Poly.biIdx_inr]
          have hbi : d = Poly.biIdx (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) :=
            (Poly.biIdx_surj d).symm
          have hc : Poly.zcoeff Q_χ (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
            rw [Poly.zcoeff, ← hbi]
            exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1
          exact congrFun (hQ_χ_hol _ _ hc) i
      · rintro rfl
        have hfun : (fun r => (Poly.biIdx (liftMidx k β) 0) (Sum.inl (tailEmb k r))) = β :=
          funext fun r => by rw [Poly.biIdx_inl, liftMidx_apply_tailEmb]
        rw [hfun]
    by_cases hmem : Poly.biIdx (liftMidx k β) 0 ∈ Q_χ.support
    · have hfmem : Poly.biIdx (liftMidx k β) 0 ∈
          Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0) :=
        Finset.mem_filter.mpr ⟨hmem, fun i hik => by
          simp [Poly.biIdx_inl, liftMidx_apply_le k β hik]⟩
      rw [Finset.sum_eq_single (Poly.biIdx (liftMidx k β) 0)]
      · have hfun : (fun r => (Poly.biIdx (liftMidx k β) 0) (Sum.inl (tailEmb k r))) = β :=
          funext fun r => by rw [Poly.biIdx_inl, liftMidx_apply_tailEmb]
        rw [hfun, ite_eq_left_iff.mpr (fun h => absurd rfl h), Poly.zcoeff]
      · intro d hd hne
        exact ite_eq_right_iff.mpr fun heq => absurd ((hd_iff d hd).mp heq) hne
      · intro h; exact absurd hfmem h
    · have hc0 : Poly.zcoeff Q_χ (liftMidx k β) 0 = 0 := by
        rw [Poly.zcoeff]
        exact MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun d hd => ?_
      exact ite_eq_right_iff.mpr fun heq =>
        absurd ((hd_iff d hd).mp heq ▸ (Finset.mem_filter.mp hd).1) hmem
  have hG_coeff_zero : G_poly.coeff 0 = 0 := by
    have h0_eq : Q_χ.coeff 0 = cplx f 0 := by
      rw [← biIdx_zero_zero]
      change Poly.zcoeff Q_χ 0 0 = cplx f 0
      rw [← Poly.zeval_zero_eq_zcoeff Q_χ]
      change Poly.toFn Q_χ 0 = cplx f 0
      rw [← congrFun hQ_χ_eq 0, Function.comp_apply, hχ_adm.map_zero]
      change Poly.zeval P_hol 0 = cplx f 0
      rw [Poly.zeval_zero_eq_zcoeff P_hol, hP_hol_zcoeff, ite_eq_left_iff.mpr (fun h => absurd (by simp [midxAbs]) h)]
      simp [P_f, zcoeff_wirtTaylorPoly]
    have h0_symm : (Finsupp.equivFunOnFinite.symm (0 : Fin (tailDim k) → ℕ) :
        Fin (tailDim k) →₀ ℕ) = 0 := by ext r; rfl
    have hl0 : Poly.zcoeff Q_χ (liftMidx k 0) 0 = Q_χ.coeff 0 := by
      have hl : liftMidx k (0 : Fin (tailDim k) → ℕ) = 0 := by funext i; simp [liftMidx]
      rw [hl, Poly.zcoeff, biIdx_zero_zero]
    dsimp only [G_poly]
    change (∑ d ∈ Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl (tailEmb k r))))
          (Q_χ.coeff d)).coeff 0 - (MvPolynomial.C (cplx f 0)).coeff 0 = 0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp_rw [MvPolynomial.coeff_monomial, ← h0_symm]
    rw [hQ_coeff_match 0, hl0, h0_eq, sub_self]
  have hG_coeff_tail : ∀ β : Fin (tailDim k) → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
      G_poly.coeff (Finsupp.equivFunOnFinite.symm β) =
        wirt (liftMidx k β) 0 (cplx (f ∘ χ)) 0 / ((midxFact (liftMidx k β) : ℂ)) := by
    intro β hβ1 hβT
    have hβ_ne : Finsupp.equivFunOnFinite.symm β ≠ (0 : Fin (tailDim k) →₀ ℕ) := by
      intro h0
      have : midxAbs β = 0 := by
        have := congrArg (fun d : Fin (tailDim k) →₀ ℕ => d.sum fun _ e => e) h0
        simpa [Finsupp.sum_fintype, midxAbs] using this
      omega
    dsimp only [G_poly]
    change (∑ d ∈ Q_χ.support.filter (fun d => ∀ i : Fin n, i ≤ k → d (Sum.inl i) = 0),
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl (tailEmb k r))))
          (Q_χ.coeff d)).coeff (Finsupp.equivFunOnFinite.symm β) -
      (MvPolynomial.C (cplx f 0)).coeff (Finsupp.equivFunOnFinite.symm β) = _
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      ite_eq_right_iff.mpr (fun h => absurd h hβ_ne.symm), sub_zero]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [hQ_coeff_match β]
    have hα_le : midxAbs (liftMidx k β) ≤ T := by rw [midxAbs_liftMidx]; exact hβT
    rw [Poly.zcoeff_eq_wirt_div, ← hQ_χ_eq, ← hwirt_eq (liftMidx k β) hα_le]
    simp
  let G_low : MvPolynomial (Fin (tailDim k)) ℂ :=
    ∑ d ∈ G_poly.support.filter (fun d => (d.sum fun _ e => e) ≤ T),
      MvPolynomial.monomial d (G_poly.coeff d)
  let G_high : MvPolynomial (Fin (tailDim k)) ℂ :=
    ∑ d ∈ G_poly.support.filter (fun d => T < (d.sum fun _ e => e)),
      MvPolynomial.monomial d (G_poly.coeff d)
  have hG_decomp : G_poly = G_low + G_high := by
    have hsum := (Finset.sum_filter_add_sum_filter_not G_poly.support
      (fun d => (d.sum fun _ e => e) ≤ T)
      (f := fun d => MvPolynomial.monomial d (G_poly.coeff d))).symm
    conv_lhs => rw [MvPolynomial.as_sum G_poly]
    simpa [G_low, G_high, not_le] using hsum
  have hG_high_bigO : (fun z'' : Cn (tailDim k) => MvPolynomial.eval (fun r => z'' r) G_high) =O[nhds 0]
      (fun z'' : Cn (tailDim k) => ‖z''‖ ^ (T + 1)) := by
    apply isBigO_mvPoly_high
    intro d hd
    obtain ⟨d', hd', hd_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    rw [MvPolynomial.support_monomial] at hd_supp
    split_ifs at hd_supp
    · simp at hd_supp
    · rw [Finset.mem_singleton] at hd_supp
      subst hd_supp
      exact (Finset.mem_filter.mp hd').2
  have hG_low_deg : G_low.totalDegree ≤ T := by
    rw [totalDegree_le_iff_deg]
    intro d hd
    obtain ⟨d', hd', hd_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    rw [MvPolynomial.support_monomial] at hd_supp
    split_ifs at hd_supp
    · simp at hd_supp
    · rw [Finset.mem_singleton] at hd_supp
      subst hd_supp
      exact (Finset.mem_filter.mp hd').2
  have hG_low_coeff : ∀ d, G_low.coeff d =
      if (d.sum fun _ e => e) ≤ T then G_poly.coeff d else 0 := by
    intro d
    simp only [G_low, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hle : (d.sum fun _ e => e) ≤ T
    · simp only [hle, ↓reduceIte]
      by_cases hmem : d ∈ G_poly.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro d' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hle⟩) h
      · have hc0 : G_poly.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hc0]
        refine Finset.sum_eq_zero fun d' hd' => ?_
        split_ifs with heq
        · subst heq; exact hc0
        · rfl
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun d' hd' => ?_
      split_ifs with heq
      · subst heq; exact absurd (Finset.mem_filter.mp hd').2 hle
      · rfl
  constructor
  · intro hPJ
    have hlow0 : G_low = 0 := by
      ext d
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hG_low_coeff]
      split_ifs with hle
      · let β : Fin (tailDim k) → ℕ := Finsupp.equivFunOnFinite d
        have hd_eq : Finsupp.equivFunOnFinite.symm β = d :=
          Finsupp.equivFunOnFinite.symm_apply_apply d
        have hβ_le : midxAbs β ≤ T := by
          have : midxAbs β = d.sum fun _ e => e := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
          omega
        by_cases hβ0 : β = 0
        · have hd0 : d = 0 := by rw [← hd_eq, hβ0]; ext r; rfl
          rw [hd0, hG_coeff_zero]
        · have hβ1 : 1 ≤ midxAbs β := midxAbs_ne_zero_pos hβ0
          rw [← hd_eq, hG_coeff_tail β hβ1 hβ_le]
          have hα_le : midxAbs (liftMidx k β) ≤ T := by rw [midxAbs_liftMidx]; exact hβ_le
          have hα_1 : 1 ≤ midxAbs (liftMidx k β) := by rw [midxAbs_liftMidx]; exact hβ1
          rw [hPJ (liftMidx k β) hα_1 hα_le (fun i hi => liftMidx_apply_le k β hi), zero_div]
      · rfl
    have hev : (fun z'' : Cn (tailDim k) =>
        a * MvPolynomial.eval (fun r => z'' r) q +
          ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin (tailDim k)) T,
            if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
            else F j γ * (MvPolynomial.eval (fun r => z'' r) q) ^ j *
              ∏ r : Fin (tailDim k), (z'' r) ^ (γ r)) =
        fun z'' => MvPolynomial.eval (fun r => z'' r) G_high := by
      funext z''
      rw [← hG_eval_RHS z'', hG_decomp, hlow0, zero_add]
    rw [hev]
    exact hG_high_bigO
  · intro hbigO
    have hlow_bigO : (fun z'' : Cn (tailDim k) => MvPolynomial.eval (fun r => z'' r) G_low) =O[nhds 0]
        (fun z'' : Cn (tailDim k) => ‖z''‖ ^ (T + 1)) := by
      have hfn : (fun z'' : Cn (tailDim k) => MvPolynomial.eval (fun r => z'' r) G_low) =
          fun z'' => (MvPolynomial.eval (fun r => z'' r) G_poly) -
            (MvPolynomial.eval (fun r => z'' r) G_high) := by
        funext z''
        rw [hG_decomp, map_add]
        ring
      have hpoly_bigO : (fun z'' : Cn (tailDim k) => MvPolynomial.eval (fun r => z'' r) G_poly) =O[nhds 0]
          (fun z'' : Cn (tailDim k) => ‖z''‖ ^ (T + 1)) := by
        have heq : (fun z'' : Cn (tailDim k) => MvPolynomial.eval (fun r => z'' r) G_poly) = _ :=
          funext hG_eval_RHS
        rw [heq]
        exact hbigO
      rw [hfn]
      exact hpoly_bigO.sub hG_high_bigO
    let Q_low : Poly (Fin (tailDim k)) := MvPolynomial.rename Sum.inl G_low
    have hQ_deg : Q_low.totalDegree ≤ T :=
      (MvPolynomial.totalDegree_rename_le _ G_low).trans hG_low_deg
    have hQ_fn : (fun z'' : Cn (tailDim k) => Poly.toFn Q_low z'') =O[nhds 0]
        (fun z'' : Cn (tailDim k) => ‖z''‖ ^ (T + 1)) := by
      have hev : (fun z'' : Cn (tailDim k) => Poly.toFn Q_low z'') =
          fun z'' => MvPolynomial.eval (fun r => z'' r) G_low := by
        funext z''
        rw [Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
        rfl
      rw [hev]
      exact hlow_bigO
    have hQ0 : Q_low = 0 := poly_eq_zero_of_isBigO T Q_low hQ_deg hQ_fn
    have hG_low0 : G_low = 0 := by
      ext d
      have := congrArg (fun p : Poly (Fin (tailDim k)) => p.coeff (Finsupp.mapDomain Sum.inl d)) hQ0
      rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective] at this
      simpa using this
    intro α hα1 hαT hα_tail
    let β := restrMidx k α
    have hα_eq : liftMidx k β = α := liftMidx_restrMidx k hα_tail
    have hβ1 : 1 ≤ midxAbs β := by rw [← midxAbs_liftMidx k β, hα_eq]; exact hα1
    have hβT : midxAbs β ≤ T := by rw [← midxAbs_liftMidx k β, hα_eq]; exact hαT
    have hsum_le : ((Finsupp.equivFunOnFinite.symm β : Fin (tailDim k) →₀ ℕ).sum fun _ e => e) ≤ T := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hβT
    have hc0 := congrArg (fun p : MvPolynomial (Fin (tailDim k)) ℂ =>
      p.coeff (Finsupp.equivFunOnFinite.symm β)) hG_low0
    rw [hG_low_coeff, ite_eq_left_iff.mpr (fun h => absurd hsum_le h), hG_coeff_tail β hβ1 hβT] at hc0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc0
    have hfact_ne : ((midxFact (liftMidx k β) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (midxFact_pos _).ne'
    rcases div_eq_zero_iff.mp hc0 with hw | hdiv0
    · rwa [← hα_eq]
    · exact absurd hdiv0 hfact_ne

private lemma ctnorm_coord_holPoly_id_le {n T : ℕ} (hT : 1 ≤ T) (k : Fin n)
    (F : Cn n → Cn n) {p : Poly (Fin n)} (hp_hol : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ T)
    (hFk : (fun w => F w k) = Poly.toFn p)
    (hoff : ∀ j : Fin n, j ≠ k → (fun w => F w j) = Poly.toFn (Poly.z j))
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : 1 ≤ B)
    (hBp : ∀ β : Fin n → ℕ, midxAbs β ≤ T → ‖Poly.zcoeff p β 0‖ ≤ B) :
    CTnorm T (closedPolydiscR n 8) F ≤ K_poly_const n T * B := by
  refine CTnorm_le_of_bound (mul_nonneg (K_poly_const_pos n T).le hB0) fun i ν hν z hz => ?_
  by_cases hik : i = k
  · subst hik
    rw [hFk]
    exact norm_wirt_holPoly_le_of_coeff_le hp_hol hp_deg hB0 hBp hν hz
  · rw [hoff i hik]
    have hdeg_z : (Poly.z i : Poly (Fin n)).totalDegree ≤ T := by
      rw [Poly.z, MvPolynomial.totalDegree_X]
      exact hT
    have h1 : ‖wirt ν 0 (Poly.toFn (Poly.z i)) z‖ ≤ K_poly_const n T * 1 := by
      refine norm_wirt_holPoly_le_of_coeff_le (isHolomorphic_z_poly i)
        hdeg_z zero_le_one (fun β _ => ?_) hν hz
      by_cases hbi : Finsupp.single (Sum.inl i : Fin n ⊕ Fin n) 1 = Poly.biIdx β 0
      · rw [Poly.zcoeff, Poly.z, MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h => absurd hbi h), norm_one]
      · rw [Poly.zcoeff, Poly.z, MvPolynomial.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hbi), norm_zero]
        exact zero_le_one
    exact h1.trans (mul_le_mul_of_nonneg_left hB1 (K_poly_const_pos n T).le)

private lemma ctnorm_coord_holPoly_zero_le {n T : ℕ} (_hT : 1 ≤ T) (k : Fin n)
    (F : Cn n → Cn n) {p : Poly (Fin n)} (hp_hol : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ T)
    (hFk : (fun w => F w k) = Poly.toFn p)
    (hoff : ∀ j : Fin n, j ≠ k → (fun w => F w j) = 0)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hBp : ∀ β : Fin n → ℕ, midxAbs β ≤ T → ‖Poly.zcoeff p β 0‖ ≤ B) :
    CTnorm T (closedPolydiscR n 8) F ≤ K_poly_const n T * B := by
  refine CTnorm_le_of_bound (mul_nonneg (K_poly_const_pos n T).le hB0) fun i ν hν z hz => ?_
  by_cases hik : i = k
  · subst hik
    rw [hFk]
    exact norm_wirt_holPoly_le_of_coeff_le hp_hol hp_deg hB0 hBp hν hz
  · rw [hoff i hik]
    have h0fn : (0 : Cn n → ℂ) = Poly.toFn (0 : Poly (Fin n)) := by
      funext w; simp [Poly.toFn, Poly.zeval]
    rw [h0fn]
    have h0w : wirt ν 0 (Poly.toFn (0 : Poly (Fin n))) z = 0 := by
      rw [Poly.wirt_toFn]
      have hp0 : Poly.wirtPoly ν 0 (0 : Poly (Fin n)) = 0 := by
        apply Poly.ext_coeff; intro α β; simp [zcoeff_wirtPoly_zero_right]
      rw [hp0]
      simp [Poly.toFn, Poly.zeval]
    rw [h0w, norm_zero]
    exact mul_nonneg (K_poly_const_pos n T).le hB0

private lemma zcoeff_C_mul_z_add_C_mul_lift_norm_le {n : ℕ} (k : Fin n)
    (c₁ c₂ : ℂ) (q : MvPolynomial (Fin (tailDim k)) ℂ)
    {B₁ B₂ Bq : ℝ} (hc₁ : ‖c₁‖ ≤ B₁) (hc₂ : ‖c₂‖ ≤ B₂) (hB₂ : 0 ≤ B₂)
    (hq : ∀ α : Fin n → ℕ, ‖Poly.zcoeff (liftMvPoly k q) α 0‖ ≤ Bq)
    (β : Fin n → ℕ) :
    ‖Poly.zcoeff (MvPolynomial.C c₁ * Poly.z k + MvPolynomial.C c₂ * liftMvPoly k q) β 0‖ ≤
      B₁ + B₂ * Bq := by
  rw [Poly.zcoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hbi : Finsupp.single (Sum.inl k : Fin n ⊕ Fin n) 1 = Poly.biIdx β 0
    · rw [MvPolynomial.coeff_C_mul, Poly.z, MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h => absurd hbi h),
        mul_one]
      exact hc₁
    · rw [MvPolynomial.coeff_C_mul, Poly.z, MvPolynomial.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hbi),
        mul_zero, norm_zero]
      exact (norm_nonneg c₁).trans hc₁
  · rw [MvPolynomial.coeff_C_mul, norm_mul]
    exact mul_le_mul hc₂ (hq β) (norm_nonneg _) hB₂

/-- [c87:aux:W7b-N1] Coordinate-shear normalization of pure holomorphic jets up to order `T` at `0 ∈ ℂⁿ` (`(PJ_k)`), with uniqueness of the degree-`≤ T` tail shear polynomial and `C^T(P̄_8)` bounds. -/
theorem normalPureJet (n T : ℕ) (hT : 1 ≤ T) :
    ∃ (C_gen : ℝ → ℝ → ℝ) (C : ℝ → ℝ),
      (∀ A M : ℝ, 0 < C_gen A M) ∧
      (∀ M : ℝ, 0 < C M) ∧
      ∀ {k : Fin n} {f : Cn n → ℝ},
        ContDiffAt ℝ (T + 1 : ℕ) f 0 →
        dz k (cplx f) 0 ≠ 0 →
        let a : ℂ := dz k (cplx f) 0
        (∃! h : Cn n → ℂ,
          IsHolPolyFn h ∧
          h 0 = 0 ∧
          (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) ∧
          (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) ∧
          SatisfiesPJ T k (f ∘ coordShear k a⁻¹ h)) ∧
        ∀ h : Cn n → ℂ,
          IsHolPolyFn h →
          h 0 = 0 →
          (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) →
          (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) →
          SatisfiesPJ T k (f ∘ coordShear k a⁻¹ h) →
          let χ : Cn n → Cn n := coordShear k a⁻¹ h
          let χInv : Cn n → Cn n := coordShearInv k a⁻¹ h
          (AdmissibleMap k χ ∧
            AdmissibleMap k χInv ∧
            Function.LeftInverse χInv χ ∧
            Function.RightInverse χInv χ ∧
            (∀ w : Cn n, χInv w k = a * (w k - h w)) ∧
            (∀ (j : Fin n) (w : Cn n), j ≠ k → χInv w j = w j)) ∧
          (dz k (cplx (f ∘ χ)) 0 = 1 ∧ SatisfiesPJ T k (f ∘ χ)) ∧
          (∀ {A M : ℝ},
            0 < A →
            A⁻¹ ≤ ‖a‖ →
            fullCTnormScalar T {0} (cplx f) ≤ M →
            CTnorm T (closedPolydiscR n 8) χ +
              CTnorm T (closedPolydiscR n 8) χInv ≤ C_gen A M) ∧
          (∀ {M η : ℝ},
            fullCTnormScalar T {0} (cplx f) ≤ M →
            ‖a - 1‖ ≤ η →
            η ≤ 1 / 2 →
            (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
              (∀ i : Fin n, i ≤ k → α i = 0) → ‖wirt α 0 (cplx f) 0‖ ≤ η) →
            CTnorm T (closedPolydiscR n 8) (χ - _root_.id) +
              CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤ C M * η) := by
  let C_fi : ℕ → ℝ → ℝ → ℝ := fun m => (formalInverse m T hT).choose_spec.choose
  have hC_fi_pos : ∀ (m : ℕ) (A B : ℝ), 0 < C_fi m A B :=
    fun m => (formalInverse m T hT).choose_spec.choose_spec.1
  let C_fi_max : ℝ → ℝ → ℝ := fun A B => ∑ m ∈ Finset.range (n + 1), C_fi m A B
  have hC_fi_max_pos : ∀ A B : ℝ, 0 < C_fi_max A B := fun A B =>
    Finset.sum_pos (fun m _ => hC_fi_pos m A B) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hC_fi_le_max : ∀ (m : ℕ), m ≤ n → ∀ A B : ℝ, C_fi m A B ≤ C_fi_max A B := by
    intro m hm A B
    exact Finset.single_le_sum (fun m' _ => (hC_fi_pos m' A B).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  let C_gen : ℝ → ℝ → ℝ :=
    fun A M => 2 * K_poly_const n T * (1 + |A| + |M| + (1 + |M|) * C_fi_max A M)
  let C : ℝ → ℝ :=
    fun M => 3 * K_poly_const n T * (1 + C_fi_max 2 M)
  refine ⟨C_gen, C, ?_, ?_, ?_⟩
  · intro A M
    have h1 : 0 < 1 + |A| + |M| + (1 + |M|) * C_fi_max A M := by
      have hpos := hC_fi_max_pos A M
      have ha0 : 0 ≤ |A| := abs_nonneg A
      have hm0 : 0 ≤ |M| := abs_nonneg M
      nlinarith
    exact mul_pos (mul_pos (by norm_num) (K_poly_const_pos n T)) h1
  · intro M
    have hpos := hC_fi_max_pos 2 M
    exact mul_pos (mul_pos (by norm_num) (K_poly_const_pos n T)) (by linarith)
  · intro k f hf ha
    dsimp only
    set a : ℂ := dz k (cplx f) 0
    let F : ℕ → (Fin (tailDim k) → ℕ) → ℂ := fun j γ =>
      if j + midxAbs γ ≤ T then
        wirt (augMidx k j γ) 0 (cplx f) 0 / ((midxFact (augMidx k j γ) : ℂ))
      else 0
    have hfi := (formalInverse (tailDim k) T hT).choose_spec.choose_spec.2.2 ha F
    have step1_unique :
        ∃! h : Cn n → ℂ,
          IsHolPolyFn h ∧
          h 0 = 0 ∧
          (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) ∧
          (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) ∧
          SatisfiesPJ T k (f ∘ coordShear k a⁻¹ h) := by
      obtain ⟨q₀, ⟨hq₀_deg, hq₀_const, hq₀_bigO⟩, hq₀_uniq⟩ := hfi.1
      refine ⟨Poly.toFn (liftMvPoly k q₀), ?_, ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := of_liftMvPoly hq₀_deg hq₀_const
        have h5 : SatisfiesPJ T k (f ∘ coordShear k a⁻¹ (Poly.toFn (liftMvPoly k q₀))) :=
          (satisfiesPJ_comp_coordShear_iff hT hf rfl ha q₀ hq₀_deg hq₀_const).mpr hq₀_bigO
        exact ⟨h1, h2, h3, h4, h5⟩
      · intro h' ⟨hh'_poly, hh'_zero, hh'_strict, hh'_deg, hh'_PJ⟩
        obtain ⟨q', hq'_deg, hq'_const, rfl⟩ :=
          exists_liftMvPoly_of_hol_tail hh'_poly hh'_zero hh'_strict hh'_deg
        have hq'_bigO :=
          (satisfiesPJ_comp_coordShear_iff hT hf rfl ha q' hq'_deg hq'_const).mp hh'_PJ
        have hq_eq : q' = q₀ := hq₀_uniq q' ⟨hq'_deg, hq'_const, hq'_bigO⟩
        rw [hq_eq]
    refine ⟨step1_unique, ?_⟩
    intro h hh_poly hh_zero hh_strict hh_deg hh_PJ
    set χ : Cn n → Cn n := coordShear k a⁻¹ h
    set χInv : Cn n → Cn n := coordShearInv k a⁻¹ h
    have step_adm :
        AdmissibleMap k χ ∧
        AdmissibleMap k χInv ∧
        Function.LeftInverse χInv χ ∧
        Function.RightInverse χInv χ ∧
        (∀ w : Cn n, χInv w k = a * (w k - h w)) ∧
        (∀ (j : Fin n) (w : Cn n), j ≠ k → χInv w j = w j) := by
      have hadm := AdmissibleMap.coordShear k (inv_ne_zero ha) hh_poly hh_zero hh_strict
      have hL := coordShear_leftInv k (inv_ne_zero ha) hh_strict
      have hR := coordShear_rightInv k (inv_ne_zero ha) hh_strict
      refine ⟨hadm.1, hadm.2.1, hL, hR, ?_, ?_⟩
      · intro w
        rw [coordShearInv_apply_self, inv_inv]
      · intro j w hjk
        exact coordShearInv_apply_ne hjk a⁻¹ h w
    have step2_dz : dz k (cplx (f ∘ χ)) 0 = 1 := by
      have hfc1 : ContDiffAt ℝ (1 : ℕ) (cplx f) 0 := by
        have hfc : ContDiffAt ℝ (T + 1 : ℕ) (cplx f) 0 :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf
        exact hfc.of_le (by exact_mod_cast Nat.le_add_left 1 T)
      have hfd : DifferentiableAt ℝ (cplx f) (χ 0) := by
        rw [step_adm.1.map_zero]
        exact hfc1.differentiableAt (by simp)
      have hcomp : cplx (f ∘ χ) = cplx f ∘ χ := rfl
      rw [hcomp, Catlin.dz_comp_holomorphic hfd (step_adm.1.differentiable 0) k, step_adm.1.map_zero]
      have hdz_h : dz k h 0 = 0 := by
        refine congrFun (Catlin.dz_eq_zero_of_indep fun z c => hh_strict _ _ fun i hi => ?_) 0
        simp [hi.ne']
      have hsum : (∑ j : Fin n, dz j (cplx f) 0 * dz k (fun w => χ w j) 0) =
          dz k (cplx f) 0 * dz k (fun w => χ w k) 0 := by
        refine Finset.sum_eq_single k ?_ (fun hk => absurd (Finset.mem_univ k) hk)
        intro j _ hjk
        have hcoord : (fun w : Cn n => χ w j) = fun w => w j :=
          funext fun w => coordShear_apply_ne hjk a⁻¹ h w
        rw [hcoord, dz_coord k j 0, ite_eq_right_iff.mpr (fun heq => absurd heq hjk), mul_zero]
      rw [hsum]
      have hχk : (fun w : Cn n => χ w k) = (fun w => a⁻¹ * w k) + h := by
        funext w; exact coordShear_apply_self k a⁻¹ h w
      have hsm1 : DifferentiableAt ℝ (fun w : Cn n => a⁻¹ * w k) 0 :=
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.const_mul a⁻¹
      have hsm2 : DifferentiableAt ℝ h 0 :=
        (hh_poly.differentiable 0).restrictScalars ℝ
      rw [hχk, Catlin.dz_add k hsm1 hsm2, hdz_h, add_zero]
      have hdz_mul : dz k (fun w : Cn n => a⁻¹ * w k) 0 = a⁻¹ := by
        have h1 : (fun w : Cn n => a⁻¹ * w k) =
            fun w => a⁻¹ * (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) w := rfl
        rw [dz_const_mul, dz_coord k k 0, ite_eq_left_iff.mpr (fun hn => absurd rfl hn), mul_one]
      rw [hdz_mul]
      exact mul_inv_cancel₀ ha
    obtain ⟨q, hq_deg, hq_const, h_eq⟩ :=
      exists_liftMvPoly_of_hol_tail hh_poly hh_zero hh_strict hh_deg
    have hq_bigO := (satisfiesPJ_comp_coordShear_iff hT hf rfl ha q hq_deg hq_const).mp
      (h_eq ▸ hh_PJ)
    have hq_fi := hfi.2 q hq_deg hq_const hq_bigO
    have hF_bound : ∀ {M : ℝ}, fullCTnormScalar T {0} (cplx f) ≤ M →
        ∀ (j : ℕ) (γ : Fin (tailDim k) → ℕ),
          ¬ (j = 1 ∧ midxAbs γ = 0) → 1 ≤ j + midxAbs γ → j + midxAbs γ ≤ T →
          ‖F j γ‖ ≤ M := by
      intro M hM j γ _ _ hle
      simp only [F, hle, ↓reduceIte, norm_div]
      have hle' : midxAbs (augMidx k j γ) + midxAbs (0 : Fin n → ℕ) ≤ T := by
        rw [midxAbs_augMidx]; simpa using hle
      have hw : ‖wirt (augMidx k j γ) 0 (cplx f) 0‖ ≤ M :=
        (norm_wirt_zero_le_fullCTnormScalar hle').trans hM
      have hfact_ge1 : (1 : ℝ) ≤ ‖((midxFact (augMidx k j γ) : ℂ))‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast midxFact_pos (augMidx k j γ)
      exact div_le_of_le_mul₀ (norm_nonneg _) ((norm_nonneg _).trans hw)
        (hw.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hw) hfact_ge1))
    have ha_le_M : ∀ {M : ℝ}, fullCTnormScalar T {0} (cplx f) ≤ M → ‖a‖ ≤ M := by
      intro M hM
      have hle : midxAbs (unitMidx k) + midxAbs (0 : Fin n → ℕ) ≤ T := by simpa using hT
      have hw : ‖wirt (unitMidx k) 0 (cplx f) 0‖ ≤ M :=
        (norm_wirt_zero_le_fullCTnormScalar hle).trans hM
      simpa [a] using hw
    have hP_q_norm : ∀ {B : ℝ}, 0 ≤ B →
        (∀ β : Fin (tailDim k) → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
          ‖q.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ B) →
        ∀ α : Fin n → ℕ, ‖Poly.zcoeff (liftMvPoly k q) α 0‖ ≤ B := by
      intro B hB0 hB α
      by_cases htail : ∀ i : Fin n, i ≤ k → α i = 0
      · let β := restrMidx k α
        have hα_eq : α = liftMidx k β := (liftMidx_restrMidx k htail).symm
        rw [hα_eq, zcoeff_liftMvPoly_liftMidx]
        by_cases hβ0 : β = 0
        · have hsymm0 : (Finsupp.equivFunOnFinite.symm β : Fin (tailDim k) →₀ ℕ) = 0 := by
            rw [hβ0]; ext r; rfl
          rw [hsymm0, ← MvPolynomial.constantCoeff_eq, hq_const, norm_zero]
          exact hB0
        · have hβ1 : 1 ≤ midxAbs β := midxAbs_ne_zero_pos hβ0
          by_cases hβT : midxAbs β ≤ T
          · exact hB β hβ1 hβT
          · have h0 : q.coeff (Finsupp.equivFunOnFinite.symm β) = 0 := by
              apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
              have hsum : ((Finsupp.equivFunOnFinite.symm β : Fin (tailDim k) →₀ ℕ).sum fun _ e => e) =
                  midxAbs β := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
              change q.totalDegree < (Finsupp.equivFunOnFinite.symm β : Fin (tailDim k) →₀ ℕ).sum fun _ e => e
              rw [hsum]
              exact lt_of_le_of_lt hq_deg (not_le.mp hβT)
            rw [h0, norm_zero]
            exact hB0
      · rw [zcoeff_liftMvPoly_of_not_tail k q htail, norm_zero]
        exact hB0
    have step_gen :
        ∀ {A M : ℝ},
          0 < A →
          A⁻¹ ≤ ‖a‖ →
          fullCTnormScalar T {0} (cplx f) ≤ M →
          CTnorm T (closedPolydiscR n 8) χ +
            CTnorm T (closedPolydiscR n 8) χInv ≤ C_gen A M := by
      intro A M hA hA_inv hM
      have hM0 : 0 ≤ M := (fullCTnormScalar_nonneg T {0} (cplx f)).trans hM
      have ha_le : ‖a‖ ≤ M := ha_le_M hM
      have ha_inv_le : ‖a⁻¹‖ ≤ A := by
        rw [norm_inv]
        exact inv_le_of_inv_le₀ hA hA_inv
      have hq_bound : ∀ β : Fin (tailDim k) → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
          ‖q.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ C_fi_max A M := by
        intro β hβ1 hβT
        have hb := (hq_fi.2 hA hM0 hA_inv (hF_bound hM)
          (fun γ hγ1 hγT => hF_bound hM 0 γ (by simp) (by simpa using hγ1) (by simpa using hγT))
          β hβ1 hβT).1
        exact hb.trans (hC_fi_le_max (tailDim k) (tailDim_le k) A M)
      have hq_coeff_le := hP_q_norm (hC_fi_max_pos A M).le hq_bound
      let p₁ : Poly (Fin n) := MvPolynomial.C a⁻¹ * Poly.z k + MvPolynomial.C (1 : ℂ) * liftMvPoly k q
      have hp₁_hol : p₁.IsHolomorphic :=
        isHolomorphic_add_poly
          (isHolomorphic_mul_poly (isHolomorphic_C_poly a⁻¹) (isHolomorphic_z_poly k))
          (isHolomorphic_mul_poly (isHolomorphic_C_poly 1) (liftMvPoly_isHolomorphic k q))
      have hp₁_deg : p₁.totalDegree ≤ T := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add, Poly.z, MvPolynomial.totalDegree_X]; exact hT)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (liftMvPoly_totalDegree_le k q).trans hq_deg)
      have hχ_k : (fun w => χ w k) = Poly.toFn p₁ := by
        funext w
        rw [coordShear_apply_self, h_eq, toFn_C_mul_z_add_C_mul_lift, one_mul]
      have hχ_off : ∀ j : Fin n, j ≠ k → (fun w => χ w j) = Poly.toFn (Poly.z j) :=
        fun j hjk => funext fun w => by
          rw [coordShear_apply_ne hjk, Poly.toFn, Poly.zeval_z]
      have hχ_ct : CTnorm T (closedPolydiscR n 8) χ ≤
          K_poly_const n T * (A + C_fi_max A M + 1) := by
        have hBp : ∀ β : Fin n → ℕ, midxAbs β ≤ T →
            ‖Poly.zcoeff p₁ β 0‖ ≤ A + C_fi_max A M + 1 := fun β _ => by
          have := zcoeff_C_mul_z_add_C_mul_lift_norm_le k a⁻¹ 1 q ha_inv_le
            (by rw [norm_one]) zero_le_one hq_coeff_le β
          linarith
        exact ctnorm_coord_holPoly_id_le hT k χ hp₁_hol hp₁_deg hχ_k hχ_off
          (by linarith [hA.le, (hC_fi_max_pos A M).le])
          (by linarith [hA.le, (hC_fi_max_pos A M).le]) hBp
      let p₂ : Poly (Fin n) := MvPolynomial.C a * Poly.z k + MvPolynomial.C (-a) * liftMvPoly k q
      have hp₂_hol : p₂.IsHolomorphic :=
        isHolomorphic_add_poly
          (isHolomorphic_mul_poly (isHolomorphic_C_poly a) (isHolomorphic_z_poly k))
          (isHolomorphic_mul_poly (isHolomorphic_C_poly (-a)) (liftMvPoly_isHolomorphic k q))
      have hp₂_deg : p₂.totalDegree ≤ T := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add, Poly.z, MvPolynomial.totalDegree_X]; exact hT)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (liftMvPoly_totalDegree_le k q).trans hq_deg)
      have hχInv_k : (fun w => χInv w k) = Poly.toFn p₂ := by
        funext w
        rw [step_adm.2.2.2.2.1, h_eq, toFn_C_mul_z_add_C_mul_lift]
        ring
      have hχInv_off : ∀ j : Fin n, j ≠ k → (fun w => χInv w j) = Poly.toFn (Poly.z j) :=
        fun j hjk => funext fun w => by
          rw [step_adm.2.2.2.2.2 j w hjk, Poly.toFn, Poly.zeval_z]
      have hχInv_ct : CTnorm T (closedPolydiscR n 8) χInv ≤
          K_poly_const n T * (M + M * C_fi_max A M + 1) := by
        have hBp : ∀ β : Fin n → ℕ, midxAbs β ≤ T →
            ‖Poly.zcoeff p₂ β 0‖ ≤ M + M * C_fi_max A M + 1 := fun β _ => by
          have ha_neg : ‖-a‖ ≤ M := by rw [norm_neg]; exact ha_le
          have := zcoeff_C_mul_z_add_C_mul_lift_norm_le k a (-a) q ha_le ha_neg hM0 hq_coeff_le β
          exact this.trans (le_add_of_nonneg_right zero_le_one)
        exact ctnorm_coord_holPoly_id_le hT k χInv hp₂_hol hp₂_deg hχInv_k hχInv_off
          (by nlinarith [hM0, (hC_fi_max_pos A M).le])
          (by nlinarith [hM0, (hC_fi_max_pos A M).le]) hBp
      calc CTnorm T (closedPolydiscR n 8) χ + CTnorm T (closedPolydiscR n 8) χInv
          ≤ K_poly_const n T * (A + C_fi_max A M + 1) +
              K_poly_const n T * (M + M * C_fi_max A M + 1) :=
            add_le_add hχ_ct hχInv_ct
        _ = K_poly_const n T * (2 + A + M + (1 + M) * C_fi_max A M) := by ring
        _ ≤ K_poly_const n T * (2 * (1 + |A| + |M| + (1 + |M|) * C_fi_max A M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (K_poly_const_pos n T).le
            rw [abs_of_pos hA, abs_of_nonneg hM0]
            have hC_nn := (hC_fi_max_pos A M).le
            nlinarith
        _ = C_gen A M := by dsimp only [C_gen]; ring
    refine ⟨step_adm, ⟨step2_dz, hh_PJ⟩, step_gen, ?_⟩
    intro M η hM ha1 hη hPJ_eta
    have hη0 : 0 ≤ η := (norm_nonneg (a - 1)).trans ha1
    have hM0 : 0 ≤ M := (fullCTnormScalar_nonneg T {0} (cplx f)).trans hM
    have step3_small : (2 : ℝ)⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ 3 / 2 ∧
        (∀ β : Fin (tailDim k) → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
          ‖q.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ C_fi_max 2 M * η) := by
      have ha_ge : (2 : ℝ)⁻¹ ≤ ‖a‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - a‖ + ‖a‖ := by
          simpa using norm_add_le ((1 : ℂ) - a) a
        rw [norm_one, norm_sub_rev] at htri
        linarith
      have ha_le : ‖a‖ ≤ 3 / 2 := by
        have htri : ‖a‖ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := by
          simpa using norm_add_le (a - 1) 1
        rw [norm_one] at htri
        linarith
      have hF0_eta : ∀ γ : Fin (tailDim k) → ℕ, 1 ≤ midxAbs γ → midxAbs γ ≤ T → ‖F 0 γ‖ ≤ η := by
        intro γ hγ1 hγT
        have hle : 0 + midxAbs γ ≤ T := by simpa using hγT
        simp only [F, hle, ↓reduceIte, augMidx_zero_left, norm_div]
        have hw : ‖wirt (liftMidx k γ) 0 (cplx f) 0‖ ≤ η := by
          refine hPJ_eta (liftMidx k γ) ?_ ?_ (fun i hi => liftMidx_apply_le k γ hi)
          · rwa [midxAbs_liftMidx]
          · rwa [midxAbs_liftMidx]
        have hfact_ge1 : (1 : ℝ) ≤ ‖((midxFact (liftMidx k γ) : ℂ))‖ := by
          rw [Complex.norm_natCast]
          exact_mod_cast midxFact_pos _
        exact div_le_of_le_mul₀ (norm_nonneg _) hη0
          (hw.trans (le_mul_of_one_le_right hη0 hfact_ge1))
      refine ⟨ha_ge, ha_le, fun β hβ1 hβT => ?_⟩
      have hb := (hq_fi.2 (by norm_num : (0 : ℝ) < 2) hM0 ha_ge (hF_bound hM) hF0_eta β hβ1 hβT).2
      exact hb.trans (mul_le_mul_of_nonneg_right (hC_fi_le_max (tailDim k) (tailDim_le k) 2 M) hη0)
    have step4_a_inv : ‖a⁻¹ - 1‖ ≤ 2 * η ∧ ‖a - 1‖ ≤ η := by
      refine ⟨?_, ha1⟩
      have heq : a⁻¹ - 1 = (1 - a) / a := by field_simp [ha]
      rw [heq, norm_div, norm_sub_rev]
      calc ‖a - 1‖ / ‖a‖ ≤ η / (1 / 2) :=
            div_le_div₀ hη0 ha1 (by norm_num) (by linarith [step3_small.1])
        _ = 2 * η := by ring
    have hq_coeff_eta : ∀ α : Fin n → ℕ, ‖Poly.zcoeff (liftMvPoly k q) α 0‖ ≤ C_fi_max 2 M * η :=
      hP_q_norm (mul_nonneg (hC_fi_max_pos 2 M).le hη0) step3_small.2.2
    let p₁ : Poly (Fin n) := MvPolynomial.C (a⁻¹ - 1) * Poly.z k + MvPolynomial.C (1 : ℂ) * liftMvPoly k q
    let p₂ : Poly (Fin n) := MvPolynomial.C (a - 1) * Poly.z k + MvPolynomial.C (-a) * liftMvPoly k q
    have step5_poly :
        p₁.IsHolomorphic ∧ p₁.totalDegree ≤ T ∧
        (fun w => ((χ - _root_.id : Cn n → Cn n) w) k) = Poly.toFn p₁ ∧
        (∀ β : Fin n → ℕ, midxAbs β ≤ T →
          ‖Poly.zcoeff p₁ β 0‖ ≤ (2 + C_fi_max 2 M) * η) ∧
        p₂.IsHolomorphic ∧ p₂.totalDegree ≤ T ∧
        (fun w => ((χInv - _root_.id : Cn n → Cn n) w) k) = Poly.toFn p₂ ∧
        (∀ β : Fin n → ℕ, midxAbs β ≤ T →
          ‖Poly.zcoeff p₂ β 0‖ ≤ (1 + (3 / 2) * C_fi_max 2 M) * η) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact isHolomorphic_add_poly
          (isHolomorphic_mul_poly (isHolomorphic_C_poly _) (isHolomorphic_z_poly k))
          (isHolomorphic_mul_poly (isHolomorphic_C_poly _) (liftMvPoly_isHolomorphic k q))
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add, Poly.z, MvPolynomial.totalDegree_X]; exact hT)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (liftMvPoly_totalDegree_le k q).trans hq_deg)
      · funext w
        change χ w k - w k = Poly.toFn p₁ w
        rw [coordShear_apply_self, h_eq, toFn_C_mul_z_add_C_mul_lift, one_mul]
        ring
      · intro β _
        have := zcoeff_C_mul_z_add_C_mul_lift_norm_le k (a⁻¹ - 1) 1 q step4_a_inv.1
          (by rw [norm_one]) zero_le_one hq_coeff_eta β
        linarith
      · exact isHolomorphic_add_poly
          (isHolomorphic_mul_poly (isHolomorphic_C_poly _) (isHolomorphic_z_poly k))
          (isHolomorphic_mul_poly (isHolomorphic_C_poly _) (liftMvPoly_isHolomorphic k q))
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add, Poly.z, MvPolynomial.totalDegree_X]; exact hT)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (liftMvPoly_totalDegree_le k q).trans hq_deg)
      · funext w
        change χInv w k - w k = Poly.toFn p₂ w
        rw [step_adm.2.2.2.2.1, h_eq, toFn_C_mul_z_add_C_mul_lift]
        ring
      · intro β _
        have ha_neg : ‖-a‖ ≤ 3 / 2 := by rw [norm_neg]; exact step3_small.2.1
        have := zcoeff_C_mul_z_add_C_mul_lift_norm_le k (a - 1) (-a) q ha1 ha_neg
          (by norm_num) hq_coeff_eta β
        linarith
    obtain ⟨hp₁_hol, hp₁_deg, hp₁_fn, hp₁_c, hp₂_hol, hp₂_deg, hp₂_fn, hp₂_c⟩ := step5_poly
    have h_ct1 : CTnorm T (closedPolydiscR n 8) (χ - _root_.id) ≤
        K_poly_const n T * ((2 + C_fi_max 2 M) * η) := by
      have hoff1 : ∀ j : Fin n, j ≠ k → (fun w => ((χ - _root_.id : Cn n → Cn n) w) j) = 0 :=
        fun j hjk => funext fun w => by
          change χ w j - w j = 0
          rw [coordShear_apply_ne hjk, sub_self]
      exact ctnorm_coord_holPoly_zero_le hT k (χ - _root_.id) hp₁_hol hp₁_deg hp₁_fn hoff1
        (mul_nonneg (by linarith [(hC_fi_max_pos 2 M).le]) hη0) hp₁_c
    have h_ct2 : CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤
        K_poly_const n T * ((1 + (3 / 2) * C_fi_max 2 M) * η) := by
      have hoff2 : ∀ j : Fin n, j ≠ k → (fun w => ((χInv - _root_.id : Cn n → Cn n) w) j) = 0 :=
        fun j hjk => funext fun w => by
          change χInv w j - w j = 0
          rw [step_adm.2.2.2.2.2 j w hjk, sub_self]
      exact ctnorm_coord_holPoly_zero_le hT k (χInv - _root_.id) hp₂_hol hp₂_deg hp₂_fn hoff2
        (mul_nonneg (by linarith [(hC_fi_max_pos 2 M).le]) hη0) hp₂_c
    have step6_ctnorm :
        CTnorm T (closedPolydiscR n 8) (χ - _root_.id) +
          CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤ C M * η := by
      calc CTnorm T (closedPolydiscR n 8) (χ - _root_.id) +
            CTnorm T (closedPolydiscR n 8) (χInv - _root_.id)
          ≤ K_poly_const n T * ((2 + C_fi_max 2 M) * η) +
              K_poly_const n T * ((1 + (3 / 2) * C_fi_max 2 M) * η) :=
            add_le_add h_ct1 h_ct2
        _ = K_poly_const n T * ((3 + (5 / 2) * C_fi_max 2 M) * η) := by ring
        _ ≤ K_poly_const n T * (3 * (1 + C_fi_max 2 M) * η) := by
            refine mul_le_mul_of_nonneg_left ?_ (K_poly_const_pos n T).le
            refine mul_le_mul_of_nonneg_right ?_ hη0
            linarith [(hC_fi_max_pos 2 M).le]
        _ = C M * η := by dsimp only [C]; ring
    exact step6_ctnorm

end Catlin.C87.W7b
