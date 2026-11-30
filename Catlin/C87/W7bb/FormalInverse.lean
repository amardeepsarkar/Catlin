import Catlin.C87.W7bb.CTnorm

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.C87 Catlin.Standard.Calculus

namespace Catlin.C87.W7b

private abbrev FiVar (m k : ℕ) : Type :=
  Option {p : ℕ × (Fin m → ℕ) //
    ¬ (p.1 = 1 ∧ midxAbs p.2 = 0) ∧
    1 ≤ p.1 + midxAbs p.2 ∧
    p.1 + midxAbs p.2 ≤ k}

private def fiLiftVar {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : FiVar m k₁ → FiVar m k₂
  | none => none
  | some q => some ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.trans hk⟩

private lemma fiLiftVar_injective {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Function.Injective (fiLiftVar (m := m) hk) := by
  intro x y hxy
  cases x <;> cases y <;> simp [fiLiftVar] at hxy ⊢
  exact Subtype.ext hxy

open Classical in
private noncomputable def fiTupleSet (m k j : ℕ) (γ β : Fin m → ℕ) :
    Finset (Fin j → (Fin m → ℕ)) :=
  (Fintype.piFinset fun _ : Fin j => (midxLt (Fin m) k).filter (fun α => 1 ≤ midxAbs α)).filter
    (fun αs => (∑ r : Fin j, αs r) + γ = β)

private noncomputable def fiPCoeff {m : ℕ} (β : Fin m → ℕ) :
    MvPolynomial (FiVar m (midxAbs β)) ℂ :=
  if h0 : midxAbs β = 0 then 0
  else
    - MvPolynomial.X none *
      (MvPolynomial.X (some ⟨(0, β), by simp, by rw [zero_add]; exact Nat.pos_of_ne_zero h0, by simp⟩) +
        ∑ j ∈ Finset.Icc 1 (midxAbs β),
          ∑ γ ∈ midxLe (Fin m) (midxAbs β),
            if hcond : ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
              MvPolynomial.X (some ⟨(j, γ), hcond.1, by omega, hcond.2.2⟩) *
                ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                  ∏ r : Fin j,
                    if hlt : midxAbs (αs r) < midxAbs β then
                      MvPolynomial.rename (fiLiftVar hlt.le) (fiPCoeff (αs r))
                    else 0
            else 0)
termination_by midxAbs β
decreasing_by exact hlt

private noncomputable def fiCompPoly {m : ℕ} (T : ℕ) (a : ℂ) (F : ℕ → (Fin m → ℕ) → ℂ)
    (h : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℂ :=
  MvPolynomial.C a * h +
    ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
      if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then 0
      else MvPolynomial.C (F j γ) * h ^ j *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1

private noncomputable def fiBoundRec (m : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, A', B' =>
    max (fiBoundRec m k A' B')
      (A' * (B' + ∑ j ∈ Finset.Icc 1 (k + 1),
        ((midxLe (Fin m) (k + 1)).card : ℝ) * B' *
          (((midxLt (Fin m) (k + 1)).card : ℝ) * fiBoundRec m k A' B') ^ j))

private noncomputable def fiEtaBoundRec (m : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, A', B' =>
    max (fiEtaBoundRec m k A' B')
      (A' * (1 + ∑ j ∈ Finset.Icc 1 (k + 1),
        ((midxLe (Fin m) (k + 1)).card : ℝ) * B' *
          (((midxLt (Fin m) (k + 1)).card : ℝ) ^ j) *
          fiEtaBoundRec m k A' B' * (fiBoundRec m k A' B') ^ (j - 1)))

private noncomputable def fiConst (m T : ℕ) (A B : ℝ) : ℝ :=
  max (fiBoundRec m T (max A 1) (max B 1)) (fiEtaBoundRec m T (max A 1) (max B 1))

private lemma one_le_fiBoundRec (m : ℕ) (A' B' : ℝ) (k : ℕ) :
    1 ≤ fiBoundRec m k A' B' := by
  induction k with
  | zero => simp [fiBoundRec]
  | succ k ih => exact ih.trans (le_max_left _ _)

private lemma one_le_fiEtaBoundRec (m : ℕ) (A' B' : ℝ) (k : ℕ) :
    1 ≤ fiEtaBoundRec m k A' B' := by
  induction k with
  | zero => simp [fiEtaBoundRec]
  | succ k ih => exact ih.trans (le_max_left _ _)

private lemma fiConst_pos (m T : ℕ) (A B : ℝ) : 0 < fiConst m T A B := by
  unfold fiConst
  linarith [one_le_fiBoundRec m (max A 1) (max B 1) T,
    le_max_left (fiBoundRec m T (max A 1) (max B 1)) (fiEtaBoundRec m T (max A 1) (max B 1))]

private lemma midxAbs_add {m : ℕ} (α β : Fin m → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private lemma midxAbs_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → (Fin m → ℕ)) :
    midxAbs (∑ r ∈ s, f r) = ∑ r ∈ s, midxAbs (f r) := by
  unfold midxAbs
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

private lemma midxAbs_equivFun {m : ℕ} (d : Fin m →₀ ℕ) :
    midxAbs (Finsupp.equivFunOnFinite d) = d.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private lemma symm_zero_eq (m : ℕ) :
    Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 := by
  ext i; rfl

private lemma symm_add {m : ℕ} (α β : Fin m → ℕ) :
    Finsupp.equivFunOnFinite.symm (α + β) =
      Finsupp.equivFunOnFinite.symm α + Finsupp.equivFunOnFinite.symm β := by
  ext i; rfl

private lemma symm_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → (Fin m → ℕ)) :
    Finsupp.equivFunOnFinite.symm (∑ r ∈ s, f r) =
      ∑ r ∈ s, Finsupp.equivFunOnFinite.symm (f r) := by
  ext i
  simp [Finsupp.finsetSum_apply]

private lemma prod_monomial {ι R σ : Type*} [CommSemiring R]
    (s : Finset ι) (d : ι → (σ →₀ ℕ)) (c : ι → R) :
    ∏ r ∈ s, MvPolynomial.monomial (d r) (c r) =
      MvPolynomial.monomial (∑ r ∈ s, d r) (∏ r ∈ s, c r) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      Finset.sum_insert ha, Finset.prod_insert ha]

private lemma fiPCoeff_support_has_j0 {m : ℕ} :
    ∀ (k : ℕ) (β : Fin m → ℕ), midxAbs β ≤ k → 1 ≤ midxAbs β →
      ∀ d ∈ (fiPCoeff β).support,
        ∃ (γ : Fin m → ℕ)
          (hγ : ¬ ((0 : ℕ) = 1 ∧ midxAbs γ = 0) ∧
            1 ≤ 0 + midxAbs γ ∧
            0 + midxAbs γ ≤ midxAbs β),
          1 ≤ d (some ⟨(0, γ), hγ⟩) := by
  classical
  intro k
  induction k with
  | zero =>
    intro β hβk hβ1
    omega
  | succ k ih =>
    intro β hβk hβ1 d hd
    by_cases hle : midxAbs β ≤ k
    · exact ih β hle hβ1 d hd
    · have hne0 : midxAbs β ≠ 0 := by omega
      rw [fiPCoeff] at hd
      simp only [hne0, ↓reduceDIte, neg_mul, MvPolynomial.support_neg] at hd
      obtain ⟨d_none, _, d_rest, hd_rest, rfl⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd_rest) with hd0 | hdS
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hd0
        subst hd0
        refine ⟨β, ⟨by simp, by rw [zero_add]; exact hβ1, by rw [zero_add]⟩, ?_⟩
        simp
      · obtain ⟨j, hj, hdS⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hdS)
        obtain ⟨γ', hγ', hdS⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hdS)
        by_cases hcond : ¬ (j = 1 ∧ midxAbs γ' = 0) ∧ 1 ≤ j ∧ j + midxAbs γ' ≤ midxAbs β
        · simp only [hcond] at hdS
          obtain ⟨d_F, _, d_sum, hd_sum, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul _ _ hdS)
          obtain ⟨αs, hαs, hd_prod⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd_sum)
          have hj_pos : 0 < j := hcond.2.1
          let r₀ : Fin j := ⟨0, hj_pos⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)] at hd_prod
          obtain ⟨d_r0, hd_r0, d_er, _, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd_prod)
          have hαs_mem : αs r₀ ∈ (midxLt (Fin m) (midxAbs β)).filter (fun α => 1 ≤ midxAbs α) :=
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r₀
          have hαs_lt : midxAbs (αs r₀) < midxAbs β :=
            mem_midxLt.mp (Finset.mem_filter.mp hαs_mem).1
          have hαs_pos : 1 ≤ midxAbs (αs r₀) := (Finset.mem_filter.mp hαs_mem).2
          simp only [hαs_lt, ↓reduceDIte] at hd_r0
          rw [MvPolynomial.support_rename_of_injective (fiLiftVar_injective hαs_lt.le),
            Finset.mem_image] at hd_r0
          obtain ⟨d', hd', rfl⟩ := hd_r0
          obtain ⟨γ₀, hγ₀, h1⟩ := ih (αs r₀) (by omega) hαs_pos d' hd'
          have hγ₀_le : 1 ≤ 0 + midxAbs γ₀ ∧ 0 + midxAbs γ₀ ≤ midxAbs β :=
            ⟨hγ₀.2.1, hγ₀.2.2.trans hαs_lt.le⟩
          refine ⟨γ₀, ⟨hγ₀.1, hγ₀_le.1, hγ₀_le.2⟩, ?_⟩
          have hmap : (Finsupp.mapDomain (fiLiftVar hαs_lt.le) d')
              (some ⟨(0, γ₀), ⟨hγ₀.1, hγ₀_le.1, hγ₀_le.2⟩⟩) =
              d' (some ⟨(0, γ₀), hγ₀⟩) := by
            change (Finsupp.mapDomain (fiLiftVar hαs_lt.le) d')
              (fiLiftVar hαs_lt.le (some ⟨(0, γ₀), hγ₀⟩)) = _
            exact Finsupp.mapDomain_apply_of_injective (fiLiftVar_injective hαs_lt.le) _ _
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
        · simp only [hcond, ↓reduceDIte, MvPolynomial.support_zero] at hdS
          simp at hdS

private lemma eval_isBigO_of_coeff_zero {m T : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (hcoeff : ∀ β : Fin m → ℕ, midxAbs β ≤ T → P.coeff (Finsupp.equivFunOnFinite.symm β) = 0) :
    (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) P) =O[𝓝 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Cn m) zero_lt_one] with z'' hz''
  rw [Metric.mem_closedBall, dist_zero_right] at hz''
  rw [MvPolynomial.eval_eq', Real.norm_of_nonneg (by positivity)]
  calc ‖∑ d ∈ P.support, P.coeff d * ∏ i : Fin m, (z'' i) ^ d i‖
      ≤ ∑ d ∈ P.support, ‖P.coeff d * ∏ i : Fin m, (z'' i) ^ d i‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * ‖z''‖ ^ (T + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hd_deg : T + 1 ≤ ∑ i : Fin m, d i := by
          have hne : P.coeff (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d)) ≠ 0 := by
            simpa using MvPolynomial.mem_support_iff.mp hd
          by_contra hlt
          exact hne (hcoeff _ (by change ∑ i : Fin m, d i ≤ T; omega))
        calc ∏ i : Fin m, ‖(z'' i) ^ d i‖
            = ∏ i : Fin m, ‖z'' i‖ ^ d i := by simp [norm_pow]
          _ ≤ ∏ i : Fin m, ‖z''‖ ^ d i := by
              refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z'' i) (d i)
          _ = ‖z''‖ ^ (∑ i : Fin m, d i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ ‖z''‖ ^ (T + 1) := pow_le_pow_of_le_one (norm_nonneg _) hz'' hd_deg
    _ = (∑ d ∈ P.support, ‖P.coeff d‖) * ‖z''‖ ^ (T + 1) := by rw [← Finset.sum_mul]

private lemma coeff_zero_of_eval_isBigO {m T : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (hbigO : (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) P) =O[𝓝 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1))) :
    ∀ β : Fin m → ℕ, midxAbs β ≤ T → P.coeff (Finsupp.equivFunOnFinite.symm β) = 0 := by
  classical
  let P_trunc : MvPolynomial (Fin m) ℂ :=
    ∑ β ∈ midxLe (Fin m) T,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
        (P.coeff (Finsupp.equivFunOnFinite.symm β))
  have hP_trunc_coeff : ∀ β : Fin m → ℕ, midxAbs β ≤ T →
      P_trunc.coeff (Finsupp.equivFunOnFinite.symm β) =
        P.coeff (Finsupp.equivFunOnFinite.symm β) := by
    intro β hβ
    simp only [P_trunc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hγβ
      simp [hγβ]
    · intro hmem
      exact absurd (mem_midxLe.mpr hβ) hmem
  have hP_trunc_deg : P_trunc.totalDegree ≤ T := by
    refine MvPolynomial.totalDegree_finsetSum_le fun β hβ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change ((Finsupp.equivFunOnFinite.symm β).sum fun _ e => e) ≤ T
    rw [← midxAbs_equivFun]
    simpa using mem_midxLe.mp hβ
  have hrem_bigO : (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) (P - P_trunc)) =O[𝓝 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
    refine eval_isBigO_of_coeff_zero (P - P_trunc) fun β hβ => ?_
    rw [MvPolynomial.coeff_sub, hP_trunc_coeff β hβ, sub_self]
  have htrunc_bigO : (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) P_trunc) =O[𝓝 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
    have hsub : (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) P_trunc) =
        fun z'' : Cn m =>
          MvPolynomial.eval (fun i => z'' i) P -
          MvPolynomial.eval (fun i => z'' i) (P - P_trunc) := by
      funext z''
      rw [map_sub]
      ring
    rw [hsub]
    exact hbigO.sub hrem_bigO
  let Q : Catlin.Poly (Fin m) := MvPolynomial.rename Sum.inl P_trunc
  have hQ_deg : Q.totalDegree ≤ T :=
    (MvPolynomial.totalDegree_rename_le Sum.inl P_trunc).trans hP_trunc_deg
  have hQ_fn : (fun z'' : Cn m => Catlin.Poly.toFn Q z'') =
      fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) P_trunc := by
    funext z''
    simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, Q, MvPolynomial.eval_rename]
    rfl
  have hQ_bigO : (fun z'' : Cn m => Catlin.Poly.toFn Q z'') =O[𝓝 0]
      (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
    rw [hQ_fn]; exact htrunc_bigO
  have hQ0 : Q = 0 := poly_eq_zero_of_isBigO T Q hQ_deg hQ_bigO
  have hP0 : P_trunc = 0 :=
    MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa [Q] using hQ0)
  intro β hβ
  rw [← hP_trunc_coeff β hβ, hP0]
  simp

private lemma coeff_pow_mul_monomial {m : ℕ} {h : MvPolynomial (Fin m) ℂ}
    (hconst : MvPolynomial.constantCoeff h = 0)
    {j : ℕ} (hj : 1 ≤ j) {γ β : Fin m → ℕ} (hcond : ¬ (j = 1 ∧ midxAbs γ = 0)) :
    (h ^ j * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1).coeff
        (Finsupp.equivFunOnFinite.symm β) =
      if j + midxAbs γ ≤ midxAbs β then
        ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
          ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
      else 0 := by
  classical
  have hpow : h ^ j =
      ∑ φ ∈ Fintype.piFinset (fun _ : Fin j => h.support),
        MvPolynomial.monomial (∑ r : Fin j, φ r) (∏ r : Fin j, h.coeff (φ r)) := by
    conv_lhs =>
      rw [← Finset.card_fin j, ← Finset.prod_const, MvPolynomial.as_sum h]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    exact prod_monomial Finset.univ φ (fun r => h.coeff (φ r))
  rw [hpow, Finset.sum_mul]
  simp_rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  have h_abs_pos : ∀ e ∈ h.support, 1 ≤ midxAbs (Finsupp.equivFunOnFinite e) := by
    intro e he
    have he0 : e ≠ 0 := by
      intro h0
      subst h0
      exact (MvPolynomial.mem_support_iff.mp he) hconst
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he0
    have hle : (Finsupp.equivFunOnFinite e) i ≤ midxAbs (Finsupp.equivFunOnFinite e) :=
      Finset.single_le_sum (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi' : 1 ≤ (Finsupp.equivFunOnFinite e) i := Nat.pos_of_ne_zero hi
    exact hi'.trans hle
  have h_filt :
      (∑ φ ∈ Fintype.piFinset (fun _ : Fin j => h.support),
        if (∑ r : Fin j, φ r) + Finsupp.equivFunOnFinite.symm γ = Finsupp.equivFunOnFinite.symm β
        then ∏ r : Fin j, h.coeff (φ r) else 0) =
      ∑ φ ∈ (Fintype.piFinset (fun _ : Fin j => h.support)).filter
          (fun φ => (∑ r : Fin j, φ r) + Finsupp.equivFunOnFinite.symm γ =
            Finsupp.equivFunOnFinite.symm β),
        ∏ r : Fin j, h.coeff (φ r) :=
    (Finset.sum_filter _ _).symm
  rw [h_filt]
  split_ifs with hdeg
  · have hsum_filter :
        ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
          ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r)) =
        ∑ αs ∈ (fiTupleSet m (midxAbs β) j γ β).filter
            (fun αs => ∀ r : Fin j, Finsupp.equivFunOnFinite.symm (αs r) ∈ h.support),
          ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun αs _ hnot => ?_).symm
      simp only [Finset.mem_filter, not_and, not_forall] at hnot
      obtain ⟨r, hr⟩ := hnot ‹_›
      exact Finset.prod_eq_zero (Finset.mem_univ r) (MvPolynomial.notMem_support_iff.mp hr)
    rw [hsum_filter]
    refine Finset.sum_bij (fun φ _ r => Finsupp.equivFunOnFinite (φ r)) ?_ ?_ ?_ ?_
    · intro φ hφ
      rw [Finset.mem_filter] at hφ
      have hφ_supp : ∀ r : Fin j, φ r ∈ h.support := Fintype.mem_piFinset.mp hφ.1
      have hφ_eq : (∑ r : Fin j, Finsupp.equivFunOnFinite (φ r)) + γ = β := by
        ext i
        have := congrArg (fun d : Fin m →₀ ℕ => d i) hφ.2
        simpa [Finsupp.finsetSum_apply] using this
      have hφ_abs_sum : (∑ r : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ r))) + midxAbs γ =
          midxAbs β := by
        rw [← midxAbs_sum, ← midxAbs_add, hφ_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, hφ_eq⟩,
        fun r => by simpa using hφ_supp r⟩
      refine Finset.mem_filter.mpr ⟨mem_midxLt.mpr ?_, h_abs_pos (φ r) (hφ_supp r)⟩
      by_cases hj1 : j = 1
      · have hγ_pos : 1 ≤ midxAbs γ := by
          have : midxAbs γ ≠ 0 := fun h0 => hcond ⟨hj1, h0⟩
          omega
        have hsum_single : ∑ r' : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ r')) =
            midxAbs (Finsupp.equivFunOnFinite (φ r)) := by
          subst hj1
          simp [Fin.eq_zero r]
        omega
      · have hj2 : 2 ≤ j := by omega
        let r' : Fin j := ⟨if r.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hr'r : r' ≠ r := by
          intro heq
          have := congrArg Fin.val heq
          dsimp [r'] at this
          split_ifs at this <;> omega
        have hr'_pos : 1 ≤ midxAbs (Finsupp.equivFunOnFinite (φ r')) := h_abs_pos _ (hφ_supp r')
        have h2_le : midxAbs (Finsupp.equivFunOnFinite (φ r)) +
            midxAbs (Finsupp.equivFunOnFinite (φ r')) ≤
            ∑ x : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ x)) := by
          calc midxAbs (Finsupp.equivFunOnFinite (φ r)) +
                midxAbs (Finsupp.equivFunOnFinite (φ r'))
              ≤ midxAbs (Finsupp.equivFunOnFinite (φ r)) +
                  ∑ x ∈ Finset.univ.erase r, midxAbs (Finsupp.equivFunOnFinite (φ x)) :=
                Nat.add_le_add_left
                  (Finset.single_le_sum
                    (f := fun x : Fin j => midxAbs (Finsupp.equivFunOnFinite (φ x)))
                    (fun _ _ => Nat.zero_le _)
                    (Finset.mem_erase.mpr ⟨hr'r, Finset.mem_univ r'⟩)) _
            _ = ∑ x : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ x)) :=
                Finset.add_sum_erase Finset.univ
                  (fun x => midxAbs (Finsupp.equivFunOnFinite (φ x))) (Finset.mem_univ r)
        omega
    · intro φ₁ _ φ₂ _ heq
      funext r
      exact Finsupp.equivFunOnFinite.injective (congrFun heq r)
    · intro αs hαs
      rw [Finset.mem_filter] at hαs
      refine ⟨fun r => Finsupp.equivFunOnFinite.symm (αs r), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hαs.2, ?_⟩
        rw [← symm_sum, ← symm_add, (Finset.mem_filter.mp hαs.1).2]
      · funext r; simp
    · intro φ _; simp
  · refine Finset.sum_eq_zero fun φ hφ => ?_
    rw [Finset.mem_filter] at hφ
    have hφ_supp : ∀ r : Fin j, φ r ∈ h.support := Fintype.mem_piFinset.mp hφ.1
    have hφ_eq : (∑ r : Fin j, Finsupp.equivFunOnFinite (φ r)) + γ = β := by
      ext i
      have := congrArg (fun d : Fin m →₀ ℕ => d i) hφ.2
      simpa [Finsupp.finsetSum_apply] using this
    have hφ_abs_sum : (∑ r : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ r))) + midxAbs γ =
        midxAbs β := by
      rw [← midxAbs_sum, ← midxAbs_add, hφ_eq]
    have hj_le_sum : j ≤ ∑ r : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ r)) := by
      calc j = ∑ _ : Fin j, 1 := by simp
        _ ≤ ∑ r : Fin j, midxAbs (Finsupp.equivFunOnFinite (φ r)) :=
            Finset.sum_le_sum fun r _ => h_abs_pos _ (hφ_supp r)
    omega

private noncomputable def fiEval {m : ℕ} (a : ℂ) (F : ℕ → (Fin m → ℕ) → ℂ)
    (β : Fin m → ℕ) : ℂ :=
  MvPolynomial.eval
    (fun o => match o with
      | none => a⁻¹
      | some q => F q.1.1 q.1.2)
    (fiPCoeff β)

private lemma fiEval_eq {m : ℕ} (a : ℂ) (F : ℕ → (Fin m → ℕ) → ℂ)
    {β : Fin m → ℕ} (hβ : 1 ≤ midxAbs β) :
    fiEval a F β =
      -a⁻¹ * (F 0 β +
        ∑ j ∈ Finset.Icc 1 (midxAbs β),
          ∑ γ ∈ midxLe (Fin m) (midxAbs β),
            if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
              F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                ∏ r : Fin j, fiEval a F (αs r)
            else 0) := by
  have hne0 : midxAbs β ≠ 0 := by omega
  unfold fiEval
  conv_lhs => rw [fiPCoeff]; simp only [hne0, ↓reduceDIte]
  simp only [map_neg, map_mul, map_add, map_sum, MvPolynomial.eval_X]
  refine congrArg (fun x => -a⁻¹ * (F 0 β + x)) ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
  split_ifs with hcond
  · simp only [map_mul, map_sum, map_prod, MvPolynomial.eval_X]
    refine congrArg (F j γ * ·) ?_
    refine Finset.sum_congr rfl fun αs hαs => Finset.prod_congr rfl fun r _ => ?_
    have hαs_mem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r
    have hlt : midxAbs (αs r) < midxAbs β := mem_midxLt.mp (Finset.mem_filter.mp hαs_mem).1
    simp only [hlt, ↓reduceDIte, MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f (fiPCoeff (αs r)))
      (funext fun o => by cases o <;> rfl)
  · simp

/-- [c87:aux:W7b-formal-inverse] Unique degree-`≤ T` formal polynomial inverse `h_T(z'')` solving `F(h_T(z''), z'') = O(‖z''‖^{T+1})` with universal polynomial coefficient formulas and linear perturbation bounds. -/
theorem formalInverse (m T : ℕ) (hT : 1 ≤ T) :
    ∃ (P_coeff : ∀ β : Fin m → ℕ,
        MvPolynomial
          (Option {p : ℕ × (Fin m → ℕ) //
            ¬ (p.1 = 1 ∧ midxAbs p.2 = 0) ∧
            1 ≤ p.1 + midxAbs p.2 ∧
            p.1 + midxAbs p.2 ≤ midxAbs β}) ℂ)
      (C : ℝ → ℝ → ℝ),
      (∀ A B : ℝ, 0 < C A B) ∧
      (∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
        (∀ d ∈ (P_coeff β).support,
          ∃ (γ : Fin m → ℕ)
            (hγ : ¬ ((0 : ℕ) = 1 ∧ midxAbs γ = 0) ∧
              1 ≤ 0 + midxAbs γ ∧
              0 + midxAbs γ ≤ midxAbs β),
            1 ≤ d (some ⟨(0, γ), hγ⟩)) ∧
        (∀ (a_inv : ℂ)
           (val : {p : ℕ × (Fin m → ℕ) //
             ¬ (p.1 = 1 ∧ midxAbs p.2 = 0) ∧
             1 ≤ p.1 + midxAbs p.2 ∧
             p.1 + midxAbs p.2 ≤ midxAbs β} → ℂ),
          MvPolynomial.eval
            (fun o => match o with
              | none => a_inv
              | some q => if q.1.1 = 0 then 0 else val q)
            (P_coeff β) = 0)) ∧
      ∀ {a : ℂ} (_ : a ≠ 0) (F : ℕ → (Fin m → ℕ) → ℂ),
        (∃! h_T : MvPolynomial (Fin m) ℂ,
          h_T.totalDegree ≤ T ∧
          MvPolynomial.constantCoeff h_T = 0 ∧
          (fun z'' : Cn m =>
            a * MvPolynomial.eval (fun i => z'' i) h_T +
              ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
                if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
                else
                  F j γ * (MvPolynomial.eval (fun i => z'' i) h_T) ^ j *
                    ∏ i : Fin m, (z'' i) ^ (γ i)) =O[nhds 0]
            (fun z'' : Cn m => ‖z''‖ ^ (T + 1))) ∧
        ∀ h_T : MvPolynomial (Fin m) ℂ,
          h_T.totalDegree ≤ T →
          MvPolynomial.constantCoeff h_T = 0 →
          (fun z'' : Cn m =>
            a * MvPolynomial.eval (fun i => z'' i) h_T +
              ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
                if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
                else
                  F j γ * (MvPolynomial.eval (fun i => z'' i) h_T) ^ j *
                    ∏ i : Fin m, (z'' i) ^ (γ i)) =O[nhds 0]
            (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) →
          (∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
            h_T.coeff (Finsupp.equivFunOnFinite.symm β) =
              MvPolynomial.eval
                (fun o => match o with
                  | none => a⁻¹
                  | some q => F q.1.1 q.1.2)
                (P_coeff β)) ∧
          ∀ {A B η : ℝ},
            0 < A →
            0 ≤ B →
            A⁻¹ ≤ ‖a‖ →
            (∀ (j : ℕ) (γ : Fin m → ℕ),
              ¬ (j = 1 ∧ midxAbs γ = 0) →
              1 ≤ j + midxAbs γ →
              j + midxAbs γ ≤ T →
              ‖F j γ‖ ≤ B) →
            (∀ γ : Fin m → ℕ, 1 ≤ midxAbs γ → midxAbs γ ≤ T → ‖F 0 γ‖ ≤ η) →
            ∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
              ‖h_T.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ C A B ∧
              ‖h_T.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ C A B * η := by
  refine ⟨fiPCoeff, fiConst m T, fiConst_pos m T, ?_, ?_⟩
  · intro β hβ1 _
    have hsupp := fiPCoeff_support_has_j0 (midxAbs β) β le_rfl hβ1
    refine ⟨hsupp, fun a_inv val => ?_⟩
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨γ, hγ, hd1⟩ := hsupp d hd
    have hmem : (some ⟨(0, γ), hγ⟩ : FiVar m (midxAbs β)) ∈ d.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    have hprod0 : ∏ i ∈ d.support,
        ((fun o => match o with
          | none => a_inv
          | some q => if q.1.1 = 0 then 0 else val q) i) ^ d i = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp [zero_pow (by omega : d (some ⟨(0, γ), hγ⟩) ≠ 0)]
    rw [hprod0, mul_zero]
  · intro a ha F
    have hCompEval : ∀ h : MvPolynomial (Fin m) ℂ,
        (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) (fiCompPoly T a F h)) =
          (fun z'' : Cn m =>
            a * MvPolynomial.eval (fun i => z'' i) h +
              ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
                if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
                else
                  F j γ * (MvPolynomial.eval (fun i => z'' i) h) ^ j *
                    ∏ i : Fin m, (z'' i) ^ (γ i)) := by
      intro h
      funext z''
      simp only [fiCompPoly, map_add, map_mul, map_sum, MvPolynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
      split_ifs
      · simp
      · simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
    -- Step 1: Coefficient of z''^β (1 ≤ |β| ≤ T) in F(h(z''), z'') is a * h_β + F_{0β} + Σ_β
    have hStep1 :
        ∀ h : MvPolynomial (Fin m) ℂ, MvPolynomial.constantCoeff h = 0 →
          MvPolynomial.constantCoeff (fiCompPoly T a F h) = 0 ∧
          ∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
            (fiCompPoly T a F h).coeff (Finsupp.equivFunOnFinite.symm β) =
              a * h.coeff (Finsupp.equivFunOnFinite.symm β) + F 0 β +
                ∑ j ∈ Finset.Icc 1 (midxAbs β),
                  ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                    if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                      F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                        ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                    else 0 := by
      intro h hconst
      constructor
      · simp only [fiCompPoly, map_add, map_mul, map_sum, MvPolynomial.constantCoeff_C,
          hconst, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun γ _ => ?_
        split_ifs with h0
        · simp
        · simp only [map_mul, map_pow, MvPolynomial.constantCoeff_C, hconst]
          by_cases hj : j = 0
          · subst hj
            have hγ0 : midxAbs γ ≠ 0 := fun hγ => h0 (Or.inr ⟨rfl, hγ⟩)
            have hsymm0 : Finsupp.equivFunOnFinite.symm γ ≠ 0 := by
              intro hs
              apply hγ0
              have := congrArg midxAbs (congrArg Finsupp.equivFunOnFinite hs)
              simpa [midxAbs] using this
            simp [MvPolynomial.constantCoeff_monomial, hsymm0]
          · simp [zero_pow hj]
      · intro β hβ1 hβT
        simp only [fiCompPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        rw [← Finset.add_sum_erase (Finset.Iic T) _ (Finset.mem_Iic.mpr (Nat.zero_le T))]
        have hIic_erase : (Finset.Iic T).erase 0 = Finset.Icc 1 T := by
          ext j; simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_Icc]; omega
        rw [hIic_erase]
        have hj0 : (∑ γ ∈ midxLe (Fin m) T,
            (if (0 = 1 ∧ midxAbs γ = 0) ∨ (0 = 0 ∧ midxAbs γ = 0) then (0 : MvPolynomial (Fin m) ℂ)
            else MvPolynomial.C (F 0 γ) * h ^ 0 *
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1).coeff
              (Finsupp.equivFunOnFinite.symm β)) = F 0 β := by
          rw [Finset.sum_eq_single β]
          · have hne0 : midxAbs β ≠ 0 := by omega
            simp [hne0, pow_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
          · intro γ _ hγβ
            by_cases hγ0 : midxAbs γ = 0
            · simp [hγ0, AddMonoidAlgebra.coeff_zero]
            · have hne_symm :
                  Finsupp.equivFunOnFinite.symm γ ≠ Finsupp.equivFunOnFinite.symm β :=
                fun heq => hγβ (Finsupp.equivFunOnFinite.symm.injective heq)
              simp [hγ0, pow_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hne_symm]
          · intro hmem
            exact absurd (mem_midxLe.mpr hβT) hmem
        rw [hj0]
        have hsum_Icc :
            (∑ j ∈ Finset.Icc 1 T, ∑ γ ∈ midxLe (Fin m) T,
              (if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : MvPolynomial (Fin m) ℂ)
              else MvPolynomial.C (F j γ) * h ^ j *
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1).coeff
                (Finsupp.equivFunOnFinite.symm β)) =
            ∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
              if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                  ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
              else 0 := by
          have hterm : ∀ j ∈ Finset.Icc 1 T, ∀ γ ∈ midxLe (Fin m) T,
              (if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : MvPolynomial (Fin m) ℂ)
              else MvPolynomial.C (F j γ) * h ^ j *
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1).coeff
                (Finsupp.equivFunOnFinite.symm β) =
              if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                  ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
              else 0 := by
            intro j hj γ _
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj0' : j ≠ 0 := by omega
            by_cases h10 : j = 1 ∧ midxAbs γ = 0
            · simp [h10]
            · simp only [h10, hj0', false_and, or_self, ↓reduceIte, not_false_eq_true, hj1, true_and]
              rw [mul_assoc, MvPolynomial.coeff_C_mul,
                coeff_pow_mul_monomial hconst hj1 h10]
              split_ifs <;> simp
          calc (∑ j ∈ Finset.Icc 1 T, ∑ γ ∈ midxLe (Fin m) T, _)
              = ∑ j ∈ Finset.Icc 1 T, ∑ γ ∈ midxLe (Fin m) T,
                  if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                    F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                      ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                  else 0 := Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun γ hγ => hterm j hj γ hγ
            _ = ∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) T,
                  if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                    F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                      ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                  else 0 := by
                refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hβT) fun j _ hj_not => ?_).symm
                refine Finset.sum_eq_zero fun γ _ => ?_
                have hneg : ¬ (¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β) := by
                  intro ⟨_, _, hle⟩
                  apply hj_not
                  simp only [Finset.mem_Icc] at *
                  omega
                simp only [hneg, ↓reduceIte]
            _ = ∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                  if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                    F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                      ∏ r : Fin j, h.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                  else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                refine (Finset.sum_subset (fun γ hγ => mem_midxLe.mpr ((mem_midxLe.mp hγ).trans hβT))
                  fun γ _ hγ_not => ?_).symm
                have hneg : ¬ (¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β) := by
                  intro ⟨_, _, hle⟩
                  apply hγ_not
                  exact mem_midxLe.mpr (by omega)
                simp only [hneg, ↓reduceIte]
        rw [hsum_Icc]
        ring
    -- Step 2: Define h_β := -a⁻¹(F_{0β} + Σ_β) by induction on |β|; existence, uniqueness, and P_coeff formula
    have hStep2 :
        (∃! h_T : MvPolynomial (Fin m) ℂ,
          h_T.totalDegree ≤ T ∧
          MvPolynomial.constantCoeff h_T = 0 ∧
          (fun z'' : Cn m =>
            a * MvPolynomial.eval (fun i => z'' i) h_T +
              ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
                if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
                else
                  F j γ * (MvPolynomial.eval (fun i => z'' i) h_T) ^ j *
                    ∏ i : Fin m, (z'' i) ^ (γ i)) =O[nhds 0]
            (fun z'' : Cn m => ‖z''‖ ^ (T + 1))) ∧
        ∀ h_T : MvPolynomial (Fin m) ℂ,
          h_T.totalDegree ≤ T →
          MvPolynomial.constantCoeff h_T = 0 →
          (fun z'' : Cn m =>
            a * MvPolynomial.eval (fun i => z'' i) h_T +
              ∑ j ∈ Finset.Iic T, ∑ γ ∈ midxLe (Fin m) T,
                if (j = 1 ∧ midxAbs γ = 0) ∨ (j = 0 ∧ midxAbs γ = 0) then (0 : ℂ)
                else
                  F j γ * (MvPolynomial.eval (fun i => z'' i) h_T) ^ j *
                    ∏ i : Fin m, (z'' i) ^ (γ i)) =O[nhds 0]
            (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) →
          ∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
            h_T.coeff (Finsupp.equivFunOnFinite.symm β) =
              MvPolynomial.eval
                (fun o => match o with
                  | none => a⁻¹
                  | some q => F q.1.1 q.1.2)
                (fiPCoeff β) := by
      have h_coeff_forced :
          ∀ h_T : MvPolynomial (Fin m) ℂ,
            MvPolynomial.constantCoeff h_T = 0 →
            (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) (fiCompPoly T a F h_T)) =O[𝓝 0]
              (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) →
            ∀ (k : ℕ) (β : Fin m → ℕ), midxAbs β ≤ k → 1 ≤ midxAbs β → midxAbs β ≤ T →
              h_T.coeff (Finsupp.equivFunOnFinite.symm β) = fiEval a F β := by
        intro h_T hconst hbigO k
        have hcomp_zero := coeff_zero_of_eval_isBigO (fiCompPoly T a F h_T) hbigO
        induction k with
        | zero =>
          intro β hβk hβ1; omega
        | succ k ih =>
          intro β hβk hβ1 hβT
          have hcomp_eq := (hStep1 h_T hconst).2 β hβ1 hβT
          have h0_eq : (fiCompPoly T a F h_T).coeff (Finsupp.equivFunOnFinite.symm β) = 0 :=
            hcomp_zero β hβT
          rw [h0_eq] at hcomp_eq
          have hsigma_eq :
              (∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                  F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                    ∏ r : Fin j, h_T.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                else 0) =
              (∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                  F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                    ∏ r : Fin j, fiEval a F (αs r)
                else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
            split_ifs
            · congr 1
              refine Finset.sum_congr rfl fun αs hαs => Finset.prod_congr rfl fun r _ => ?_
              have hαs_mem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r
              have hlt : midxAbs (αs r) < midxAbs β := mem_midxLt.mp (Finset.mem_filter.mp hαs_mem).1
              have hpos : 1 ≤ midxAbs (αs r) := (Finset.mem_filter.mp hαs_mem).2
              exact ih (αs r) (by omega) hpos (by omega)
            · rfl
          rw [hsigma_eq] at hcomp_eq
          rw [fiEval_eq a F hβ1]
          have ha_inv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
          calc h_T.coeff (Finsupp.equivFunOnFinite.symm β)
              = a⁻¹ * (a * h_T.coeff (Finsupp.equivFunOnFinite.symm β)) := by
                  rw [← mul_assoc, ha_inv, one_mul]
            _ = a⁻¹ * (-(F 0 β +
                  ∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                    if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                      F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                        ∏ r : Fin j, fiEval a F (αs r)
                    else 0)) := by
                  congr 1
                  linear_combination -hcomp_eq
            _ = _ := by ring
      let h_cand : MvPolynomial (Fin m) ℂ :=
        ∑ β ∈ (midxLe (Fin m) T).filter (fun β => 1 ≤ midxAbs β),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (fiEval a F β)
      have h_cand_deg : h_cand.totalDegree ≤ T := by
        refine MvPolynomial.totalDegree_finsetSum_le fun β hβ => ?_
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        change ((Finsupp.equivFunOnFinite.symm β).sum fun _ e => e) ≤ T
        rw [← midxAbs_equivFun]
        simpa using mem_midxLe.mp (Finset.mem_filter.mp hβ).1
      have h_cand_const : MvPolynomial.constantCoeff h_cand = 0 := by
        simp only [h_cand, map_sum, MvPolynomial.constantCoeff_monomial]
        refine Finset.sum_eq_zero fun β hβ => ?_
        have h1 : 1 ≤ midxAbs β := (Finset.mem_filter.mp hβ).2
        have hne0 : Finsupp.equivFunOnFinite.symm β ≠ 0 := by
          intro hs
          have h0 : midxAbs β = 0 := by
            calc midxAbs β = midxAbs (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm β)) := by simp
              _ = midxAbs (Finsupp.equivFunOnFinite 0) := by rw [hs]
              _ = 0 := by simp [midxAbs]
          omega
        simp [hne0]
      have h_cand_coeff : ∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
          h_cand.coeff (Finsupp.equivFunOnFinite.symm β) = fiEval a F β := by
        intro β hβ1 hβT
        simp only [h_cand, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single β]
        · simp
        · intro γ _ hγβ
          simp [hγβ]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨mem_midxLe.mpr hβT, hβ1⟩) hmem
      have h_cand_bigO :
          (fun z'' : Cn m => MvPolynomial.eval (fun i => z'' i) (fiCompPoly T a F h_cand)) =O[𝓝 0]
            (fun z'' : Cn m => ‖z''‖ ^ (T + 1)) := by
        refine eval_isBigO_of_coeff_zero (fiCompPoly T a F h_cand) fun β hβT => ?_
        by_cases hβ0 : midxAbs β = 0
        · have hβ_eq0 : β = 0 := funext fun i => Finset.sum_eq_zero_iff.mp hβ0 i (Finset.mem_univ i)
          subst hβ_eq0
          rw [symm_zero_eq]
          exact (hStep1 h_cand h_cand_const).1
        · have hβ1 : 1 ≤ midxAbs β := by omega
          rw [(hStep1 h_cand h_cand_const).2 β hβ1 hβT, h_cand_coeff β hβ1 hβT]
          have hsigma :
              (∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                  F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                    ∏ r : Fin j, h_cand.coeff (Finsupp.equivFunOnFinite.symm (αs r))
                else 0) =
              (∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
                if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
                  F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                    ∏ r : Fin j, fiEval a F (αs r)
                else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
            split_ifs
            · congr 1
              refine Finset.sum_congr rfl fun αs hαs => Finset.prod_congr rfl fun r _ => ?_
              have hαs_mem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r
              have hlt : midxAbs (αs r) < midxAbs β := mem_midxLt.mp (Finset.mem_filter.mp hαs_mem).1
              have hpos : 1 ≤ midxAbs (αs r) := (Finset.mem_filter.mp hαs_mem).2
              exact h_cand_coeff (αs r) hpos (hlt.le.trans hβT)
            · rfl
          rw [hsigma, fiEval_eq a F hβ1]
          let S : ℂ := ∑ j ∈ Finset.Icc 1 (midxAbs β), ∑ γ ∈ midxLe (Fin m) (midxAbs β),
            if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ midxAbs β then
              F j γ * ∑ αs ∈ fiTupleSet m (midxAbs β) j γ β,
                ∏ r : Fin j, fiEval a F (αs r)
            else 0
          change a * (-a⁻¹ * (F 0 β + S)) + F 0 β + S = 0
          have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
          linear_combination -(F 0 β + S) * ha_inv
      constructor
      · refine ⟨h_cand, ⟨h_cand_deg, h_cand_const, ?_⟩, ?_⟩
        · rw [← hCompEval h_cand]; exact h_cand_bigO
        · intro h' ⟨h'deg, h'const, h'bigO⟩
          rw [← hCompEval h'] at h'bigO
          ext d
          let β := Finsupp.equivFunOnFinite d
          have hd_eq : d = Finsupp.equivFunOnFinite.symm β := by simp [β]
          rw [hd_eq]
          by_cases hβT : midxAbs β ≤ T
          · by_cases hβ0 : midxAbs β = 0
            · have hβ_eq0 : β = 0 := funext fun i => Finset.sum_eq_zero_iff.mp hβ0 i (Finset.mem_univ i)
              rw [hβ_eq0, symm_zero_eq]
              exact h'const.trans h_cand_const.symm
            · have hβ1 : 1 ≤ midxAbs β := by omega
              rw [h_cand_coeff β hβ1 hβT]
              exact h_coeff_forced h' h'const h'bigO (midxAbs β) β le_rfl hβ1 hβT
          · have hdeg_gt : h'.totalDegree < d.sum fun _ e => e := by
              rw [← midxAbs_equivFun]
              exact lt_of_le_of_lt h'deg (lt_of_not_ge hβT)
            have hcdeg_gt : h_cand.totalDegree < d.sum fun _ e => e := by
              rw [← midxAbs_equivFun]
              exact lt_of_le_of_lt h_cand_deg (lt_of_not_ge hβT)
            rw [← hd_eq, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg_gt,
              MvPolynomial.coeff_eq_zero_of_totalDegree_lt hcdeg_gt]
      · intro h_T _ hconst hbigO β hβ1 hβT
        rw [← hCompEval h_T] at hbigO
        exact h_coeff_forced h_T hconst hbigO (midxAbs β) β le_rfl hβ1 hβT
    -- Step 3: Bounds by induction on |β| (including the O(η) bound when |F_{0γ}| ≤ η)
    have hStep3 :
        ∀ h_T : MvPolynomial (Fin m) ℂ,
          (∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
            h_T.coeff (Finsupp.equivFunOnFinite.symm β) =
              MvPolynomial.eval
                (fun o => match o with
                  | none => a⁻¹
                  | some q => F q.1.1 q.1.2)
                (fiPCoeff β)) →
          ∀ {A B η : ℝ},
            0 < A →
            0 ≤ B →
            A⁻¹ ≤ ‖a‖ →
            (∀ (j : ℕ) (γ : Fin m → ℕ),
              ¬ (j = 1 ∧ midxAbs γ = 0) →
              1 ≤ j + midxAbs γ →
              j + midxAbs γ ≤ T →
              ‖F j γ‖ ≤ B) →
            (∀ γ : Fin m → ℕ, 1 ≤ midxAbs γ → midxAbs γ ≤ T → ‖F 0 γ‖ ≤ η) →
            ∀ β : Fin m → ℕ, 1 ≤ midxAbs β → midxAbs β ≤ T →
              ‖h_T.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ fiConst m T A B ∧
              ‖h_T.coeff (Finsupp.equivFunOnFinite.symm β)‖ ≤ fiConst m T A B * η := by
      intro h_T hcoeff_eq A B η hA hB ha_lb hF_B hF_eta β hβ1 hβT
      let A' : ℝ := max A 1
      let B' : ℝ := max B 1
      have ha_inv_le : ‖a⁻¹‖ ≤ A' := by
        rw [norm_inv]
        have h1 : ‖a‖⁻¹ ≤ A := by
          have : 0 < ‖a‖ := lt_of_lt_of_le (inv_pos.mpr hA) ha_lb
          rw [inv_le_comm₀ this hA]
          exact ha_lb
        exact h1.trans (le_max_left A 1)
      have hF_B' : ∀ (j : ℕ) (γ : Fin m → ℕ),
          ¬ (j = 1 ∧ midxAbs γ = 0) → 1 ≤ j + midxAbs γ → j + midxAbs γ ≤ T → ‖F j γ‖ ≤ B' :=
        fun j γ h1 h2 h3 => (hF_B j γ h1 h2 h3).trans (le_max_left B 1)
      have hA'_nn : 0 ≤ A' := le_trans (by norm_num) (le_max_right A 1)
      have hB'_nn : 0 ≤ B' := le_trans (by norm_num) (le_max_right B 1)
      have h_eta_nn : 0 ≤ η := le_trans (norm_nonneg (F 0 β)) (hF_eta β hβ1 hβT)
      have h_bound_O1 : ∀ (k : ℕ), k ≤ T →
          ∀ α : Fin m → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ k →
            ‖fiEval a F α‖ ≤ fiBoundRec m k A' B' := by
        intro k
        induction k with
        | zero =>
          intro _ α hα1 hα0; omega
        | succ k ih =>
          intro hkT α hα1 hαk
          by_cases hle : midxAbs α ≤ k
          · exact (ih (by omega) α hα1 hle).trans (le_max_left _ _)
          · have hα_eq : midxAbs α = k + 1 := by omega
            refine le_trans ?_ (le_max_right _ _)
            rw [fiEval_eq a F hα1, norm_mul, norm_neg]
            refine mul_le_mul ha_inv_le ?_ (norm_nonneg _) hA'_nn
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · exact hF_B' 0 α (by simp) (by omega) (by omega)
            · rw [hα_eq]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
              refine (norm_sum_le _ _).trans ?_
              have hterm_le : ∀ γ ∈ midxLe (Fin m) (k + 1),
                  ‖if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ k + 1 then
                    F j γ * ∑ αs ∈ fiTupleSet m (k + 1) j γ α, ∏ r : Fin j, fiEval a F (αs r)
                  else 0‖ ≤
                  B' * (((midxLt (Fin m) (k + 1)).card : ℝ) * fiBoundRec m k A' B') ^ j := by
                intro γ hγ
                split_ifs with hcond
                · rw [norm_mul]
                  refine mul_le_mul (hF_B' j γ hcond.1 (by omega) (by omega)) ?_
                    (norm_nonneg _) hB'_nn
                  refine (norm_sum_le _ _).trans ?_
                  have hprod_le : ∀ αs ∈ fiTupleSet m (k + 1) j γ α,
                      ‖∏ r : Fin j, fiEval a F (αs r)‖ ≤ (fiBoundRec m k A' B') ^ j := by
                    intro αs hαs
                    rw [norm_prod]
                    calc ∏ r : Fin j, ‖fiEval a F (αs r)‖
                        ≤ ∏ _ : Fin j, fiBoundRec m k A' B' := by
                          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
                          have hmem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r
                          have hlt := mem_midxLt.mp (Finset.mem_filter.mp hmem).1
                          have hpos := (Finset.mem_filter.mp hmem).2
                          exact ih (by omega) (αs r) hpos (by omega)
                      _ = (fiBoundRec m k A' B') ^ j := by simp
                  refine (Finset.sum_le_card_nsmul _ _ _ hprod_le).trans ?_
                  rw [nsmul_eq_mul, mul_pow]
                  have hfb_nn : 0 ≤ fiBoundRec m k A' B' :=
                    le_trans (by norm_num) (one_le_fiBoundRec m A' B' k)
                  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hfb_nn j)
                  have hcard : (fiTupleSet m (k + 1) j γ α).card ≤
                      (midxLt (Fin m) (k + 1)).card ^ j := by
                    calc (fiTupleSet m (k + 1) j γ α).card
                        ≤ (Fintype.piFinset fun _ : Fin j =>
                            (midxLt (Fin m) (k + 1)).filter (fun x => 1 ≤ midxAbs x)).card :=
                          Finset.card_le_card (Finset.filter_subset _ _)
                      _ = ∏ _ : Fin j, ((midxLt (Fin m) (k + 1)).filter (fun x => 1 ≤ midxAbs x)).card :=
                          Fintype.card_piFinset _
                      _ ≤ ∏ _ : Fin j, (midxLt (Fin m) (k + 1)).card :=
                          Finset.prod_le_prod fun _ _ => Finset.card_filter_le _ _
                      _ = (midxLt (Fin m) (k + 1)).card ^ j := by simp
                  exact_mod_cast hcard
                · rw [norm_zero]
                  have hfb_nn : 0 ≤ fiBoundRec m k A' B' :=
                    le_trans (by norm_num) (one_le_fiBoundRec m A' B' k)
                  positivity
              refine (Finset.sum_le_sum hterm_le).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact le_of_eq (by ring)
      have h_bound_eta : ∀ (k : ℕ), k ≤ T →
          ∀ α : Fin m → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ k →
            ‖fiEval a F α‖ ≤ fiEtaBoundRec m k A' B' * η := by
        intro k
        induction k with
        | zero =>
          intro _ α hα1 hα0; omega
        | succ k ih =>
          intro hkT α hα1 hαk
          by_cases hle : midxAbs α ≤ k
          · exact (ih (by omega) α hα1 hle).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_eta_nn)
          · have hα_eq : midxAbs α = k + 1 := by omega
            refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h_eta_nn)
            rw [fiEval_eq a F hα1, norm_mul, norm_neg]
            have h_rhs_factor :
                A' * (1 + ∑ j ∈ Finset.Icc 1 (k + 1),
                  ((midxLe (Fin m) (k + 1)).card : ℝ) * B' *
                    ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                    fiEtaBoundRec m k A' B' * fiBoundRec m k A' B' ^ (j - 1)) * η =
                A' * (η + ∑ j ∈ Finset.Icc 1 (k + 1),
                  ((midxLe (Fin m) (k + 1)).card : ℝ) * B' *
                    ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                    (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1)) := by
              rw [mul_assoc]
              congr 1
              rw [add_mul, one_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [h_rhs_factor]
            refine mul_le_mul ha_inv_le ?_ (norm_nonneg _) hA'_nn
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · exact hF_eta α hα1 (by omega)
            · rw [hα_eq]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
              refine (norm_sum_le _ _).trans ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hterm_le : ∀ γ ∈ midxLe (Fin m) (k + 1),
                  ‖if ¬ (j = 1 ∧ midxAbs γ = 0) ∧ 1 ≤ j ∧ j + midxAbs γ ≤ k + 1 then
                    F j γ * ∑ αs ∈ fiTupleSet m (k + 1) j γ α, ∏ r : Fin j, fiEval a F (αs r)
                  else 0‖ ≤
                  B' * ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                    (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) := by
                intro γ hγ
                split_ifs with hcond
                · rw [norm_mul]
                  have hrest_le : ‖∑ αs ∈ fiTupleSet m (k + 1) j γ α, ∏ r : Fin j, fiEval a F (αs r)‖ ≤
                      ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                        (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) := by
                    refine (norm_sum_le _ _).trans ?_
                    have hprod_le : ∀ αs ∈ fiTupleSet m (k + 1) j γ α,
                        ‖∏ r : Fin j, fiEval a F (αs r)‖ ≤
                          (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) := by
                      intro αs hαs
                      rw [norm_prod]
                      let r₀ : Fin j := ⟨0, hj1⟩
                      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
                      have hmem0 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r₀
                      have hlt0 := mem_midxLt.mp (Finset.mem_filter.mp hmem0).1
                      have hpos0 := (Finset.mem_filter.mp hmem0).2
                      have h0_le : ‖fiEval a F (αs r₀)‖ ≤ fiEtaBoundRec m k A' B' * η :=
                        ih (by omega) (αs r₀) hpos0 (by omega)
                      have her_le : ∏ r ∈ Finset.univ.erase r₀, ‖fiEval a F (αs r)‖ ≤
                          fiBoundRec m k A' B' ^ (j - 1) := by
                        calc ∏ r ∈ Finset.univ.erase r₀, ‖fiEval a F (αs r)‖
                            ≤ ∏ _ ∈ Finset.univ.erase r₀, fiBoundRec m k A' B' := by
                              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
                              have hmem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hαs).1) r
                              have hlt := mem_midxLt.mp (Finset.mem_filter.mp hmem).1
                              have hpos := (Finset.mem_filter.mp hmem).2
                              exact h_bound_O1 k (by omega) (αs r) hpos (by omega)
                          _ = fiBoundRec m k A' B' ^ (Finset.univ.erase r₀).card := Finset.prod_const _
                          _ = fiBoundRec m k A' B' ^ (j - 1) := by
                              rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
                      have heta_nn' : 0 ≤ fiEtaBoundRec m k A' B' * η :=
                        mul_nonneg (le_trans (by norm_num) (one_le_fiEtaBoundRec m A' B' k)) h_eta_nn
                      exact mul_le_mul h0_le her_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) heta_nn'
                    refine (Finset.sum_le_card_nsmul _ _ _ hprod_le).trans ?_
                    rw [nsmul_eq_mul]
                    have hcard : (fiTupleSet m (k + 1) j γ α).card ≤
                        (midxLt (Fin m) (k + 1)).card ^ j := by
                      calc (fiTupleSet m (k + 1) j γ α).card
                          ≤ (Fintype.piFinset fun _ : Fin j =>
                              (midxLt (Fin m) (k + 1)).filter (fun x => 1 ≤ midxAbs x)).card :=
                            Finset.card_le_card (Finset.filter_subset _ _)
                        _ = ∏ _ : Fin j, ((midxLt (Fin m) (k + 1)).filter (fun x => 1 ≤ midxAbs x)).card :=
                            Fintype.card_piFinset _
                        _ ≤ ∏ _ : Fin j, (midxLt (Fin m) (k + 1)).card :=
                            Finset.prod_le_prod fun _ _ => Finset.card_filter_le _ _
                        _ = (midxLt (Fin m) (k + 1)).card ^ j := by simp
                    have hnn : 0 ≤ (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) :=
                      mul_nonneg (mul_nonneg (le_trans (by norm_num) (one_le_fiEtaBoundRec m A' B' k)) h_eta_nn)
                        (pow_nonneg (le_trans (by norm_num) (one_le_fiBoundRec m A' B' k)) _)
                    calc ((fiTupleSet m (k + 1) j γ α).card : ℝ) *
                          ((fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1))
                        ≤ ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                          ((fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1)) :=
                          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
                      _ = ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                          (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) := by ring
                  calc ‖F j γ‖ * ‖∑ αs ∈ fiTupleSet m (k + 1) j γ α, ∏ r : Fin j, fiEval a F (αs r)‖
                      ≤ B' * (((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                          (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1)) :=
                        mul_le_mul (hF_B' j γ hcond.1 (by omega) (by omega)) hrest_le
                          (norm_nonneg _) hB'_nn
                    _ = B' * ((midxLt (Fin m) (k + 1)).card : ℝ) ^ j *
                          (fiEtaBoundRec m k A' B' * η) * fiBoundRec m k A' B' ^ (j - 1) := by ring
                · rw [norm_zero]
                  have hfb_nn : 0 ≤ fiBoundRec m k A' B' :=
                    le_trans (by norm_num) (one_le_fiBoundRec m A' B' k)
                  have heta_nn'' : 0 ≤ fiEtaBoundRec m k A' B' :=
                    le_trans (by norm_num) (one_le_fiEtaBoundRec m A' B' k)
                  positivity
              refine (Finset.sum_le_sum hterm_le).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact le_of_eq (by ring)
      rw [hcoeff_eq β hβ1 hβT]
      change ‖fiEval a F β‖ ≤ fiConst m T A B ∧ ‖fiEval a F β‖ ≤ fiConst m T A B * η
      refine ⟨(h_bound_O1 T le_rfl β hβ1 hβT).trans (le_max_left _ _),
        (h_bound_eta T le_rfl β hβ1 hβT).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h_eta_nn)⟩
    refine ⟨hStep2.1, fun h_T hdeg hconst hbigO => ?_⟩
    exact ⟨hStep2.2 h_T hdeg hconst hbigO, hStep3 h_T (hStep2.2 h_T hdeg hconst hbigO)⟩

end Catlin.C87.W7b
