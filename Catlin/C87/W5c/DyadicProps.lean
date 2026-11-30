import Catlin.C87.W5c.Dyadic

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C87

/-- For every `t` there is `m` such that `a_j(t) ≠ 0` forces `j ∈ {m, m+1}` (Step 2). -/
private theorem dyadicProps_idx_loc (D : DyadicCutoff) (t : ℝ) :
    ∃ m : ℕ, ∀ j : ℕ, D.a j t ≠ 0 → j = m ∨ j = m + 1 := by
  classical
  rcases le_or_gt t 1 with ht1 | ht1
  · refine ⟨0, fun j hj => ?_⟩
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      exact absurd (D.a_succ_eq_zero_of_le j
        (ht1.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) hj
  · have hex : ∃ K : ℕ, t ≤ (2 : ℝ) ^ K := by
      obtain ⟨K, hK⟩ := exists_nat_gt t
      refine ⟨K, hK.le.trans ?_⟩
      have hnat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    let K := Nat.find hex
    have hK_le : t ≤ (2 : ℝ) ^ K := Nat.find_spec hex
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hK_le
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hK_ne)
    have hm_lt : (2 : ℝ) ^ m < t := by
      have hmin := Nat.find_min hex (by omega : m < K)
      exact lt_of_not_ge hmin
    have hm1_le : t ≤ (2 : ℝ) ^ (m + 1) := by simpa [hm_eq] using hK_le
    refine ⟨m, fun k hk => ?_⟩
    by_contra hcon
    push Not at hcon
    apply hk
    rcases lt_or_gt_of_ne hcon.1 with hkm | hkm
    · cases k with
      | zero =>
        have hm1 : 1 ≤ m := by omega
        have h2 : (2 : ℝ) ≤ t := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
            _ ≤ t := hm_lt.le
        exact D.a_zero_eq_zero_of_two_le h2
      | succ j =>
        have hj : j + 2 ≤ m := by omega
        have hge : (2 : ℝ) ^ (j + 2) ≤ t :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hm_lt.le
        exact D.a_succ_eq_zero_of_ge j hge
    · have hkm1 : m + 2 ≤ k := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hmj : m + 1 ≤ j := by omega
      have hle : t ≤ (2 : ℝ) ^ j :=
        hm1_le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmj)
      exact D.a_succ_eq_zero_of_le j hle

private theorem dyadicProps_hasDerivAt_a (D : DyadicCutoff) (j : ℕ) (t : ℝ) :
    HasDerivAt (D.a j) (deriv (D.a j) t) t :=
  ((D.contDiff_a j).differentiable (by simp)).differentiableAt.hasDerivAt

/-- `|a_j'| ≤ 3 Ψ 2^{-j}` (Step 4). -/
private theorem dyadicProps_abs_deriv_a_le (D : DyadicCutoff) (j : ℕ) (t : ℝ) :
    |deriv (D.a j) t| ≤ 3 * D.Ψ * ((2 : ℝ) ^ j)⁻¹ := by
  have hΨ := D.Ψ_pos
  cases j with
  | zero =>
    have hfun : D.a 0 = D.ψ₀ := funext fun s => rfl
    rw [hfun, pow_zero, inv_one, mul_one]
    linarith [D.abs_deriv_le t]
  | succ m =>
    set c1 : ℝ := ((2 : ℝ) ^ (m + 1))⁻¹ with hc1
    set c2 : ℝ := ((2 : ℝ) ^ m)⁻¹ with hc2
    have hc1pos : 0 < c1 := by positivity
    have hc21 : c2 = 2 * c1 := by
      rw [hc1, hc2, pow_succ]
      field_simp
    have hfun : D.a (m + 1) = fun s => D.ψ₀ (c1 * s) - D.ψ₀ (c2 * s) := funext fun s => rfl
    have hψ : ∀ x : ℝ, HasDerivAt D.ψ₀ (deriv D.ψ₀ x) x := fun x =>
      (D.isDyadicCutoff.differentiable x).hasDerivAt
    have h1 : HasDerivAt (fun s => D.ψ₀ (c1 * s)) (deriv D.ψ₀ (c1 * t) * (c1 * 1)) t :=
      (hψ (c1 * t)).comp t ((hasDerivAt_id' t).const_mul c1)
    have h2 : HasDerivAt (fun s => D.ψ₀ (c2 * s)) (deriv D.ψ₀ (c2 * t) * (c2 * 1)) t :=
      (hψ (c2 * t)).comp t ((hasDerivAt_id' t).const_mul c2)
    have h12 := h1.fun_sub h2
    rw [hfun, h12.deriv]
    have e1 := D.abs_deriv_le (c1 * t)
    have e2 := D.abs_deriv_le (c2 * t)
    calc |deriv D.ψ₀ (c1 * t) * (c1 * 1) - deriv D.ψ₀ (c2 * t) * (c2 * 1)|
        ≤ |deriv D.ψ₀ (c1 * t) * (c1 * 1)| + |deriv D.ψ₀ (c2 * t) * (c2 * 1)| := abs_sub _ _
      _ = |deriv D.ψ₀ (c1 * t)| * c1 + |deriv D.ψ₀ (c2 * t)| * c2 := by
          rw [mul_one, mul_one, abs_mul, abs_mul, abs_of_pos hc1pos,
            abs_of_pos (show (0 : ℝ) < c2 by rw [hc21]; positivity)]
      _ ≤ D.Ψ * c1 + D.Ψ * c2 := by
          gcongr
      _ = 3 * D.Ψ * c1 := by rw [hc21]; ring

/-- Derivative of `S` as a finite sum near `t` (Step 4). -/
private theorem dyadicProps_hasDerivAt_S (D : DyadicCutoff) {K : ℕ} {t : ℝ}
    (ht : t < (2 : ℝ) ^ K) :
    HasDerivAt D.S (∑ j ∈ Finset.range (K + 1), 2 * D.a j t * deriv (D.a j) t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range (K + 1))
    (A := fun j s => (D.a j s) ^ 2)
    (fun j _ => (dyadicProps_hasDerivAt_a D j t).fun_pow 2)
  have heq : (∑ j ∈ Finset.range (K + 1),
      ((2 : ℕ) : ℝ) * D.a j t ^ (2 - 1) * deriv (D.a j) t) =
      ∑ j ∈ Finset.range (K + 1), 2 * D.a j t * deriv (D.a j) t :=
    Finset.sum_congr rfl fun j _ => by norm_num
  rw [heq] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact D.S_eq_sum_range_of_le hs.le

/-- `|p_k'(t)| ≤ 73 Ψ 2^{-k}` for every `t` (Step 4). -/
private theorem dyadicProps_abs_deriv_p_le (D : DyadicCutoff) (k : ℕ) (t : ℝ) :
    |deriv (D.p k) t| ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ := by
  have hΨ := D.Ψ_pos
  have hC : D.C_p = 73 * D.Ψ := rfl
  set B : ℝ := D.Ψ * ((2 : ℝ) ^ k)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨m, hm⟩ := dyadicProps_idx_loc D t
  obtain ⟨K0, hK0⟩ : ∃ K : ℕ, t < (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := exists_nat_gt t
    refine ⟨K, hK.trans_le ?_⟩
    have hnat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  set K := max K0 (m + 1) with hKdef
  have ht : t < (2 : ℝ) ^ K :=
    hK0.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _))
  have hS := dyadicProps_hasDerivAt_S D ht
  set S' := ∑ j ∈ Finset.range (K + 1), 2 * D.a j t * deriv (D.a j) t with hS'
  have hSpos := D.S_pos t
  have hsq := hS.sqrt hSpos.ne'
  have hcpos : 0 < Real.sqrt (D.S t) := Real.sqrt_pos.mpr hSpos
  have hp := (dyadicProps_hasDerivAt_a D k t).fun_div hsq hcpos.ne'
  have hpfun : D.p k = fun s => D.a k s / Real.sqrt (D.S s) := rfl
  rw [hpfun, hp.deriv]
  set a := D.a k t with ha
  set a' := deriv (D.a k) t with ha'
  set c := Real.sqrt (D.S t) with hc
  have hc7 : 7 / 10 ≤ c := by
    calc (7 / 10 : ℝ) = Real.sqrt ((7 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ c := Real.sqrt_le_sqrt (by nlinarith [D.half_le_S t])
  -- bounds on the pieces
  have hda : |a'| ≤ 3 * B := by
    have := dyadicProps_abs_deriv_a_le D k t
    rw [hB]; linarith
  have haS : |a| * |S'| ≤ 18 * B := by
    by_cases ha0 : a = 0
    · rw [ha0, abs_zero, zero_mul]; positivity
    · have hk := hm k ha0
      have hkm : k ≤ m + 1 := by omega
      have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (K + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]
        have : m + 1 ≤ K := le_max_right _ _
        omega
      have hS'eq : S' = 2 * D.a m t * deriv (D.a m) t +
          2 * D.a (m + 1) t * deriv (D.a (m + 1)) t := by
        rw [hS', ← Finset.sum_subset hsub, Finset.sum_pair (by omega : m ≠ m + 1)]
        intro j _ hj
        have hz : D.a j t = 0 := by
          by_contra hne
          rcases hm j hne with rfl | rfl <;> simp at hj
        rw [hz]; ring
      have hterm : ∀ j : ℕ, |2 * D.a j t * deriv (D.a j) t| ≤ 6 * D.Ψ * ((2 : ℝ) ^ j)⁻¹ := by
        intro j
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (D.a_nonneg j t)]
        have h1 := dyadicProps_abs_deriv_a_le D j t
        have h2 := D.a_le_one j t
        have h3 := D.a_nonneg j t
        have h4 := abs_nonneg (deriv (D.a j) t)
        nlinarith
      have hpow : ((2 : ℝ) ^ m)⁻¹ = 2 * ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [pow_succ]; field_simp
      have hkk : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkm)
      have hS'b : |S'| ≤ 18 * B := by
        rw [hS'eq]
        calc _ ≤ |2 * D.a m t * deriv (D.a m) t| +
              |2 * D.a (m + 1) t * deriv (D.a (m + 1)) t| := abs_add_le _ _
          _ ≤ 6 * D.Ψ * ((2 : ℝ) ^ m)⁻¹ + 6 * D.Ψ * ((2 : ℝ) ^ (m + 1))⁻¹ :=
              add_le_add (hterm m) (hterm (m + 1))
          _ = 18 * D.Ψ * ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [hpow]; ring
          _ ≤ 18 * D.Ψ * ((2 : ℝ) ^ k)⁻¹ := by gcongr
          _ = 18 * B := by rw [hB]; ring
      have haa : |a| ≤ 1 := by
        rw [ha, abs_of_nonneg (D.a_nonneg k t)]; exact D.a_le_one k t
      calc |a| * |S'| ≤ 1 * (18 * B) :=
            mul_le_mul haa hS'b (abs_nonneg _) zero_le_one
        _ = 18 * B := one_mul _
  -- the derivative formula
  set u : ℝ := c⁻¹ with hu
  have hupos : 0 < u := inv_pos.mpr hcpos
  have hu7 : u ≤ 10 / 7 := by
    rw [hu]
    calc c⁻¹ ≤ (7 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hc7
      _ = 10 / 7 := by norm_num
  have he : (a' * c - a * (S' / (2 * c))) / c ^ 2 = a' * u - a * S' * u ^ 3 / 2 := by
    rw [hu]; field_simp
  rw [he, hC]
  have h1 : |a'| * u ≤ 3 * B * (10 / 7) := mul_le_mul hda hu7 hupos.le (by positivity)
  have h2 : |a| * |S'| * u ^ 3 ≤ 18 * B * (10 / 7) ^ 3 :=
    mul_le_mul haS (pow_le_pow_left₀ hupos.le hu7 3) (by positivity) (by positivity)
  have hfin : |a' * u - a * S' * u ^ 3 / 2| ≤ |a'| * u + |a| * |S'| * u ^ 3 / 2 := by
    calc _ ≤ |a' * u| + |a * S' * u ^ 3 / 2| := abs_sub _ _
      _ = _ := by
        simp only [abs_mul, abs_div, abs_two, abs_pow, abs_of_pos hupos]
  have : D.Ψ * ((2 : ℝ) ^ k)⁻¹ = B := rfl
  calc _ ≤ |a'| * u + |a| * |S'| * u ^ 3 / 2 := hfin
    _ ≤ 3 * B * (10 / 7) + 18 * B * (10 / 7) ^ 3 / 2 := by linarith
    _ ≤ 73 * D.Ψ * ((2 : ℝ) ^ k)⁻¹ := by rw [mul_assoc 73, this]; nlinarith

/-- Lipschitz bound for `p_k` (Step 4, mean value inequality). -/
private theorem dyadicProps_lip (D : DyadicCutoff) (k : ℕ) (s t : ℝ) :
    |D.p k t - D.p k s| ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := D.p k)
    (fun x _ => ((D.contDiff_p k).differentiable (by simp)).differentiableAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact dyadicProps_abs_deriv_p_le D k x)
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using this

/-- Comparability of `x^{2t}` with `2^{2kt}` when `2^{k-1} ≤ x ≤ 2^{k+2}` (Step 6). -/
private theorem dyadicProps_rpow_bounds {x : ℝ} {k : ℕ} (hL : (2 : ℝ) ^ ((k : ℤ) - 1) ≤ x)
    (hU : x ≤ (2 : ℝ) ^ (k + 2)) (t : ℝ) :
    (16 : ℝ) ^ (-|t|) * (2 : ℝ) ^ (2 * (k : ℝ) * t) ≤ x ^ (2 * t) ∧
      x ^ (2 * t) ≤ (16 : ℝ) ^ |t| * (2 : ℝ) ^ (2 * (k : ℝ) * t) := by
  have hLpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℤ) - 1) := zpow_pos (by norm_num) _
  have hx : 0 < x := hLpos.trans_le hL
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : ((k : ℝ) - 1) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log hLpos hL
    rw [Real.log_zpow] at this
    push_cast at this
    exact this
  have hl2 : Real.log x ≤ ((k : ℝ) + 2) * Real.log 2 := by
    have := Real.log_le_log hx hU
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add, h16]
  constructor
  · apply Real.exp_le_exp.mpr
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hl1 ht, mul_nonneg ht hL2.le]
    · rw [abs_of_neg ht]
      nlinarith [mul_le_mul_of_nonpos_left hl2 ht.le]
  · apply Real.exp_le_exp.mpr
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hl2 ht]
    · rw [abs_of_neg ht]
      nlinarith [mul_le_mul_of_nonpos_left hl1 ht.le, mul_nonneg (neg_nonneg.mpr ht.le) hL2.le]

/-- [pde:lem:dyadic] Support, partition-of-unity, Lipschitz (`C_p = 73 Ψ`), smoothness, and Japanese-bracket comparability properties of the dyadic functions `a_k`, `S`, `p_k` and symbols `p_k(ξ)`. -/
theorem dyadicProps (D : DyadicCutoff) (d : ℕ) :
    (∀ k : ℕ, (∀ t : ℝ, 0 ≤ t → 0 ≤ D.a k t) ∧
      (∀ K : ℕ, ∀ t : ℝ,
        (∑ j ∈ Finset.range (K + 1), D.a j t) = D.ψ₀ (((2 : ℝ) ^ K)⁻¹ * t)) ∧
      (∀ t : ℝ, 0 ≤ t → HasSum (fun j : ℕ => D.a j t) 1)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, D.a k t ≠ 0 →
        (2 : ℝ) ^ (k - 1) < t ∧ t < (2 : ℝ) ^ (k + 1)) ∧
      (∀ t : ℝ, 2 ≤ t → D.a 0 t = 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ S_idx : Finset ℕ, S_idx.card ≤ 2 ∧ ∀ k : ℕ, D.a k t ≠ 0 → k ∈ S_idx) ∧
      (∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) ≤ D.S t ∧ D.S t ≤ 1)) ∧
    ((∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ D.p k t) ∧
      (∀ t : ℝ, 0 ≤ t → HasSum (fun k : ℕ => (D.p k t) ^ 2) 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ξ : TangentialSpace d, D.symbol d k ξ ≠ 0 →
        (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)) ∧
      (∀ ξ : TangentialSpace d, D.symbol d 0 ξ ≠ 0 → ‖ξ‖ ≤ 2) ∧
      (∀ k l : ℕ, 3 ≤ |(k : ℤ) - (l : ℤ)| →
        (∀ t : ℝ, D.p k t * D.p l t = 0) ∧
        (∀ ξ : TangentialSpace d, D.symbol d k ξ * D.symbol d l ξ = 0))) ∧
    (∀ k : ℕ,
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        |D.p k t - D.p k s| ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * |t - s|) ∧
      (∀ ξ η : TangentialSpace d,
        ‖D.symbol d k ξ - D.symbol d k η‖ ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * ‖ξ - η‖)) ∧
    (∀ k : ℕ,
      ContDiff ℝ ∞ (D.symbol d k) ∧
      HasCompactSupport (D.symbol d k) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ : TangentialSpace d, ‖iteratedFDeriv ℝ m (D.symbol d k) ξ‖ ≤ C) ∧
    (∀ k : ℕ, ∀ ξ ∈ tsupport (D.symbol d k),
      (2 : ℝ) ^ ((k : ℤ) - 1) ≤ japaneseBracket ξ ∧
      japaneseBracket ξ ≤ (2 : ℝ) ^ (k + 2) ∧
      ∀ t : ℝ,
        (16 : ℝ) ^ (-|t|) * (2 : ℝ) ^ (2 * (k : ℝ) * t) ≤ japaneseBracket ξ ^ (2 * t) ∧
        japaneseBracket ξ ^ (2 * t) ≤ (16 : ℝ) ^ |t| * (2 : ℝ) ^ (2 * (k : ℝ) * t)) := by
  -- Step 1: nonnegativity, telescoping, partition of unity.
  have step1 : ∀ k : ℕ, (∀ t : ℝ, 0 ≤ t → 0 ≤ D.a k t) ∧
      (∀ K : ℕ, ∀ t : ℝ,
        (∑ j ∈ Finset.range (K + 1), D.a j t) = D.ψ₀ (((2 : ℝ) ^ K)⁻¹ * t)) ∧
      (∀ t : ℝ, 0 ≤ t → HasSum (fun j : ℕ => D.a j t) 1) := fun k =>
    ⟨fun t _ => D.a_nonneg k t, fun K t => D.sum_a_range_succ K t,
      fun t _ => (D.summable_a t).hasSum_iff.mpr (D.tsum_a t)⟩
  -- Step 2: supports, at most two nonzero terms, `1/2 ≤ S ≤ 1`.
  have step2 : (∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, D.a k t ≠ 0 →
        (2 : ℝ) ^ (k - 1) < t ∧ t < (2 : ℝ) ^ (k + 1)) ∧
      (∀ t : ℝ, 2 ≤ t → D.a 0 t = 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ S_idx : Finset ℕ, S_idx.card ≤ 2 ∧
        ∀ k : ℕ, D.a k t ≠ 0 → k ∈ S_idx) ∧
      (∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) ≤ D.S t ∧ D.S t ≤ 1) := by
    refine ⟨fun k hk t hne => ?_, fun t ht => D.a_zero_eq_zero_of_two_le ht,
      fun t _ => ?_, fun t _ => ⟨D.half_le_S t, D.S_le_one t⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h := D.mem_Ioo_of_a_succ_ne_zero hne
      rw [Nat.add_sub_cancel]
      exact ⟨h.1, by simpa [add_assoc] using h.2⟩
    · obtain ⟨m, hm⟩ := dyadicProps_idx_loc D t
      refine ⟨{m, m + 1}, Finset.card_le_two, fun k hk => ?_⟩
      rcases hm k hk with rfl | rfl <;> simp
  -- Step 3: properties of `p_k` and of the symbols.
  have step3 : (∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ D.p k t) ∧
      (∀ t : ℝ, 0 ≤ t → HasSum (fun k : ℕ => (D.p k t) ^ 2) 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ξ : TangentialSpace d, D.symbol d k ξ ≠ 0 →
        (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)) ∧
      (∀ ξ : TangentialSpace d, D.symbol d 0 ξ ≠ 0 → ‖ξ‖ ≤ 2) ∧
      (∀ k l : ℕ, 3 ≤ |(k : ℤ) - (l : ℤ)| →
        (∀ t : ℝ, D.p k t * D.p l t = 0) ∧
        (∀ ξ : TangentialSpace d, D.symbol d k ξ * D.symbol d l ξ = 0)) := by
    refine ⟨fun k t _ => D.p_nonneg k t,
      fun t _ => (D.summable_p_sq t).hasSum_iff.mpr (D.tsum_p_sq t),
      fun k hk ξ hne => ?_, fun ξ hne => D.norm_le_two_of_symbol_zero_ne_zero hne,
      fun k l hkl => ⟨fun t => D.p_mul_p_eq_zero hkl t,
        fun ξ => D.symbol_mul_symbol_eq_zero d hkl ξ⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := D.mem_Ioo_of_symbol_succ_ne_zero hne
    rw [Nat.add_sub_cancel]
    exact ⟨h.1.le, by simpa [add_assoc] using h.2.le⟩
  -- Step 4: Lipschitz bounds.
  have step4 : ∀ k : ℕ,
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        |D.p k t - D.p k s| ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * |t - s|) ∧
      (∀ ξ η : TangentialSpace d,
        ‖D.symbol d k ξ - D.symbol d k η‖ ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * ‖ξ - η‖) := by
    intro k
    refine ⟨fun s t _ _ => dyadicProps_lip D k s t, fun ξ η => ?_⟩
    have hC0 : 0 ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ := by
      have := D.C_p_pos; positivity
    have hsym : D.symbol d k ξ - D.symbol d k η = ((D.p k ‖ξ‖ - D.p k ‖η‖ : ℝ) : ℂ) := by
      simp [DyadicCutoff.symbol, DyadicCutoff.p]
    rw [hsym, Complex.norm_real, Real.norm_eq_abs]
    calc |D.p k ‖ξ‖ - D.p k ‖η‖| ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * |‖ξ‖ - ‖η‖| :=
          dyadicProps_lip D k ‖η‖ ‖ξ‖
      _ ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * ‖ξ - η‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ξ η) hC0
  -- Step 5: smoothness, compact support, bounded derivatives.
  have step5 : ∀ k : ℕ,
      ContDiff ℝ ∞ (D.symbol d k) ∧
      HasCompactSupport (D.symbol d k) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ : TangentialSpace d, ‖iteratedFDeriv ℝ m (D.symbol d k) ξ‖ ≤ C := by
    intro k
    refine ⟨D.contDiff_symbol d k, D.hasCompactSupport_symbol d k, fun m => ?_⟩
    obtain ⟨C, hC⟩ := ((D.contDiff_symbol d k).continuous_iteratedFDeriv
      (m := m) (mod_cast le_top)).bounded_above_of_compact_support
      ((D.hasCompactSupport_symbol d k).iteratedFDeriv m)
    exact ⟨max C 0, le_max_right _ _, fun ξ => (hC ξ).trans (le_max_left _ _)⟩
  -- Step 6: Japanese bracket on the support.
  have step6 : ∀ k : ℕ, ∀ ξ ∈ tsupport (D.symbol d k),
      (2 : ℝ) ^ ((k : ℤ) - 1) ≤ japaneseBracket ξ ∧
      japaneseBracket ξ ≤ (2 : ℝ) ^ (k + 2) ∧
      ∀ t : ℝ,
        (16 : ℝ) ^ (-|t|) * (2 : ℝ) ^ (2 * (k : ℝ) * t) ≤ japaneseBracket ξ ^ (2 * t) ∧
        japaneseBracket ξ ^ (2 * t) ≤ (16 : ℝ) ^ |t| * (2 : ℝ) ^ (2 * (k : ℝ) * t) := by
    intro k ξ hξ
    have hnorm_le : ‖ξ‖ ≤ japaneseBracket ξ := by
      unfold japaneseBracket
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hone_le : 1 ≤ japaneseBracket ξ := by
      unfold japaneseBracket
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
    have hLU : (2 : ℝ) ^ ((k : ℤ) - 1) ≤ japaneseBracket ξ ∧
        japaneseBracket ξ ≤ (2 : ℝ) ^ (k + 2) := by
      cases k with
      | zero =>
        have h2 := D.norm_le_two_of_mem_tsupport_symbol_zero hξ
        refine ⟨?_, ?_⟩
        · refine le_trans ?_ hone_le
          norm_num
        · unfold japaneseBracket
          calc Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt (((2 : ℝ) ^ (0 + 2)) ^ 2) :=
                Real.sqrt_le_sqrt (by
                  norm_num
                  nlinarith [norm_nonneg ξ, h2, mul_le_mul h2 h2 (norm_nonneg ξ) (by norm_num)])
            _ = (2 : ℝ) ^ (0 + 2) := Real.sqrt_sq (by positivity)
      | succ m =>
        have h := D.mem_Icc_of_mem_tsupport_symbol_succ hξ
        refine ⟨?_, ?_⟩
        · have : (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) = (2 : ℝ) ^ m := by
            rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, zpow_natCast]
          rw [this]; exact h.1.trans hnorm_le
        · have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
          have he : (2 : ℝ) ^ (m + 1 + 2) = 2 * (2 : ℝ) ^ (m + 2) := by ring
          unfold japaneseBracket
          calc Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt (((2 : ℝ) ^ (m + 1 + 2)) ^ 2) := by
                apply Real.sqrt_le_sqrt
                rw [he]
                nlinarith [norm_nonneg ξ, h.2]
            _ = (2 : ℝ) ^ (m + 1 + 2) := Real.sqrt_sq (by positivity)
    exact ⟨hLU.1, hLU.2, dyadicProps_rpow_bounds hLU.1 hLU.2⟩
  exact ⟨step1, step2, step3, step4, step5, step6⟩

end Catlin.C87
