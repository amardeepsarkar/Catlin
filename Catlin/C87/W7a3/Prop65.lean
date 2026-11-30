import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a3.DeltaSix
import Catlin.C87.W7a3.Prop64
import Catlin.C87.W7a2.Prop53
import Catlin.C87.W7a3.DilationEquivariance
import Catlin.C87.W7a3.DilationSeparation
import Catlin.C87.W7a3.UniformFromJets
import Catlin.C87.W7a3.ThresholdReps
import Catlin.C87.W7a1.DerivBounds
import Catlin.C87.W7a1.FirstEntry

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

private theorem rpow_zero' (x : ℝ) : Real.rpow x 0 = 1 :=
  Real.rpow_zero x

private theorem rpow_one' (x : ℝ) : Real.rpow x 1 = x :=
  Real.rpow_one x

private theorem rpow_natCast' (x : ℝ) (m : ℕ) : Real.rpow x (m : ℝ) = x ^ m :=
  Real.rpow_natCast x m

private theorem rpow_nonneg' {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ Real.rpow x y :=
  Real.rpow_nonneg hx y

private theorem rpow_add' {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Real.rpow x (a + b) = Real.rpow x a * Real.rpow x b :=
  Real.rpow_add hx a b

private theorem rpow_neg' {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    Real.rpow x (-a) = (Real.rpow x a)⁻¹ :=
  Real.rpow_neg hx a

private theorem rpow_mul' {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) :
    Real.rpow (Real.rpow x a) b = Real.rpow x (a * b) :=
  (Real.rpow_mul hx a b).symm

private theorem div_rpow' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) :
    Real.rpow (x / y) a = Real.rpow x a / Real.rpow y a :=
  Real.div_rpow hx hy a

private theorem inv_rpow' {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    Real.rpow x⁻¹ a = (Real.rpow x a)⁻¹ :=
  Real.inv_rpow hx a

private theorem mul_rpow' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) :
    Real.rpow (x * y) a = Real.rpow x a * Real.rpow y a :=
  Real.mul_rpow hx hy

private noncomputable def cstarFn (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ C

private theorem cstarFn_mono (C : ℕ → ℝ) : Monotone (cstarFn C) := by
  intro a b hab
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact Finset.le_sup' C (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans hab))

private theorem cstarFn_congr {C₁ C₂ : ℕ → ℝ} {N : ℕ}
    (h : ∀ k : ℕ, k ≤ N → C₁ k = C₂ k) :
    cstarFn C₁ N = cstarFn C₂ N := by
  unfold cstarFn
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₂ hk
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [← h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₁ hk

private noncomputable def mScaleFn (n T : ℕ) (C : ℕ → ℝ) : ℝ :=
  mOfBstar (cstarFn C T + (n : ℝ) + 2)

private theorem mScaleFn_congr {n T : ℕ} {C₁ C₂ : ℕ → ℝ}
    (h : ∀ k : ℕ, k ≤ T → C₁ k = C₂ k) :
    mScaleFn n T C₁ = mScaleFn n T C₂ := by
  simp [mScaleFn, cstarFn_congr h]

private noncomputable def prop64K : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
  Classical.choose Prop64

private noncomputable def kBaseFn (n T : ℕ) (c_viii C_x : ℝ) (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  if 0 < mScaleFn n T C then
    (mScaleFn n T C)⁻¹ *
      max (max 0 (cstarFn C m + (n : ℝ) + 2))
        ((Finset.Iic T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩
          (prop64K n T c_viii C_x C))
  else 0

private theorem kBaseFn_nonneg (n T : ℕ) (c_viii C_x : ℝ) (C : ℕ → ℝ) (m : ℕ) :
    0 ≤ kBaseFn n T c_viii C_x C m := by
  unfold kBaseFn
  split_ifs with hm
  · exact mul_nonneg (inv_nonneg.mpr hm.le)
      (le_trans (le_refl 0) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · exact le_rfl

private theorem kBaseFn_mono (n T : ℕ) (c_viii C_x : ℝ) (C : ℕ → ℝ) :
    Monotone (kBaseFn n T c_viii C_x C) := by
  intro a b hab
  unfold kBaseFn
  split_ifs with hm
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm.le)
    exact max_le_max (max_le_max le_rfl (by linarith [cstarFn_mono C hab])) le_rfl
  · exact le_rfl

private theorem kBaseFn_congr {n T m : ℕ} {c_viii C_x : ℝ} {C₁ C₂ : ℕ → ℝ}
    (h : ∀ k : ℕ, k ≤ max m (T + n * (T + 2)) → C₁ k = C₂ k) :
    kBaseFn n T c_viii C_x C₁ m = kBaseFn n T c_viii C_x C₂ m := by
  have hm_eq : mScaleFn n T C₁ = mScaleFn n T C₂ :=
    mScaleFn_congr fun k hk => h k (le_trans hk (le_trans (Nat.le_add_right T _) (le_max_right _ _)))
  have hcs_eq : cstarFn C₁ m = cstarFn C₂ m :=
    cstarFn_congr fun k hk => h k (hk.trans (le_max_left _ _))
  have h64_eq : ∀ j ∈ Finset.Iic T,
      prop64K n T c_viii C_x C₁ j = prop64K n T c_viii C_x C₂ j := by
    intro j hj
    have hjT : j ≤ T := Finset.mem_Iic.mp hj
    exact (Classical.choose_spec Prop64).2.1 n T j c_viii C_x fun k hk =>
      h k (le_trans hk (le_trans (Nat.add_le_add_right hjT _) (le_max_right _ _)))
  have hsup_eq :
      (Finset.Iic T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ (prop64K n T c_viii C_x C₁) =
      (Finset.Iic T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ (prop64K n T c_viii C_x C₂) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [h64_eq j hj]
      exact Finset.le_sup' (prop64K n T c_viii C_x C₂) hj
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [← h64_eq j hj]
      exact Finset.le_sup' (prop64K n T c_viii C_x C₁) hj
  simp only [kBaseFn, hm_eq, hcs_eq, hsup_eq]

private noncomputable def kPrimeFn (n T : ℕ) (R c_viii C_x : ℝ) (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ R then
    max (kBaseFn n T c_viii C_x C N)
      (kBaseFn n T c_viii C_x C T * Real.exp (2 * (n : ℝ) * R) +
        (2 * (n : ℝ)) ^ (T + 1) * kBaseFn n T c_viii C_x C (T + 1) * R ^ (T + 1))
  else 0

private theorem kPrimeFn_nonneg (n T : ℕ) (R c_viii C_x : ℝ) (C : ℕ → ℝ) (N : ℕ) :
    0 ≤ kPrimeFn n T R c_viii C_x C N := by
  unfold kPrimeFn
  split_ifs with hR
  · exact le_trans (kBaseFn_nonneg n T c_viii C_x C N) (le_max_left _ _)
  · exact le_rfl

private theorem kPrimeFn_congr (n T N : ℕ) (R c_viii C_x : ℝ) {C₁ C₂ : ℕ → ℝ}
    (h : ∀ k : ℕ, k ≤ max N (T + 1 + n * (T + 2)) → C₁ k = C₂ k) :
    kPrimeFn n T R c_viii C_x C₁ N = kPrimeFn n T R c_viii C_x C₂ N := by
  have hN : kBaseFn n T c_viii C_x C₁ N = kBaseFn n T c_viii C_x C₂ N :=
    kBaseFn_congr fun k hk => h k (by
      rcases le_max_iff.mp hk with hkN | hkT
      · exact hkN.trans (le_max_left _ _)
      · exact hkT.trans (le_trans (by omega) (le_max_right _ _)))
  have hT : kBaseFn n T c_viii C_x C₁ T = kBaseFn n T c_viii C_x C₂ T :=
    kBaseFn_congr fun k hk => h k (by
      rcases le_max_iff.mp hk with hkT | hkT2
      · exact hkT.trans (le_trans (by omega) (le_max_right _ _))
      · exact hkT2.trans (le_trans (by omega) (le_max_right _ _)))
  have hT1 : kBaseFn n T c_viii C_x C₁ (T + 1) = kBaseFn n T c_viii C_x C₂ (T + 1) :=
    kBaseFn_congr fun k hk => h k (by
      rcases le_max_iff.mp hk with hkT1 | hkT2
      · exact hkT1.trans (le_trans (by omega) (le_max_right _ _))
      · exact hkT2.trans (le_trans (by omega) (le_max_right _ _)))
  simp only [kPrimeFn, hN, hT, hT1]

private theorem listRecip_append_singleton_lt {n : ℕ} (Λ : _root_.List ℝ) (lam : ℝ)
    {k : Fin n} (hk : k.val < Λ.length) :
    listRecip n (Λ ++ [lam]) k = listRecip n Λ k := by
  have hk' : k.val < (Λ ++ [lam]).length := by simp; omega
  rw [listRecip_of_lt (Λ ++ [lam]) hk', listRecip_of_lt Λ hk, _root_.List.getElem_append_left hk]

private theorem listRecip_append_singleton_ge {n : ℕ} (Λ : _root_.List ℝ) (lam : ℝ)
    {k : Fin n} (hk : Λ.length ≤ k.val) :
    listRecip n (Λ ++ [lam]) k = 1 / lam := by
  have hne : Λ ++ [lam] ≠ [] := by simp
  by_cases hkeq : k.val = Λ.length
  · have hk' : k.val < (Λ ++ [lam]).length := by simp [hkeq]
    rw [listRecip_of_lt (Λ ++ [lam]) hk', _root_.List.getElem_append_right hk]
    simp [hkeq, one_div]
  · have hk' : (Λ ++ [lam]).length ≤ k.val := by simp; omega
    rw [listRecip_of_ge (Λ ++ [lam]) hne hk', _root_.List.getLast_append_singleton, one_div]

private theorem rpow_ratio_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    Real.rpow b (-x + y) * Real.rpow a (x - y) = Real.rpow (a / b) (x - y) := by
  have hneg : -x + y = -(x - y) := by ring
  rw [hneg, rpow_neg' hb.le, div_rpow' ha.le hb.le]
  ring

private theorem headWt_lt_one_imp_zero {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (hlen : 0 < Λ.length) {ν : Fin n → ℕ} (hν : headWt Λ ν < 1) :
    ∀ h0 : 0 < n, ν ⟨0, h0⟩ = 0 := by
  intro h0
  have hΛ0 : Λ[0]'hlen = 1 := hΛ.2.2.1 hlen
  have hterm_le : (ν ⟨0, h0⟩ : ℝ) / Λ[0]'hlen ≤ headWt Λ ν := by
    unfold headWt
    have := Finset.single_le_sum (f := fun i : Fin n =>
      if h : i.val < Λ.length then (ν i : ℝ) / Λ[i.val] else 0)
      (fun i _ => by
        by_cases hi : i.val < Λ.length
        · simp only [hi, ↓reduceDIte]
          exact div_nonneg (Nat.cast_nonneg _) (entry_pos_of_mem_GammaPrime hΛ i.val hi).le
        · simp [hi])
      (Finset.mem_univ ⟨0, h0⟩)
    simpa [hlen] using this
  rw [hΛ0, div_one] at hterm_le
  have hlt1 : (ν ⟨0, h0⟩ : ℝ) < 1 := lt_of_le_of_lt hterm_le hν
  have hnat : ν ⟨0, h0⟩ < 1 := by exact_mod_cast hlt1
  omega

private theorem sec5_a_nonneg' {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (ν : Fin n → ℕ) : 0 ≤ H.a ν := by
  unfold Sec5Standing.a headWt
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i.val < H.Λ.length
  · simp only [hi, ↓reduceDIte]
    exact div_nonneg (Nat.cast_nonneg _) (entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi).le
  · simp [hi]

private theorem sec5_midxAbs_div_T_le' {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (ν : Fin n → ℕ) :
    (midxAbs ν : ℝ) / (S.T : ℝ) ≤ H.a ν + (H.b ν : ℝ) / (S.T : ℝ) := by
  unfold midxAbs Sec5Standing.a headWt Sec5Standing.b tailAbs
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.val < v
  · have hi_len : i.val < H.Λ.length := by rw [H.cl_i_len]; exact hi
    have hnot : ¬ v ≤ i.val := Nat.not_le_of_lt hi
    simp only [hi_len, ↓reduceDIte, hnot, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
    have hlam_pos : 0 < H.Λ[i.val]'hi_len := entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi_len
    have hlam_le_T : H.Λ[i.val]'hi_len ≤ (S.T : ℝ) := by
      rcases Nat.eq_zero_or_pos i.val with h0 | hipos
      · have h0' : H.Λ[0]'(by rw [H.cl_i_len]; exact H.one_le_v) = 1 := H.lam_first_eq_one
        have heq : H.Λ[i.val]'hi_len = 1 := by simpa [h0] using h0'
        rw [heq]
        exact_mod_cast S.one_le_T
      · exact (H.cl_i_mem.2.2.2.1 i.val hi_len hipos).2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlam_pos hlam_le_T
  · have hnot : ¬ i.val < H.Λ.length := by rw [H.cl_i_len]; exact hi
    have hle : v ≤ i.val := Nat.le_of_not_lt hi
    simp [hnot, hle]

private theorem low_midxAbs_lt_T {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {t lam_star : ℝ} (ht : t ≤ 1) (ν : Fin n → ℕ)
    (hlow : ¬ (t ≤ H.a ν + (H.b ν : ℝ) / (S.T : ℝ) ∨
      t < H.a ν + (H.b ν : ℝ) / lam_star)) :
    midxAbs ν < S.T := by
  have hlt : H.a ν + (H.b ν : ℝ) / (S.T : ℝ) < t :=
    lt_of_not_ge fun hge => hlow (Or.inl hge)
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hdiv : (midxAbs ν : ℝ) / (S.T : ℝ) < 1 :=
    lt_of_le_of_lt (sec5_midxAbs_div_T_le' H ν) (lt_of_lt_of_le hlt ht)
  have hcast : (midxAbs ν : ℝ) < (S.T : ℝ) := (div_lt_one hT_pos).mp hdiv
  exact_mod_cast hcast

private theorem cplx_two_re_eq' {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => 2 * (w k).re) = fun w : Cn n => w k + conj (w k) := by
  funext w
  apply Complex.ext
  · simp [cplx]; ring
  · simp [cplx]

private theorem cplx_norm_sq_eq' {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => ‖w k‖ ^ 2) = fun w : Cn n => w k * conj (w k) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem contDiff_coord' {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => w k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem contDiff_conj_coord' {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => conj (w k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord' k)

private theorem contDiff_two_re_coord' {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w k).re)) := by
  rw [cplx_two_re_eq']
  exact (contDiff_coord' k).add (contDiff_conj_coord' k)

private theorem contDiff_norm_sq_coord' {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w k‖ ^ 2)) := by
  rw [cplx_norm_sq_eq']
  exact (contDiff_coord' k).mul (contDiff_conj_coord' k)

private theorem exists_add_single_of_ne_zero' {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α = α' + Pi.single j 1 := by
  have hex : ∃ j : Fin n, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun i => if i = j then α i - 1 else α i, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    omega
  · simp [Pi.add_apply, hij]

private theorem wirt_zero_fn' {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 := by
  have h := wirtDir_const_mul (fun j : Fin n => (Cn.e j : Cn n)) α β 0 (fun _ : Cn n => (1 : ℂ))
  simpa [wirt] using h

private theorem wirt_const_eq' {n : ℕ} (α β : Fin n → ℕ) (c : ℂ) (z : Cn n) :
    wirt α β (fun _ : Cn n => c) z = if α = 0 ∧ β = 0 then c else 0 := by
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · subst hα; subst hβ; simp [wirt_zero]
    · obtain ⟨j, β', hβeq⟩ := exists_add_single_of_ne_zero' hβ
      have h0 : wirt α β (fun _ : Cn n => c) z = 0 := by
        rw [hβeq, ← wirt_dzbar j α β' (SmoothNear.const c z)]
        have hdzb : dzbar j (fun _ : Cn n => c) = fun _ => 0 :=
          funext fun w => dzbarDir_const (Cn.e j) c w
        rw [hdzb, wirt_zero_fn']
      simp [hβ, h0]
  · obtain ⟨j, α', hαeq⟩ := exists_add_single_of_ne_zero' hα
    have h0 : wirt α β (fun _ : Cn n => c) z = 0 := by
      rw [hαeq, ← wirt_dz j α' β (SmoothNear.const c z)]
      have hdz : dz j (fun _ : Cn n => c) = fun _ => 0 :=
        funext fun w => dzDir_const (Cn.e j) c w
      rw [hdz, wirt_zero_fn']
    simp [hα, h0]

private theorem wirt_coord_eq' {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z =
      if β = 0 then (if α = 0 then z k else if α = Pi.single k 1 then 1 else 0) else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = 0
    · subst hα; simp [wirt_zero]
    · obtain ⟨j, α', hαeq⟩ := exists_add_single_of_ne_zero' hα
      have hw : wirt α 0 (fun w : Cn n => w k) z =
          if α' = 0 then (if k = j then (1 : ℂ) else 0) else 0 := by
        rw [hαeq, ← wirt_dz j α' 0 (SmoothNear.of_contDiff (contDiff_coord' k) z)]
        have hdz : dz j (fun w : Cn n => w k) = fun _ => if k = j then (1 : ℂ) else 0 :=
          funext fun w => dz_coord j k w
        rw [hdz, wirt_const_eq']
        simp
      by_cases hα' : α' = 0
      · subst hα'
        simp only [zero_add] at hαeq
        by_cases hkj : k = j
        · subst hkj; rw [hw]; simp [hαeq]
        · have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := by
            intro hpk
            have hval := congrFun hpk k
            simp [Pi.single_eq_of_ne hkj] at hval
          rw [hw]; simp [hαeq, hkj, hne]
      · have hne : α' + Pi.single j 1 ≠ Pi.single k 1 := by
          obtain ⟨i, α'', hi⟩ := exists_add_single_of_ne_zero' hα'
          have hi0 : α' i ≠ 0 := by
            have := congrFun hi i
            simp at this
            omega
          intro hpk
          have hi_eq := congrFun hpk i
          have hj_eq := congrFun hpk j
          simp only [Pi.add_apply] at hi_eq hj_eq
          by_cases hij : i = j
          · subst hij
            by_cases hik : i = k
            · subst hik; simp at hj_eq; omega
            · simp [Pi.single_eq_of_ne hik] at hj_eq
          · by_cases hik : i = k
            · subst hik; simp [Pi.single_eq_of_ne (Ne.symm hij)] at hj_eq
            · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hi_eq
              exact hi0 hi_eq
        rw [hw]; simp [hαeq, hα', hne]
  · obtain ⟨j, β', hβeq⟩ := exists_add_single_of_ne_zero' hβ
    have h0 : wirt α β (fun w : Cn n => w k) z = 0 := by
      rw [hβeq, ← wirt_dzbar j α β' (SmoothNear.of_contDiff (contDiff_coord' k) z)]
      have hdzb : dzbar j (fun w : Cn n => w k) = fun _ => 0 :=
        funext fun w => dzbar_coord j k w
      rw [hdzb, wirt_zero_fn']
    simp [hβ, h0]

private theorem norm_wirt_coord_le_R {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {R : ℝ} (hR : 1 ≤ R) {w : Cn n} (hw : w ∈ polydiscR n R) :
    ‖wirt α β (fun u : Cn n => u k) w‖ ≤ R := by
  rw [wirt_coord_eq']
  split_ifs
  · exact (hw k).le
  · simp [hR]
  · simp; linarith
  · simp; linarith

private theorem norm_wirt_conj_coord_le_R {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {R : ℝ} (hR : 1 ≤ R) {w : Cn n} (hw : w ∈ polydiscR n R) :
    ‖wirt α β (fun u : Cn n => conj (u k)) w‖ ≤ R := by
  rw [wirt_conj α β (SmoothNear.of_contDiff (contDiff_coord' k) w), Complex.norm_conj]
  exact norm_wirt_coord_le_R β α k hR hw

private theorem norm_wirt_two_re_coord_le_R {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {R : ℝ} (hR : 1 ≤ R) {w : Cn n} (hw : w ∈ polydiscR n R) :
    ‖wirt α β (cplx (fun u : Cn n => 2 * (u k).re)) w‖ ≤ 2 * R := by
  rw [cplx_two_re_eq']
  change ‖wirt α β ((fun u : Cn n => u k) + (fun u : Cn n => conj (u k))) w‖ ≤ 2 * R
  rw [wirt_add α β (SmoothNear.of_contDiff (contDiff_coord' k) w)
    (SmoothNear.of_contDiff (contDiff_conj_coord' k) w)]
  have h1 := norm_wirt_coord_le_R α β k hR hw
  have h2 := norm_wirt_conj_coord_le_R α β k hR hw
  exact (norm_add_le _ _).trans (by linarith)

private theorem norm_wirt_norm_sq_coord_le_R {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {R : ℝ} (hR : 1 ≤ R) {w : Cn n} (hw : w ∈ polydiscR n R) :
    ‖wirt α β (cplx (fun u : Cn n => ‖u k‖ ^ 2)) w‖ ≤ R ^ 2 := by
  rw [cplx_norm_sq_eq']
  change ‖wirt α β ((fun u : Cn n => u k) * (fun u : Cn n => conj (u k))) w‖ ≤ R ^ 2
  rw [wirt_mul α β (SmoothNear.of_contDiff (contDiff_coord' k) w)
    (SmoothNear.of_contDiff (contDiff_conj_coord' k) w)]
  have hprod :
      (∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν (fun u : Cn n => u k) w *
          wirt (α - μ) (β - ν) (fun u : Cn n => conj (u k)) w) =
        wirt α 0 (fun u : Cn n => u k) w *
          wirt 0 β (fun u : Cn n => conj (u k)) w := by
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro ν _ hν
        rw [show wirt α ν (fun u : Cn n => u k) w = 0 by simp [wirt_coord_eq', hν]]
        ring
      · intro h0
        exact False.elim (h0 (Finset.mem_Iic.mpr fun _ => Nat.zero_le _))
    · intro μ hμ hμα
      have hsub_ne : α - μ ≠ 0 := by
        intro hsub
        have hle : μ ≤ α := Finset.mem_Iic.mp hμ
        apply hμα
        funext i
        have hi1 : μ i ≤ α i := hle i
        have hi2 : α i - μ i = 0 := congrFun hsub i
        omega
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hconj0 : wirt (α - μ) (β - ν) (fun u : Cn n => conj (u k)) w = 0 := by
        rw [wirt_conj (α - μ) (β - ν) (SmoothNear.of_contDiff (contDiff_coord' k) w)]
        simp [wirt_coord_eq', hsub_ne]
      rw [hconj0]
      ring
    · intro hα
      exact False.elim (hα (Finset.mem_Iic.mpr le_rfl))
  rw [hprod, norm_mul]
  calc ‖wirt α 0 (fun u : Cn n => u k) w‖ * ‖wirt 0 β (fun u : Cn n => conj (u k)) w‖
      ≤ R * R := mul_le_mul (norm_wirt_coord_le_R α 0 k hR hw)
          (norm_wirt_conj_coord_le_R 0 β k hR hw) (norm_nonneg _) (by linarith)
    _ = R ^ 2 := by ring

private noncomputable def termSq' {n : ℕ} (p : ℕ) (k : Fin n) (w : Cn n) : ℂ :=
  if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun u : Cn n => ‖u k‖ ^ 2) w else 0

private theorem contDiff_termSq' {n : ℕ} (p : ℕ) (k : Fin n) :
    ContDiff ℝ ∞ (termSq' p k) := by
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · have heq : termSq' p k = cplx (fun u : Cn n => ‖u k‖ ^ 2) :=
      funext fun w => by simp [termSq', hk]
    rw [heq]
    exact contDiff_norm_sq_coord' k
  · have heq : termSq' p k = fun _ => 0 :=
      funext fun w => by simp [termSq', hk]
    rw [heq]
    exact contDiff_const

private theorem norm_wirt_termSq_le_R {n : ℕ} (p : ℕ) (α β : Fin n → ℕ) (k : Fin n)
    {R : ℝ} (hR : 1 ≤ R) {w : Cn n} (hw : w ∈ polydiscR n R) :
    ‖wirt α β (termSq' p k) w‖ ≤ R ^ 2 := by
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · have heq : termSq' p k = cplx (fun u : Cn n => ‖u k‖ ^ 2) :=
      funext fun w => by simp [termSq', hk]
    rw [heq]
    exact norm_wirt_norm_sq_coord_le_R α β k hR hw
  · have heq : termSq' p k = fun _ => 0 :=
      funext fun w => by simp [termSq', hk]
    rw [heq, wirt_zero_fn']
    simpa using sq_nonneg R

private theorem word_map_rpow_prod {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {Λ : _root_.List ℝ} (k : Fin n) (p : ℕ)
    (hk : k.val < Λ.length)
    (u : C84.Word n) (hu : ∀ x ∈ u, p + 1 ≤ x.1.val ∧ x.1 ≤ k) :
    (u.map fun x => Real.rpow γ (listRecip n Λ x.1)).prod =
      Real.rpow γ (∑ μ : Fin n,
        if p + 1 ≤ μ.val ∧ μ ≤ k then (C84.Word.countIdx u μ : ℝ) / Λ.getD μ.val 0 else 0) := by
  induction u with
  | nil =>
    simp [C84.Word.countIdx]
  | cons a t ih =>
    rcases a with ⟨j, b⟩
    have ha : p + 1 ≤ j.val ∧ j ≤ k := hu (j, b) (by simp)
    have ht : ∀ x ∈ t, p + 1 ≤ x.1.val ∧ x.1 ≤ k := fun x hx => hu x (by simp [hx])
    have ih_t := ih ht
    have hcount : ∀ μ : Fin n,
        C84.Word.countIdx ((j, b) :: t) μ =
          C84.Word.countIdx t μ + (if μ = j then 1 else 0) := by
      intro μ
      by_cases hμ : μ = j
      · subst hμ; simp [C84.Word.countIdx, Nat.add_comm]
      · have hne : j ≠ μ := Ne.symm hμ
        simp [C84.Word.countIdx, hμ, hne]
    have hsum_eq :
        (∑ μ : Fin n,
          if p + 1 ≤ μ.val ∧ μ ≤ k then
            (C84.Word.countIdx ((j, b) :: t) μ : ℝ) / Λ.getD μ.val 0
          else 0) =
        (∑ μ : Fin n,
          if p + 1 ≤ μ.val ∧ μ ≤ k then
            (C84.Word.countIdx t μ : ℝ) / Λ.getD μ.val 0
          else 0) +
        (1 : ℝ) / Λ.getD j.val 0 := by
      have hterm : ∀ μ : Fin n,
          (if p + 1 ≤ μ.val ∧ μ ≤ k then
            (C84.Word.countIdx ((j, b) :: t) μ : ℝ) / Λ.getD μ.val 0
          else 0) =
          (if p + 1 ≤ μ.val ∧ μ ≤ k then
            (C84.Word.countIdx t μ : ℝ) / Λ.getD μ.val 0
          else 0) +
          (if μ = j then (1 : ℝ) / Λ.getD j.val 0 else 0) := by
        intro μ
        rw [hcount μ]
        by_cases hcond : p + 1 ≤ μ.val ∧ μ ≤ k
        · by_cases hμ : μ = j
          · subst hμ; simp [hcond, add_div]
          · simp [hcond, hμ]
        · have hμ : μ ≠ j := fun h => hcond (h ▸ ha)
          simp [hμ]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro μ _ hμ; simp [hμ]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hj_len : j.val < Λ.length := Nat.lt_of_le_of_lt ha.2 hk
    have hrecip_j : listRecip n Λ j = (1 : ℝ) / Λ.getD j.val 0 := by
      rw [listRecip_of_lt Λ hj_len]
      simp [hj_len, one_div]
    rw [_root_.List.map_cons, _root_.List.prod_cons, ih_t, hsum_eq, rpow_add' hγ, hrecip_j,
      mul_comm]

private theorem realPartChoice_real_mul (b : Bool) (a : ℝ) (z : ℂ) :
    C84.realPartChoice b ((a : ℂ) * z) = a * C84.realPartChoice b z := by
  cases b <;> simp [C84.realPartChoice]

/-- [c87:prop:6.5] Anisotropic dilation at scale `γ = (δ')^{T^{n-1}}` producing the rescaled system `ℬ'_v = {s_1, s_{p+2}, …, s_v; L'_2, …, L'_v}` on `R · 𝔻ⁿ` with origin jet bounds `(6.28)`–`(6.29)`, uniform derivative bounds `(6.25)`/`(6.27)`, structural clauses of Definition 4.1, and `‖D^{ᾱ} D̄^{β̄} s_1(0)‖ = 1` (Catlin 1987, (6.15)–(6.29) and Proposition 6.5, pp. 168–171). -/
theorem Prop65 :
    ∃ (K64 : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ)
      (K' : ℕ → ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ),
      (∀ n T c_viii C_x C N, 0 ≤ K64 n T c_viii C_x C N) ∧
      (∀ (n T N : ℕ) (c_viii C_x : ℝ) {C₁ C₂ : ℕ → ℝ},
        (∀ k : ℕ, k ≤ N + n * (T + 2) → C₁ k = C₂ k) →
        K64 n T c_viii C_x C₁ N = K64 n T c_viii C_x C₂ N) ∧
      (∀ n T R c_viii C_x C N, 0 ≤ K' n T R c_viii C_x C N) ∧
      (∀ (n T N : ℕ) (R c_viii C_x : ℝ) {C₁ C₂ : ℕ → ℝ},
        (∀ k : ℕ, k ≤ max N (T + 1 + n * (T + 2)) → C₁ k = C₂ k) →
        K' n T R c_viii C_x C₁ N = K' n T R c_viii C_x C₂ N) ∧
      ∀ ⦃n : ℕ⦄ {S : StandingData n} {B : BoundDatum} {p v : ℕ}
        (H : Sec5Standing S B p v),
        S.δ₀ ≤ H.deltaSix →
        ∀ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
          IsLeast
            {i : Fin H.candCount |
              ∃ hi : i.val + 1 < H.candCount,
                ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
            i₀ →
          let lam_star : ℝ := H.candLam i₀
          let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
          let Λ_next : _root_.List ℝ := H.Λ ++ [lam_star]
          let δ'' : ℝ := S.delta Λ_next
          let δ' : ℝ := S.delta (H.Λ ++ [lam_succ])
          ∀ (αBar βBar : Fin n → ℕ),
            (αBar, βBar) ∈ H.Fset lam_star →
            (∀ σ ∈ Set.Icc δ'' δ',
              H.DReal σ =
                Real.rpow σ (1 / lam_star) *
                  Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ)))) →
            ∀ {R : ℝ}, 1 ≤ R → R * Real.rpow S.δ₀ (1 / (S.T : ℝ)) < 1 →
              let γ : ℝ := δ' ^ (S.T ^ (n - 1))
              let e : Fin n → ℝ := scaleVec n H.Λ γ (H.DReal γ)
              let Φ : Cn n → Cn n := fun w => Cn.mk fun k => (e k : ℂ) * w k
              let s : Fin n → Cn n → ℝ := fun i w =>
                Real.rpow γ (-listRecip n H.Λ i) * H.rSys i (Φ w)
              let L' : Fin n → VField n := fun i =>
                VField.ofCoeff fun k w =>
                  ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) *
                    (H.L i).coeff k (Φ w)
              let W : (Fin n → ℕ) → ℝ := fun ν => H.a ν + (H.b ν : ℝ) / lam_star
              let K'_seq : ℕ → ℝ := K' n S.T R B.c_viii B.C_x B.C
              let C' : ℕ → ℝ := fun k => K'_seq k + (n : ℝ) * R ^ 2 + 2 * R + 2
              (δ'' ≤ γ ∧
                γ ≤ δ' ∧
                Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) ∧
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ContDiffOn ℝ ∞ (s i) (polydiscR n R)) ∧
                (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                  ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R))) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β (cplx (s i)) 0‖ ≤
                    K64 n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β))) ∧
              (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β ((L' i).coeff k) 0‖ ≤
                    K64 n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ)
                        (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β))) ∧
              ((∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β (cplx (s i)) w‖ ≤ K'_seq (midxAbs α + midxAbs β)) ∧
                (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β ((L' i).coeff k) w‖ ≤ K'_seq (midxAbs α + midxAbs β))) ∧
              ((H.Λ.length = v ∧
                  H.Λ ∈ GammaPrime n S.q S.T ∧
                  ∀ (i : ℕ) (hi : i < H.Λ.length), 1 ≤ i → i ≤ p → H.Λ[i]'hi = 2) ∧
                (∃ R₁' : Cn n → ℝ,
                  ContDiffOn ℝ ∞ R₁' (polydiscR n R) ∧
                  R₁' 0 = 0 ∧
                  fderiv ℝ R₁' 0 = 0 ∧
                  (∀ w ∈ polydiscR n R,
                    s ⟨0, S.n_pos⟩ w =
                      2 * (w ⟨0, S.n_pos⟩).re +
                        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) +
                        R₁' w) ∧
                  (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
                    wirt α 0 (cplx R₁') 0 = 0) ∧
                  (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                    dz j (dzbar j (cplx R₁')) 0 = 0) ∧
                  (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
                    midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
                    wirt α 0 (dzbar j (cplx R₁')) 0 = 0) ∧
                  (∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β (cplx R₁') w‖ ≤ C' (midxAbs α + midxAbs β))) ∧
                (∃ Rk' : Fin n → Cn n → ℝ,
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ContDiffOn ℝ ∞ (Rk' k) (polydiscR n R)) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                    s k w = 2 * (w k).re + Rk' k w) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
                      (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk' k)) 0 = 0) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    dz k (cplx (Rk' k)) 0 = 0) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                      ‖wirt α β (cplx (Rk' k)) w‖ ≤ C' (midxAbs α + midxAbs β))) ∧
                (∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β ((L' k).coeff i) w‖ ≤ C' (midxAbs α + midxAbs β)) ∧
                ((∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ w ∈ polydiscR n R,
                    B.c_viii ≤
                      (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                        (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ∧
                    (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                      (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ≤ B.C_viii) ∧
                  (∀ w ∈ polydiscR n R,
                    B.c_viii ≤ ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ∧
                    ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ≤ B.C_viii)) ∧
                ((∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
                    ∀ w ∈ polydiscR n R, (L' i).apply (cplx (s k)) w = 0) ∧
                  (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
                    ∀ w ∈ polydiscR n R,
                      CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                        (CVField.ofHol (L' i)) (CVField.ofBar (L' j)) w = 0)) ∧
                ((∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (H.w k).length) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    (H.w k).IsRangeWord (p + 1) k.val) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (H.w k).IsOrdered) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    1 ≤ (H.w k).countIdx k ∧
                    (∑ μ : Fin n,
                      if p + 1 ≤ μ.val ∧ μ ≤ k then
                        ((H.w k).countIdx μ : ℝ) / H.Λ.getD μ.val 0
                      else 0) = 1) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    B.c_xi ≤
                      ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                        (C84.Word.realize L' (H.w k)) 0‖ ∧
                    ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                      (C84.Word.realize L' (H.w k)) 0‖ ≤ B.C_xi) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                    s k w =
                      C84.realPartChoice (H.useIm k)
                        (C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                          (C84.Word.realize L' (H.w k).tail) w)))) ∧
              ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1 := by
  refine ⟨prop64K, kPrimeFn, (Classical.choose_spec Prop64).1,
    (Classical.choose_spec Prop64).2.1, kPrimeFn_nonneg, kPrimeFn_congr, ?_⟩
  intro n S B p v H hδ₀ i₀ hi_succ hi₀ lam_star lam_succ Λ_next δ'' δ'
    αBar βBar hF hDReal_eq R hR hRδ γ e Φ s L' W K'_seq C'
  have hδ₅₁ : S.δ₀ ≤ H.deltaFiveOne :=
    hδ₀.trans (deltaSix_le_deltaFiveOne n S.q S.T B)
  obtain ⟨i₀', hi_succ', hi₀', h53_1, h53_2, _, αBar', βBar', h53_456, h53_7⟩ :=
    Prop53 H hδ₅₁
  have hi₀_eq : i₀' = i₀ := le_antisymm (hi₀'.2 hi₀.1) (hi₀.2 hi₀'.1)
  subst i₀'
  have hΛ_len_pos : 0 < H.Λ.length := by rw [H.cl_i_len]; exact H.one_le_v
  have hδ''_pos : 0 < δ'' := h53_2.1
  have hδ'_pos : 0 < δ' := S.delta_pos _
  have hδ'_le_δ₀ : δ' ≤ S.δ₀ := S.delta_le_δ₀ _
  have hδ'_lt_one : δ' < 1 := S.delta_lt_one _
  have hlam_pos : 0 < lam_star :=
    lt_of_lt_of_le (by norm_num) ((two_le_tildeLam H.Λ).trans h53_1.1)
  have hlam_le_T : lam_star ≤ (S.T : ℝ) :=
    h53_1.2.1.trans (by exact_mod_cast H.T0_add_v_lt_T.le)
  have hδ''_le_γ : δ'' ≤ γ := by
    have hexp : S.T ^ (n - 1) ≤ deltaExpBase S.T n :=
      Nat.pow_le_pow_right S.one_le_T (by omega)
    exact h53_2.2.1.trans (pow_le_pow_of_le_one hδ'_pos.le hδ'_lt_one.le hexp)
  have hγ_le_δ' : γ ≤ δ' := by
    have hexp : 1 ≤ S.T ^ (n - 1) := Nat.one_le_pow (n - 1) S.T S.one_le_T
    calc γ = δ' ^ (S.T ^ (n - 1)) := rfl
      _ ≤ δ' ^ 1 := pow_le_pow_of_le_one hδ'_pos.le hδ'_lt_one.le hexp
      _ = δ' := pow_one δ'
  have hγ_pos : 0 < γ := pow_pos hδ'_pos _
  have hγ_lt_one : γ < 1 := lt_of_le_of_lt hγ_le_δ' hδ'_lt_one
  have hγ_Icc : γ ∈ Set.Icc δ'' δ' := ⟨hδ''_le_γ, hγ_le_δ'⟩
  have hδ''_Icc : δ'' ∈ Set.Icc δ'' δ' := ⟨le_rfl, hδ''_le_γ.trans hγ_le_δ'⟩
  have hδ'_Icc : δ' ∈ Set.Icc δ'' δ' := ⟨hδ''_le_γ.trans hγ_le_δ', le_rfl⟩
  have hDγ_bounds := h53_7.1 γ hγ_Icc
  have hDδ''_bounds := h53_7.1 δ'' hδ''_Icc
  have hDγ_pos : 0 < H.DReal γ :=
    lt_of_lt_of_le (mul_pos H.mT_pos (Real.rpow_pos_of_pos hγ_pos _)) hDγ_bounds.1
  have hDδ''_pos : 0 < H.DReal δ'' :=
    lt_of_lt_of_le (mul_pos H.mT_pos (Real.rpow_pos_of_pos hδ''_pos _)) hDδ''_bounds.1
  have hDγ_le_one : H.DReal γ ≤ 1 := hDγ_bounds.2.1.trans hDγ_bounds.2.2.1
  have he_pos : ∀ k : Fin n, 0 < e k :=
    scaleVec_pos (fun i hi => entry_pos_of_mem_GammaPrime H.cl_i_mem i hi) hγ_pos hDγ_pos
  have hec : ∀ k : Fin n, (e k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (he_pos k).ne'
  have hmaps : Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) := by
    have he_le : ∀ k : Fin n, e k ≤ Real.rpow S.δ₀ (1 / (S.T : ℝ)) := by
      intro k
      have hk_γ : e k ≤ Real.rpow γ (1 / (S.T : ℝ)) := by
        dsimp only [e]
        by_cases hk : k.val < H.Λ.length
        · rw [scaleVec_of_lt H.Λ γ (H.DReal γ) hk]
          have hlam_pos_k : 0 < H.Λ[k.val]'hk := entry_pos_of_mem_GammaPrime H.cl_i_mem k.val hk
          have hlam_le_k : H.Λ[k.val]'hk ≤ (S.T : ℝ) := by
            rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
            · have hk0' : H.Λ[k.val]'hk = 1 := by
                have := H.lam_first_eq_one
                simpa [hk0] using this
              rw [hk0']
              exact_mod_cast S.one_le_T
            · exact (H.cl_i_mem.2.2.2.1 k.val hk hkpos).2
          exact Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt_one.le
            (one_div_le_one_div_of_le hlam_pos_k hlam_le_k)
        · rw [scaleVec_of_ge H.Λ γ (H.DReal γ) (Nat.le_of_not_lt hk)]
          exact hDγ_bounds.2.1
      have hγ_le_δ₀ : γ ≤ S.δ₀ := hγ_le_δ'.trans hδ'_le_δ₀
      exact hk_γ.trans (Real.rpow_le_rpow hγ_pos.le hγ_le_δ₀ (by positivity))
    intro w hw k
    have hnorm_ek : ‖(e k : ℂ)‖ = e k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he_pos k)]
    rw [show Φ w k = (e k : ℂ) * w k from rfl, norm_mul, hnorm_ek]
    have hmul_lt : e k * ‖w k‖ < e k * R := mul_lt_mul_of_pos_left (hw k) (he_pos k)
    have hmul_le : e k * R ≤ Real.rpow S.δ₀ (1 / (S.T : ℝ)) * R :=
      mul_le_mul_of_nonneg_right (he_le k) (by linarith)
    linarith [hmul_lt, hmul_le]
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    let eCLE := Catlin.Standard.Holomorphic.diagCLE (fun k => (e k : ℂ)) hec
    have heq : Φ = (eCLE : Cn n → Cn n) := by
      funext z
      apply Cn.ext
      intro k
      rfl
    rw [heq]
    exact (eCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hΦ_cdOn : ContDiffOn ℝ ∞ Φ (polydiscR n R) := hΦ_cd.contDiffOn
  have hΦ0 : Φ 0 = 0 := Cn.ext fun k => by simp [Φ]
  have hΦ0_raw : (fun w : Cn n => Cn.mk fun k => (e k : ℂ) * w k) 0 = 0 := hΦ0
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h0_mem : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
  have hs_cdOn : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ContDiffOn ℝ ∞ (s i) (polydiscR n R) := by
    intro i hi
    have hr_cd : ContDiffOn ℝ ∞ (H.rSys i) (unitPolydisc n) := by
      rcases hi with h0 | ⟨hp1, hkv⟩
      · have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext h0
        rw [hi0]
        exact H.smooth_r1
      · exact H.smooth_rk i hp1 hkv
    exact contDiffOn_const.mul (hr_cd.comp hΦ_cdOn hmaps)
  have hL'_cdOn : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R) := by
    intro i k hi1 hiv
    have hL_cd : ContDiffOn ℝ ∞ ((H.L i).coeff k) (unitPolydisc n) :=
      (VField.contDiffOn_iff_coeff (H.L i) (unitPolydisc n)).mp (H.smooth_Lk i hi1 hiv) k
    exact contDiffOn_const.mul (hL_cd.comp hΦ_cdOn hmaps)
  have step1 :
      (δ'' ≤ γ ∧
        γ ≤ δ' ∧
        Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) ∧
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ContDiffOn ℝ ∞ (s i) (polydiscR n R)) ∧
        (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R))) :=
    ⟨hδ''_le_γ, hγ_le_δ', hmaps, hs_cdOn, hL'_cdOn⟩
  have hscaleProd : ∀ ν : Fin n → ℕ,
      scaleProd e ν = Real.rpow γ (H.a ν) * Real.rpow (H.DReal γ) (H.b ν : ℝ) := by
    intro ν
    rw [show scaleProd e ν = scaleProd (scaleVec n H.Λ γ (H.DReal γ)) ν from rfl,
      scaleProd_scaleVec_eq_pow H.Λ hγ_pos (H.DReal γ) ν, ← H.b_eq_tailAbs_len ν,
      ← rpow_natCast' (H.DReal γ)]
    rfl
  have step2 :
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ α β : Fin n → ℕ, ∀ w ∈ polydiscR n R,
          wirt α β (cplx (s i)) w =
            ((Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
                Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) : ℂ) *
              wirt α β (cplx (H.rSys i)) (Φ w)) ∧
      (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        ∀ α β : Fin n → ℕ, ∀ w ∈ polydiscR n R,
          wirt α β ((L' i).coeff k) w =
            ((Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) : ℂ) *
              wirt α β ((H.L i).coeff k) (Φ w)) := by
    refine ⟨?_, ?_⟩
    · intro i hi α β w hw
      have hr_cd : ContDiffOn ℝ ∞ (cplx (H.rSys i)) (unitPolydisc n) := by
        rcases hi with h0 | ⟨hp1, hkv⟩
        · have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext h0
          rw [hi0]
          exact H.smooth_r1.cplx
        · exact (H.smooth_rk i hp1 hkv).cplx
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        hr_cd hmaps).1 α β w hw
      have hs_eq : cplx (s i) =
          fun y => (Real.rpow γ (-listRecip n H.Λ i) : ℂ) * (cplx (H.rSys i) ∘ Φ) y := by
        funext y
        simp only [cplx, s, Function.comp_apply, Complex.ofReal_mul]
      rw [hs_eq, congrFun (wirt_const_mul α β (Real.rpow γ (-listRecip n H.Λ i) : ℂ)
        (cplx (H.rSys i) ∘ Φ)) w, hde, hscaleProd (α + β), ← mul_assoc]
      congr 1
      push_cast
      rw [rpow_add' hγ_pos]
      push_cast
      ring
    · intro i k hi1 hiv α β w hw
      have hL_cd : ContDiffOn ℝ ∞ ((H.L i).coeff k) (unitPolydisc n) :=
        (VField.contDiffOn_iff_coeff (H.L i) (unitPolydisc n)).mp (H.smooth_Lk i hi1 hiv) k
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        hL_cd hmaps).1 α β w hw
      have hL'_eq : (L' i).coeff k =
          fun y => ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) *
            ((H.L i).coeff k ∘ Φ) y := rfl
      rw [hL'_eq, congrFun (wirt_const_mul α β
        ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ)
        ((H.L i).coeff k ∘ Φ)) w, hde, hscaleProd (α + β), ← mul_assoc]
      congr 1
      push_cast
      rw [rpow_add' hγ_pos]
      push_cast
      ring
  have hD_ratio : ∀ b : ℕ,
      Real.rpow (H.DReal γ) (b : ℝ) * Real.rpow (H.DReal δ'') (-(b : ℝ)) =
        Real.rpow (δ'' / γ) (-((b : ℝ) / lam_star)) := by
    intro b
    have hdiv : H.DReal γ / H.DReal δ'' = Real.rpow (γ / δ'') (1 / lam_star) :=
      h53_7.2.2 γ hγ_Icc
    calc Real.rpow (H.DReal γ) (b : ℝ) * Real.rpow (H.DReal δ'') (-(b : ℝ))
        = Real.rpow (H.DReal γ) (b : ℝ) / Real.rpow (H.DReal δ'') (b : ℝ) := by
          rw [rpow_neg' hDδ''_pos.le, div_eq_mul_inv]
      _ = Real.rpow (H.DReal γ / H.DReal δ'') (b : ℝ) :=
          (div_rpow' hDγ_pos.le hDδ''_pos.le (b : ℝ)).symm
      _ = Real.rpow (Real.rpow (γ / δ'') (1 / lam_star)) (b : ℝ) := by rw [hdiv]
      _ = Real.rpow (γ / δ'') ((b : ℝ) / lam_star) := by
          rw [rpow_mul' (div_pos hγ_pos hδ''_pos).le]
          congr 1
          ring
      _ = (Real.rpow (δ'' / γ) ((b : ℝ) / lam_star))⁻¹ := by
          rw [← inv_rpow' (div_pos hδ''_pos hγ_pos).le, inv_div]
      _ = Real.rpow (δ'' / γ) (-((b : ℝ) / lam_star)) :=
          (rpow_neg' (div_pos hδ''_pos hγ_pos).le _).symm
  have step3 :
      ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ α β : Fin n → ℕ,
          ‖wirt α β (cplx (s i)) 0‖ ≤
            prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β)) := by
    intro i hi α β
    have h64 := ((Classical.choose_spec Prop64).2.2 H hδ₀ i₀ hi₀
      (midxAbs α + midxAbs β)).1 i hi α β le_rfl
    have heq := step2.1 i hi α β 0 h0_mem
    rw [hΦ0] at heq
    have hfac_nn : 0 ≤ Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
        Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) :=
      mul_nonneg (rpow_nonneg' hγ_pos.le _) (rpow_nonneg' hDγ_pos.le _)
    have hnorm_eq :
        ‖wirt α β (cplx (s i)) 0‖ =
          (Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
            Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) * ‖wirt α β (cplx (H.rSys i)) 0‖ := by
      rw [heq]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
        abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
    rw [hnorm_eq]
    have hmul := mul_le_mul_of_nonneg_left h64 hfac_nn
    have hrhs_eq :
        (Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
            Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
          (prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
            Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
            Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) =
          prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β)) := by
      calc (Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
              Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
            (prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
              Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))
          = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              ((Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
                  Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β))) *
                (Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) *
                  Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) := by ring
        _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              (Real.rpow (δ'' / γ) (listRecip n H.Λ i - H.a (α + β)) *
                Real.rpow (δ'' / γ) (-((H.b (α + β) : ℝ) / lam_star))) := by
              rw [rpow_ratio_mul hδ''_pos hγ_pos, hD_ratio]
        _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β)) := by
              rw [← rpow_add' (div_pos hδ''_pos hγ_pos)]
              congr 2
              dsimp only [W]
              ring
    exact hmul.trans_eq hrhs_eq
  have step4 :
      ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        ∀ α β : Fin n → ℕ,
          ‖wirt α β ((L' i).coeff k) 0‖ ≤
            prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              Real.rpow (δ'' / γ)
                (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) := by
    intro i k hi1 hiv α β
    have h64 := ((Classical.choose_spec Prop64).2.2 H hδ₀ i₀ hi₀
      (midxAbs α + midxAbs β)).2 i k hi1 hiv α β le_rfl
    have heq := step2.2 i k hi1 hiv α β 0 h0_mem
    rw [hΦ0] at heq
    have hfac_nn : 0 ≤ Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
        Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) :=
      mul_nonneg (mul_nonneg (rpow_nonneg' hγ_pos.le _) (inv_nonneg.mpr (he_pos k).le))
        (rpow_nonneg' hDγ_pos.le _)
    have hnorm_eq :
        ‖wirt α β ((L' i).coeff k) 0‖ =
          (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
            Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
            ‖wirt α β ((H.L i).coeff k) 0‖ := by
      rw [heq]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
        abs_of_nonneg (inv_nonneg.mpr (he_pos k).le),
        abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
    rw [hnorm_eq]
    have hmul := mul_le_mul_of_nonneg_left h64 hfac_nn
    have hscale_k :
        scaleVec n H.Λ δ'' (H.DReal δ'') k * (e k)⁻¹ =
          Real.rpow (δ'' / γ) (listRecip n Λ_next k) := by
      dsimp only [e]
      by_cases hk : k.val < H.Λ.length
      · rw [scaleVec_of_lt H.Λ δ'' (H.DReal δ'') hk,
          scaleVec_of_lt H.Λ γ (H.DReal γ) hk,
          listRecip_append_singleton_lt H.Λ lam_star hk, listRecip_of_lt H.Λ hk, one_div]
        rw [div_rpow' hδ''_pos.le hγ_pos.le, div_eq_mul_inv]
      · have hk_ge : H.Λ.length ≤ k.val := Nat.le_of_not_lt hk
        rw [scaleVec_of_ge H.Λ δ'' (H.DReal δ'') hk_ge,
          scaleVec_of_ge H.Λ γ (H.DReal γ) hk_ge,
          listRecip_append_singleton_ge H.Λ lam_star hk_ge]
        have hdiv : H.DReal γ / H.DReal δ'' = Real.rpow (γ / δ'') (1 / lam_star) :=
          h53_7.2.2 γ hγ_Icc
        calc H.DReal δ'' * (H.DReal γ)⁻¹
            = (H.DReal γ / H.DReal δ'')⁻¹ := by
              rw [inv_div, div_eq_mul_inv]
          _ = (Real.rpow (γ / δ'') (1 / lam_star))⁻¹ := by rw [hdiv]
          _ = Real.rpow (δ'' / γ) (1 / lam_star) := by
              rw [← inv_rpow' (div_pos hγ_pos hδ''_pos).le, inv_div]
    have hrhs_eq :
        (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
            Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
          (prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
            scaleVec n H.Λ δ'' (H.DReal δ'') k *
            Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
            Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) =
          prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) := by
      have h1 : Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
            Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) =
          Real.rpow (δ'' / γ) (-listRecip n H.Λ i - H.a (α + β)) := by
        have h_eq : listRecip n H.Λ i + H.a (α + β) = -(-listRecip n H.Λ i - H.a (α + β)) := by
          ring
        rw [h_eq, rpow_neg' hγ_pos.le, mul_comm, ← div_eq_mul_inv,
          div_rpow' hδ''_pos.le hγ_pos.le]
      calc (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
              Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
            (prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              scaleVec n H.Λ δ'' (H.DReal δ'') k *
              Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
              Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))
          = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              ((scaleVec n H.Λ δ'' (H.DReal δ'') k * (e k)⁻¹) *
                (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
                  Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β))) *
                (Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) *
                  Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) := by ring
        _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              (Real.rpow (δ'' / γ) (listRecip n Λ_next k) *
                Real.rpow (δ'' / γ) (-listRecip n H.Λ i - H.a (α + β)) *
                Real.rpow (δ'' / γ) (-((H.b (α + β) : ℝ) / lam_star))) := by
              rw [hscale_k, h1, hD_ratio]
        _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
              Real.rpow (δ'' / γ)
                (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) := by
              rw [← rpow_add' (div_pos hδ''_pos hγ_pos),
                ← rpow_add' (div_pos hδ''_pos hγ_pos)]
              congr 2
              dsimp only [W]
              ring
    exact hmul.trans_eq hrhs_eq
  have hF_mem_P := hF.1
  have hbBar_ge1 : 1 ≤ H.b (αBar + βBar) := by
    rw [H.b_eq_tailAbs_len]
    exact hF_mem_P.2.2.1
  have haBar_lt : H.a (αBar + βBar) < 1 := hF_mem_P.2.1
  have haBar_eq : H.a (αBar + βBar) = 1 - (H.b (αBar + βBar) : ℝ) / lam_star := by
    have h1a_ne : 1 - H.a (αBar + βBar) ≠ 0 := (sub_pos.mpr haBar_lt).ne'
    have hpw : (H.b (αBar + βBar) : ℝ) / (1 - H.a (αBar + βBar)) = lam_star := by
      have hp := hF.2
      unfold pairWeight at hp
      dsimp only [Sec5Standing.a]
      rw [H.b_eq_tailAbs_len]
      exact hp
    have hmul : (H.b (αBar + βBar) : ℝ) = lam_star * (1 - H.a (αBar + βBar)) :=
      (div_eq_iff h1a_ne).mp hpw
    have hdiv : 1 - H.a (αBar + βBar) = (H.b (αBar + βBar) : ℝ) / lam_star :=
      (eq_div_iff hlam_pos.ne').mpr (by linarith)
    linarith
  have hνBar0 : ∀ h0 : 0 < n, (αBar + βBar) ⟨0, h0⟩ = 0 :=
    headWt_lt_one_imp_zero H.cl_i_mem hΛ_len_pos haBar_lt
  have hδ'_le_cBar : δ' ≤ ‖H.c αBar βBar‖ := by
    have hc_pos : 0 < ‖H.c αBar βBar‖ := norm_pos_iff.mpr hF_mem_P.2.2.2
    have hb_pos : (0 : ℝ) < (H.b (αBar + βBar) : ℝ) := by exact_mod_cast hbBar_ge1
    have hcb_pos : 0 < Real.rpow ‖H.c αBar βBar‖ (1 / (H.b (αBar + βBar) : ℝ)) :=
      Real.rpow_pos_of_pos hc_pos _
    have hDδ'_le_one : H.DReal δ' ≤ 1 :=
      (h53_7.1 δ' hδ'_Icc).2.1.trans (h53_7.1 δ' hδ'_Icc).2.2.1
    rw [hDReal_eq δ' hδ'_Icc, rpow_neg' hc_pos.le, ← div_eq_mul_inv] at hDδ'_le_one
    have hpow_le : Real.rpow δ' (1 / lam_star) ≤
        Real.rpow ‖H.c αBar βBar‖ (1 / (H.b (αBar + βBar) : ℝ)) :=
      (div_le_one hcb_pos).mp hDδ'_le_one
    have hpow_b :
        Real.rpow (Real.rpow δ' (1 / lam_star)) (H.b (αBar + βBar) : ℝ) ≤
          Real.rpow (Real.rpow ‖H.c αBar βBar‖ (1 / (H.b (αBar + βBar) : ℝ)))
            (H.b (αBar + βBar) : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hδ'_pos.le _) hpow_le hb_pos.le
    rw [rpow_mul' hδ'_pos.le, rpow_mul' hc_pos.le,
      one_div_mul_cancel hb_pos.ne', rpow_one',
      show (1 / lam_star) * (H.b (αBar + βBar) : ℝ) = (H.b (αBar + βBar) : ℝ) / lam_star by ring] at hpow_b
    have hexp_le1 : (H.b (αBar + βBar) : ℝ) / lam_star ≤ 1 := by
      have ha_nn : 0 ≤ H.a (αBar + βBar) := sec5_a_nonneg' H (αBar + βBar)
      linarith
    have hδ'_le_pow : δ' ≤ Real.rpow δ' ((H.b (αBar + βBar) : ℝ) / lam_star) := by
      calc δ' = Real.rpow δ' 1 := (rpow_one' δ').symm
        _ ≤ Real.rpow δ' ((H.b (αBar + βBar) : ℝ) / lam_star) :=
            Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_lt_one.le hexp_le1
    exact hδ'_le_pow.trans hpow_b
  have hfactor_le_one :
      ∀ {t : ℝ} (m : ℕ → ℕ),
        t = 1 - ∑ j ∈ Finset.Ico 1 H.Λ.length, (m j : ℝ) / H.Λ.getD j 0 →
        t ≤ 1 →
        ∀ ν : Fin n → ℕ,
          (t ≤ H.a ν + (H.b ν : ℝ) / (S.T : ℝ) ∨
            t < H.a ν + (H.b ν : ℝ) / lam_star) →
          Real.rpow γ (H.a ν - t) * Real.rpow (H.DReal γ) (H.b ν : ℝ) ≤ 1 := by
    intro t m hm ht1 ν hhigh
    by_cases hA : t ≤ H.a ν + (H.b ν : ℝ) / (S.T : ℝ)
    · have hDb_le : Real.rpow (H.DReal γ) (H.b ν : ℝ) ≤
          Real.rpow γ ((H.b ν : ℝ) / (S.T : ℝ)) := by
        calc Real.rpow (H.DReal γ) (H.b ν : ℝ)
            ≤ Real.rpow (Real.rpow γ (1 / (S.T : ℝ))) (H.b ν : ℝ) :=
                Real.rpow_le_rpow hDγ_pos.le hDγ_bounds.2.1 (Nat.cast_nonneg _)
          _ = Real.rpow γ ((H.b ν : ℝ) / (S.T : ℝ)) := by
                rw [rpow_mul' hγ_pos.le]
                congr 1
                ring
      calc Real.rpow γ (H.a ν - t) * Real.rpow (H.DReal γ) (H.b ν : ℝ)
          ≤ Real.rpow γ (H.a ν - t) * Real.rpow γ ((H.b ν : ℝ) / (S.T : ℝ)) :=
              mul_le_mul_of_nonneg_left hDb_le (rpow_nonneg' hγ_pos.le _)
        _ = Real.rpow γ (H.a ν + (H.b ν : ℝ) / (S.T : ℝ) - t) := by
              rw [← rpow_add' hγ_pos]
              congr 1
              ring
        _ ≤ Real.rpow γ 0 :=
              Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt_one.le (by linarith)
        _ = 1 := rpow_zero' γ
    · have hAT_lt : H.a ν + (H.b ν : ℝ) / (S.T : ℝ) < t := lt_of_not_ge hA
      have hlam_lt : t < H.a ν + (H.b ν : ℝ) / lam_star :=
        hhigh.resolve_left hA
      have ha_lt_t : H.a ν < t := by
        have hb_nn : 0 ≤ (H.b ν : ℝ) / (S.T : ℝ) := by positivity
        linarith
      have hν0 : ∀ h0 : 0 < n, ν ⟨0, h0⟩ = 0 :=
        headWt_lt_one_imp_zero H.cl_i_mem hΛ_len_pos (lt_of_lt_of_le ha_lt_t ht1)
      have hb_ge1 : 1 ≤ H.b ν := by
        by_contra h0
        have hb0 : H.b ν = 0 := by omega
        rw [hb0, Nat.cast_zero, zero_div, add_zero] at hAT_lt hlam_lt
        linarith
      have hb_lt_T : H.b ν < S.T := by
        have ha_nn : 0 ≤ H.a ν := sec5_a_nonneg' H ν
        have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
        have hdiv_lt : (H.b ν : ℝ) / (S.T : ℝ) < 1 := by linarith
        have hcast_lt : (H.b ν : ℝ) < (S.T : ℝ) := (div_lt_one hT_pos).mp hdiv_lt
        exact_mod_cast hcast_lt
      have hb_len : 1 ≤ tailAbs H.Λ.length ν := by
        rw [← H.b_eq_tailAbs_len]
        exact hb_ge1
      have hrepBar : headWt H.Λ (αBar + βBar) + (H.b (αBar + βBar) : ℝ) / lam_star = 1 := by
        change H.a (αBar + βBar) + (H.b (αBar + βBar) : ℝ) / lam_star = 1
        linarith
      have hsep := dilationSeparation H.cl_i_mem hlam_pos hνBar0 hbBar_ge1 hrepBar m hν0 hb_len
      rw [← hm] at hsep
      have hsep' := hsep ha_lt_t (by rw [← H.b_eq_tailAbs_len]; exact hlam_lt)
      rw [← H.b_eq_tailAbs_len, H.cl_i_len] at hsep'
      have hDγ_le : H.DReal γ ≤
          Real.rpow γ (1 / lam_star) * Real.rpow δ' (-(1 / (H.b (αBar + βBar) : ℝ))) := by
        rw [hDReal_eq γ hγ_Icc]
        refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg' hγ_pos.le _)
        exact Real.rpow_le_rpow_of_nonpos hδ'_pos hδ'_le_cBar (neg_nonpos.mpr (by positivity))
      have hDb_le : Real.rpow (H.DReal γ) (H.b ν : ℝ) ≤
          Real.rpow γ ((H.b ν : ℝ) / lam_star) *
            Real.rpow δ' (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ))) := by
        calc Real.rpow (H.DReal γ) (H.b ν : ℝ)
            ≤ Real.rpow (Real.rpow γ (1 / lam_star) *
                  Real.rpow δ' (-(1 / (H.b (αBar + βBar) : ℝ)))) (H.b ν : ℝ) :=
                Real.rpow_le_rpow hDγ_pos.le hDγ_le (Nat.cast_nonneg _)
          _ = Real.rpow (Real.rpow γ (1 / lam_star)) (H.b ν : ℝ) *
                Real.rpow (Real.rpow δ' (-(1 / (H.b (αBar + βBar) : ℝ)))) (H.b ν : ℝ) :=
                mul_rpow' (rpow_nonneg' hγ_pos.le _) (rpow_nonneg' hδ'_pos.le _) _
          _ = Real.rpow γ ((H.b ν : ℝ) / lam_star) *
                Real.rpow δ' (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ))) := by
                rw [rpow_mul' hγ_pos.le, rpow_mul' hδ'_pos.le]
                congr 2 <;> ring
      have hγ_pow : Real.rpow γ (W ν - t) =
          Real.rpow δ' ((S.T : ℝ) ^ (n - 1) * (W ν - t)) := by
        have hγ_eq : γ = Real.rpow δ' ((S.T : ℝ) ^ (n - 1)) := by
          change δ' ^ (S.T ^ (n - 1)) = Real.rpow δ' ((S.T : ℝ) ^ (n - 1))
          rw [← Real.rpow_natCast δ' (S.T ^ (n - 1))]
          push_cast
          rfl
        rw [hγ_eq, rpow_mul' hδ'_pos.le]
      have hexp_nn : 0 ≤ (S.T : ℝ) ^ (n - 1) * (W ν - t) -
          (H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ) := by
        have hv1 : 1 ≤ v := H.one_le_v
        have hvn1 : v ≤ n - 1 := H.v_le_n_sub_one
        have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
        have hbBar_pos : (0 : ℝ) < (H.b (αBar + βBar) : ℝ) := by exact_mod_cast hbBar_ge1
        have hpow_ge : (S.T : ℝ) ≤ (S.T : ℝ) ^ (n - 1) * ((S.T : ℝ) ^ (v - 1))⁻¹ := by
          have hpow_split : (S.T : ℝ) ^ (n - 1) =
              (S.T : ℝ) ^ (n - v) * (S.T : ℝ) ^ (v - 1) := by
            rw [← pow_add]
            congr 1
            omega
          have hnv_ge1 : 1 ≤ n - v := by omega
          have hT_ge1 : (1 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.one_le_T
          have hpow_nv : (S.T : ℝ) ≤ (S.T : ℝ) ^ (n - v) := by
            calc (S.T : ℝ) = (S.T : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (S.T : ℝ) ^ (n - v) := pow_le_pow_right₀ hT_ge1 hnv_ge1
          rw [hpow_split, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hT_pos.ne'), mul_one]
          exact hpow_nv
        have hmul_sep :
            (S.T : ℝ) ^ (n - 1) * (((S.T : ℝ) ^ (v - 1))⁻¹ / (H.b (αBar + βBar) : ℝ)) ≤
              (S.T : ℝ) ^ (n - 1) * (W ν - t) :=
          mul_le_mul_of_nonneg_left hsep' (pow_nonneg hT_pos.le _)
        have hdiv_ge : (H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ) ≤
            (S.T : ℝ) ^ (n - 1) * (((S.T : ℝ) ^ (v - 1))⁻¹ / (H.b (αBar + βBar) : ℝ)) := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hbBar_pos.le
          exact le_trans (by exact_mod_cast hb_lt_T.le) hpow_ge
        linarith
      calc Real.rpow γ (H.a ν - t) * Real.rpow (H.DReal γ) (H.b ν : ℝ)
          ≤ Real.rpow γ (H.a ν - t) *
              (Real.rpow γ ((H.b ν : ℝ) / lam_star) *
                Real.rpow δ' (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hDb_le (rpow_nonneg' hγ_pos.le _)
        _ = (Real.rpow γ (H.a ν - t) * Real.rpow γ ((H.b ν : ℝ) / lam_star)) *
              Real.rpow δ' (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ))) := by ring
        _ = Real.rpow γ (W ν - t) *
              Real.rpow δ' (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ))) := by
              rw [← rpow_add' hγ_pos]
              congr 2
              dsimp only [W]
              ring
        _ = Real.rpow δ' ((S.T : ℝ) ^ (n - 1) * (W ν - t) +
              (-((H.b ν : ℝ) / (H.b (αBar + βBar) : ℝ)))) := by
              rw [hγ_pow, ← rpow_add' hδ'_pos]
        _ ≤ Real.rpow δ' 0 :=
              Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_lt_one.le (by linarith)
        _ = 1 := rpow_zero' δ'
  have hmT_eq : mScaleFn n S.T B.C = H.mT := by
    change mOfBstar (cstarFn B.C S.T + (n : ℝ) + 2) = B.mScale n S.T
    rw [BoundDatum.mScale, B.derivBoundMax_eq_Cstar_add n S.T]
    rfl
  have hm_pos : 0 < mScaleFn n S.T B.C := by rw [hmT_eq]; exact H.mT_pos
  have hm_inv_ge1 : 1 ≤ (mScaleFn n S.T B.C)⁻¹ := by
    rw [hmT_eq]
    exact (one_le_inv₀ H.mT_pos).mpr H.mT_le_one
  let K : ℕ → ℝ := kBaseFn n S.T B.c_viii B.C_x B.C
  have hK_mono : Monotone K := kBaseFn_mono n S.T B.c_viii B.C_x B.C
  have hcstar_le_K : ∀ m : ℕ, cstarFn B.C m + (n : ℝ) + 2 ≤ K m := by
    intro m
    have hcs_nn : 0 ≤ cstarFn B.C m + (n : ℝ) + 2 := by
      have := B.C_pos 0
      have h0 : B.C 0 ≤ cstarFn B.C m := Finset.le_sup' B.C (Finset.mem_Iic.mpr (Nat.zero_le m))
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hmax_le : cstarFn B.C m + (n : ℝ) + 2 ≤
        max (max 0 (cstarFn B.C m + (n : ℝ) + 2))
          ((Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
            (prop64K n S.T B.c_viii B.C_x B.C)) :=
      (le_max_right 0 _).trans (le_max_left _ _)
    calc cstarFn B.C m + (n : ℝ) + 2
        = 1 * (cstarFn B.C m + (n : ℝ) + 2) := (one_mul _).symm
      _ ≤ (mScaleFn n S.T B.C)⁻¹ * (cstarFn B.C m + (n : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hm_inv_ge1 hcs_nn
      _ ≤ (mScaleFn n S.T B.C)⁻¹ *
            max (max 0 (cstarFn B.C m + (n : ℝ) + 2))
              ((Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
                (prop64K n S.T B.c_viii B.C_x B.C)) :=
          mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hm_pos.le)
      _ = K m := by simp [K, kBaseFn, hm_pos]
  have hmul_inv_le_K : ∀ m : ℕ, (mScaleFn n S.T B.C)⁻¹ * (cstarFn B.C m + (n : ℝ) + 2) ≤ K m := by
    intro m
    have hmax_le : cstarFn B.C m + (n : ℝ) + 2 ≤
        max (max 0 (cstarFn B.C m + (n : ℝ) + 2))
          ((Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
            (prop64K n S.T B.c_viii B.C_x B.C)) :=
      (le_max_right 0 _).trans (le_max_left _ _)
    calc (mScaleFn n S.T B.C)⁻¹ * (cstarFn B.C m + (n : ℝ) + 2)
        ≤ (mScaleFn n S.T B.C)⁻¹ *
            max (max 0 (cstarFn B.C m + (n : ℝ) + 2))
              ((Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
                (prop64K n S.T B.c_viii B.C_x B.C)) :=
          mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hm_pos.le)
      _ = K m := by simp [K, kBaseFn, hm_pos]
  have h64_le_K : ∀ m : ℕ, m ≤ S.T → prop64K n S.T B.c_viii B.C_x B.C m ≤ K m := by
    intro m hmT
    have h64_nn : 0 ≤ prop64K n S.T B.c_viii B.C_x B.C m :=
      (Classical.choose_spec Prop64).1 n S.T B.c_viii B.C_x B.C m
    have hsup_le : prop64K n S.T B.c_viii B.C_x B.C m ≤
        (Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
          (prop64K n S.T B.c_viii B.C_x B.C) :=
      Finset.le_sup' (prop64K n S.T B.c_viii B.C_x B.C) (Finset.mem_Iic.mpr hmT)
    calc prop64K n S.T B.c_viii B.C_x B.C m
        = 1 * prop64K n S.T B.c_viii B.C_x B.C m := (one_mul _).symm
      _ ≤ (mScaleFn n S.T B.C)⁻¹ * prop64K n S.T B.c_viii B.C_x B.C m :=
          mul_le_mul_of_nonneg_right hm_inv_ge1 h64_nn
      _ ≤ (mScaleFn n S.T B.C)⁻¹ *
            max (max 0 (cstarFn B.C m + (n : ℝ) + 2))
              ((Finset.Iic S.T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le S.T)⟩
                (prop64K n S.T B.c_viii B.C_x B.C)) :=
          mul_le_mul_of_nonneg_left (hsup_le.trans (le_max_right _ _)) (inv_nonneg.mpr hm_pos.le)
      _ = K m := by simp [K, kBaseFn, hm_pos]
  have hK_le_K' : ∀ m : ℕ, K m ≤ K'_seq m := by
    intro m
    change kBaseFn n S.T B.c_viii B.C_x B.C m ≤ kPrimeFn n S.T R B.c_viii B.C_x B.C m
    simp only [kPrimeFn, hR, ↓reduceIte, le_max_left]
  have hKT_le_K' : ∀ m : ℕ,
      K S.T * Real.exp (2 * (n : ℝ) * R) +
        (2 * (n : ℝ)) ^ (S.T + 1) * K (S.T + 1) * R ^ (S.T + 1) ≤ K'_seq m := by
    intro m
    dsimp only [K, K'_seq, kPrimeFn]
    simp only [hR, ↓reduceIte, le_max_right]
  have hfromJets : ∀ {f' : Cn n → ℂ} (hf' : ContDiffOn ℝ ∞ f' (polydiscR n R))
      {t : ℝ} (ht : t ≤ 1)
      (hU1 : ∀ α β : Fin n → ℕ,
        (t ≤ H.a (α + β) + (H.b (α + β) : ℝ) / (S.T : ℝ) ∨
          t < H.a (α + β) + (H.b (α + β) : ℝ) / lam_star) →
        ∀ w ∈ polydiscR n R, ‖wirt α β f' w‖ ≤ K (midxAbs (α + β)))
      (hU2 : ∀ α β : Fin n → ℕ,
        ¬ (t ≤ H.a (α + β) + (H.b (α + β) : ℝ) / (S.T : ℝ) ∨
            t < H.a (α + β) + (H.b (α + β) : ℝ) / lam_star) →
        ‖wirt α β f' 0‖ ≤ K (midxAbs (α + β))),
      ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
        ‖wirt α β f' w‖ ≤ K'_seq (midxAbs α + midxAbs β) := by
    intro f' hf' t ht hU1 hU2 α β w hw
    have hU1' : ∀ α β : Fin n → ℕ,
        (t ≤ headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / (S.T : ℝ) ∨
          t < headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / lam_star) →
        ∀ w ∈ polydiscR n R, ‖wirt α β f' w‖ ≤ K (midxAbs (α + β)) := by
      intro α' β' hhi
      rw [← H.b_eq_tailAbs_len] at hhi
      exact hU1 α' β' hhi
    have hU2' : ∀ α β : Fin n → ℕ,
        ¬ (t ≤ headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / (S.T : ℝ) ∨
            t < headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / lam_star) →
        ‖wirt α β f' 0‖ ≤ K (midxAbs (α + β)) := by
      intro α' β' hlow
      rw [← H.b_eq_tailAbs_len] at hlow
      exact hU2 α' β' hlow
    have hmidx : midxAbs (α + β) = midxAbs α + midxAbs β := by
      simp [midxAbs, Finset.sum_add_distrib]
    by_cases hhi : t ≤ H.a (α + β) + (H.b (α + β) : ℝ) / (S.T : ℝ) ∨
        t < H.a (α + β) + (H.b (α + β) : ℝ) / lam_star
    · exact (hU1 α β hhi w hw).trans (by rw [hmidx]; exact hK_le_K' _)
    · have hlow' : ¬ (t ≤ headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / (S.T : ℝ) ∨
          t < headWt H.Λ (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / lam_star) := by
        dsimp only [Sec5Standing.a] at hhi
        rw [← H.b_eq_tailAbs_len]
        exact hhi
      have huf := (uniformFromJets H.cl_i_mem hR hf' ht hlam_pos hlam_le_T hK_mono hU1' hU2').2
        α β hlow' w hw
      exact huf.trans (hKT_le_K' _)
  have hδγ_pos : 0 < δ'' / γ := div_pos hδ''_pos hγ_pos
  have hδγ_le1 : δ'' / γ ≤ 1 := (div_le_one hγ_pos).mpr hδ''_le_γ
  have hthr := thresholdReps H.toApproxBoundarySystem
  have step5_10 :
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
          ‖wirt α β (cplx (s i)) w‖ ≤ K'_seq (midxAbs α + midxAbs β)) ∧
      (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
          ‖wirt α β ((L' i).coeff k) w‖ ≤ K'_seq (midxAbs α + midxAbs β)) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have hiv : i.val < v := by
        rcases hi with h0 | ⟨_, hkv⟩
        · rw [h0]; exact H.one_le_v
        · exact hkv
      have hi_len : i.val < H.Λ.length := by rw [H.cl_i_len]; exact hiv
      obtain ⟨⟨m, hm_eq⟩, ht1⟩ := hthr.1 i hi
      have ht_eq : listRecip n H.Λ i = 1 / (H.Λ[i.val]'hi_len) := by
        rw [listRecip_of_lt H.Λ hi_len, one_div]
      rw [← ht_eq] at hm_eq ht1
      refine hfromJets (hs_cdOn i hi).cplx ht1 (fun α β hhi w hw => ?_) (fun α β hlow => ?_)
      · have heq := step2.1 i hi α β w hw
        have hfac_le : Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
            Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) ≤ 1 := by
          rw [show -listRecip n H.Λ i + H.a (α + β) = H.a (α + β) - listRecip n H.Λ i by ring]
          exact hfactor_le_one m hm_eq ht1 (α + β) hhi
        have hdb : ‖wirt α β (cplx (H.rSys i)) (Φ w)‖ ≤
            B.C (midxAbs α + midxAbs β) + (n : ℝ) + 2 := by
          have h := derivBounds H.toApproxBoundarySystem α β (hmaps hw)
          rcases hi with h0 | ⟨hp1, hkv⟩
          · have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext h0
            rw [hi0]
            exact h.1
          · exact h.2 i hp1 hkv
        have hc_le : B.C (midxAbs α + midxAbs β) + (n : ℝ) + 2 ≤
            cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2 := by
          have hmem : midxAbs α + midxAbs β ≤ midxAbs (α + β) := by
            simp [midxAbs, Finset.sum_add_distrib]
          have hsup : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C (midxAbs (α + β)) :=
            Finset.le_sup' B.C (Finset.mem_Iic.mpr hmem)
          linarith
        have hnorm_eq : ‖wirt α β (cplx (s i)) w‖ =
            (Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
              Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
              ‖wirt α β (cplx (H.rSys i)) (Φ w)‖ := by
          rw [heq]
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
            abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
        rw [hnorm_eq]
        calc (Real.rpow γ (-listRecip n H.Λ i + H.a (α + β)) *
                Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
              ‖wirt α β (cplx (H.rSys i)) (Φ w)‖
            ≤ 1 * (cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2) :=
              mul_le_mul hfac_le (hdb.trans hc_le) (norm_nonneg _) zero_le_one
          _ = cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2 := one_mul _
          _ ≤ K (midxAbs (α + β)) := hcstar_le_K _
      · have hW_le : W (α + β) ≤ listRecip n H.Λ i := by
          by_contra hgt
          exact hlow (Or.inr (lt_of_not_ge hgt))
        have hrp_le1 : Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β)) ≤ 1 :=
          Real.rpow_le_one hδγ_pos.le hδγ_le1 (sub_nonneg.mpr hW_le)
        have h3 := step3 i hi α β
        have h64_nn : 0 ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) :=
          (Classical.choose_spec Prop64).1 n S.T B.c_viii B.C_x B.C _
        have hmidx : midxAbs α + midxAbs β = midxAbs (α + β) := by
          simp [midxAbs, Finset.sum_add_distrib]
        have hlt_T : midxAbs (α + β) < S.T := low_midxAbs_lt_T H ht1 (α + β) hlow
        calc ‖wirt α β (cplx (s i)) 0‖
            ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β)) := h3
          _ ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) * 1 :=
              mul_le_mul_of_nonneg_left hrp_le1 h64_nn
          _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs (α + β)) := by rw [mul_one, hmidx]
          _ ≤ K (midxAbs (α + β)) := h64_le_K _ hlt_T.le
    · intro i k hi1 hiv
      have hi_len : i.val < H.Λ.length := by rw [H.cl_i_len]; exact hiv
      by_cases hkv : k.val < v
      · have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
        obtain ⟨⟨m, hm_eq⟩, ht1⟩ := hthr.2 k i hkv hi1 hiv
        have htk_eq : listRecip n H.Λ k = 1 / (H.Λ[k.val]'hk_len) := by
          rw [listRecip_of_lt H.Λ hk_len, one_div]
        have hti_eq : listRecip n H.Λ i = 1 / (H.Λ[i.val]'hi_len) := by
          rw [listRecip_of_lt H.Λ hi_len, one_div]
        rw [← htk_eq, ← hti_eq] at hm_eq ht1
        refine hfromJets (hL'_cdOn i k hi1 hiv) ht1 (fun α β hhi w hw => ?_) (fun α β hlow => ?_)
        · have heq := step2.2 i k hi1 hiv α β w hw
          have hek_eq : (e k)⁻¹ = Real.rpow γ (-listRecip n H.Λ k) := by
            dsimp only [e]
            rw [scaleVec_of_lt H.Λ γ (H.DReal γ) hk_len, listRecip_of_lt H.Λ hk_len, one_div,
              rpow_neg' hγ_pos.le]
          have hfac_eq :
              Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                  Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) =
                Real.rpow γ (H.a (α + β) - (listRecip n H.Λ k - listRecip n H.Λ i)) *
                  Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) := by
            rw [hek_eq]
            have h1 : Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
                  Real.rpow γ (-listRecip n H.Λ k) =
                Real.rpow γ (H.a (α + β) - (listRecip n H.Λ k - listRecip n H.Λ i)) := by
              rw [← rpow_add' hγ_pos]
              congr 1
              ring
            rw [h1]
          have hfac_le : Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
              Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) ≤ 1 := by
            rw [hfac_eq]
            exact hfactor_le_one m hm_eq ht1 (α + β) hhi
          have hL_bound : ‖wirt α β ((H.L i).coeff k) (Φ w)‖ ≤
              cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2 := by
            have h := H.cl_vii i k hi1 hiv α β (Φ w) (hmaps hw)
            have hmidx : midxAbs α + midxAbs β ≤ midxAbs (α + β) := by
              simp [midxAbs, Finset.sum_add_distrib]
            have hsup : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C (midxAbs (α + β)) :=
              Finset.le_sup' B.C (Finset.mem_Iic.mpr hmidx)
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hnorm_eq : ‖wirt α β ((L' i).coeff k) w‖ =
              (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
                ‖wirt α β ((H.L i).coeff k) (Φ w)‖ := by
            rw [heq]
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
              abs_of_nonneg (inv_nonneg.mpr (he_pos k).le),
              abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
          rw [hnorm_eq]
          calc (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                  Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
                ‖wirt α β ((H.L i).coeff k) (Φ w)‖
              ≤ 1 * (cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2) :=
                mul_le_mul hfac_le hL_bound (norm_nonneg _) zero_le_one
            _ = cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2 := one_mul _
            _ ≤ K (midxAbs (α + β)) := hcstar_le_K _
        · have hW_le : W (α + β) ≤ listRecip n H.Λ k - listRecip n H.Λ i := by
            by_contra hgt
            exact hlow (Or.inr (lt_of_not_ge hgt))
          have hnext : listRecip n Λ_next k = listRecip n H.Λ k :=
            listRecip_append_singleton_lt H.Λ lam_star hk_len
          have hrp_le1 : Real.rpow (δ'' / γ)
              (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) ≤ 1 := by
            rw [hnext]
            exact Real.rpow_le_one hδγ_pos.le hδγ_le1 (sub_nonneg.mpr hW_le)
          have h4 := step4 i k hi1 hiv α β
          have h64_nn : 0 ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) :=
            (Classical.choose_spec Prop64).1 n S.T B.c_viii B.C_x B.C _
          have hmidx : midxAbs α + midxAbs β = midxAbs (α + β) := by
            simp [midxAbs, Finset.sum_add_distrib]
          have hlt_T : midxAbs (α + β) < S.T := low_midxAbs_lt_T H ht1 (α + β) hlow
          calc ‖wirt α β ((L' i).coeff k) 0‖
              ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                  Real.rpow (δ'' / γ)
                    (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) := h4
            _ ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) * 1 :=
                mul_le_mul_of_nonneg_left hrp_le1 h64_nn
            _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs (α + β)) := by rw [mul_one, hmidx]
            _ ≤ K (midxAbs (α + β)) := h64_le_K _ hlt_T.le
      · have hvk : v ≤ k.val := Nat.le_of_not_lt hkv
        have hk_ge : H.Λ.length ≤ k.val := by rw [H.cl_i_len]; exact hvk
        let t : ℝ := 1 / lam_star - listRecip n H.Λ i
        have ht1 : t ≤ 1 := by
          have hlam_ge2 : (2 : ℝ) ≤ lam_star := (two_le_tildeLam H.Λ).trans h53_1.1
          have h1_le : 1 / lam_star ≤ (1 : ℝ) / 2 :=
            one_div_le_one_div_of_le (by norm_num) hlam_ge2
          have hrecip_nn : 0 ≤ listRecip n H.Λ i := by
            rw [listRecip_of_lt H.Λ hi_len]
            exact inv_nonneg.mpr (entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi_len).le
          dsimp only [t]
          linarith
        refine hfromJets (hL'_cdOn i k hi1 hiv) ht1 (fun α β hhi w hw => ?_) (fun α β hlow => ?_)
        · have heq := step2.2 i k hi1 hiv α β w hw
          have hek_eq : e k = H.DReal γ := scaleVec_of_ge H.Λ γ (H.DReal γ) hk_ge
          have hfac_le : Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
              Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) ≤ (mScaleFn n S.T B.C)⁻¹ := by
            rw [hek_eq]
            by_cases hb0 : H.b (α + β) = 0
            · have ha_ge : t ≤ H.a (α + β) := by
                rcases hhi with h1 | h2
                · simpa [hb0] using h1
                · exact (le_of_lt (by simpa [hb0] using h2))
              have hD_inv : (H.DReal γ)⁻¹ ≤
                  (mScaleFn n S.T B.C)⁻¹ * Real.rpow γ (-(1 / lam_star)) := by
                have hm_pos' : 0 < H.mT := H.mT_pos
                have hinv := inv_anti₀ (mul_pos hm_pos' (Real.rpow_pos_of_pos hγ_pos _))
                  hDγ_bounds.1
                change (H.DReal γ)⁻¹ ≤ (H.mT * Real.rpow γ (1 / lam_star))⁻¹ at hinv
                rw [mul_inv, ← rpow_neg' hγ_pos.le, ← hmT_eq] at hinv
                exact hinv
              have hrb : Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) = 1 := by
                rw [hb0, Nat.cast_zero, rpow_zero']
              rw [hrb, mul_one]
              calc Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (H.DReal γ)⁻¹
                  ≤ Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
                      ((mScaleFn n S.T B.C)⁻¹ * Real.rpow γ (-(1 / lam_star))) :=
                    mul_le_mul_of_nonneg_left hD_inv (rpow_nonneg' hγ_pos.le _)
                _ = (mScaleFn n S.T B.C)⁻¹ *
                      (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
                        Real.rpow γ (-(1 / lam_star))) := by ring
                _ = (mScaleFn n S.T B.C)⁻¹ *
                      Real.rpow γ (listRecip n H.Λ i + H.a (α + β) + -(1 / lam_star)) := by
                      rw [← rpow_add' hγ_pos]
                _ ≤ (mScaleFn n S.T B.C)⁻¹ * Real.rpow γ 0 := by
                      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
                      exact Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt_one.le
                        (by dsimp only [t] at ha_ge; linarith)
                _ = (mScaleFn n S.T B.C)⁻¹ := by rw [rpow_zero', mul_one]
            · have hb_ge1 : 1 ≤ H.b (α + β) := Nat.one_le_iff_ne_zero.mpr hb0
              have hD_prod : (H.DReal γ)⁻¹ * Real.rpow (H.DReal γ) (H.b (α + β) : ℝ) ≤ 1 := by
                have hsplit : (H.b (α + β) : ℝ) = ((H.b (α + β) - 1 : ℕ) : ℝ) + 1 := by
                  have : H.b (α + β) = (H.b (α + β) - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  push_cast
                  rfl
                rw [hsplit, rpow_add' hDγ_pos, rpow_one']
                have hcancel : (H.DReal γ)⁻¹ *
                    (Real.rpow (H.DReal γ) ((H.b (α + β) - 1 : ℕ) : ℝ) * H.DReal γ) =
                    Real.rpow (H.DReal γ) ((H.b (α + β) - 1 : ℕ) : ℝ) := by
                  calc (H.DReal γ)⁻¹ *
                        (Real.rpow (H.DReal γ) ((H.b (α + β) - 1 : ℕ) : ℝ) * H.DReal γ)
                      = Real.rpow (H.DReal γ) ((H.b (α + β) - 1 : ℕ) : ℝ) *
                          ((H.DReal γ)⁻¹ * H.DReal γ) := by ring
                    _ = Real.rpow (H.DReal γ) ((H.b (α + β) - 1 : ℕ) : ℝ) := by
                        rw [inv_mul_cancel₀ hDγ_pos.ne', mul_one]
                rw [hcancel]
                exact Real.rpow_le_one hDγ_pos.le hDγ_le_one (Nat.cast_nonneg _)
              have hγ_le1 : Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) ≤ 1 := by
                have hrecip_nn : 0 ≤ listRecip n H.Λ i := by
                  rw [listRecip_of_lt H.Λ hi_len]
                  exact inv_nonneg.mpr (entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi_len).le
                exact Real.rpow_le_one hγ_pos.le hγ_lt_one.le
                  (add_nonneg hrecip_nn (sec5_a_nonneg' H _))
              rw [mul_assoc]
              calc Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) *
                    ((H.DReal γ)⁻¹ * Real.rpow (H.DReal γ) (H.b (α + β) : ℝ))
                  ≤ 1 * 1 := mul_le_mul hγ_le1 hD_prod
                    (mul_nonneg (inv_nonneg.mpr hDγ_pos.le) (rpow_nonneg' hDγ_pos.le _))
                    zero_le_one
                _ = 1 := one_mul 1
                _ ≤ (mScaleFn n S.T B.C)⁻¹ := hm_inv_ge1
          have hL_bound : ‖wirt α β ((H.L i).coeff k) (Φ w)‖ ≤
              cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2 := by
            have h := H.cl_vii i k hi1 hiv α β (Φ w) (hmaps hw)
            have hmidx : midxAbs α + midxAbs β ≤ midxAbs (α + β) := by
              simp [midxAbs, Finset.sum_add_distrib]
            have hsup : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C (midxAbs (α + β)) :=
              Finset.le_sup' B.C (Finset.mem_Iic.mpr hmidx)
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hnorm_eq : ‖wirt α β ((L' i).coeff k) w‖ =
              (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
                ‖wirt α β ((H.L i).coeff k) (Φ w)‖ := by
            rw [heq]
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
              abs_of_nonneg (inv_nonneg.mpr (he_pos k).le),
              abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
          rw [hnorm_eq]
          calc (Real.rpow γ (listRecip n H.Λ i + H.a (α + β)) * (e k)⁻¹ *
                  Real.rpow (H.DReal γ) (H.b (α + β) : ℝ)) *
                ‖wirt α β ((H.L i).coeff k) (Φ w)‖
              ≤ (mScaleFn n S.T B.C)⁻¹ * (cstarFn B.C (midxAbs (α + β)) + (n : ℝ) + 2) :=
                mul_le_mul hfac_le hL_bound (norm_nonneg _) (inv_nonneg.mpr hm_pos.le)
            _ ≤ K (midxAbs (α + β)) := hmul_inv_le_K _
        · have hW_le : W (α + β) ≤ t := by
            by_contra hgt
            exact hlow (Or.inr (lt_of_not_ge hgt))
          have hnext : listRecip n Λ_next k = 1 / lam_star :=
            listRecip_append_singleton_ge H.Λ lam_star hk_ge
          have hrp_le1 : Real.rpow (δ'' / γ)
              (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) ≤ 1 := by
            rw [hnext]
            exact Real.rpow_le_one hδγ_pos.le hδγ_le1 (sub_nonneg.mpr hW_le)
          have h4 := step4 i k hi1 hiv α β
          have h64_nn : 0 ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) :=
            (Classical.choose_spec Prop64).1 n S.T B.c_viii B.C_x B.C _
          have hmidx : midxAbs α + midxAbs β = midxAbs (α + β) := by
            simp [midxAbs, Finset.sum_add_distrib]
          have hlt_T : midxAbs (α + β) < S.T := low_midxAbs_lt_T H ht1 (α + β) hlow
          calc ‖wirt α β ((L' i).coeff k) 0‖
              ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                  Real.rpow (δ'' / γ)
                    (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β)) := h4
            _ ≤ prop64K n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) * 1 :=
                mul_le_mul_of_nonneg_left hrp_le1 h64_nn
            _ = prop64K n S.T B.c_viii B.C_x B.C (midxAbs (α + β)) := by rw [mul_one, hmidx]
            _ ≤ K (midxAbs (α + β)) := h64_le_K _ hlt_T.le
  have hrecip0 : listRecip n H.Λ ⟨0, S.n_pos⟩ = 1 := by
    rw [listRecip_of_lt H.Λ (by rw [H.cl_i_len]; exact H.one_le_v), H.lam_first_eq_one, inv_one]
  have hs0_coeff : Real.rpow γ (-listRecip n H.Λ ⟨0, S.n_pos⟩) = γ⁻¹ := by
    rw [hrecip0, rpow_neg' hγ_pos.le, rpow_one']
  have he0 : e ⟨0, S.n_pos⟩ = γ := by
    dsimp only [e]
    rw [scaleVec_of_lt H.Λ γ (H.DReal γ) (by rw [H.cl_i_len]; exact H.one_le_v),
      H.lam_first_eq_one, div_one, rpow_one']
  have hek_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → e k = Real.rpow γ (1 / 2) := by
    intro k hk1 hkp
    have hkv : k.val < v := Nat.lt_of_le_of_lt hkp H.hpv
    have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
    dsimp only [e]
    rw [scaleVec_of_lt H.Λ γ (H.DReal γ) hk_len, H.cl_i_two k.val hk_len hk1 hkp]
  have step11 :
      (H.Λ.length = v ∧
        H.Λ ∈ GammaPrime n S.q S.T ∧
        ∀ (i : ℕ) (hi : i < H.Λ.length), 1 ≤ i → i ≤ p → H.Λ[i]'hi = 2) ∧
      (∃ R₁' : Cn n → ℝ,
        ContDiffOn ℝ ∞ R₁' (polydiscR n R) ∧
        R₁' 0 = 0 ∧
        fderiv ℝ R₁' 0 = 0 ∧
        (∀ w ∈ polydiscR n R,
          s ⟨0, S.n_pos⟩ w =
            2 * (w ⟨0, S.n_pos⟩).re +
              (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) +
              R₁' w) ∧
        (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          wirt α 0 (cplx R₁') 0 = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          dz j (dzbar j (cplx R₁')) 0 = 0) ∧
        (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
          midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
          wirt α 0 (dzbar j (cplx R₁')) 0 = 0) ∧
        (∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
          ‖wirt α β (cplx R₁') w‖ ≤ C' (midxAbs α + midxAbs β))) := by
    refine ⟨⟨H.cl_i_len, H.cl_i_mem, H.cl_i_two⟩, ?_⟩
    let R₁' : Cn n → ℝ := fun w => γ⁻¹ * H.R₁ (Φ w)
    refine ⟨R₁', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact contDiffOn_const.mul (H.cl_v_smooth.comp hΦ_cdOn hmaps)
    · dsimp only [R₁']
      rw [hΦ0, H.cl_v_zero, mul_zero]
    · have hR1_diff : DifferentiableAt ℝ H.R₁ 0 :=
        (H.cl_v_smooth.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
          (by simp)
      have hR1_hfda : HasFDerivAt H.R₁ (0 : Cn n →L[ℝ] ℝ) (Φ 0) := by
        rw [hΦ0, ← H.cl_v_dzero]
        exact hR1_diff.hasFDerivAt
      have hΦ_hfda : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 :=
        (hΦ_cd.differentiable (by simp) 0).hasFDerivAt
      have hcomp := (hR1_hfda.comp 0 hΦ_hfda).const_mul γ⁻¹
      simpa [R₁'] using hcomp.fderiv
    · intro w hw
      dsimp only [s, R₁']
      rw [hs0_coeff, H.cl_v_eq (Φ w) (hmaps hw)]
      have hre : (Φ w ⟨0, S.n_pos⟩).re = γ * (w ⟨0, S.n_pos⟩).re := by
        simp [Φ, he0]
      have hsum : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖Φ w k‖ ^ 2 else 0) =
          γ * ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · have hek : e k = Real.rpow γ (1 / 2) := hek_levi k hk.1 hk.2
          have hnorm_k : ‖(e k : ℂ)‖ = Real.rpow γ (1 / 2) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he_pos k), hek]
          have hsq : Real.rpow γ (1 / 2) ^ 2 = γ := by
            rw [← rpow_natCast' (Real.rpow γ (1 / 2)) 2, rpow_mul' hγ_pos.le]
            norm_num [rpow_one']
          rw [show Φ w k = (e k : ℂ) * w k from rfl, norm_mul, mul_pow, hnorm_k, hsq]
        · ring
      rw [hre, hsum]
      have hne : γ ≠ 0 := hγ_pos.ne'
      field_simp [hne]
    · intro α hα0 hα1 hαT
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        H.cl_v_smooth.cplx hmaps).1 α 0 0 h0_mem
      have hR1'_eq : cplx R₁' = fun y => (γ⁻¹ : ℂ) * (cplx H.R₁ ∘ Φ) y := by
        funext y; simp [cplx, R₁']
      rw [hR1'_eq, congrFun (wirt_const_mul α 0 (γ⁻¹ : ℂ) (cplx H.R₁ ∘ Φ)) 0, hde, hΦ0_raw,
        H.cl_v_a α hα0 hα1 hαT, mul_zero, mul_zero]
    · intro j hj1 hjp
      rw [← wirt_unitMidx_left j (dzbar j (cplx R₁')), ← wirt_single_bar_eq]
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        H.cl_v_smooth.cplx hmaps).1 (unitMidx j) (unitMidx j) 0 h0_mem
      have hR1'_eq : cplx R₁' = fun y => (γ⁻¹ : ℂ) * (cplx H.R₁ ∘ Φ) y := by
        funext y; simp [cplx, R₁']
      rw [hR1'_eq, congrFun (wirt_const_mul (unitMidx j) (unitMidx j) (γ⁻¹ : ℂ)
        (cplx H.R₁ ∘ Φ)) 0, hde, hΦ0_raw, wirt_single_bar_eq, wirt_unitMidx_left,
        H.cl_v_b j hj1 hjp, mul_zero, mul_zero]
    · intro j α hj1 hjp hαT hzero
      rw [← wirt_single_bar_eq]
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        H.cl_v_smooth.cplx hmaps).1 α (unitMidx j) 0 h0_mem
      have hR1'_eq : cplx R₁' = fun y => (γ⁻¹ : ℂ) * (cplx H.R₁ ∘ Φ) y := by
        funext y; simp [cplx, R₁']
      rw [hR1'_eq, congrFun (wirt_const_mul α (unitMidx j) (γ⁻¹ : ℂ)
        (cplx H.R₁ ∘ Φ)) 0, hde, hΦ0_raw, wirt_single_bar_eq,
        H.cl_v_c j α hj1 hjp hαT hzero, mul_zero, mul_zero]
    · intro α β w hw
      let Q1 : Cn n → ℂ := cplx (fun u : Cn n => 2 * (u ⟨0, S.n_pos⟩).re)
      let Q2 : Cn n → ℂ := fun u => ∑ k : Fin n, termSq' p k u
      let Q : Cn n → ℝ := fun u =>
        2 * (u ⟨0, S.n_pos⟩).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0
      have hQ_eq : cplx Q = Q1 + Q2 := by
        funext u
        simp only [Q, Q1, Q2, cplx, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [termSq', *]
      have hQ1_cd : ContDiff ℝ ∞ Q1 := contDiff_two_re_coord' ⟨0, S.n_pos⟩
      have hQ2_cd : ContDiff ℝ ∞ Q2 := ContDiff.sum fun k _ => contDiff_termSq' p k
      have hQ_cd : ContDiff ℝ ∞ (cplx Q) := by rw [hQ_eq]; exact hQ1_cd.add hQ2_cd
      have hQ_norm : ‖wirt α β (cplx Q) w‖ ≤ (n : ℝ) * R ^ 2 + 2 * R + 2 := by
        rw [hQ_eq, wirt_add α β (SmoothNear.of_contDiff hQ1_cd w) (SmoothNear.of_contDiff hQ2_cd w),
          wirt_sum_on α β Finset.univ (fun k _ => (contDiff_termSq' p k).contDiffOn)
            isOpen_univ (by simp) (Set.mem_univ w)]
        have h1 : ‖wirt α β Q1 w‖ ≤ 2 * R := norm_wirt_two_re_coord_le_R α β ⟨0, S.n_pos⟩ hR hw
        have h2 : ‖∑ k : Fin n, wirt α β (termSq' p k) w‖ ≤ (n : ℝ) * R ^ 2 := by
          calc ‖∑ k : Fin n, wirt α β (termSq' p k) w‖
              ≤ ∑ k : Fin n, ‖wirt α β (termSq' p k) w‖ := norm_sum_le _ _
            _ ≤ ∑ _ : Fin n, R ^ 2 :=
                Finset.sum_le_sum fun k _ => norm_wirt_termSq_le_R p α β k hR hw
            _ = (n : ℝ) * R ^ 2 := by simp
        exact (norm_add_le _ _).trans (by linarith)
      have hev : cplx R₁' =ᶠ[nhds w] cplx (s ⟨0, S.n_pos⟩) - cplx Q := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds hw] with u hu
        change (R₁' u : ℂ) = (s ⟨0, S.n_pos⟩ u : ℂ) - (Q u : ℂ)
        have hs0_u : s ⟨0, S.n_pos⟩ u = Q u + R₁' u := by
          dsimp only [s, R₁', Q]
          rw [hs0_coeff, H.cl_v_eq (Φ u) (hmaps hu)]
          have hre : (Φ u ⟨0, S.n_pos⟩).re = γ * (u ⟨0, S.n_pos⟩).re := by
            simp [Φ, he0]
          have hsum : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖Φ u k‖ ^ 2 else 0) =
              γ * ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hk
            · have hek : e k = Real.rpow γ (1 / 2) := hek_levi k hk.1 hk.2
              have hnorm_k : ‖(e k : ℂ)‖ = Real.rpow γ (1 / 2) := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he_pos k), hek]
              have hsq : Real.rpow γ (1 / 2) ^ 2 = γ := by
                rw [← rpow_natCast' (Real.rpow γ (1 / 2)) 2, rpow_mul' hγ_pos.le]
                norm_num [rpow_one']
              rw [show Φ u k = (e k : ℂ) * u k from rfl, norm_mul, mul_pow, hnorm_k, hsq]
            · ring
          rw [hre, hsum]
          have hne : γ ≠ 0 := hγ_pos.ne'
          field_simp [hne]
        rw [hs0_u]
        push_cast
        ring
      have hs0_sm : SmoothNear (cplx (s ⟨0, S.n_pos⟩)) w :=
        SmoothNear.of_contDiffOn (hs_cdOn ⟨0, S.n_pos⟩ (Or.inl rfl)).cplx (isOpen_polydiscR R) hw
      have hQ_sm : SmoothNear (cplx Q) w := SmoothNear.of_contDiff hQ_cd w
      rw [wirt_congr_of_eventuallyEq α β hev, wirt_sub α β hs0_sm hQ_sm]
      have hs_b := step5_10.1 ⟨0, S.n_pos⟩ (Or.inl rfl) α β w hw
      exact (norm_sub_le _ _).trans (by dsimp only [C']; linarith)
  have step12 :
      (∃ Rk' : Fin n → Cn n → ℝ,
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ContDiffOn ℝ ∞ (Rk' k) (polydiscR n R)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
          s k w = 2 * (w k).re + Rk' k w) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
            (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk' k)) 0 = 0) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          dz k (cplx (Rk' k)) 0 = 0) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
            ‖wirt α β (cplx (Rk' k)) w‖ ≤ C' (midxAbs α + midxAbs β))) ∧
      (∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
          ‖wirt α β ((L' k).coeff i) w‖ ≤ C' (midxAbs α + midxAbs β)) := by
    refine ⟨?_, ?_⟩
    · let Rk' : Fin n → Cn n → ℝ := fun k w =>
        Real.rpow γ (-listRecip n H.Λ k) * H.Rk k (Φ w)
      refine ⟨Rk', ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hkv
        exact contDiffOn_const.mul ((H.cl_vi_smooth k hk1 hkv).comp hΦ_cdOn hmaps)
      · intro k hk1 hkv w hw
        have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
        have hek : e k = Real.rpow γ (listRecip n H.Λ k) := by
          dsimp only [e]
          rw [scaleVec_of_lt H.Λ γ (H.DReal γ) hk_len, listRecip_of_lt H.Λ hk_len, one_div]
        have hinv_k : Real.rpow γ (-listRecip n H.Λ k) * e k = 1 := by
          rw [hek, ← rpow_add' hγ_pos, neg_add_cancel, rpow_zero']
        dsimp only [s, Rk']
        rw [H.cl_vi_eq k hk1 hkv (Φ w) (hmaps hw), mul_add]
        congr 1
        have hre : (Φ w k).re = e k * (w k).re := by simp [Φ]
        rw [hre]
        calc Real.rpow γ (-listRecip n H.Λ k) * (2 * (e k * (w k).re))
            = 2 * ((Real.rpow γ (-listRecip n H.Λ k) * e k) * (w k).re) := by ring
          _ = 2 * (w k).re := by rw [hinv_k, one_mul]
      · intro k hk1 hkv α hα1 hαT hzero
        have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
          (H.cl_vi_smooth k hk1 hkv).cplx hmaps).1 α 0 0 h0_mem
        have hRk'_eq : cplx (Rk' k) =
            fun y => (Real.rpow γ (-listRecip n H.Λ k) : ℂ) * (cplx (H.Rk k) ∘ Φ) y := by
          funext y; simp [cplx, Rk']
        rw [hRk'_eq, congrFun (wirt_const_mul α 0 (Real.rpow γ (-listRecip n H.Λ k) : ℂ)
          (cplx (H.Rk k) ∘ Φ)) 0, hde, hΦ0_raw, H.cl_vi_a k hk1 hkv α hα1 hαT hzero,
          mul_zero, mul_zero]
      · intro k hk1 hkv
        rw [← wirt_unitMidx_left k (cplx (Rk' k))]
        have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
          (H.cl_vi_smooth k hk1 hkv).cplx hmaps).1 (unitMidx k) 0 0 h0_mem
        have hRk'_eq : cplx (Rk' k) =
            fun y => (Real.rpow γ (-listRecip n H.Λ k) : ℂ) * (cplx (H.Rk k) ∘ Φ) y := by
          funext y; simp [cplx, Rk']
        rw [hRk'_eq, congrFun (wirt_const_mul (unitMidx k) 0 (Real.rpow γ (-listRecip n H.Λ k) : ℂ)
          (cplx (H.Rk k) ∘ Φ)) 0, hde, hΦ0_raw, wirt_unitMidx_left, H.cl_vi_b k hk1 hkv,
          mul_zero, mul_zero]
      · intro k hk1 hkv α β w hw
        have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
        have hek : e k = Real.rpow γ (listRecip n H.Λ k) := by
          dsimp only [e]
          rw [scaleVec_of_lt H.Λ γ (H.DReal γ) hk_len, listRecip_of_lt H.Λ hk_len, one_div]
        have hinv_k : Real.rpow γ (-listRecip n H.Λ k) * e k = 1 := by
          rw [hek, ← rpow_add' hγ_pos, neg_add_cancel, rpow_zero']
        have hev : cplx (Rk' k) =ᶠ[nhds w]
            cplx (s k) - cplx (fun u : Cn n => 2 * (u k).re) := by
          filter_upwards [(isOpen_polydiscR R).mem_nhds hw] with u hu
          change (Rk' k u : ℂ) = (s k u : ℂ) - ((2 * (u k).re : ℝ) : ℂ)
          have hsk_u : s k u = 2 * (u k).re + Rk' k u := by
            dsimp only [s, Rk']
            rw [H.cl_vi_eq k hk1 hkv (Φ u) (hmaps hu), mul_add]
            congr 1
            have hre : (Φ u k).re = e k * (u k).re := by simp [Φ]
            rw [hre]
            calc Real.rpow γ (-listRecip n H.Λ k) * (2 * (e k * (u k).re))
                = 2 * ((Real.rpow γ (-listRecip n H.Λ k) * e k) * (u k).re) := by ring
              _ = 2 * (u k).re := by rw [hinv_k, one_mul]
          rw [hsk_u]
          push_cast
          ring
        have hsk_sm : SmoothNear (cplx (s k)) w :=
          SmoothNear.of_contDiffOn (hs_cdOn k (Or.inr ⟨hk1, hkv⟩)).cplx (isOpen_polydiscR R) hw
        have hre_sm : SmoothNear (cplx (fun u : Cn n => 2 * (u k).re)) w :=
          SmoothNear.of_contDiff (contDiff_two_re_coord' k) w
        rw [wirt_congr_of_eventuallyEq α β hev, wirt_sub α β hsk_sm hre_sm]
        have hs_b := step5_10.1 k (Or.inr ⟨hk1, hkv⟩) α β w hw
        have hre_b := norm_wirt_two_re_coord_le_R α β k hR hw
        have hnR2_nn : 0 ≤ (n : ℝ) * R ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg R)
        exact (norm_sub_le _ _).trans (by dsimp only [C']; linarith)
    · intro k i hk1 hkv α β w hw
      have hL_b := step5_10.2 k i hk1 hkv α β w hw
      have hnR2_nn : 0 ≤ (n : ℝ) * R ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg R)
      dsimp only [C']
      linarith
  let pullVF : VField n → VField n := fun X =>
    VField.ofCoeff fun j w => X.coeff j (Φ w) * ((e j : ℂ))⁻¹
  let cVec : Fin n → ℝ := fun i => Real.rpow γ (listRecip n H.Λ i)
  have hcVec_pos : ∀ i : Fin n, 0 < cVec i := fun i => Real.rpow_pos_of_pos hγ_pos _
  have hL'_eq_smul : ∀ i : Fin n, L' i = (cVec i : ℂ) • pullVF (H.L i) := by
    intro i
    funext w
    apply Cn.ext
    intro k
    change ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) * (H.L i).coeff k (Φ w) =
      (cVec i : ℂ) * ((H.L i).coeff k (Φ w) * ((e k : ℂ))⁻¹)
    simp only [cVec, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have heval_word : ∀ (u : C84.Word n), ∀ y ∈ polydiscR n R,
      C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩)) (C84.Word.realize L' u) y =
        ((γ⁻¹ * (u.map fun x => cVec x.1).prod : ℝ) : ℂ) *
          C84.evalListDdbar (cplx H.r1) (C84.Word.realize H.L u) (Φ y) := by
    intro u y hy
    have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
      H.smooth_r1.cplx hmaps).2.2.2 (inv_pos.mpr hγ_pos) hcVec_pos H.L u y hy
    have hs0_eq : cplx (s ⟨0, S.n_pos⟩) = fun x => ((γ⁻¹ : ℝ) : ℂ) * cplx H.r1 (Φ x) := by
      funext x
      change ((s ⟨0, S.n_pos⟩ x : ℝ) : ℂ) = ((γ⁻¹ : ℝ) : ℂ) * ((H.rSys ⟨0, S.n_pos⟩ (Φ x) : ℝ) : ℂ)
      dsimp only [s]
      rw [hs0_coeff, Complex.ofReal_mul]
    have hL'_fn : L' = fun k => (cVec k : ℂ) • pullVF (H.L k) := funext hL'_eq_smul
    rw [hs0_eq, hL'_fn]
    exact hde
  have step13 :
      (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ w ∈ polydiscR n R,
        B.c_viii ≤
          (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
            (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ∧
        (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
          (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ≤ B.C_viii) ∧
      (∀ w ∈ polydiscR n R,
        B.c_viii ≤ ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ∧
        ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ≤ B.C_viii) := by
    refine ⟨?_, ?_⟩
    · intro k hk1 hkp w hw
      have hkv : k.val < v := Nat.lt_of_le_of_lt hkp H.hpv
      have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
      have hck : cVec k = Real.rpow γ (1 / 2) := by
        dsimp only [cVec]
        rw [listRecip_of_lt H.Λ hk_len, H.cl_i_two k.val hk_len hk1 hkp, one_div]
      have hev := heval_word [(k, false), (k, true)] w hw
      have hprod : γ⁻¹ * (([(k, false), (k, true)] : C84.Word n).map fun x => cVec x.1).prod = 1 := by
        simp only [_root_.List.map_cons, _root_.List.map_nil, _root_.List.prod_cons,
          _root_.List.prod_nil, mul_one, hck]
        rw [← rpow_add' hγ_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one',
          inv_mul_cancel₀ hγ_pos.ne']
      rw [hprod, Complex.ofReal_one, one_mul] at hev
      change CVField.ddbar (cplx (s ⟨0, S.n_pos⟩)) (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w =
        CVField.ddbar (cplx H.r1) (CVField.ofHol (H.L k)) (CVField.ofBar (H.L k)) (Φ w) at hev
      rw [hev]
      exact H.cl_viii_levi k hk1 hkp (Φ w) (hmaps hw)
    · intro w hw
      have hmat :
          leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w =
            leviSubmatrix H.L p H.toApproxBoundarySystem.p_lt_n (Φ w) := by
        have hp_lt_n : p < n := H.toApproxBoundarySystem.p_lt_n
        ext a b
        simp only [leviSubmatrix_apply]
        have ha_lt : a.val < p := a.isLt
        have hb_lt : b.val < p := b.isLt
        have ha1 : 1 ≤ (⟨a.val + 1, by omega⟩ : Fin n).val := by simp
        have hap : (⟨a.val + 1, by omega⟩ : Fin n).val ≤ p := by simp
        have hb1 : 1 ≤ (⟨b.val + 1, by omega⟩ : Fin n).val := by simp
        have hbp : (⟨b.val + 1, by omega⟩ : Fin n).val ≤ p := by simp
        have hav : a.val + 1 < v := Nat.lt_of_le_of_lt (by omega) H.hpv
        have ha_len : a.val + 1 < H.Λ.length := by rw [H.cl_i_len]; exact hav
        have hca : Real.rpow γ (listRecip n H.Λ ⟨a.val + 1, by omega⟩) = Real.rpow γ (1 / 2) := by
          rw [listRecip_of_lt H.Λ ha_len, H.cl_i_two (a.val + 1) ha_len ha1 hap, one_div]
        have heb : e ⟨b.val + 1, by omega⟩ = Real.rpow γ (1 / 2) := hek_levi _ hb1 hbp
        change ((Real.rpow γ (listRecip n H.Λ ⟨a.val + 1, by omega⟩) *
              (e ⟨b.val + 1, by omega⟩)⁻¹ : ℝ) : ℂ) *
            (H.L ⟨a.val + 1, by omega⟩).coeff ⟨b.val + 1, by omega⟩ (Φ w) =
          (H.L ⟨a.val + 1, by omega⟩).coeff ⟨b.val + 1, by omega⟩ (Φ w)
        have hpos : (0 : ℝ) < Real.rpow γ (1 / 2) := Real.rpow_pos_of_pos hγ_pos _
        rw [hca, heb, mul_inv_cancel₀ hpos.ne',
          Complex.ofReal_one, one_mul]
      rw [hmat]
      exact H.cl_viii_det (Φ w) (hmaps hw)
  have step14 :
      (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
        ∀ w ∈ polydiscR n R, (L' i).apply (cplx (s k)) w = 0) ∧
      (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
        ∀ w ∈ polydiscR n R,
          CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
            (CVField.ofHol (L' i)) (CVField.ofBar (L' j)) w = 0) := by
    refine ⟨?_, ?_⟩
    · intro i k hi1 hiv hk hki w hw
      have hr_cd : ContDiffOn ℝ ∞ (cplx (H.rSys k)) (unitPolydisc n) := by
        rcases hk with h0 | ⟨hp1, hkv⟩
        · have hk0 : k = ⟨0, S.n_pos⟩ := Fin.ext h0
          rw [hk0]; exact H.smooth_r1.cplx
        · exact (H.smooth_rk k hp1 hkv).cplx
      have hde := (dilationEquivariance he_pos (isOpen_polydiscR R) isOpen_unitPolydisc
        hr_cd hmaps).2.1 (H.L i) (cplx (H.rSys k)) w hw
      have hL'_apply : ∀ (g : Cn n → ℂ) (y : Cn n),
          (L' i).apply g y = (cVec i : ℂ) * (pullVF (H.L i)).apply g y := by
        intro g y
        rw [hL'_eq_smul i, VField.apply_def, VField.apply_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Pi.smul_apply, mul_assoc]
      have hsk_eq : cplx (s k) =
          fun y => (Real.rpow γ (-listRecip n H.Λ k) : ℂ) * (cplx (H.rSys k) ∘ Φ) y := by
        funext y; simp [cplx, s]
      rw [hL'_apply, hsk_eq, VField.apply_const_mul, hde.1,
        H.cl_ix_tang i k hi1 hiv hk hki (Φ w) (hmaps hw), mul_zero, mul_zero]
    · intro i j hj1 hjp hi1 hiv hij w hw
      have hev := heval_word [(i, false), (j, true)] w hw
      change CVField.ddbar (cplx (s ⟨0, S.n_pos⟩)) (CVField.ofHol (L' i)) (CVField.ofBar (L' j)) w =
        ((γ⁻¹ * (cVec i * (cVec j * 1)) : ℝ) : ℂ) *
          CVField.ddbar (cplx H.r1) (CVField.ofHol (H.L i)) (CVField.ofBar (H.L j)) (Φ w) at hev
      have hcl := H.cl_ix_orth i j hj1 hjp hi1 hiv hij (Φ w) (hmaps hw)
      change CVField.ddbar (cplx H.r1) (CVField.ofHol (H.L i)) (CVField.ofBar (H.L j)) (Φ w) = 0 at hcl
      rw [hev, hcl, mul_zero]
  have step15_16 :
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (H.w k).length) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (H.w k).IsRangeWord (p + 1) k.val) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (H.w k).IsOrdered) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        1 ≤ (H.w k).countIdx k ∧
        (∑ μ : Fin n,
          if p + 1 ≤ μ.val ∧ μ ≤ k then
            ((H.w k).countIdx μ : ℝ) / H.Λ.getD μ.val 0
          else 0) = 1) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        B.c_xi ≤
          ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
            (C84.Word.realize L' (H.w k)) 0‖ ∧
        ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
          (C84.Word.realize L' (H.w k)) 0‖ ≤ B.C_xi) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
        s k w =
          C84.realPartChoice (H.useIm k)
            (C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
              (C84.Word.realize L' (H.w k).tail) w)) := by
    refine ⟨H.cl_xi_len, H.cl_xi_alpha, H.cl_xi_beta, H.cl_xi_gamma, ?_, ?_⟩
    · intro k hk1 hkv
      have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
      have hrange : ∀ x ∈ H.w k, p + 1 ≤ x.1.val ∧ x.1 ≤ k := by
        intro x hx
        have h := (H.cl_xi_alpha k hk1 hkv).2 x hx
        exact ⟨h.1, Fin.le_def.mpr h.2⟩
      have hprod_w :
          ((H.w k).map fun x => cVec x.1).prod = γ := by
        change ((H.w k).map fun x => Real.rpow γ (listRecip n H.Λ x.1)).prod = γ
        rw [word_map_rpow_prod hγ_pos k p hk_len (H.w k) hrange,
          (H.cl_xi_gamma k hk1 hkv).2, rpow_one']
      have hev := heval_word (H.w k) 0 h0_mem
      rw [hprod_w, inv_mul_cancel₀ hγ_pos.ne', Complex.ofReal_one, one_mul, hΦ0] at hev
      rw [hev]
      exact H.cl_xi_delta k hk1 hkv
    · intro k hk1 hkv w hw
      have hk_len : k.val < H.Λ.length := by rw [H.cl_i_len]; exact hkv
      have hfe := firstEntry H.toApproxBoundarySystem k hk1 hkv
      obtain ⟨b, hb⟩ := hfe.1
      have hrange_tail : ∀ x ∈ (H.w k).tail, p + 1 ≤ x.1.val ∧ x.1 ≤ k := by
        intro x hx
        have hx_mem : x ∈ H.w k := by
          rw [hb]
          exact _root_.List.mem_cons_of_mem _ hx
        have h := (H.cl_xi_alpha k hk1 hkv).2 x hx_mem
        exact ⟨h.1, Fin.le_def.mpr h.2⟩
      have hprod_tail :
          ((H.w k).tail.map fun x => cVec x.1).prod =
            Real.rpow γ (1 - 1 / H.Λ.getD k.val 0) := by
        change ((H.w k).tail.map fun x => Real.rpow γ (listRecip n H.Λ x.1)).prod = _
        rw [word_map_rpow_prod hγ_pos k p hk_len (H.w k).tail hrange_tail]
        exact congrArg (Real.rpow γ) hfe.2.2.2
      have hγ_inv_eq : γ⁻¹ = Real.rpow γ (-1) := by
        rw [rpow_neg' hγ_pos.le, rpow_one']
      have hcoeff_tail :
          γ⁻¹ * ((H.w k).tail.map fun x => cVec x.1).prod =
            Real.rpow γ (-listRecip n H.Λ k) := by
        rw [hprod_tail, hγ_inv_eq, ← rpow_add' hγ_pos, listRecip_of_lt H.Λ hk_len]
        congr 1
        simp [hk_len, one_div]
        ring
      have hev := heval_word (H.w k).tail w hw
      have hcl := H.cl_xii k hk1 hkv (Φ w) (hmaps hw)
      change H.rSys k (Φ w) =
        C84.realPartChoice (H.useIm k)
          (C84.evalListDdbar (cplx H.r1) (C84.Word.realize H.L (H.w k).tail) (Φ w)) at hcl
      rw [hev, hcoeff_tail, realPartChoice_real_mul, ← hcl]
  have step17 : ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1 := by
    have heq := step2.1 ⟨0, S.n_pos⟩ (Or.inl rfl) αBar βBar 0 h0_mem
    rw [hΦ0, hrecip0] at heq
    change ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1
    have hc_pos : 0 < ‖H.c αBar βBar‖ := norm_pos_iff.mpr hF_mem_P.2.2.2
    have hbBar_pos : (0 : ℝ) < (H.b (αBar + βBar) : ℝ) := by exact_mod_cast hbBar_ge1
    have hDγ_pow :
        Real.rpow (H.DReal γ) (H.b (αBar + βBar) : ℝ) =
          Real.rpow γ ((H.b (αBar + βBar) : ℝ) / lam_star) * ‖H.c αBar βBar‖⁻¹ := by
      rw [hDReal_eq γ hγ_Icc, mul_rpow' (rpow_nonneg' hγ_pos.le _) (rpow_nonneg' hc_pos.le _),
        rpow_mul' hγ_pos.le, rpow_mul' hc_pos.le,
        show (1 / lam_star) * (H.b (αBar + βBar) : ℝ) = (H.b (αBar + βBar) : ℝ) / lam_star by ring,
        show -(1 / (H.b (αBar + βBar) : ℝ)) * (H.b (αBar + βBar) : ℝ) = -1 by
          field_simp [hbBar_pos.ne'],
        rpow_neg' hc_pos.le, rpow_one']
    rw [heq]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg' hγ_pos.le _),
      abs_of_nonneg (rpow_nonneg' hDγ_pos.le _)]
    change Real.rpow γ (-1 + H.a (αBar + βBar)) * Real.rpow (H.DReal γ) (H.b (αBar + βBar) : ℝ) *
        ‖H.c αBar βBar‖ = 1
    rw [hDγ_pow, ← mul_assoc, ← rpow_add' hγ_pos,
      show -1 + H.a (αBar + βBar) + (H.b (αBar + βBar) : ℝ) / lam_star = 0 by linarith,
      rpow_zero', one_mul, inv_mul_cancel₀ hc_pos.ne']
  exact ⟨step1, step3, step4, step5_10,
    ⟨step11.1, step11.2, step12.1, step12.2, step13, step14, step15_16⟩, step17⟩

end Catlin.C87
