import Catlin.C87.W7ba.RescaledClass
import Catlin.Cited.Cramer
import Catlin.Cited.MeanValue
import Catlin.Cited.LeibnizWirtinger
import Catlin.Cited.BlockTriangularDet

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

/-! ### Explicit constants and linear system definitions -/

private noncomputable def B_M (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (n + 1 : ℝ) * (2 : ℝ) ^ m * K (m + 2) * K m

private noncomputable def B_det (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((2 : ℝ) ^ m * B_M n K m) ^ n

private noncomputable def B_detInv (c_inv : ℝ) (Bd : ℕ → ℝ) : ℕ → ℝ
  | 0 => c_inv
  | m + 1 => max (B_detInv c_inv Bd m) (c_inv * (2 : ℝ) ^ (m + 1) * Bd (m + 1) * B_detInv c_inv Bd m)

private noncomputable def C_S (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  (n + 1 : ℝ) ^ 4 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (n + 1) * (K 1 + 1) ^ (n + 2) * K 2

private noncomputable def eps1_const (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  min (1 / 2 : ℝ) (((2 * C_S n K)⁻¹) ^ 3)

private noncomputable def C_rho (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  4 * K 0 * ((n + 1 : ℝ) * (n.factorial : ℝ) * (B_M n K 0) ^ n * (2 * (n + 1 : ℝ) * B_M n K 1))

private noncomputable def rhoU_const (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  min (1 / 2 : ℝ) (C_rho n K)⁻¹

private noncomputable def rho0_const (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  rhoU_const n K / 2

private def U_theta_set (n : ℕ) (K : ℕ → ℝ) : Set (Cn n) :=
  polydiscR n (rhoU_const n K)

private noncomputable def C_9c (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  2 * (n.factorial : ℝ) * (n : ℝ) ^ 2 * (K 0) ^ 2 * K 2 * (B_M n K 0) ^ n

private noncomputable def K_double_prime (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (C_9c n K)
    ((n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K m * B_detInv (4 * K 0) (B_det n K) m * B_M n K m)

/-- Matrix `M(w)` (`v × v`) of the linear system defining `L_θ` (`c87:aux:W7b-Ltheta` Step 1). -/
private noncomputable def sysMatrix {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (w : Cn n) : Matrix (Fin v) (Fin v) ℂ :=
  Matrix.of fun i k =>
    let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
    let k' : Fin n := ⟨k.val, Nat.lt_trans k.isLt hvn⟩
    if i.val = 0 then
      dz k' (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w
    else if i.val ≤ p then
      CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (VField.coord k')) (CVField.ofBar (L_sys i')) w
    else
      dz k' (cplx (S_sys i')) w

/-- Column-`s` right-hand-side vector `g_s(w)` (`s ≥ v`) of the linear system. -/
private noncomputable def sysRHSBasis {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (s : Fin n) (w : Cn n) : Fin v → ℂ :=
  fun i =>
    let i' : Fin n := ⟨i.val, Nat.lt_trans i.isLt hvn⟩
    if i.val = 0 then
      dz s (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w
    else if i.val ≤ p then
      CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (CVField.ofHol (VField.coord s)) (CVField.ofBar (L_sys i')) w
    else
      dz s (cplx (S_sys i')) w

/-- Total right-hand-side `-g_θ(w)` of `M(w) a(w) = -g_θ(w)`. -/
private noncomputable def sysRHS {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (θ : Cn n) (w : Cn n) : Fin v → ℂ :=
  - ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
      θ s • sysRHSBasis S_sys L_sys v p hvn s w

/-- Basis solution `a_{k, s}(w)` for `k < v`, `s ≥ v`. -/
private noncomputable def aBasisOf {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (k s : Fin n) (w : Cn n) : ℂ :=
  if hk : k.val < v then
    -(((sysMatrix S_sys L_sys v p hvn w)⁻¹.mulVec
        (sysRHSBasis S_sys L_sys v p hvn s w)) ⟨k.val, hk⟩)
  else 0

/-- Constructed `(1, 0)` field `L_θ(w)`. -/
private noncomputable def lThetaOf {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (θ : Cn n) : VField n :=
  VField.ofCoeff fun k w =>
    if hk : k.val < v then
      ((sysMatrix S_sys L_sys v p hvn w)⁻¹.mulVec
        (sysRHS S_sys L_sys v p hvn θ w)) ⟨k.val, hk⟩
    else θ k

/-! ### Helper lemmas for constants, algebra, and Wirtinger computations -/

private theorem one_le_K_of_isPackageSeq {K : ℕ → ℝ} (hK : IsPackageSeq K) (m : ℕ) : 1 ≤ K m :=
  hK.2.trans (hK.1 (Nat.zero_le m))

private theorem one_le_B_M {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K) (m : ℕ) :
    1 ≤ B_M n K m := by
  unfold B_M
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hk1 : 1 ≤ K (m + 2) := one_le_K_of_isPackageSeq hK (m + 2)
  have hk2 : 1 ≤ K m := one_le_K_of_isPackageSeq hK m
  have hp1 : 1 ≤ (n + 1 : ℝ) * (2 : ℝ) ^ m := by nlinarith
  have hp2 : 1 ≤ (n + 1 : ℝ) * (2 : ℝ) ^ m * K (m + 2) := by nlinarith
  nlinarith

private theorem monotone_B_M (n : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    Monotone (B_M n K) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold B_M
  have hn0 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by gcongr; norm_num; exact Nat.le_succ m
  have hk0 : 0 ≤ K m := by linarith [one_le_K_of_isPackageSeq hK m]
  have hk20 : 0 ≤ K (m + 2) := by linarith [one_le_K_of_isPackageSeq hK (m + 2)]
  have hk30 : 0 ≤ K (m + 3) := by linarith [one_le_K_of_isPackageSeq hK (m + 3)]
  have hka : K m ≤ K (m + 1) := hK.1 (Nat.le_succ m)
  have hkb : K (m + 2) ≤ K (m + 3) := hK.1 (Nat.le_succ (m + 2))
  have hm1 : (n + 1 : ℝ) * (2 : ℝ) ^ m ≤ (n + 1 : ℝ) * (2 : ℝ) ^ (m + 1) :=
    mul_le_mul_of_nonneg_left h2le hn0
  have hm2 : (n + 1 : ℝ) * (2 : ℝ) ^ m * K (m + 2) ≤ (n + 1 : ℝ) * (2 : ℝ) ^ (m + 1) * K (m + 3) :=
    mul_le_mul hm1 hkb hk20 (mul_nonneg hn0 (by positivity))
  exact mul_le_mul hm2 hka hk0 (mul_nonneg (mul_nonneg hn0 (by positivity)) hk30)

private theorem one_le_B_det {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K) (m : ℕ) :
    1 ≤ B_det n K m := by
  unfold B_det
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ m * B_M n K m := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hbm : 1 ≤ B_M n K m := one_le_B_M hK m
    nlinarith
  have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ m * B_M n K m) ^ n := one_le_pow₀ hbase
  nlinarith

private theorem monotone_B_det (n : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    Monotone (B_det n K) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold B_det
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  have hbm0 : 0 ≤ B_M n K m := by linarith [one_le_B_M (n := n) hK m]
  have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by gcongr; norm_num; exact Nat.le_succ m
  have hbmle : B_M n K m ≤ B_M n K (m + 1) := monotone_B_M n hK (Nat.le_succ m)
  have hm1 : (2 : ℝ) ^ m * B_M n K m ≤ (2 : ℝ) ^ (m + 1) * B_M n K (m + 1) :=
    mul_le_mul h2le hbmle hbm0 (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hbm0) hm1 n) hfac

private theorem one_le_B_detInv {c_inv : ℝ} {Bd : ℕ → ℝ} (hc : 1 ≤ c_inv) (m : ℕ) :
    1 ≤ B_detInv c_inv Bd m := by
  induction m with
  | zero => exact hc
  | succ m ih => exact le_max_of_le_left ih

private theorem monotone_B_detInv (c_inv : ℝ) (Bd : ℕ → ℝ) :
    Monotone (B_detInv c_inv Bd) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

private theorem sum_fin_split_v {n v : ℕ} (hvn : v < n) (f : Fin n → ℂ) :
    (∑ k : Fin n, f k) =
      (∑ k : Fin v, f ⟨k.val, Nat.lt_trans k.isLt hvn⟩) +
        ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val), f s := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun k : Fin n => k.val < v) f]
  congr 1
  · refine (Finset.sum_bij (fun k _ => ⟨k.val, Nat.lt_trans k.isLt hvn⟩) ?_ ?_ ?_ ?_).symm
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro y hy
      exact ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      rfl
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private theorem ddbar_coord_ofBar_eq_sum {n : ℕ} (f : Cn n → ℂ) (k : Fin n) (M : VField n)
    (w : Cn n) :
    CVField.ddbar f (CVField.ofHol (VField.coord k)) (CVField.ofBar M) w =
      ∑ m : Fin n, dz k (dzbar m f) w * conj (M.coeff m w) := by
  rw [ddbar_ofHol_ofBar_sum]
  rw [Finset.sum_eq_single k]
  · simp [VField.coord]
  · intro j _ hjk
    refine Finset.sum_eq_zero fun m _ => ?_
    have hcoeff : (VField.coord k).coeff j w = 0 := by
      simp [VField.coord, VField.coeff, hjk]
    change dz j (dzbar m f) w * (VField.coord k).coeff j w * conj (M.coeff m w) = 0
    rw [hcoeff, mul_zero, zero_mul]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private theorem cplx_two_re_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => 2 * (w i).re) = fun w => w i + conj (w i) := by
  funext w
  apply Complex.ext <;> (simp; try ring)

private theorem cplx_normSq_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => ‖w i‖ ^ 2) = fun w => w i * conj (w i) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dz_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dz j (fun w : Cn n => conj (w i)) x = 0 := by
  rw [← Complex.conj_conj (dz j (fun w : Cn n => conj (w i)) x), conj_dz]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dzbar_coord, map_zero]

private theorem dzbar_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dzbar j (fun w : Cn n => conj (w i)) x = if i = j then 1 else 0 := by
  rw [← Complex.conj_conj (dzbar j (fun w : Cn n => conj (w i)) x), conj_dzbar]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dz_coord]
  by_cases hij : i = j <;> simp [hij]

private theorem dz_two_re {n : ℕ} (k i : Fin n) (x : Cn n) :
    dz k (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = k then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dz k ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dz_add k h1 h2, dz_coord, dz_coord_conj, add_zero]

private theorem dzbar_two_re {n : ℕ} (m i : Fin n) (x : Cn n) :
    dzbar m (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = m then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dzbar m ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dzbar_add m h1 h2, dzbar_coord, dzbar_coord_conj, zero_add]

private theorem dz_norm_sq_zero {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) 0 = 0 := by
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) (0 : Cn n) :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) (0 : Cn n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 h1
  have hdz := dz_mul (j := k) h1 h2
  simpa using hdz

private theorem dzbar_norm_sq_eq {n : ℕ} (m i : Fin n) :
    dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = m then w i else 0 := by
  funext w
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdzbar := dzbar_mul (j := m) (f := fun y : Cn n => y i) (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dzbar m (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdzbar, dzbar_coord]
  have h2val : dzbar m (fun y : Cn n => starRingEnd ℂ (y i)) w = if i = m then 1 else 0 :=
    dzbar_coord_conj m i w
  rw [h2val]
  by_cases him : i = m <;> simp [him]

private theorem dz_dzbar_norm_sq {n : ℕ} (k m i : Fin n) (x : Cn n) :
    dz k (dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2))) x = if i = m ∧ i = k then 1 else 0 := by
  rw [dzbar_norm_sq_eq]
  by_cases him : i = m
  · simp [him, dz_coord]
  · simp only [him, false_and, ↓reduceIte]
    exact dz_const k 0 x

/-! ### Steps 3–5 helpers: auxiliary weights `λ_i ≥ 3`, `S`-block bounds, and `det M(0)` lower bound -/

private def finAddEquiv {a b c : ℕ} (h : a + b = c) : Fin a ⊕ Fin b ≃ Fin c :=
  finSumFinEquiv.trans ⟨Fin.cast h, Fin.cast h.symm, fun _ => rfl, fun _ => rfl⟩

@[simp] private theorem finAddEquiv_inl {a b c : ℕ} (h : a + b = c) (i : Fin a) :
    finAddEquiv h (Sum.inl i) = ⟨i.val, by omega⟩ := rfl

@[simp] private theorem finAddEquiv_inr {a b c : ℕ} (h : a + b = c) (j : Fin b) :
    finAddEquiv h (Sum.inr j) = ⟨a + j.val, by omega⟩ := by
  simp [finAddEquiv, Fin.cast]

private theorem lambdaGeThree_of_rescaled {n T v p : ℕ} {Λ_ext : _root_.List ℝ}
    {K : ℕ → ℝ} {ε : ℝ} (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv) := by
  intro i hi1 hiv
  have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_lt hi1 hiv
  have hp1_lt_n : p + 1 < n := Nat.lt_trans hp1_lt_v sys.hvn
  let k0 : Fin n := ⟨p + 1, hp1_lt_n⟩
  have hlen3 : 3 ≤ (sys.w k0).length := sys.s6_len k0 le_rfl hp1_lt_v
  have hrange : (sys.w k0).IsRangeWord (p + 1) k0.val := sys.s6_alpha k0 le_rfl hp1_lt_v
  have hgam := sys.s6_gamma k0 le_rfl hp1_lt_v
  have hcount_eq : (sys.w k0).countIdx k0 = (sys.w k0).length := by
    unfold C84.Word.countIdx
    rw [_root_.List.filter_eq_self.mpr]
    intro x hx
    have hmem := hrange.2 x hx
    have hmem1 : p + 1 ≤ x.1.val := hmem.1
    have hmem2 : x.1.val ≤ k0.val := hmem.2
    have hk0v : k0.val = p + 1 := rfl
    exact decide_eq_true (Fin.ext (by omega))
  have hsum_single :
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k0 then
          ((sys.w k0).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) =
        ((sys.w k0).countIdx k0 : ℝ) / Λ_ext[p + 1]'(by rw [sys.hΛ_len]; omega) := by
    rw [Finset.sum_eq_single k0]
    · have hk0_cond : p + 1 ≤ k0.val ∧ k0 ≤ k0 := ⟨le_rfl, le_rfl⟩
      have hlt_len : k0.val < Λ_ext.length := by rw [sys.hΛ_len]; change p + 1 < v + 1; omega
      simp only [hk0_cond.1, hk0_cond.2, and_self, ↓reduceIte, _root_.List.getD_eq_getElem?_getD,
        hlt_len, getElem?_pos, Option.getD_some, k0]
    · intro μ _ hμk0
      have hnot : ¬ (p + 1 ≤ μ.val ∧ μ ≤ k0) := by
        intro ⟨h1, h2⟩
        apply hμk0
        have h2v : μ.val ≤ k0.val := h2
        have hk0v : k0.val = p + 1 := rfl
        exact Fin.ext (by omega)
      simp only [hnot, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k0))
  have hratio : ((sys.w k0).countIdx k0 : ℝ) / Λ_ext[p + 1]'(by rw [sys.hΛ_len]; omega) = 1 :=
    hsum_single.symm.trans hgam.2
  have hpos : 0 < Λ_ext[p + 1]'(by rw [sys.hΛ_len]; omega) :=
    entry_pos_of_mem_GammaPrime sys.hΛ_mem (p + 1) (by rw [sys.hΛ_len]; omega)
  have hlam_eq : Λ_ext[p + 1]'(by rw [sys.hΛ_len]; omega) = ((sys.w k0).length : ℝ) := by
    rw [← hcount_eq]
    exact (div_eq_one_iff_eq hpos.ne').mp hratio |>.symm
  have h3_p1 : 3 ≤ Λ_ext[p + 1]'(by rw [sys.hΛ_len]; omega) := by
    rw [hlam_eq]
    exact_mod_cast hlen3
  have hmono := mono_of_mem_GammaPrime sys.hΛ_mem
    (by rw [sys.hΛ_len]; omega) (by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hiv) hi1
  exact h3_p1.trans hmono

private theorem listRecip_le_one_third {n T v p : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_ge3 : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv))
    {k : Fin n} (hk : p + 1 ≤ k.val)
    (hk_cond : k.val < v ∨ 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v)) :
    listRecip n Λ_ext k ≤ 1 / 3 := by
  have h3 : 3 ≤ tildeLambdaVec n Λ_ext k := by
    by_cases hlt : k.val < v
    · have hklen : k.val < Λ_ext.length := by rw [hΛ_len]; omega
      rw [tildeLambdaVec_of_lt Λ_ext hklen]
      exact hΛ_ge3 k.val hk hlt
    · have hge : v ≤ k.val := Nat.le_of_not_lt hlt
      rcases hk_cond with hlt' | h3v
      · exact False.elim (hlt hlt')
      · by_cases hkv : k.val = v
        · have hklen : k.val < Λ_ext.length := by rw [hΛ_len]; omega
          rw [tildeLambdaVec_of_lt Λ_ext hklen]
          simpa [hkv] using h3v
        · have hklen : Λ_ext.length ≤ k.val := by rw [hΛ_len]; omega
          have hne := ne_nil_of_mem_GammaPrime hΛ_mem
          rw [tildeLambdaVec_of_ge hne hklen, _root_.List.getLast_eq_getElem]
          simpa [hΛ_len] using h3v
  rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ_mem) k]
  rw [one_div]
  exact inv_anti₀ (by norm_num) h3

private theorem lev_entry_bound_rescaled {n T v p : ℕ} {Λ_ext : _root_.List ℝ}
    {K : ℕ → ℝ} {ε : ℝ} (sys : RescaledClass (n := n) T v p Λ_ext K ε)
    (hdzbar_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
      dz k (dzbar m (cplx sys.s1)) 0 = 0 ∧ dz m (dzbar k (cplx sys.s1)) 0 = 0)
    (hb_zero : ∀ j : Fin n, 1 ≤ j.val → j.val < v → (sys.L j).coeff ⟨0, sys.n_pos⟩ 0 = 0)
    {j k : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) (hk1 : p + 1 ≤ k.val)
    (hk_cond : k.val < v ∨ 3 ≤ sys.lamNext) :
    ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol (VField.coord k)) (CVField.ofBar (sys.L j)) 0‖ ≤
      (n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) := by
  have hjv : j.val < v := lt_of_le_of_lt hjp sys.hpv
  have hge3 := lambdaGeThree_of_rescaled sys
  have hv3 : 3 ≤ Λ_ext[v]'(by rw [sys.hΛ_len]; exact Nat.lt_succ_self v) := by
    rcases hk_cond with hkv | h3v
    · have hlt_p : p + 1 < v := Nat.lt_of_le_of_lt hk1 hkv
      have h3k := hge3 k.val hk1 hkv
      have hmono := mono_of_mem_GammaPrime sys.hΛ_mem
        (by rw [sys.hΛ_len]; exact Nat.lt_succ_of_lt hkv)
        (by rw [sys.hΛ_len]; exact Nat.lt_succ_self v) (Nat.le_of_lt hkv)
      exact h3k.trans hmono
    · exact h3v
  have hk_recip : listRecip n Λ_ext k ≤ 1 / 3 :=
    listRecip_le_one_third sys.hΛ_len sys.hΛ_mem hge3 hk1 (Or.inr hv3)
  rw [ddbar_coord_ofBar_eq_sum]
  calc ‖∑ m : Fin n, dz k (dzbar m (cplx sys.s1)) 0 * conj ((sys.L j).coeff m 0)‖
      ≤ ∑ m : Fin n, ‖dz k (dzbar m (cplx sys.s1)) 0 * conj ((sys.L j).coeff m 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) := by
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hm0 : m.val = 0
        · have hm_eq : m = ⟨0, sys.n_pos⟩ := Fin.ext hm0
          rw [hm_eq, hb_zero j hj1 hjv, map_zero, mul_zero, norm_zero]
          have hK0p : 0 ≤ K 0 := by linarith [sys.hK0]
          have hK2p : 0 ≤ K 2 := by linarith [one_le_K_of_isPackageSeq sys.isPackageSeq 2]
          exact mul_nonneg (mul_nonneg hK0p hK2p) (Real.rpow_nonneg sys.ε_pos.le _)
        · by_cases hmp : m.val ≤ p
          · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
            have h0 := (hdzbar_off m k hm1 hmp hk1).1
            change ‖dz k (dzbar m (cplx sys.s1)) 0 * conj ((sys.L j).coeff m 0)‖ ≤ _
            rw [h0, zero_mul, norm_zero]
            have hK0p : 0 ≤ K 0 := by linarith [sys.hK0]
            have hK2p : 0 ≤ K 2 := by linarith [one_le_K_of_isPackageSeq sys.isPackageSeq 2]
            exact mul_nonneg (mul_nonneg hK0p hK2p) (Real.rpow_nonneg sys.ε_pos.le _)
          · have hm1 : p + 1 ≤ m.val := by omega
            have hm_recip : listRecip n Λ_ext m ≤ 1 / 3 :=
              listRecip_le_one_third sys.hΛ_len sys.hΛ_mem hge3 hm1 (Or.inr hv3)
            have hs8 := sys.s8_s ⟨0, sys.n_pos⟩ (Or.inl rfl) (unitMidx k) (unitMidx m)
            have hw_eq : dz k (dzbar m (cplx sys.s1)) 0 =
                wirt (unitMidx k) (unitMidx m) (cplx sys.s1) 0 := by
              rw [wirt_single_bar_eq, wirt_unitMidx_left]
            have hrec0 : listRecip n Λ_ext ⟨0, sys.n_pos⟩ = 1 := by
              rw [listRecip_of_lt Λ_ext (by rw [sys.hΛ_len]; exact Nat.succ_pos v),
                sys.lam_first_eq_one, inv_one]
            have hwt_le : listWt Λ_ext (unitMidx k + unitMidx m) ≤ 2 / 3 := by
              rw [listWt_add, listWt_unitMidx, listWt_unitMidx]
              linarith
            have hexp_ge : (1 : ℝ) / 3 ≤
                listRecip n Λ_ext ⟨0, sys.n_pos⟩ - listWt Λ_ext (unitMidx k + unitMidx m) := by
              rw [hrec0]
              linarith
            have hrpow_le :
                Real.rpow ε (listRecip n Λ_ext ⟨0, sys.n_pos⟩ -
                  listWt Λ_ext (unitMidx k + unitMidx m)) ≤ Real.rpow ε ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_ge sys.ε_pos sys.ε_le_one hexp_ge
            have hmidx : midxAbs (unitMidx k) + midxAbs (unitMidx m) = 2 := by
              rw [midxAbs_unitMidx, midxAbs_unitMidx]
            rw [hmidx] at hs8
            have hs_bd : ‖dz k (dzbar m (cplx sys.s1)) 0‖ ≤ K 2 * Real.rpow ε ((1 : ℝ) / 3) := by
              rw [hw_eq]
              exact hs8.trans (mul_le_mul_of_nonneg_left hrpow_le
                (by linarith [one_le_K_of_isPackageSeq sys.isPackageSeq 2]))
            have hb_bd : ‖conj ((sys.L j).coeff m 0)‖ ≤ K 0 := by
              rw [RCLike.norm_conj]
              simpa [wirt_zero] using sys.s1_bound_b j m hj1 hjv 0 0 0 zero_mem_unitPolydisc
            rw [norm_mul]
            calc ‖dz k (dzbar m (cplx sys.s1)) 0‖ * ‖conj ((sys.L j).coeff m 0)‖
                ≤ (K 2 * Real.rpow ε ((1 : ℝ) / 3)) * K 0 :=
                  mul_le_mul hs_bd hb_bd (norm_nonneg _)
                    (mul_nonneg (by linarith [one_le_K_of_isPackageSeq sys.isPackageSeq 2])
                      (Real.rpow_nonneg sys.ε_pos.le _))
              _ = K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) := by ring
    _ = (n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) := by
        simp [mul_assoc]

private theorem lev_entry_zero_limit {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_ge3 : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv))
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS8_s1 : cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) ∈
      aclassList n Λ_ext (listRecip n Λ_ext ⟨0, Nat.zero_lt_of_lt hvn⟩))
    (hdzbar_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
      dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0 ∧
      dz m (dzbar k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0)
    (hb_zero : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      (L_sys j).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    {j k : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) (hk1 : p + 1 ≤ k.val)
    (hk_cond : k.val < v ∨ 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v)) :
    CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
      (CVField.ofHol (VField.coord k)) (CVField.ofBar (L_sys j)) 0 = 0 := by
  have hjv : j.val < v := lt_of_le_of_lt hjp hpv
  have hv3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) := by
    rcases hk_cond with hkv | h3v
    · have h3k := hΛ_ge3 k.val hk1 hkv
      have hmono := mono_of_mem_GammaPrime hΛ_mem
        (by rw [hΛ_len]; exact Nat.lt_succ_of_lt hkv)
        (by rw [hΛ_len]; exact Nat.lt_succ_self v) (Nat.le_of_lt hkv)
      exact h3k.trans hmono
    · exact h3v
  have hk_recip : listRecip n Λ_ext k ≤ 1 / 3 :=
    listRecip_le_one_third hΛ_len hΛ_mem hΛ_ge3 hk1 (Or.inr hv3)
  rw [ddbar_coord_ofBar_eq_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm0 : m.val = 0
  · have hm_eq : m = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext hm0
    rw [hm_eq, hb_zero j hj1 hjv, map_zero, mul_zero]
  · by_cases hmp : m.val ≤ p
    · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
      rw [(hdzbar_off m k hm1 hmp hk1).1, zero_mul]
    · have hm1 : p + 1 ≤ m.val := by omega
      have hm_recip : listRecip n Λ_ext m ≤ 1 / 3 :=
        listRecip_le_one_third hΛ_len hΛ_mem hΛ_ge3 hm1 (Or.inr hv3)
      have hrec0 : listRecip n Λ_ext ⟨0, Nat.zero_lt_of_lt hvn⟩ = 1 := by
        rw [listRecip_of_lt Λ_ext (by rw [hΛ_len]; exact Nat.succ_pos v),
          hΛ_mem.2.2.1 (by rw [hΛ_len]; exact Nat.succ_pos v), inv_one]
      have hwt_lt : wt (listRecip n Λ_ext) (unitMidx k) (unitMidx m) <
          listRecip n Λ_ext ⟨0, Nat.zero_lt_of_lt hvn⟩ := by
        rw [← listWt_add_eq_wt, listWt_add, listWt_unitMidx, listWt_unitMidx, hrec0]
        linarith
      have hvan := hS8_s1.2 (unitMidx k) (unitMidx m) hwt_lt
      have hw_eq : dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 =
          wirt (unitMidx k) (unitMidx m) (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [hw_eq, hvan, zero_mul]

private theorem det_sysMatrix_zero_ge {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hdz_s1 : ∀ k : Fin n, dz k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0 =
      if k.val = 0 then 1 else 0)
    (hdz_si : ∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → i ≤ k →
      dz k (cplx (S_sys i)) 0 = if k = i then 1 else 0)
    (hdzbar_diag : ∀ k m : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ m.val → m.val ≤ p →
      dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = if k = m then 1 else 0)
    (hdzbar_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
      dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0 ∧
      dz m (dzbar k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0)
    (hb_zero : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      (L_sys j).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (hS1_s_tail : ∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → 1 ≤ k.val → k.val < v →
      ‖dz k (cplx (S_sys i)) 0‖ ≤ K 1)
    (hS1_b_lev : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
      ‖(L_sys j).coeff k 0‖ ≤ K 0)
    (hS4_det : (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖)
    {S_bd : ℝ} (hS_bd_nn : 0 ≤ S_bd)
    (hS_bd : ∀ (j : Fin p) (k : Fin (v - 1 - p)),
      ‖sysMatrix S_sys L_sys v p hvn 0 ⟨j.val + 1, by omega⟩ ⟨k.val + p + 1, by omega⟩‖ ≤ S_bd)
    (hS_small : (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) * S_bd ≤ 1 / 2) :
    (2 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn 0).det‖ := by
  let M0 : Matrix (Fin v) (Fin v) ℂ := sysMatrix S_sys L_sys v p hvn 0
  let e1 : Fin 1 ⊕ Fin (v - 1) ≃ Fin v := finAddEquiv (by omega)
  let M1 : Matrix (Fin 1 ⊕ Fin (v - 1)) (Fin 1 ⊕ Fin (v - 1)) ℂ := M0.reindex e1.symm e1.symm
  have hdet1 : M0.det = M1.det := (Matrix.det_reindex_self e1.symm M0).symm
  have hM1_eq : M1 = Matrix.fromBlocks M1.toBlocks₁₁ M1.toBlocks₁₂ M1.toBlocks₂₁ M1.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M1).symm
  have h11 : M1.toBlocks₁₁ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    change M0 (e1 (Sum.inl 0)) (e1 (Sum.inl 0)) = 1
    simp [e1, M0, sysMatrix, hdz_s1]
  have h12 : M1.toBlocks₁₂ = 0 := by
    ext i j
    fin_cases i
    change M0 (e1 (Sum.inl 0)) (e1 (Sum.inr j)) = 0
    simp [e1, M0, sysMatrix, hdz_s1]
  have hM0_D1 : M0.det = M1.toBlocks₂₂.det := by
    calc M0.det = M1.det := hdet1
      _ = (Matrix.fromBlocks 1 0 M1.toBlocks₂₁ M1.toBlocks₂₂).det := by
          rw [← h11, ← h12, ← hM1_eq]
      _ = M1.toBlocks₂₂.det := by
          rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  let D1 : Matrix (Fin (v - 1)) (Fin (v - 1)) ℂ := M1.toBlocks₂₂
  let e2 : Fin p ⊕ Fin (v - 1 - p) ≃ Fin (v - 1) := finAddEquiv (by omega)
  let D2 : Matrix (Fin p ⊕ Fin (v - 1 - p)) (Fin p ⊕ Fin (v - 1 - p)) ℂ := D1.reindex e2.symm e2.symm
  have hdet2 : D1.det = D2.det := (Matrix.det_reindex_self e2.symm D1).symm
  let Bbar : Matrix (Fin p) (Fin p) ℂ := D2.toBlocks₁₁
  let S : Matrix (Fin p) (Fin (v - 1 - p)) ℂ := D2.toBlocks₁₂
  let Z : Matrix (Fin (v - 1 - p)) (Fin p) ℂ := D2.toBlocks₂₁
  let U : Matrix (Fin (v - 1 - p)) (Fin (v - 1 - p)) ℂ := D2.toBlocks₂₂
  have hD2_eq : D2 = Matrix.fromBlocks Bbar S Z U := (Matrix.fromBlocks_toBlocks D2).symm
  have hBbar_eq : Bbar =
      (leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).map (starRingEnd ℂ) := by
    ext j k
    have hj_lt : j.val < p := j.isLt
    have hk_lt : k.val < p := k.isLt
    change M0 (e1 (Sum.inr (e2 (Sum.inl j)))) (e1 (Sum.inr (e2 (Sum.inl k)))) = _
    have hj0 : (1 + j.val) ≠ 0 := by omega
    have hjp : 1 + j.val ≤ p := by omega
    simp only [e1, e2, finAddEquiv_inr, finAddEquiv_inl, M0, sysMatrix, Matrix.of_apply, hj0,
      ↓reduceIte, hjp, Matrix.map_apply, leviSubmatrix_apply]
    rw [ddbar_coord_ofBar_eq_sum]
    let k' : Fin n := ⟨1 + k.val, by omega⟩
    have hk1 : 1 ≤ k'.val := by dsimp [k']; omega
    have hkp : k'.val ≤ p := by dsimp [k']; omega
    rw [Finset.sum_eq_single k']
    · rw [hdzbar_diag k' k' hk1 hkp hk1 hkp]
      simp only [↓reduceIte, one_mul]
      have hj_eq : (⟨1 + j.val, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := Fin.ext (by ring)
      have hk_eq : k' = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k']; ring)
      rw [hj_eq, hk_eq]
    · intro m _ hmk
      by_cases hm0 : m.val = 0
      · have hm_eq : m = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext hm0
        let j' : Fin n := ⟨1 + j.val, by omega⟩
        have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
        have hj'v : j'.val < v := by dsimp [j']; omega
        change _ * conj ((L_sys j').coeff m 0) = 0
        rw [hm_eq, hb_zero j' hj'1 hj'v, map_zero, mul_zero]
      · by_cases hmp : m.val ≤ p
        · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
          have hne : k' ≠ m := hmk.symm
          rw [hdzbar_diag k' m hk1 hkp hm1 hmp]
          simp only [hne, ↓reduceIte, zero_mul]
        · have hpk : p < m.val := by omega
          rw [(hdzbar_off k' m hk1 hkp hpk).2, zero_mul]
    · intro hk_mem
      exact False.elim (hk_mem (Finset.mem_univ k'))
  have hBbar_det_norm : (K 0)⁻¹ ≤ ‖Bbar.det‖ := by
    rw [hBbar_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, RCLike.norm_conj]
    exact hS4_det
  have hK0_pos : 0 < K 0 := by linarith [hK.2]
  have hK0_inv_pos : 0 < (K 0)⁻¹ := inv_pos.mpr hK0_pos
  have hBbar_ne : Bbar.det ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hK0_inv_pos hBbar_det_norm)
  have hSchur : D2.det = Bbar.det * (U - Z * Bbar⁻¹ * S).det := by
    rw [hD2_eq]
    exact Catlin.Cited.cramer_det_fromBlocks_schur Bbar S Z U hBbar_ne
  have hU_det : U.det = 1 := by
    rw [← Matrix.det_transpose]
    refine Catlin.Cited.det_eq_one_of_blockUnitriangular (b := id) ?_ ?_
    · intro i j hij
      have hi_lt : i.val < v - 1 - p := i.isLt
      have hj_lt : j.val < v - 1 - p := j.isLt
      change U j i = 0
      change M0 (e1 (Sum.inr (e2 (Sum.inr j)))) (e1 (Sum.inr (e2 (Sum.inr i)))) = 0
      have hj0 : 1 + (p + j.val) ≠ 0 := by omega
      have hjp : ¬ 1 + (p + j.val) ≤ p := by omega
      simp only [e1, e2, finAddEquiv_inr, M0, sysMatrix, Matrix.of_apply, hj0, ↓reduceIte, hjp]
      have hlt : j.val < i.val := hij
      let j' : Fin n := ⟨1 + (p + j.val), by omega⟩
      let i' : Fin n := ⟨1 + (p + i.val), by omega⟩
      have hj'1 : p + 1 ≤ j'.val := by dsimp [j']; omega
      have hj'v : j'.val < v := by dsimp [j']; omega
      have hle : j' ≤ i' := by change 1 + (p + j.val) ≤ 1 + (p + i.val); omega
      change dz i' (cplx (S_sys j')) 0 = 0
      rw [hdz_si j' i' hj'1 hj'v hle]
      have hne : i' ≠ j' := by
        intro h; have := Fin.mk.inj h; omega
      simp [hne]
    · intro i j hij
      have heq : i = j := hij
      subst heq
      have hi_lt : i.val < v - 1 - p := i.isLt
      rw [Matrix.transpose_apply, Matrix.one_apply_eq]
      change M0 (e1 (Sum.inr (e2 (Sum.inr i)))) (e1 (Sum.inr (e2 (Sum.inr i)))) = 1
      have hi0 : 1 + (p + i.val) ≠ 0 := by omega
      have hip : ¬ 1 + (p + i.val) ≤ p := by omega
      simp only [e1, e2, finAddEquiv_inr, M0, sysMatrix, Matrix.of_apply, hi0, ↓reduceIte, hip]
      let i' : Fin n := ⟨1 + (p + i.val), by omega⟩
      have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
      have hi'v : i'.val < v := by dsimp [i']; omega
      change dz i' (cplx (S_sys i')) 0 = 1
      rw [hdz_si i' i' hi'1 hi'v le_rfl]
      simp
  have hU_entry : ∀ i k : Fin (v - 1 - p), ‖U i k‖ ≤ K 1 := by
    intro i k
    have hi_lt : i.val < v - 1 - p := i.isLt
    have hk_lt : k.val < v - 1 - p := k.isLt
    change ‖M0 (e1 (Sum.inr (e2 (Sum.inr i)))) (e1 (Sum.inr (e2 (Sum.inr k))))‖ ≤ K 1
    have hi0 : 1 + (p + i.val) ≠ 0 := by omega
    have hip : ¬ 1 + (p + i.val) ≤ p := by omega
    simp only [e1, e2, finAddEquiv_inr, M0, sysMatrix, Matrix.of_apply, hi0, ↓reduceIte, hip]
    let i' : Fin n := ⟨1 + (p + i.val), by omega⟩
    let k' : Fin n := ⟨1 + (p + k.val), by omega⟩
    have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
    have hi'v : i'.val < v := by dsimp [i']; omega
    have hk'1 : 1 ≤ k'.val := by dsimp [k']; omega
    have hk'v : k'.val < v := by dsimp [k']; omega
    exact hS1_s_tail i' k' hi'1 hi'v hk'1 hk'v
  have hZ_entry : ∀ (i : Fin (v - 1 - p)) (a : Fin p), ‖Z i a‖ ≤ K 1 := by
    intro i a
    have hi_lt : i.val < v - 1 - p := i.isLt
    have ha_lt : a.val < p := a.isLt
    change ‖M0 (e1 (Sum.inr (e2 (Sum.inr i)))) (e1 (Sum.inr (e2 (Sum.inl a))))‖ ≤ K 1
    have hi0 : 1 + (p + i.val) ≠ 0 := by omega
    have hip : ¬ 1 + (p + i.val) ≤ p := by omega
    simp only [e1, e2, finAddEquiv_inr, finAddEquiv_inl, M0, sysMatrix, Matrix.of_apply,
      hi0, ↓reduceIte, hip]
    let i' : Fin n := ⟨1 + (p + i.val), by omega⟩
    let a' : Fin n := ⟨1 + a.val, by omega⟩
    have hi'1 : p + 1 ≤ i'.val := by dsimp [i']; omega
    have hi'v : i'.val < v := by dsimp [i']; omega
    have ha'1 : 1 ≤ a'.val := by dsimp [a']; omega
    have ha'v : a'.val < v := by dsimp [a']; omega
    exact hS1_s_tail i' a' hi'1 hi'v ha'1 ha'v
  have hBbar_entry : ∀ a b : Fin p, ‖Bbar a b‖ ≤ K 0 := by
    intro a b
    have ha_lt : a.val < p := a.isLt
    have hb_lt : b.val < p := b.isLt
    rw [hBbar_eq, Matrix.map_apply, RCLike.norm_conj, leviSubmatrix_apply]
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    let b' : Fin n := ⟨b.val + 1, by omega⟩
    have ha'1 : 1 ≤ a'.val := by dsimp [a']; omega
    have ha'p : a'.val ≤ p := by dsimp [a']; omega
    have hb'1 : 1 ≤ b'.val := by dsimp [b']; omega
    have hb'p : b'.val ≤ p := by dsimp [b']; omega
    exact hS1_b_lev a' b' ha'1 ha'p hb'1 hb'p
  have hBbar_inv : ∀ a b : Fin p, ‖Bbar⁻¹ a b‖ ≤ (n.factorial : ℝ) * (K 0) ^ n := by
    intro a b
    have hcr := Catlin.Cited.cramer_norm_inv_apply_le Bbar (by linarith [hK.2])
      hBbar_entry hK0_inv_pos hBbar_det_norm a b
    have hpfac : ((p - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hp_pow : (K 0) ^ (p - 1) ≤ (K 0) ^ (n - 1) := by
      exact pow_le_pow_right₀ hK.2 (by omega)
    have hk_pow : (K 0) ^ (n - 1) * K 0 ≤ (K 0) ^ n := by
      have hn1 : 1 ≤ n := by omega
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hnum : (((Fintype.card (Fin p) - 1).factorial : ℝ) * (K 0) ^ (Fintype.card (Fin p) - 1)) / (K 0)⁻¹ ≤
        (n.factorial : ℝ) * (K 0) ^ n := by
      rw [Fintype.card_fin, div_inv_eq_mul]
      calc (((p - 1).factorial : ℝ) * (K 0) ^ (p - 1)) * K 0
          ≤ ((n.factorial : ℝ) * (K 0) ^ (n - 1)) * K 0 := by
            gcongr
        _ = (n.factorial : ℝ) * ((K 0) ^ (n - 1) * K 0) := by ring
        _ ≤ (n.factorial : ℝ) * (K 0) ^ n := by gcongr
    exact hcr.trans hnum
  have hS_entry : ∀ b : Fin p, ∀ k : Fin (v - 1 - p), ‖S b k‖ ≤ S_bd := by
    intro b k
    have hb_lt : b.val < p := b.isLt
    have hk_lt : k.val < v - 1 - p := k.isLt
    change ‖M0 (e1 (Sum.inr (e2 (Sum.inl b)))) (e1 (Sum.inr (e2 (Sum.inr k))))‖ ≤ S_bd
    have h1 : (⟨1 + b.val, by omega⟩ : Fin v) = ⟨b.val + 1, by omega⟩ := Fin.ext (by ring)
    have h2 : (⟨1 + (p + k.val), by omega⟩ : Fin v) = ⟨k.val + p + 1, by omega⟩ :=
      Fin.ext (by ring)
    simp only [e1, e2, finAddEquiv_inr, finAddEquiv_inl]
    change ‖M0 ⟨1 + b.val, by omega⟩ ⟨1 + (p + k.val), by omega⟩‖ ≤ S_bd
    rw [h1, h2]
    exact hS_bd b k
  let D_pert : ℝ := (p : ℝ) ^ 2 * K 1 * ((n.factorial : ℝ) * (K 0) ^ n) * S_bd
  have hK1 : 1 ≤ K 1 := one_le_K_of_isPackageSeq hK 1
  have hK1p : 0 ≤ K 1 + 1 := by linarith
  have hZBS_entry : ∀ i k : Fin (v - 1 - p), ‖(Z * Bbar⁻¹ * S) i k‖ ≤ D_pert := by
    intro i k
    rw [Matrix.mul_apply]
    calc ‖∑ b : Fin p, (Z * Bbar⁻¹) i b * S b k‖
        ≤ ∑ b : Fin p, ‖(Z * Bbar⁻¹) i b * S b k‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin p, (p : ℝ) * (K 1 * ((n.factorial : ℝ) * (K 0) ^ n)) * S_bd := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, Matrix.mul_apply]
          have hzb : ‖∑ a : Fin p, Z i a * Bbar⁻¹ a b‖ ≤
              (p : ℝ) * (K 1 * ((n.factorial : ℝ) * (K 0) ^ n)) := by
            calc ‖∑ a : Fin p, Z i a * Bbar⁻¹ a b‖
                ≤ ∑ a : Fin p, ‖Z i a * Bbar⁻¹ a b‖ := norm_sum_le _ _
              _ ≤ ∑ _ : Fin p, K 1 * ((n.factorial : ℝ) * (K 0) ^ n) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  rw [norm_mul]
                  exact mul_le_mul (hZ_entry i a) (hBbar_inv a b) (norm_nonneg _)
                    (by linarith)
              _ = (p : ℝ) * (K 1 * ((n.factorial : ℝ) * (K 0) ^ n)) := by simp
          exact mul_le_mul hzb (hS_entry b k) (norm_nonneg _) (by positivity)
      _ = D_pert := by simp [D_pert]; ring
  have hD_pert_le : D_pert ≤ 1 / 2 := by
    have hpn : (p : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : p ≤ n + 1)
    have hD_le : D_pert ≤
        (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) * S_bd := by
      have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hk1_le : K 1 ≤ (K 1 + 1) ^ (n + 2) := by
        calc K 1 ≤ K 1 + 1 := by linarith
          _ ≤ (K 1 + 1) ^ (n + 2) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero (n + 1))
      have hp2_le : (p : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 3 := by
        have h1 : (p : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by gcongr
        have h2 : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 3 :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
        exact h1.trans h2
      calc D_pert
          = (p : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ n * K 1 * S_bd := by dsimp [D_pert]; ring
        _ ≤ (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) * S_bd := by
            have hfac_sq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
            gcongr
    exact hD_le.trans hS_small
  have hU_pert_det : 1 / 2 ≤ ‖(U - Z * Bbar⁻¹ * S).det‖ := by
    have hsub_le : ∀ r c : Fin (v - 1 - p), ‖(U - Z * Bbar⁻¹ * S) r c - U r c‖ ≤ D_pert := by
      intro r c
      have heq : (U - Z * Bbar⁻¹ * S) r c - U r c = -(Z * Bbar⁻¹ * S) r c := by
        simp [sub_eq_add_neg]
      rw [heq, norm_neg]
      exact hZBS_entry r c
    have hU_le1 : ∀ r c : Fin (v - 1 - p), ‖U r c‖ ≤ K 1 + 1 := fun r c =>
      (hU_entry r c).trans (by linarith)
    have hUS_le1 : ∀ r c : Fin (v - 1 - p), ‖(U - Z * Bbar⁻¹ * S) r c‖ ≤ K 1 + 1 := fun r c => by
      change ‖U r c - (Z * Bbar⁻¹ * S) r c‖ ≤ K 1 + 1
      calc ‖U r c - (Z * Bbar⁻¹ * S) r c‖
          ≤ ‖U r c‖ + ‖(Z * Bbar⁻¹ * S) r c‖ := norm_sub_le _ _
        _ ≤ K 1 + D_pert := add_le_add (hU_entry r c) (hZBS_entry r c)
        _ ≤ K 1 + 1 := by linarith
    have hcr := Catlin.Cited.cramer_det_norm_lower_of_entry_sub_le U (U - Z * Bbar⁻¹ * S)
      hK1p hU_le1 hUS_le1 hsub_le (by rw [hU_det, norm_one])
    have hcard_le : (Fintype.card (Fin (v - 1 - p)) : ℝ) *
        ((Fintype.card (Fin (v - 1 - p))).factorial : ℝ) *
        (K 1 + 1) ^ (Fintype.card (Fin (v - 1 - p)) - 1) * D_pert ≤ 1 / 2 := by
      rw [Fintype.card_fin]
      have hm1 : ((v - 1 - p : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : v - 1 - p ≤ n + 1)
      have hm2 : ((v - 1 - p).factorial : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hm3 : (K 1 + 1) ^ (v - 1 - p - 1) ≤ (K 1 + 1) ^ (n + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hm_prod : ((v - 1 - p : ℕ) : ℝ) * ((v - 1 - p).factorial : ℝ) *
          (K 1 + 1) ^ (v - 1 - p - 1) * D_pert ≤
          (n + 1 : ℝ) * (n.factorial : ℝ) * (K 1 + 1) ^ (n + 1) * D_pert := by
        have hDnn : 0 ≤ D_pert := by unfold D_pert; positivity
        gcongr
      have hbound : (n + 1 : ℝ) * (n.factorial : ℝ) * (K 1 + 1) ^ (n + 1) * D_pert ≤ 1 / 2 := by
        have hp2_le : (p : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
          have : (p : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : p ≤ n + 1)
          gcongr
        have hk1_le : K 1 ≤ (K 1 + 1) := by linarith
        have hpow_le : (K 1 + 1) ^ (n + 1) * K 1 ≤ (K 1 + 1) ^ (n + 1) * (K 1 + 1) := by gcongr
        calc (n + 1 : ℝ) * (n.factorial : ℝ) * (K 1 + 1) ^ (n + 1) * D_pert
            = ((n + 1 : ℝ) * (p : ℝ) ^ 2) * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n *
                ((K 1 + 1) ^ (n + 1) * K 1) * S_bd := by dsimp [D_pert]; ring
          _ ≤ ((n + 1 : ℝ) * (n + 1 : ℝ) ^ 2) * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n *
                ((K 1 + 1) ^ (n + 1) * (K 1 + 1)) * S_bd := by
              gcongr
          _ = (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) *
                S_bd := by ring
          _ ≤ 1 / 2 := hS_small
      exact hm_prod.trans hbound
    linarith
  rw [hM0_D1, hdet2, hSchur, norm_mul]
  calc (2 * K 0)⁻¹ = (K 0)⁻¹ * (1 / 2) := by ring
    _ ≤ ‖Bbar.det‖ * ‖(U - Z * Bbar⁻¹ * S).det‖ :=
        mul_le_mul hBbar_det_norm hU_pert_det (by norm_num) (norm_nonneg _)


/-! ### Steps 6–9 helpers: smoothness, determinant MV bound, `B_det`, `B_detInv`, and `K_double_prime` -/

private theorem midxAbs_add {n : ℕ} (α β : Fin n → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private theorem sum_Iic_mul_right {n : ℕ} (α β : Fin n → ℕ) (f : (Fin n → ℕ) → (Fin n → ℕ) → ℝ)
    (C : ℝ) :
    (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β, f μ κ * C) =
      (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β, f μ κ) * C := by
  have h1 : ∀ μ : Fin n → ℕ,
      (∑ κ ∈ Finset.Iic β, f μ κ * C) = (∑ κ ∈ Finset.Iic β, f μ κ) * C :=
    fun μ => (Finset.sum_mul _ _ _).symm
  simp_rw [h1]
  exact (Finset.sum_mul _ _ _).symm

private theorem midxAbs_le_of_le {n : ℕ} {μ α : Fin n → ℕ} (h : μ ≤ α) :
    midxAbs μ ≤ midxAbs α :=
  Finset.sum_le_sum fun i _ => h i

private theorem midxAbs_tsub_le {n : ℕ} (α μ : Fin n → ℕ) :
    midxAbs (α - μ) ≤ midxAbs α :=
  Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (μ i)

private theorem norm_le_sqrt_mul_of_mem_polydiscR {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {w : Cn n}
    (hw : w ∈ polydiscR n R) :
    ‖w‖ ≤ Real.sqrt (n : ℝ) * R := by
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc (∑ j : Fin n, ‖w j‖ ^ 2)
        ≤ ∑ _ : Fin n, R ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hw j).le 2
      _ = (n : ℝ) * R ^ 2 := by simp
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * R := mul_nonneg (Real.sqrt_nonneg _) hR
  nlinarith [norm_nonneg w]

private theorem dz_sum_on {n : ℕ} {ι : Type*} [DecidableEq ι] (j : Fin n) (s : Finset ι)
    {F : ι → Cn n → ℂ} {U : Set (Cn n)} (hU : IsOpen U)
    (hF : ∀ q ∈ s, ContDiffOn ℝ ∞ (F q) U) {x : Cn n} (hx : x ∈ U) :
    dz j (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, dz j (F q) x := by
  rw [← wirt_unitMidx_left, wirt_sum_on (unitMidx j) 0 s hF hU (by simp) hx]
  simp_rw [wirt_unitMidx_left]

private theorem dzbar_sum_on {n : ℕ} {ι : Type*} [DecidableEq ι] (j : Fin n) (s : Finset ι)
    {F : ι → Cn n → ℂ} {U : Set (Cn n)} (hU : IsOpen U)
    (hF : ∀ q ∈ s, ContDiffOn ℝ ∞ (F q) U) {x : Cn n} (hx : x ∈ U) :
    dzbar j (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, dzbar j (F q) x := by
  rw [← wirt_zero (dzbar j (fun y => ∑ q ∈ s, F q y)),
    ← wirt_single_bar_eq 0 j (fun y => ∑ q ∈ s, F q y),
    wirt_sum_on 0 (unitMidx j) s hF hU (by simp) hx]
  simp_rw [wirt_single_bar_eq 0 j, wirt_zero]

private noncomputable def sysEntry {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (p : ℕ) (i0 i col : Fin n) (w : Cn n) : ℂ :=
  if i.val = 0 then
    dz col (cplx (S_sys i0)) w
  else if i.val ≤ p then
    CVField.ddbar (cplx (S_sys i0)) (CVField.ofHol (VField.coord col)) (CVField.ofBar (L_sys i)) w
  else
    dz col (cplx (S_sys i)) w

private theorem sysMatrix_eq_sysEntry {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (i k : Fin v) :
    (fun w => sysMatrix S_sys L_sys v p hvn w i k) =
      sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩
        ⟨i.val, Nat.lt_trans i.isLt hvn⟩ ⟨k.val, Nat.lt_trans k.isLt hvn⟩ := rfl

private theorem sysRHSBasis_eq_sysEntry {n : ℕ} (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (v p : ℕ) (hvn : v < n) (s : Fin n) (i : Fin v) :
    (fun w => sysRHSBasis S_sys L_sys v p hvn s w i) =
      sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩
        ⟨i.val, Nat.lt_trans i.isLt hvn⟩ s := rfl

private theorem sysEntry_contDiffOn {n v p : ℕ} (_hpv : p + 1 ≤ v) (hvn : v < n)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n} {U : Set (Cn n)} (hU : IsOpen U)
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U)
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) U)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) U)
    {i col : Fin n} (hi : i.val < v) :
    ContDiffOn ℝ ∞ (sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col) U := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  by_cases hi0 : i.val = 0
  · have heq : sysEntry S_sys L_sys p i0 i col = dz col (cplx (S_sys i0)) := by
      funext w; simp [sysEntry, hi0, i0]
    rw [heq]
    exact hS0.cplx.dz hU col
  · by_cases hip : i.val ≤ p
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have heq : sysEntry S_sys L_sys p i0 i col =
          fun w => ∑ r : Fin n,
            dz col (dzbar r (cplx (S_sys i0))) w * conj ((L_sys i).coeff r w) := by
        funext w
        simp only [sysEntry, hi0, ↓reduceIte, hip, i0]
        exact ddbar_coord_ofBar_eq_sum _ _ _ _
      rw [heq]
      refine ContDiffOn.sum fun r _ => ?_
      have h1 : ContDiffOn ℝ ∞ (dz col (dzbar r (cplx (S_sys i0)))) U :=
        (hS0.cplx.dzbar hU r).dz hU col
      have h2 : ContDiffOn ℝ ∞ (fun w => conj ((L_sys i).coeff r w)) U :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
      exact h1.mul h2
    · have hip1 : p + 1 ≤ i.val := by omega
      have heq : sysEntry S_sys L_sys p i0 i col = dz col (cplx (S_sys i)) := by
        funext w; simp [sysEntry, hi0, hip]
      rw [heq]
      exact (hSi i hip1 hi).cplx.dz hU col

private theorem sysEntry_wirt_bound {n v p : ℕ} (_hpv : p + 1 ≤ v) (hvn : v < n)
    {K' : ℕ → ℝ} (hK' : IsPackageSeq K')
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n} {U : Set (Cn n)} (hU : IsOpen U)
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U)
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) U)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) U)
    (hKs : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β (cplx (S_sys i)) w‖ ≤ K' (midxAbs α + midxAbs β))
    (hKb : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K' (midxAbs α + midxAbs β))
    {i col : Fin n} (hi : i.val < v) (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col) w‖ ≤
      B_M n K' (midxAbs α + midxAbs β) := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  let m : ℕ := midxAbs α + midxAbs β
  have hKm : 1 ≤ K' m := one_le_K_of_isPackageSeq hK' m
  have hKm1 : K' (m + 1) ≤ K' (m + 2) := hK'.1 (Nat.le_succ (m + 1))
  have hKm2_pos : 0 ≤ K' (m + 2) := by linarith [one_le_K_of_isPackageSeq hK' (m + 2)]
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  by_cases hi0 : i.val = 0
  · have hi_eq : i = i0 := Fin.ext hi0
    have heq : sysEntry S_sys L_sys p i0 i col = dz col (cplx (S_sys i0)) := by
      funext y; simp [sysEntry, hi0, i0]
    rw [heq, wirt_dz_on col α β hS0.cplx hU (by simp) hw]
    have hbd := hKs i0 (Or.inl rfl) (α + unitMidx col) β w hw
    have hidx : midxAbs (α + unitMidx col) + midxAbs β = m + 1 := by
      rw [midxAbs_add, midxAbs_unitMidx]; dsimp [m]; omega
    rw [hidx] at hbd
    have hle_k2 : K' (m + 1) ≤ K' (m + 2) := hKm1
    have hk2_bm : K' (m + 2) ≤ B_M n K' m := by
      unfold B_M
      have hfac1 : 1 ≤ (n + 1 : ℝ) * (2 : ℝ) ^ m := by nlinarith
      calc K' (m + 2) = 1 * K' (m + 2) * 1 := by ring
        _ ≤ ((n + 1 : ℝ) * (2 : ℝ) ^ m) * K' (m + 2) * K' m := by
            gcongr
        _ = (n + 1 : ℝ) * (2 : ℝ) ^ m * K' (m + 2) * K' m := by ring
    exact hbd.trans (hle_k2.trans hk2_bm)
  · by_cases hip : i.val ≤ p
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have heq : sysEntry S_sys L_sys p i0 i col =
          fun y => ∑ r : Fin n,
            dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y) := by
        funext y
        simp only [sysEntry, hi0, ↓reduceIte, hip, i0]
        exact ddbar_coord_ofBar_eq_sum _ _ _ _
      rw [heq]
      have hterm_cd : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          ContDiffOn ℝ ∞ (fun y =>
            dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) U := by
        intro r _
        exact ((hS0.cplx.dzbar hU r).dz hU col).mul
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
            ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r))
      rw [wirt_sum_on α β Finset.univ hterm_cd hU (by simp) hw]
      calc ‖∑ r : Fin n,
              wirt α β (fun y => dz col (dzbar r (cplx (S_sys i0))) y *
                conj ((L_sys i).coeff r y)) w‖
          ≤ ∑ r : Fin n,
              ‖wirt α β (fun y => dz col (dzbar r (cplx (S_sys i0))) y *
                conj ((L_sys i).coeff r y)) w‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (2 : ℝ) ^ m * K' (m + 2) * K' m := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hf : ContDiffOn ℝ ∞ (dz col (dzbar r (cplx (S_sys i0)))) U :=
              (hS0.cplx.dzbar hU r).dz hU col
            have hg : ContDiffOn ℝ ∞ (fun y => conj ((L_sys i).coeff r y)) U :=
              (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
                ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
            have hmul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hf hg α β (by simp) hw
            refine hmul.trans ?_
            calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                    (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                      ‖wirt μ κ (dz col (dzbar r (cplx (S_sys i0)))) w‖ *
                      ‖wirt (α - μ) (β - κ) (fun y => conj ((L_sys i).coeff r y)) w‖
                ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                    (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * (K' (m + 2) * K' m) := by
                  refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
                  have hμ_le : μ ≤ α := Finset.mem_Iic.mp hμ
                  have hκ_le : κ ≤ β := Finset.mem_Iic.mp hκ
                  have h1 : ‖wirt μ κ (dz col (dzbar r (cplx (S_sys i0)))) w‖ ≤ K' (m + 2) := by
                    rw [wirt_dz_on col μ κ (hS0.cplx.dzbar hU r) hU (by simp) hw]
                    change ‖wirt (μ + unitMidx col) κ (dzbar r (cplx (S_sys i0))) w‖ ≤ K' (m + 2)
                    rw [wirt_dzbar_on r (μ + unitMidx col) κ hS0.cplx hU (by simp) hw]
                    have hbd := hKs i0 (Or.inl rfl) (μ + unitMidx col) (κ + unitMidx r) w hw
                    have hidx : midxAbs (μ + unitMidx col) + midxAbs (κ + unitMidx r) ≤ m + 2 := by
                      rw [midxAbs_add, midxAbs_add, midxAbs_unitMidx, midxAbs_unitMidx]
                      have hma := midxAbs_le_of_le hμ_le
                      have hkb := midxAbs_le_of_le hκ_le
                      dsimp [m]; omega
                    exact hbd.trans (hK'.1 hidx)
                  have h2 : ‖wirt (α - μ) (β - κ) (fun y => conj ((L_sys i).coeff r y)) w‖ ≤
                      K' m := by
                    rw [Catlin.Cited.leibnizWirtinger_wirt_conj_on hU
                      ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
                      (α - μ) (β - κ) (by simp) hw, RCLike.norm_conj]
                    have hbd := hKb i r hi1 hi (β - κ) (α - μ) w hw
                    have hidx : midxAbs (β - κ) + midxAbs (α - μ) ≤ m := by
                      have ha := midxAbs_tsub_le α μ
                      have hb := midxAbs_tsub_le β κ
                      dsimp [m]; omega
                    exact hbd.trans (hK'.1 hidx)
                  have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
                  have h12 :
                      ‖wirt μ κ (dz col (dzbar r (cplx (S_sys i0)))) w‖ *
                        ‖wirt (α - μ) (β - κ) (fun y => conj ((L_sys i).coeff r y)) w‖ ≤
                        K' (m + 2) * K' m :=
                    mul_le_mul h1 h2 (norm_nonneg _) hKm2_pos
                  calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                          ‖wirt μ κ (dz col (dzbar r (cplx (S_sys i0)))) w‖ *
                          ‖wirt (α - μ) (β - κ) (fun y => conj ((L_sys i).coeff r y)) w‖
                      = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                          (‖wirt μ κ (dz col (dzbar r (cplx (S_sys i0)))) w‖ *
                            ‖wirt (α - μ) (β - κ) (fun y => conj ((L_sys i).coeff r y)) w‖) := by
                          ring
                    _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (K' (m + 2) * K' m) := by
                        gcongr
              _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                      (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (K' (m + 2) * K' m) := by
                  exact sum_Iic_mul_right α β (fun μ κ => (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ))
                    (K' (m + 2) * K' m)
              _ = (2 : ℝ) ^ m * K' (m + 2) * K' m := by
                  rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
                  dsimp [m]; ring
        _ = (n : ℝ) * ((2 : ℝ) ^ m * K' (m + 2) * K' m) := by simp
        _ ≤ B_M n K' m := by
            unfold B_M
            have hnle : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
            calc (n : ℝ) * ((2 : ℝ) ^ m * K' (m + 2) * K' m)
                ≤ (n + 1 : ℝ) * ((2 : ℝ) ^ m * K' (m + 2) * K' m) := by
                  gcongr
              _ = (n + 1 : ℝ) * (2 : ℝ) ^ m * K' (m + 2) * K' m := by ring
    · have hip1 : p + 1 ≤ i.val := by omega
      have heq : sysEntry S_sys L_sys p i0 i col = dz col (cplx (S_sys i)) := by
        funext y; simp [sysEntry, hi0, hip]
      rw [heq, wirt_dz_on col α β (hSi i hip1 hi).cplx hU (by simp) hw]
      have hbd := hKs i (Or.inr ⟨hip1, hi⟩) (α + unitMidx col) β w hw
      have hidx : midxAbs (α + unitMidx col) + midxAbs β = m + 1 := by
        rw [midxAbs_add, midxAbs_unitMidx]; dsimp [m]; omega
      rw [hidx] at hbd
      have hk2_bm : K' (m + 2) ≤ B_M n K' m := by
        unfold B_M
        have hfac1 : 1 ≤ (n + 1 : ℝ) * (2 : ℝ) ^ m := by nlinarith
        calc K' (m + 2) = 1 * K' (m + 2) * 1 := by ring
          _ ≤ ((n + 1 : ℝ) * (2 : ℝ) ^ m) * K' (m + 2) * K' m := by gcongr
          _ = (n + 1 : ℝ) * (2 : ℝ) ^ m * K' (m + 2) * K' m := by ring
      exact hbd.trans (hKm1.trans hk2_bm)

private theorem wirt_fin_prod_bound {n t m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Fin t → Cn n → ℂ} (hf : ∀ i : Fin t, ContDiffOn ℝ ∞ (f i) U)
    {B : ℝ} (hB : 1 ≤ B)
    (hbd : ∀ i : Fin t, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (f i) w‖ ≤ B)
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => ∏ i : Fin t, f i y) w‖ ≤ ((2 : ℝ) ^ m * B) ^ t := by
  induction t generalizing α β with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    by_cases h0 : midxAbs α + midxAbs β = 0
    · have hα0 : α = 0 := by
        ext i
        have := Finset.sum_eq_zero_iff.mp (by omega : midxAbs α = 0) i (Finset.mem_univ i)
        exact this
      have hβ0 : β = 0 := by
        ext i
        have := Finset.sum_eq_zero_iff.mp (by omega : midxAbs β = 0) i (Finset.mem_univ i)
        exact this
      subst hα0; subst hβ0
      simp [wirt_zero]
    · have hpos : 0 < midxAbs α + midxAbs β := Nat.pos_of_ne_zero h0
      rw [Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero (1 : ℂ) hpos w, norm_zero]
      norm_num
  | succ t ih =>
    have heq : (fun y => ∏ i : Fin (t + 1), f i y) =
        (fun y => ∏ i : Fin t, f i.castSucc y) * f (Fin.last t) := by
      funext y; simp [Fin.prod_univ_castSucc]
    rw [heq]
    have hprod_cd : ContDiffOn ℝ ∞ (fun y => ∏ i : Fin t, f i.castSucc y) U :=
      contDiffOn_prod fun i _ => hf i.castSucc
    have hmul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hprod_cd
      (hf (Fin.last t)) α β (by simp) hw
    refine hmul.trans ?_
    have hB0 : 0 ≤ B := by linarith
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ m * B) ^ t := by positivity
    calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
            (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
              ‖wirt μ κ (fun y => ∏ i : Fin t, f i.castSucc y) w‖ *
              ‖wirt (α - μ) (β - κ) (f (Fin.last t)) w‖
        ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
            (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
              ((((2 : ℝ) ^ m * B) ^ t) * B) := by
          refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
          have hμ_le : μ ≤ α := Finset.mem_Iic.mp hμ
          have hκ_le : κ ≤ β := Finset.mem_Iic.mp hκ
          have hm1 : midxAbs μ + midxAbs κ ≤ m :=
            (add_le_add (midxAbs_le_of_le hμ_le) (midxAbs_le_of_le hκ_le)).trans hαβ
          have hm2 : midxAbs (α - μ) + midxAbs (β - κ) ≤ m :=
            (add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ
          have hih := ih (fun i => hf i.castSucc) (fun i => hbd i.castSucc) μ κ hm1
          have hlast := hbd (Fin.last t) (α - μ) (β - κ) hm2 w hw
          have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
          have h12 :
              ‖wirt μ κ (fun y => ∏ i : Fin t, f i.castSucc y) w‖ *
                ‖wirt (α - μ) (β - κ) (f (Fin.last t)) w‖ ≤
                (((2 : ℝ) ^ m * B) ^ t) * B :=
            mul_le_mul hih hlast (norm_nonneg _) hpow_nn
          calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  ‖wirt μ κ (fun y => ∏ i : Fin t, f i.castSucc y) w‖ *
                  ‖wirt (α - μ) (β - κ) (f (Fin.last t)) w‖
              = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                  (‖wirt μ κ (fun y => ∏ i : Fin t, f i.castSucc y) w‖ *
                    ‖wirt (α - μ) (β - κ) (f (Fin.last t)) w‖) := by ring
            _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * ((((2 : ℝ) ^ m * B) ^ t) * B) := by
                gcongr
      _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
              (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * ((((2 : ℝ) ^ m * B) ^ t) * B) := by
          exact sum_Iic_mul_right α β (fun μ κ => (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ))
            ((((2 : ℝ) ^ m * B) ^ t) * B)
      _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * (((2 : ℝ) ^ m * B) ^ t * B) := by
          rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
      _ ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ m * B) ^ t * B) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
      _ = ((2 : ℝ) ^ m * B) ^ (t + 1) := by rw [pow_succ]; ring

private theorem fin_prod_deriv_bound {n t : ℕ}
    (D : (Cn n → ℂ) → Cn n → ℂ)
    (hmul : ∀ f g w, DifferentiableAt ℝ f w → DifferentiableAt ℝ g w →
      D (f * g) w = D f w * g w + f w * D g w)
    {w : Cn n} {f : Fin (t + 1) → Cn n → ℂ}
    (hdiff : ∀ i : Fin (t + 1), DifferentiableAt ℝ (f i) w)
    {B0 B1 : ℝ} (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (h0 : ∀ i : Fin (t + 1), ‖f i w‖ ≤ B0)
    (h1 : ∀ i : Fin (t + 1), ‖D (f i) w‖ ≤ B1) :
    ‖D (fun y => ∏ i : Fin (t + 1), f i y) w‖ ≤ ((t + 1 : ℕ) : ℝ) * B0 ^ t * B1 := by
  induction t with
  | zero =>
    have heq : (fun y => ∏ i : Fin 1, f i y) = f 0 := by funext y; simp
    rw [heq]
    simpa using h1 0
  | succ t ih =>
    have heq : (fun y => ∏ i : Fin (t + 2), f i y) =
        f 0 * (fun y => ∏ i : Fin (t + 1), f i.succ y) := by
      funext y; simp [Fin.prod_univ_succ]
    rw [heq]
    have hprod_diff : DifferentiableAt ℝ (fun y => ∏ i : Fin (t + 1), f i.succ y) w := by
      have key : ∀ (m : ℕ) (g : Fin m → Cn n → ℂ), (∀ i, DifferentiableAt ℝ (g i) w) →
          DifferentiableAt ℝ (fun y => ∏ i : Fin m, g i y) w := by
        intro m g hg
        induction m with
        | zero => simp [differentiableAt_const]
        | succ m ihm =>
          have heq' : (fun y => ∏ i : Fin (m + 1), g i y) =
              (fun y => g 0 y * ∏ i : Fin m, g i.succ y) := by
            funext y; exact Fin.prod_univ_succ (fun i => g i y)
          rw [heq']
          exact (hg 0).mul (ihm _ fun i => hg i.succ)
      exact key (t + 1) (fun i => f i.succ) (fun i => hdiff i.succ)
    rw [hmul _ _ _ (hdiff 0) hprod_diff]
    have hprod_norm : ‖∏ i : Fin (t + 1), f i.succ w‖ ≤ B0 ^ (t + 1) := by
      have key : ∀ (m : ℕ) (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B0) →
          ‖∏ i : Fin m, g i‖ ≤ B0 ^ m := by
        intro m g hg
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Fin.prod_univ_succ, norm_mul, pow_succ']
          exact mul_le_mul (hg 0) (ihm _ fun i => hg i.succ) (norm_nonneg _) hB0
      exact key (t + 1) (fun i => f i.succ w) (fun i => h0 i.succ)
    have hih := ih (fun i => hdiff i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
    calc ‖D (f 0) w * (∏ i : Fin (t + 1), f i.succ w) +
            f 0 w * D (fun y => ∏ i : Fin (t + 1), f i.succ y) w‖
        ≤ ‖D (f 0) w * (∏ i : Fin (t + 1), f i.succ w)‖ +
            ‖f 0 w * D (fun y => ∏ i : Fin (t + 1), f i.succ y) w‖ := norm_add_le _ _
      _ = ‖D (f 0) w‖ * ‖∏ i : Fin (t + 1), f i.succ w‖ +
            ‖f 0 w‖ * ‖D (fun y => ∏ i : Fin (t + 1), f i.succ y) w‖ := by simp only [norm_mul]
      _ ≤ B1 * B0 ^ (t + 1) + B0 * (((t + 1 : ℕ) : ℝ) * B0 ^ t * B1) := by
          refine add_le_add (mul_le_mul (h1 0) hprod_norm (norm_nonneg _) hB1)
            (mul_le_mul (h0 0) hih (norm_nonneg _) hB0)
      _ = ((t + 2 : ℕ) : ℝ) * B0 ^ (t + 1) * B1 := by push_cast; ring

private theorem det_wirt_bound {n v m : ℕ} (hvn : v ≤ n) {U : Set (Cn n)} (hU : IsOpen U)
    {M : Cn n → Matrix (Fin v) (Fin v) ℂ}
    (hM : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M w i j) U)
    {B : ℝ} (hB : 1 ≤ B)
    (hbd : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M y i j) w‖ ≤ B)
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => (M y).det) w‖ ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ m * B) ^ n := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin v), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, M y (σ i) i := by
    funext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hterm_cd : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin v))),
      ContDiffOn ℝ ∞ (fun y => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, M y (σ i) i) U := by
    intro σ _
    exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)
  rw [wirt_sum_on α β Finset.univ hterm_cd hU (by simp) hw]
  have h1_base : 1 ≤ (2 : ℝ) ^ m * B := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow_le : ((2 : ℝ) ^ m * B) ^ v ≤ ((2 : ℝ) ^ m * B) ^ n :=
    pow_le_pow_right₀ h1_base hvn
  have hfac_le : (v.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hvn
  calc ‖∑ σ : Equiv.Perm (Fin v),
          wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, M y (σ i) i) w‖
      ≤ ∑ σ : Equiv.Perm (Fin v),
          ‖wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, M y (σ i) i) w‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin v), ((2 : ℝ) ^ m * B) ^ v := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hw_c :
            wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, M y (σ i) i) w =
              (Equiv.Perm.sign σ : ℂ) * wirt α β (fun y => ∏ i : Fin v, M y (σ i) i) w := by
          exact congrFun (wirt_const_mul α β (Equiv.Perm.sign σ : ℂ) _) w
        rw [hw_c, norm_mul]
        have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        exact wirt_fin_prod_bound hU (fun i => hM (σ i) i) hB (fun i => hbd (σ i) i) α β hαβ hw
    _ = (v.factorial : ℝ) * ((2 : ℝ) ^ m * B) ^ v := by
        simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ m * B) ^ n := by
        gcongr

private theorem adjugate_wirt_bound {n v m : ℕ} (hvn : v ≤ n) {U : Set (Cn n)} (hU : IsOpen U)
    {M : Cn n → Matrix (Fin v) (Fin v) ℂ}
    (hM : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M w i j) U)
    {B : ℝ} (hB : 1 ≤ B)
    (hbd : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M y i j) w‖ ≤ B)
    (i j : Fin v) (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m)
    {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => (M y).adjugate i j) w‖ ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ m * B) ^ n := by
  have heq : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext y; exact Matrix.adjugate_apply _ i j
  rw [heq]
  refine det_wirt_bound hvn hU (fun r c => ?_) hB (fun r c μ κ hμκ y hy => ?_) α β hαβ hw
  · by_cases hr : r = j
    · subst hr; simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simpa only [Matrix.updateRow_ne hr] using hM r c
  · by_cases hr : r = j
    · subst hr
      have hconst : (fun y : Cn n => ((M y).updateRow r (Pi.single i (1 : ℂ))) r c) =
          (fun _ : Cn n => (Pi.single i (1 : ℂ) : Fin v → ℂ) c) := by
        funext y; simp [Matrix.updateRow_self]
      rw [hconst]
      by_cases h0 : midxAbs μ + midxAbs κ = 0
      · have hμ0 : μ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs μ = 0) k (Finset.mem_univ k)
        have hκ0 : κ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs κ = 0) k (Finset.mem_univ k)
        subst hμ0; subst hκ0
        simp only [wirt_zero]
        by_cases hci : c = i
        · subst hci; simp only [Pi.single_eq_same, norm_one]; exact hB
        · simp only [Pi.single_eq_of_ne hci, norm_zero]; linarith
      · have hpos : 0 < midxAbs μ + midxAbs κ := Nat.pos_of_ne_zero h0
        rw [Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero _ hpos y, norm_zero]
        linarith
    · simpa only [Matrix.updateRow_ne hr] using hbd r c μ κ hμκ y hy

private theorem detInv_wirt_bound {n m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {d : Cn n → ℂ} (hd : ContDiffOn ℝ ∞ d U)
    {c_inv : ℝ} (hc_pos : 0 < c_inv) (hinv : ∀ w ∈ U, c_inv⁻¹ ≤ ‖d w‖)
    {Bd : ℕ → ℝ} (hBd_mono : Monotone Bd) (hBd_nn : 0 ≤ Bd 0)
    (hd_bd : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β d w‖ ≤ Bd (midxAbs α + midxAbs β))
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => (d y)⁻¹) w‖ ≤ B_detInv c_inv Bd (midxAbs α + midxAbs β) := by
  have hd_ne : ∀ y ∈ U, d y ≠ 0 := fun y hy =>
    norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hc_pos) (hinv y hy))
  have hg : ContDiffOn ℝ ∞ (fun y => (d y)⁻¹) U := hd.inv hd_ne
  have hfg : ∀ y ∈ U, d y * (d y)⁻¹ = 1 := fun y hy => mul_inv_cancel₀ (hd_ne y hy)
  suffices key : ∀ N : ℕ, N ≤ m → ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β = N →
      ∀ y ∈ U, ‖wirt α β (fun z => (d z)⁻¹) y‖ ≤ B_detInv c_inv Bd N by
    exact key (midxAbs α + midxAbs β) hαβ α β rfl w hw
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNm α β hN y hy
    cases N with
    | zero =>
      have hα0 : α = 0 := by
        ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs α = 0) k (Finset.mem_univ k)
      have hβ0 : β = 0 := by
        ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs β = 0) k (Finset.mem_univ k)
      subst hα0; subst hβ0
      simp only [wirt_zero, norm_inv, B_detInv]
      have hdy_pos : 0 < ‖d y‖ := lt_of_lt_of_le (inv_pos.mpr hc_pos) (hinv y hy)
      exact (inv_anti₀ (inv_pos.mpr hc_pos) (hinv y hy)).trans_eq (inv_inv c_inv)
    | succ N' =>
      have hpos : 0 < midxAbs α + midxAbs β := by omega
      have hrec := Catlin.Cited.leibnizWirtinger_mul_eq_one_on hU hd hg hfg hpos (by simp) hy
      have hdy_ne : ‖d y‖ ≠ 0 := norm_ne_zero_iff.mpr (hd_ne y hy)
      have hsum_bd : ‖d y * wirt α β (fun z => (d z)⁻¹) y‖ ≤
          (2 : ℝ) ^ (N' + 1) * Bd (N' + 1) * B_detInv c_inv Bd N' := by
        rw [hrec, norm_neg]
        have hBn : 0 ≤ B_detInv c_inv Bd N' := by
          have : c_inv ≤ B_detInv c_inv Bd N' := by
            have := monotone_B_detInv c_inv Bd (Nat.zero_le N')
            simpa [B_detInv] using this
          linarith
        have hBd_n1 : 0 ≤ Bd (N' + 1) := hBd_nn.trans (hBd_mono (Nat.zero_le _))
        calc ‖∑ q ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                (midxChoose α q.1 : ℂ) * (midxChoose β q.2 : ℂ) *
                  wirt q.1 q.2 d y * wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖
            ≤ ∑ q ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                ‖(midxChoose α q.1 : ℂ) * (midxChoose β q.2 : ℂ) *
                  wirt q.1 q.2 d y * wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ q ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                (midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ) *
                  (Bd (N' + 1) * B_detInv c_inv Bd N') := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq_ne : q ≠ (0, 0) := (Finset.mem_erase.mp hq).1
              have hq_prod := Finset.mem_product.mp (Finset.mem_erase.mp hq).2
              have hq1_le : q.1 ≤ α := Finset.mem_Iic.mp hq_prod.1
              have hq2_le : q.2 ≤ β := Finset.mem_Iic.mp hq_prod.2
              have hq_pos : 0 < midxAbs q.1 + midxAbs q.2 := by
                by_contra h0
                have hzero : midxAbs q.1 + midxAbs q.2 = 0 := by omega
                have hq1_0 : q.1 = 0 := by
                  ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs q.1 = 0) k (Finset.mem_univ k)
                have hq2_0 : q.2 = 0 := by
                  ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs q.2 = 0) k (Finset.mem_univ k)
                exact hq_ne (Prod.ext hq1_0 hq2_0)
              have hadd_α : midxAbs (α - q.1) + midxAbs q.1 = midxAbs α := by
                have : (α - q.1) + q.1 = α := funext fun k => Nat.sub_add_cancel (hq1_le k)
                rw [← midxAbs_add, this]
              have hadd_β : midxAbs (β - q.2) + midxAbs q.2 = midxAbs β := by
                have : (β - q.2) + q.2 = β := funext fun k => Nat.sub_add_cancel (hq2_le k)
                rw [← midxAbs_add, this]
              let Nq : ℕ := midxAbs (α - q.1) + midxAbs (β - q.2)
              have hNq_lt : Nq < N' + 1 := by dsimp [Nq]; omega
              have h1 : ‖wirt q.1 q.2 d y‖ ≤ Bd (N' + 1) := by
                have hq_le : midxAbs q.1 + midxAbs q.2 ≤ N' + 1 := by omega
                exact (hd_bd q.1 q.2 (hq_le.trans hNm) y hy).trans (hBd_mono hq_le)
              have h2 : ‖wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖ ≤
                  B_detInv c_inv Bd N' := by
                have hih := ih Nq hNq_lt (by omega) (α - q.1) (β - q.2) rfl y hy
                exact hih.trans (monotone_B_detInv c_inv Bd (by omega : Nq ≤ N'))
              simp only [norm_mul, Complex.norm_natCast]
              have hc : 0 ≤ (midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ) := by positivity
              have h12 :
                  ‖wirt q.1 q.2 d y‖ * ‖wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖ ≤
                    Bd (N' + 1) * B_detInv c_inv Bd N' :=
                mul_le_mul h1 h2 (norm_nonneg _) hBd_n1
              calc (midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ) *
                      ‖wirt q.1 q.2 d y‖ * ‖wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖
                  = ((midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ)) *
                      (‖wirt q.1 q.2 d y‖ * ‖wirt (α - q.1) (β - q.2) (fun z => (d z)⁻¹) y‖) := by
                      ring
                _ ≤ ((midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ)) *
                      (Bd (N' + 1) * B_detInv c_inv Bd N') := by gcongr
          _ = (∑ q ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
                  (midxChoose α q.1 : ℝ) * (midxChoose β q.2 : ℝ)) *
                (Bd (N' + 1) * B_detInv c_inv Bd N') := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * (Bd (N' + 1) * B_detInv c_inv Bd N') := by
              have hsum := Catlin.Cited.leibnizWirtinger_choose_sum_erase_zero_le_real α β
              have hmul_nn : 0 ≤ Bd (N' + 1) * B_detInv c_inv Bd N' := mul_nonneg hBd_n1 hBn
              exact mul_le_mul_of_nonneg_right hsum hmul_nn
          _ = (2 : ℝ) ^ (N' + 1) * Bd (N' + 1) * B_detInv c_inv Bd N' := by
              rw [hN]; ring
      have hinv_le : ‖d y‖⁻¹ ≤ c_inv := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hc_pos) (hinv y hy)
      have hnorm_eq : ‖wirt α β (fun z => (d z)⁻¹) y‖ =
          ‖d y‖⁻¹ * ‖d y * wirt α β (fun z => (d z)⁻¹) y‖ := by
        rw [norm_mul, inv_mul_cancel_left₀ hdy_ne]
      rw [hnorm_eq]
      calc ‖d y‖⁻¹ * ‖d y * wirt α β (fun z => (d z)⁻¹) y‖
          ≤ c_inv * ((2 : ℝ) ^ (N' + 1) * Bd (N' + 1) * B_detInv c_inv Bd N') := by
            exact mul_le_mul hinv_le hsum_bd (norm_nonneg _) hc_pos.le
        _ = c_inv * (2 : ℝ) ^ (N' + 1) * Bd (N' + 1) * B_detInv c_inv Bd N' := by ring
        _ ≤ B_detInv c_inv Bd (N' + 1) := le_max_right _ _

private theorem aBasisOf_eq_sum {n v p : ℕ} (hvn : v < n)
    (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    {k s : Fin n} (hk : k.val < v) (w : Cn n) :
    aBasisOf S_sys L_sys v p hvn k s w =
      ∑ r : Fin v, (-1 : ℂ) *
        (((sysMatrix S_sys L_sys v p hvn w).adjugate ⟨k.val, hk⟩ r *
            ((sysMatrix S_sys L_sys v p hvn w).det)⁻¹) *
          sysRHSBasis S_sys L_sys v p hvn s w r) := by
  simp only [aBasisOf, hk, ↓reduceDIte, Matrix.mulVec, dotProduct,
    Catlin.Cited.cramer_inv_apply, div_eq_mul_inv]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem lThetaOf_coeff_eq_sum {n v p : ℕ} (hvn : v < n)
    (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (θ : Cn n) {k : Fin n} (hk : k.val < v) (w : Cn n) :
    (lThetaOf S_sys L_sys v p hvn θ).coeff k w =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
        θ s * aBasisOf S_sys L_sys v p hvn k s w := by
  simp only [lThetaOf, VField.coeff_ofCoeff, hk, ↓reduceDIte]
  let M := sysMatrix S_sys L_sys v p hvn w
  let θ' : Fin n → ℂ := fun s => if v ≤ s.val then θ s else 0
  have hrhs : sysRHS S_sys L_sys v p hvn θ w =
      - ∑ s : Fin n, θ' s • sysRHSBasis S_sys L_sys v p hvn s w := by
    unfold sysRHS
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [θ']
    split_ifs <;> simp
  rw [hrhs, Catlin.Cited.cramer_inv_mulVec_neg_sum_smul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp [θ']
  split_ifs with hs
  · simp [aBasisOf, hk]
  · simp

private theorem aBasisOf_wirt_bound {n v p m : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {U : Set (Cn n)} (hU : IsOpen U)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U)
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) U)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) U)
    {K' : ℕ → ℝ} (hK' : IsPackageSeq K')
    (hKs : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β (cplx (S_sys i)) w‖ ≤ K' (midxAbs α + midxAbs β))
    (hKb : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K' (midxAbs α + midxAbs β))
    {c_inv : ℝ} (hc_pos : 0 < c_inv)
    (hdet_ge : ∀ w ∈ U, c_inv⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn w).det‖)
    {k s : Fin n} (hk : k.val < v) (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m)
    {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (aBasisOf S_sys L_sys v p hvn k s) w‖ ≤
      (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
  have hM_cd : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun y => sysMatrix S_sys L_sys v p hvn y i j) U := by
    intro i j
    rw [sysMatrix_eq_sysEntry]
    exact sysEntry_contDiffOn hpv hvn hU hS0 hSi hL i.isLt
  have hg_cd : ∀ r : Fin v, ContDiffOn ℝ ∞ (fun y => sysRHSBasis S_sys L_sys v p hvn s y r) U :=
    fun r => by
      rw [sysRHSBasis_eq_sysEntry]
      exact sysEntry_contDiffOn hpv hvn hU hS0 hSi hL r.isLt
  have hM_bd : ∀ i j : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U,
      ‖wirt μ κ (fun z => sysMatrix S_sys L_sys v p hvn z i j) y‖ ≤ B_M n K' m := by
    intro i j μ κ hμκ y hy
    rw [sysMatrix_eq_sysEntry]
    exact (sysEntry_wirt_bound hpv hvn hK' hU hS0 hSi hL hKs hKb i.isLt μ κ hy).trans
      (monotone_B_M n hK' hμκ)
  have hg_bd : ∀ r : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U,
      ‖wirt μ κ (fun z => sysRHSBasis S_sys L_sys v p hvn s z r) y‖ ≤ B_M n K' m := by
    intro r μ κ hμκ y hy
    rw [sysRHSBasis_eq_sysEntry]
    exact (sysEntry_wirt_bound hpv hvn hK' hU hS0 hSi hL hKs hKb r.isLt μ κ hy).trans
      (monotone_B_M n hK' hμκ)
  have hdet_cd : ContDiffOn ℝ ∞ (fun y => (sysMatrix S_sys L_sys v p hvn y).det) U :=
    Catlin.Cited.cramer_contDiffOn_det hM_cd
  have hdet_ne : ∀ y ∈ U, (sysMatrix S_sys L_sys v p hvn y).det ≠ 0 := fun y hy =>
    norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hc_pos) (hdet_ge y hy))
  have hdet_inv_cd : ContDiffOn ℝ ∞ (fun y => ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) U :=
    hdet_cd.inv hdet_ne
  have hadj_cd : ∀ r : Fin v,
      ContDiffOn ℝ ∞ (fun y => (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) U :=
    fun r => Catlin.Cited.cramer_contDiffOn_adjugate hM_cd ⟨k.val, hk⟩ r
  have hadj_bd : ∀ r : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U,
      ‖wirt μ κ (fun z => (sysMatrix S_sys L_sys v p hvn z).adjugate ⟨k.val, hk⟩ r) y‖ ≤
        B_det n K' m := by
    intro r μ κ hμκ y hy
    unfold B_det
    exact adjugate_wirt_bound hvn.le hU hM_cd (one_le_B_M hK' m) hM_bd ⟨k.val, hk⟩ r μ κ hμκ hy
  have hdet_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U,
      ‖wirt μ κ (fun z => (sysMatrix S_sys L_sys v p hvn z).det) y‖ ≤
        B_det n K' (midxAbs μ + midxAbs κ) := by
    intro μ κ hμκ y hy
    unfold B_det
    refine det_wirt_bound hvn.le hU hM_cd (one_le_B_M hK' (midxAbs μ + midxAbs κ)) ?_ μ κ le_rfl hy
    intro i j μ' κ' hμ'κ' z hz
    rw [sysMatrix_eq_sysEntry]
    exact (sysEntry_wirt_bound hpv hvn hK' hU hS0 hSi hL hKs hKb i.isLt μ' κ' hz).trans
      (monotone_B_M n hK' hμ'κ')
  have hBdet0 : 0 ≤ B_det n K' 0 := by linarith [one_le_B_det (n := n) hK' 0]
  have hdinv_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U,
      ‖wirt μ κ (fun z => ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹) y‖ ≤
        B_detInv c_inv (B_det n K') m := by
    intro μ κ hμκ y hy
    exact (detInv_wirt_bound hU hdet_cd hc_pos hdet_ge (monotone_B_det n hK') hBdet0 hdet_bd
      μ κ hμκ hy).trans (monotone_B_detInv c_inv (B_det n K') hμκ)
  have heq : aBasisOf S_sys L_sys v p hvn k s =
      fun y => ∑ r : Fin v, (-1 : ℂ) *
        (((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
            ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
          sysRHSBasis S_sys L_sys v p hvn s y r) := by
    funext y
    exact aBasisOf_eq_sum hvn S_sys L_sys hk y
  rw [heq]
  have hterm_cd : ∀ r ∈ (Finset.univ : Finset (Fin v)),
      ContDiffOn ℝ ∞ (fun y => (-1 : ℂ) *
        (((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
            ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
          sysRHSBasis S_sys L_sys v p hvn s y r)) U := by
    intro r _
    exact contDiffOn_const.mul (((hadj_cd r).mul hdet_inv_cd).mul (hg_cd r))
  rw [wirt_sum_on α β Finset.univ hterm_cd hU (by simp) hw]
  have hBdet_nn : 0 ≤ B_det n K' m := by linarith [one_le_B_det (n := n) hK' m]
  have hBdinv_nn : 0 ≤ B_detInv c_inv (B_det n K') m := by
    have := monotone_B_detInv c_inv (B_det n K') (Nat.zero_le m)
    simp only [B_detInv] at this
    linarith
  have hBM_nn : 0 ≤ B_M n K' m := by linarith [one_le_B_M (n := n) hK' m]
  have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  calc ‖∑ r : Fin v, wirt α β (fun y => (-1 : ℂ) *
            (((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
              sysRHSBasis S_sys L_sys v p hvn s y r)) w‖
      ≤ ∑ r : Fin v, ‖wirt α β (fun y => (-1 : ℂ) *
            (((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
              sysRHSBasis S_sys L_sys v p hvn s y r)) w‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin v,
          (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hw_c :
            wirt α β (fun y => (-1 : ℂ) *
                (((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                    ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
                  sysRHSBasis S_sys L_sys v p hvn s y r)) w =
              (-1 : ℂ) * wirt α β (fun y =>
                ((sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                    ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
                  sysRHSBasis S_sys L_sys v p hvn s y r) w :=
          congrFun (wirt_const_mul α β (-1 : ℂ) _) w
        rw [hw_c, norm_mul, norm_neg, norm_one, one_mul]
        have hf12 : ContDiffOn ℝ ∞
            (fun y => (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
              ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) U :=
          (hadj_cd r).mul hdet_inv_cd
        have hmul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hf12 (hg_cd r) α β
          (by simp) hw
        refine hmul.trans ?_
        have hf12_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
            ‖wirt μ κ (fun y =>
              (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖ ≤
              (2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m := by
          intro μ κ hμκ
          have hmul12 := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU (hadj_cd r) hdet_inv_cd
            μ κ (by simp) hw
          refine hmul12.trans ?_
          calc ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    ‖wirt μ' κ' (fun y =>
                      (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) w‖ *
                    ‖wirt (μ - μ') (κ - κ') (fun y =>
                      ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖
              ≤ ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    (B_det n K' m * B_detInv c_inv (B_det n K') m) := by
                refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
                have hμ'_le : μ' ≤ μ := Finset.mem_Iic.mp hμ'
                have hκ'_le : κ' ≤ κ := Finset.mem_Iic.mp hκ'
                have ha := hadj_bd r μ' κ'
                  ((add_le_add (midxAbs_le_of_le hμ'_le) (midxAbs_le_of_le hκ'_le)).trans hμκ) w hw
                have hb := hdinv_bd (μ - μ') (κ - κ')
                  ((add_le_add (midxAbs_tsub_le μ μ') (midxAbs_tsub_le κ κ')).trans hμκ) w hw
                have hc : 0 ≤ (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) := by positivity
                have hab :
                    ‖wirt μ' κ' (fun y =>
                        (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) w‖ *
                      ‖wirt (μ - μ') (κ - κ') (fun y =>
                        ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖ ≤
                      B_det n K' m * B_detInv c_inv (B_det n K') m :=
                  mul_le_mul ha hb (norm_nonneg _) hBdet_nn
                calc (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                        ‖wirt μ' κ' (fun y =>
                          (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) w‖ *
                        ‖wirt (μ - μ') (κ - κ') (fun y =>
                          ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖
                    = ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        (‖wirt μ' κ' (fun y =>
                          (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) w‖ *
                          ‖wirt (μ - μ') (κ - κ') (fun y =>
                            ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖) := by ring
                  _ ≤ ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        (B_det n K' m * B_detInv c_inv (B_det n K') m) := by gcongr
            _ = (∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                    (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                  (B_det n K' m * B_detInv c_inv (B_det n K') m) := by
                exact sum_Iic_mul_right μ κ
                  (fun μ' κ' => (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ))
                  (B_det n K' m * B_detInv c_inv (B_det n K') m)
            _ = (2 : ℝ) ^ (midxAbs μ + midxAbs κ) * (B_det n K' m * B_detInv c_inv (B_det n K') m) := by
                rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) μ κ]
            _ ≤ (2 : ℝ) ^ m * (B_det n K' m * B_detInv c_inv (B_det n K') m) := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hμκ)
                  (mul_nonneg hBdet_nn hBdinv_nn)
            _ = (2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m := by ring
        calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  ‖wirt μ κ (fun y =>
                    (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                      ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖ *
                  ‖wirt (α - μ) (β - κ) (fun y => sysRHSBasis S_sys L_sys v p hvn s y r) w‖
            ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m) := by
              refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
              have hμ_le : μ ≤ α := Finset.mem_Iic.mp hμ
              have hκ_le : κ ≤ β := Finset.mem_Iic.mp hκ
              have ha := hf12_bd μ κ
                ((add_le_add (midxAbs_le_of_le hμ_le) (midxAbs_le_of_le hκ_le)).trans hαβ)
              have hb := hg_bd r (α - μ) (β - κ)
                ((add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ) w hw
              have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
              have h12_nn : 0 ≤ (2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m := by
                positivity
              have hab := mul_le_mul ha hb (norm_nonneg _) h12_nn
              calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                      ‖wirt μ κ (fun y =>
                        (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                          ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖ *
                      ‖wirt (α - μ) (β - κ) (fun y => sysRHSBasis S_sys L_sys v p hvn s y r) w‖
                  = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      (‖wirt μ κ (fun y =>
                        (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
                          ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) w‖ *
                        ‖wirt (α - μ) (β - κ) (fun y => sysRHSBasis S_sys L_sys v p hvn s y r) w‖) := by
                      ring
                _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m) := by
                      gcongr
          _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                  (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m) := by
              exact sum_Iic_mul_right α β
                (fun μ κ => (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ))
                (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m)
          _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) *
                (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m) := by
              rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
          _ ≤ (2 : ℝ) ^ m *
                (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m) := by
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
          _ = (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
              have h24 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ m *
                      (((2 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m) * B_M n K' m)
                  = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * B_det n K' m * B_detInv c_inv (B_det n K') m *
                      B_M n K' m := by ring
                _ = (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
                    rw [h24]
    _ = (v : ℝ) * ((4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m) := by
        simp
    _ ≤ (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
        have hv_le : (v : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : v ≤ n + 1)
        have hfac_nn : 0 ≤ (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
          positivity
        calc (v : ℝ) * ((4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m)
            ≤ (n + 1 : ℝ) * ((4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m) :=
              mul_le_mul_of_nonneg_right hv_le hfac_nn
          _ = (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K' m * B_detInv c_inv (B_det n K') m * B_M n K' m := by
              ring

private theorem step6_to_9_shared {n v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hKs : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β))
    (hKb : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β))
    (hdet0 : (2 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn 0).det‖)
    (hdz_s1 : ∀ k : Fin n, dz k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0 =
      if k.val = 0 then 1 else 0) :
    (∀ w ∈ U_theta_set n K, (4 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn w).det‖) ∧
    (∀ (k s : Fin n), k.val < v → v ≤ s.val →
      ContDiffOn ℝ ∞ (aBasisOf S_sys L_sys v p hvn k s) (U_theta_set n K) ∧
      ∀ (α β : Fin n → ℕ), ∀ w ∈ U_theta_set n K,
        ‖wirt α β (aBasisOf S_sys L_sys v p hvn k s) w‖ ≤
          K_double_prime n K (midxAbs α + midxAbs β)) ∧
    (∀ θ : Cn n, (lThetaOf S_sys L_sys v p hvn θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0) := by
  have hK0 : 1 ≤ K 0 := hK.2
  have hBM0 : 1 ≤ B_M n K 0 := one_le_B_M hK 0
  have hBM1 : 1 ≤ B_M n K 1 := one_le_B_M hK 1
  have hBM0_nn : 0 ≤ B_M n K 0 := by linarith
  have hBM1_nn : 0 ≤ B_M n K 1 := by linarith
  have hCrho_pos : 0 < C_rho n K := by
    unfold C_rho
    have hK0p : 0 < K 0 := by linarith
    have hBM0p : 0 < B_M n K 0 := by linarith
    have hBM1p : 0 < B_M n K 1 := by linarith
    positivity
  have hrhoU_pos : 0 < rhoU_const n K := by
    unfold rhoU_const
    positivity
  have hrhoU_le_half : rhoU_const n K ≤ 1 / 2 := min_le_left _ _
  have hrhoU_le_inv : rhoU_const n K ≤ (C_rho n K)⁻¹ := min_le_right _ _
  have hU_open : IsOpen (U_theta_set n K) := isOpen_polydiscR _
  have hU_conv : Convex ℝ (U_theta_set n K) := convex_polydiscR _
  have h0_mem : (0 : Cn n) ∈ U_theta_set n K := zero_mem_polydiscR hrhoU_pos
  have hU_sub : U_theta_set n K ⊆ unitPolydisc n := fun w hw j =>
    lt_of_lt_of_le (hw j) (hrhoU_le_half.trans (by norm_num))
  have hM_cd : ∀ i j : Fin v,
      ContDiffOn ℝ ∞ (fun y => sysMatrix S_sys L_sys v p hvn y i j) (unitPolydisc n) := by
    intro i j
    rw [sysMatrix_eq_sysEntry]
    exact sysEntry_contDiffOn hpv hvn isOpen_unitPolydisc hS0 hSi hL i.isLt
  have hdet_ge : ∀ w ∈ U_theta_set n K,
      (4 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn w).det‖ := by
    intro w hw
    let φ : Cn n → ℂ := fun y => (sysMatrix S_sys L_sys v p hvn y).det
    have hφ_cd : ContDiffOn ℝ ∞ φ (unitPolydisc n) :=
      Catlin.Cited.cramer_contDiffOn_det hM_cd
    have hφ_diff : ∀ u ∈ U_theta_set n K, DifferentiableAt ℝ φ u := fun u hu =>
      (hφ_cd.contDiffAt (isOpen_unitPolydisc.mem_nhds (hU_sub hu))).differentiableAt (by simp)
    let D1 : ℝ := (n.factorial : ℝ) * (n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1
    have hD1_eq_sum : ∀ (D : (Cn n → ℂ) → Cn n → ℂ)
        (hsum : ∀ (F : Equiv.Perm (Fin v) → Cn n → ℂ) (u : Cn n),
          (∀ σ : Equiv.Perm (Fin v), ContDiffOn ℝ ∞ (F σ) (unitPolydisc n)) →
          u ∈ unitPolydisc n →
          D (fun y => ∑ σ : Equiv.Perm (Fin v), F σ y) u =
            ∑ σ : Equiv.Perm (Fin v), D (F σ) u)
        (hcmul : ∀ c : ℂ, ∀ f : Cn n → ℂ, ∀ u : Cn n, D (fun y => c * f y) u = c * D f u)
        (hmul : ∀ f g u, DifferentiableAt ℝ f u → DifferentiableAt ℝ g u →
          D (f * g) u = D f u * g u + f u * D g u)
        (hM1 : ∀ i j : Fin v, ∀ u ∈ U_theta_set n K,
          ‖D (fun y => sysMatrix S_sys L_sys v p hvn y i j) u‖ ≤ B_M n K 1),
        ∀ u ∈ U_theta_set n K, ‖D φ u‖ ≤ D1 := by
      intro D hsum hcmul hmul hM1 u hu
      have hu_unit : u ∈ unitPolydisc n := hU_sub hu
      have hφ_eq : φ = fun y => ∑ σ : Equiv.Perm (Fin v),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i := by
        funext y; simp only [φ, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      let Fperm : Equiv.Perm (Fin v) → Cn n → ℂ := fun σ y =>
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i
      have hterm_cd : ∀ σ : Equiv.Perm (Fin v), ContDiffOn ℝ ∞ (Fperm σ) (unitPolydisc n) :=
        fun σ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM_cd (σ i) i)
      have h_lin := hsum Fperm u hterm_cd hu_unit
      have h_norm_eq : ‖D φ u‖ = ‖∑ σ : Equiv.Perm (Fin v), D (Fperm σ) u‖ := by
        rw [hφ_eq]; exact congrArg norm h_lin
      rw [h_norm_eq]
      have hM0_bd : ∀ i j : Fin v, ‖sysMatrix S_sys L_sys v p hvn u i j‖ ≤ B_M n K 0 := by
        intro i j
        have hb := sysEntry_wirt_bound hpv hvn hK isOpen_unitPolydisc hS0 hSi hL hKs hKb
          (i := ⟨i.val, Nat.lt_trans i.isLt hvn⟩) (col := ⟨j.val, Nat.lt_trans j.isLt hvn⟩)
          i.isLt 0 0 hu_unit
        have heq0 : sysMatrix S_sys L_sys v p hvn u i j =
            wirt 0 0 (fun y => sysMatrix S_sys L_sys v p hvn y i j) u :=
          (congrFun (wirt_zero (fun y => sysMatrix S_sys L_sys v p hvn y i j)) u).symm
        rw [heq0, sysMatrix_eq_sysEntry]
        simpa using hb
      have hD_term : ∀ σ : Equiv.Perm (Fin v),
          ‖D (fun y => ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i) u‖ ≤
            (n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1 := by
        intro σ
        have hv1 : 1 ≤ v := Nat.le_trans (Nat.le_add_left 1 p) hpv
        let e : Fin ((v - 1) + 1) ≃ Fin v := Fin.castOrderIso (by omega) |>.toEquiv
        have hprod_eq : (fun y => ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i) =
            fun y => ∏ i : Fin ((v - 1) + 1),
              sysMatrix S_sys L_sys v p hvn y (σ (e i)) (e i) := by
          funext y
          exact (Equiv.prod_comp e (fun i => sysMatrix S_sys L_sys v p hvn y (σ i) i)).symm
        rw [hprod_eq]
        have hdiff_i : ∀ i : Fin ((v - 1) + 1),
            DifferentiableAt ℝ (fun y => sysMatrix S_sys L_sys v p hvn y (σ (e i)) (e i)) u :=
          fun i => ((hM_cd (σ (e i)) (e i)).contDiffAt
            (isOpen_unitPolydisc.mem_nhds hu_unit)).differentiableAt (by simp)
        have hbd := fin_prod_deriv_bound D hmul hdiff_i hBM0_nn hBM1_nn
          (fun i => hM0_bd (σ (e i)) (e i)) (fun i => hM1 (σ (e i)) (e i) u hu)
        refine hbd.trans ?_
        have h1 : (((v - 1 + 1 : ℕ) : ℝ)) ≤ (n + 1 : ℝ) := by
          exact_mod_cast (by omega : v - 1 + 1 ≤ n + 1)
        have h2 : (B_M n K 0) ^ (v - 1) ≤ (B_M n K 0) ^ n :=
          pow_le_pow_right₀ hBM0 (by omega)
        gcongr
      calc ‖∑ σ : Equiv.Perm (Fin v),
              D (fun y => (Equiv.Perm.sign σ : ℂ) *
                ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i) u‖
          ≤ ∑ σ : Equiv.Perm (Fin v),
              ‖D (fun y => (Equiv.Perm.sign σ : ℂ) *
                ∏ i : Fin v, sysMatrix S_sys L_sys v p hvn y (σ i) i) u‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Equiv.Perm (Fin v), (n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1 := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [hcmul, norm_mul]
            have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
            exact hD_term σ
        _ = (v.factorial : ℝ) * ((n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1) := by
            simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        _ ≤ D1 := by
            have hfac : (v.factorial : ℝ) ≤ (n.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le hvn.le
            have hr_nn : 0 ≤ (n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1 := by positivity
            calc (v.factorial : ℝ) * ((n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1)
                ≤ (n.factorial : ℝ) * ((n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1) :=
                  mul_le_mul_of_nonneg_right hfac hr_nn
              _ = D1 := by dsimp [D1]; ring
    have hdz_bd : ∀ j : Fin n, ∀ u ∈ U_theta_set n K, ‖dz j φ u‖ ≤ D1 := fun j =>
      hD1_eq_sum (dz j) (fun F u hF hu => dz_sum_on j Finset.univ isOpen_unitPolydisc (fun σ _ => hF σ) hu)
        (fun c f u => dz_const_mul j c f u)
        (fun f g u hf hg => dz_mul hf hg j)
        fun i k u hu => by
          have hb := sysEntry_wirt_bound hpv hvn hK isOpen_unitPolydisc hS0 hSi hL hKs hKb
            (i := ⟨i.val, Nat.lt_trans i.isLt hvn⟩) (col := ⟨k.val, Nat.lt_trans k.isLt hvn⟩)
            i.isLt (unitMidx j) 0 (hU_sub hu)
          rw [sysMatrix_eq_sysEntry]
          simpa [wirt_unitMidx_left, midxAbs_unitMidx] using hb
    have hdzbar_bd : ∀ j : Fin n, ∀ u ∈ U_theta_set n K, ‖dzbar j φ u‖ ≤ D1 := fun j =>
      hD1_eq_sum (dzbar j) (fun F u hF hu => dzbar_sum_on j Finset.univ isOpen_unitPolydisc (fun σ _ => hF σ) hu)
        (fun c f u => dzbar_const_mul j c f u)
        (fun f g u hf hg => dzbar_mul hf hg j)
        fun i k u hu => by
          have hb := sysEntry_wirt_bound hpv hvn hK isOpen_unitPolydisc hS0 hSi hL hKs hKb
            (i := ⟨i.val, Nat.lt_trans i.isLt hvn⟩) (col := ⟨k.val, Nat.lt_trans k.isLt hvn⟩)
            i.isLt 0 (unitMidx j) (hU_sub hu)
          rw [sysMatrix_eq_sysEntry]
          simpa [wirt_single_bar_eq, wirt_zero, midxAbs_unitMidx] using hb
    have hmv := Catlin.Cited.meanValue_wirtinger hU_conv hφ_diff hdz_bd hdzbar_bd hw h0_mem
    have hwnorm : ‖w - 0‖ ≤ Real.sqrt (n : ℝ) * rhoU_const n K := by
      simpa using norm_le_sqrt_mul_of_mem_polydiscR hrhoU_pos.le hw
    have hdiff_le : ‖φ w - φ 0‖ ≤ (4 * K 0)⁻¹ := by
      have hD1_nn : 0 ≤ D1 := by dsimp [D1]; positivity
      calc ‖φ w - φ 0‖
          ≤ 2 * Real.sqrt (n : ℝ) * D1 * ‖w - 0‖ := hmv
        _ ≤ 2 * Real.sqrt (n : ℝ) * D1 * (Real.sqrt (n : ℝ) * rhoU_const n K) := by
            gcongr
        _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * D1 * rhoU_const n K := by ring
        _ = 2 * (n : ℝ) * D1 * rhoU_const n K := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ ≤ ((n + 1 : ℝ) * (n.factorial : ℝ) * (B_M n K 0) ^ n * (2 * (n + 1 : ℝ) * B_M n K 1)) *
              (C_rho n K)⁻¹ := by
            have hnle : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
            have hfac_le : 2 * (n : ℝ) * D1 ≤
                ((n + 1 : ℝ) * (n.factorial : ℝ) * (B_M n K 0) ^ n * (2 * (n + 1 : ℝ) * B_M n K 1)) := by
              dsimp [D1]
              calc 2 * (n : ℝ) * ((n.factorial : ℝ) * (n + 1 : ℝ) * (B_M n K 0) ^ n * B_M n K 1)
                  = (n + 1 : ℝ) * (n.factorial : ℝ) * (B_M n K 0) ^ n * (2 * (n : ℝ) * B_M n K 1) := by
                      ring
                _ ≤ (n + 1 : ℝ) * (n.factorial : ℝ) * (B_M n K 0) ^ n * (2 * (n + 1 : ℝ) * B_M n K 1) := by
                      gcongr
            exact mul_le_mul hfac_le hrhoU_le_inv hrhoU_pos.le (by positivity)
        _ = (4 * K 0)⁻¹ := by
            have hK0_ne : K 0 ≠ 0 := by linarith
            have hCr_ne : C_rho n K ≠ 0 := hCrho_pos.ne'
            unfold C_rho
            field_simp [hK0_ne, hCr_ne]
    have htri : ‖φ 0‖ ≤ ‖φ w‖ + ‖φ w - φ 0‖ := by
      calc ‖φ 0‖ = ‖φ w - (φ w - φ 0)‖ := by abel_nf
        _ ≤ ‖φ w‖ + ‖φ w - φ 0‖ := norm_sub_le _ _
    have hK0_ne : K 0 ≠ 0 := by linarith
    have h4 : (4 * K 0)⁻¹ = (2 * K 0)⁻¹ - (4 * K 0)⁻¹ := by field_simp [hK0_ne]; ring
    change (4 * K 0)⁻¹ ≤ ‖φ w‖
    linarith [hdet0]
  refine ⟨hdet_ge, ?_, ?_⟩
  · intro k s hk hs
    have hM_cdU : ∀ i j : Fin v,
        ContDiffOn ℝ ∞ (fun y => sysMatrix S_sys L_sys v p hvn y i j) (U_theta_set n K) :=
      fun i j => (hM_cd i j).mono hU_sub
    have hg_cdU : ∀ j : Fin v,
        ContDiffOn ℝ ∞ (fun y => sysRHSBasis S_sys L_sys v p hvn s y j) (U_theta_set n K) :=
      fun j => by
        rw [sysRHSBasis_eq_sysEntry]
        exact (sysEntry_contDiffOn hpv hvn isOpen_unitPolydisc hS0 hSi hL j.isLt).mono hU_sub
    have hdet_ne : ∀ y ∈ U_theta_set n K, (sysMatrix S_sys L_sys v p hvn y).det ≠ 0 := fun y hy =>
      norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith : 0 < 4 * K 0)) (hdet_ge y hy))
    constructor
    · have heq : aBasisOf S_sys L_sys v p hvn k s =
          fun y => -(((sysMatrix S_sys L_sys v p hvn y)⁻¹.mulVec
            (sysRHSBasis S_sys L_sys v p hvn s y)) ⟨k.val, hk⟩) := by
        funext y; simp [aBasisOf, hk]
      rw [heq]
      exact (Catlin.Cited.cramer_contDiffOn_inv_mulVec hM_cdU hg_cdU hdet_ne ⟨k.val, hk⟩).neg
    · intro α β w hw
      have hbd := aBasisOf_wirt_bound (s := s) hpv hvn hU_open (hS0.mono hU_sub)
        (fun i hi1 hiv => (hSi i hi1 hiv).mono hU_sub)
        (fun j hj1 hjv => (hL j hj1 hjv).mono hU_sub)
        hK (fun i hi μ κ y hy => hKs i hi μ κ y (hU_sub hy))
        (fun j r hj1 hjv μ κ y hy => hKb j r hj1 hjv μ κ y (hU_sub hy))
        (by linarith : 0 < 4 * K 0) hdet_ge hk α β le_rfl hw
      exact hbd.trans (le_max_right _ _)
  · intro θ
    let M0 := sysMatrix S_sys L_sys v p hvn 0
    have hM0_ne : M0.det ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith)) hdet0)
    let a0 : Fin v → ℂ := fun k =>
      (lThetaOf S_sys L_sys v p hvn θ).coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ 0
    have ha0 : a0 = M0⁻¹.mulVec (sysRHS S_sys L_sys v p hvn θ 0) := by
      funext k
      simp [a0, lThetaOf, M0]
    have hmv := (Catlin.Cited.cramer_mulVec_eq_iff hM0_ne a0 _).mpr ha0
    have h0 := congrFun hmv ⟨0, Nat.zero_lt_of_lt hpv⟩
    have hlhs : (M0.mulVec a0) ⟨0, Nat.zero_lt_of_lt hpv⟩ =
        (lThetaOf S_sys L_sys v p hvn θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_of_lt hpv⟩]
      · simp [M0, sysMatrix, hdz_s1, a0]
      · intro k _ hk0
        have hk_val : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [M0, sysMatrix, hdz_s1, hk_val]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hrhs : sysRHS S_sys L_sys v p hvn θ 0 ⟨0, Nat.zero_lt_of_lt hpv⟩ = 0 := by
      simp only [sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sysRHSBasis, ↓reduceIte, neg_eq_zero]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsv : v ≤ s.val := (Finset.mem_filter.mp hs).2
      have hs0 : s.val ≠ 0 := by omega
      rw [hdz_s1 s, ite_eq_right_iff.mpr (fun h => False.elim (hs0 h)), mul_zero]
    rw [hlhs, hrhs] at h0
    exact h0

private theorem step9c_rescaled {n T v p : ℕ} {Λ_ext : _root_.List ℝ}
    {K : ℕ → ℝ} {ε : ℝ} (sys : RescaledClass (n := n) T v p Λ_ext K ε)
    (hdet0 : (2 * K 0)⁻¹ ≤ ‖(sysMatrix sys.rSys sys.L v p sys.hvn 0).det‖)
    (hdz_s1 : ∀ k : Fin n, dz k (cplx sys.s1) 0 = if k.val = 0 then 1 else 0)
    (hdz_si : ∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → i ≤ k →
      dz k (cplx (sys.rSys i)) 0 = if k = i then 1 else 0)
    (hdzbar_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
      dz k (dzbar m (cplx sys.s1)) 0 = 0 ∧ dz m (dzbar k (cplx sys.s1)) 0 = 0)
    (hb_zero : ∀ j : Fin n, 1 ≤ j.val → j.val < v → (sys.L j).coeff ⟨0, sys.n_pos⟩ 0 = 0)
    (h3v : 3 ≤ sys.lamNext) (θ : Cn n) {k : Fin n} (hk : k.val < v) :
    ‖(lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff k 0‖ ≤
      K_double_prime n K 0 * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖ := by
  have hpv := sys.hpv
  have hvn := sys.hvn
  have hK := sys.isPackageSeq
  have hK0 : 1 ≤ K 0 := hK.2
  have hrpow_nn : 0 ≤ Real.rpow ε ((1 : ℝ) / 3) := Real.rpow_nonneg sys.ε_pos.le ((1 : ℝ) / 3)
  let M0 := sysMatrix sys.rSys sys.L v p sys.hvn 0
  let b0 := sysRHS sys.rSys sys.L v p sys.hvn θ 0
  have hM0_bd : ∀ i j : Fin v, ‖M0 i j‖ ≤ B_M n K 0 := by
    intro i j
    have hb := sysEntry_wirt_bound hpv hvn hK isOpen_unitPolydisc sys.smooth_s1 sys.smooth_si
      sys.smooth_L sys.s1_bound_s sys.s1_bound_b
      (i := ⟨i.val, Nat.lt_trans i.isLt hvn⟩) (col := ⟨j.val, Nat.lt_trans j.isLt hvn⟩)
      i.isLt 0 0 zero_mem_unitPolydisc
    have heq0 : M0 i j = wirt 0 0 (fun w => sysMatrix sys.rSys sys.L v p sys.hvn w i j) 0 :=
      (congrFun (wirt_zero (fun w => sysMatrix sys.rSys sys.L v p sys.hvn w i j)) 0).symm
    rw [heq0, sysMatrix_eq_sysEntry]
    simpa using hb
  let B_b : ℝ := (n : ℝ) ^ 2 * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖
  have hK0p : 0 ≤ K 0 := by linarith
  have hK2p : 0 ≤ K 2 := by linarith [one_le_K_of_isPackageSeq hK 2]
  have hBb_nn : 0 ≤ B_b := by
    dsimp [B_b]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2) hK0p) hK2p)
      hrpow_nn) (norm_nonneg θ)
  have hb0_bd : ∀ j : Fin v, ‖b0 j‖ ≤ B_b := by
    intro j
    have hj_lt := j.isLt
    simp only [b0, sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, norm_neg]
    calc ‖∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            θ s * sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j‖
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            ‖θ s * sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            ((n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3)) * ‖θ‖ := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsv : v ≤ s.val := (Finset.mem_filter.mp hs).2
          have hs_norm : ‖θ s‖ ≤ ‖θ‖ := Catlin.Cited.cramer_cn_coord_norm_le θ s
          have hg_norm : ‖sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j‖ ≤
              (n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3) := by
            by_cases hj0 : j.val = 0
            · have hs0 : s.val ≠ 0 := by omega
              have heq0 : sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j = dz s (cplx sys.s1) 0 := by
                simp [sysRHSBasis, hj0, RescaledClass.s1]
              rw [heq0, hdz_s1 s]
              simp only [hs0, ↓reduceIte, norm_zero]
              positivity
            · by_cases hjp : j.val ≤ p
              · let j' : Fin n := ⟨j.val, by omega⟩
                have heq : sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j =
                    CVField.ddbar (cplx sys.s1) (CVField.ofHol (VField.coord s))
                      (CVField.ofBar (sys.L j')) 0 := by
                  simp [sysRHSBasis, hj0, hjp, RescaledClass.s1, j']
                rw [heq]
                have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
                have hj'p : j'.val ≤ p := by dsimp [j']; omega
                have hs1 : p + 1 ≤ s.val := by omega
                exact lev_entry_bound_rescaled sys hdzbar_off hb_zero hj'1 hj'p hs1 (Or.inr h3v)
              · let j' : Fin n := ⟨j.val, by omega⟩
                have hj'1 : p + 1 ≤ j'.val := by dsimp [j']; omega
                have hj'v : j'.val < v := by dsimp [j']; omega
                have hjs : j' ≤ s := by change j.val ≤ s.val; omega
                have hjne : s ≠ j' := by
                  intro h; have := Fin.mk.inj h; omega
                have heq : sysRHSBasis sys.rSys sys.L v p sys.hvn s 0 j =
                    dz s (cplx (sys.rSys j')) 0 := by
                  simp [sysRHSBasis, hj0, hjp, j']
                rw [heq, hdz_si j' s hj'1 hj'v hjs]
                simp only [hjne, ↓reduceIte, norm_zero]
                positivity
          rw [norm_mul, mul_comm ((n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3)) ‖θ‖]
          exact mul_le_mul hs_norm hg_norm (norm_nonneg _) (norm_nonneg θ)
      _ ≤ (n : ℝ) * (((n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3)) * ‖θ‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val)).card : ℝ) ≤
              (n : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = B_b := by dsimp [B_b]; ring
  have hBM0 : 1 ≤ B_M n K 0 := one_le_B_M hK 0
  have hBM0_nn : 0 ≤ B_M n K 0 := by linarith
  have hcr := (Catlin.Cited.cramer_norm_inv_mulVec_apply_le M0 hBM0_nn hM0_bd
    (inv_pos.mpr (by linarith : 0 < 2 * K 0)) hdet0 hBb_nn hb0_bd ⟨k.val, hk⟩).2
  have hcoeff_eq : (lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff k 0 =
      (M0⁻¹.mulVec b0) ⟨k.val, hk⟩ := by
    simp [lThetaOf, hk, M0, b0]
  rw [hcoeff_eq]
  refine hcr.trans ?_
  rw [Fintype.card_fin]
  have hv_fac : (v.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hvn.le
  have hbm_pow : (B_M n K 0) ^ (v - 1) ≤ (B_M n K 0) ^ n :=
    pow_le_pow_right₀ hBM0 (by omega)
  have hdiv_le : ((v.factorial : ℝ) * (B_M n K 0) ^ (v - 1)) / (2 * K 0)⁻¹ ≤
      2 * (n.factorial : ℝ) * K 0 * (B_M n K 0) ^ n := by
    rw [div_inv_eq_mul]
    calc ((v.factorial : ℝ) * (B_M n K 0) ^ (v - 1)) * (2 * K 0)
        ≤ ((n.factorial : ℝ) * (B_M n K 0) ^ n) * (2 * K 0) := by gcongr
      _ = 2 * (n.factorial : ℝ) * K 0 * (B_M n K 0) ^ n := by ring
  calc (((v.factorial : ℝ) * (B_M n K 0) ^ (v - 1)) / (2 * K 0)⁻¹) * B_b
      ≤ (2 * (n.factorial : ℝ) * K 0 * (B_M n K 0) ^ n) * B_b := by
        exact mul_le_mul_of_nonneg_right hdiv_le hBb_nn
    _ = C_9c n K * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖ := by
        dsimp [C_9c, B_b]; ring
    _ ≤ K_double_prime n K 0 * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖ := by
        have hle : C_9c n K ≤ K_double_prime n K 0 := le_max_left _ _
        gcongr


private theorem lThetaOf_contDiffOn {n v p : ℕ} (hvn : v < n)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n} {U : Set (Cn n)}
    (ha_cd : ∀ k s : Fin n, k.val < v → v ≤ s.val →
      ContDiffOn ℝ ∞ (aBasisOf S_sys L_sys v p hvn k s) U)
    (θ : Cn n) :
    ContDiffOn ℝ ∞ (lThetaOf S_sys L_sys v p hvn θ) U := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  by_cases hk : k.val < v
  · have heq : (lThetaOf S_sys L_sys v p hvn θ).coeff k =
        fun y => ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
          θ s * aBasisOf S_sys L_sys v p hvn k s y := by
      funext y
      exact lThetaOf_coeff_eq_sum hvn S_sys L_sys θ hk y
    rw [heq]
    exact ContDiffOn.sum fun s hs =>
      contDiffOn_const.mul (ha_cd k s hk (Finset.mem_filter.mp hs).2)
  · have heq : (lThetaOf S_sys L_sys v p hvn θ).coeff k = fun _ => θ k := by
      funext y
      simp [lThetaOf, hk]
    rw [heq]
    exact contDiffOn_const

private theorem lThetaOf_wirt_bound {n v p : ℕ} (hvn : v < n)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n} {U : Set (Cn n)} (hU : IsOpen U)
    (ha_cd : ∀ k s : Fin n, k.val < v → v ≤ s.val →
      ContDiffOn ℝ ∞ (aBasisOf S_sys L_sys v p hvn k s) U)
    {B_a : ℝ} (hBa : 1 ≤ B_a)
    (α β : Fin n → ℕ)
    (ha_bd : ∀ k s : Fin n, k.val < v → v ≤ s.val → ∀ w ∈ U,
      ‖wirt α β (aBasisOf S_sys L_sys v p hvn k s) w‖ ≤ B_a)
    (θ : Cn n) (k : Fin n) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β ((lThetaOf S_sys L_sys v p hvn θ).coeff k) w‖ ≤ (n : ℝ) * B_a * ‖θ‖ := by
  by_cases hk : k.val < v
  · have heq : (lThetaOf S_sys L_sys v p hvn θ).coeff k =
        fun y => ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
          θ s * aBasisOf S_sys L_sys v p hvn k s y := by
      funext y
      exact lThetaOf_coeff_eq_sum hvn S_sys L_sys θ hk y
    rw [heq]
    have hterm_cd : ∀ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
        ContDiffOn ℝ ∞ (fun y => θ s * aBasisOf S_sys L_sys v p hvn k s y) U := fun s hs =>
      contDiffOn_const.mul (ha_cd k s hk (Finset.mem_filter.mp hs).2)
    rw [wirt_sum_on α β _ hterm_cd hU (by simp) hw]
    calc ‖∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            wirt α β (fun y => θ s * aBasisOf S_sys L_sys v p hvn k s y) w‖
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            ‖wirt α β (fun y => θ s * aBasisOf S_sys L_sys v p hvn k s y) w‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            B_a * ‖θ‖ := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hw_c : wirt α β (fun y => θ s * aBasisOf S_sys L_sys v p hvn k s y) w =
              θ s * wirt α β (aBasisOf S_sys L_sys v p hvn k s) w :=
            congrFun (wirt_const_mul α β (θ s) (aBasisOf S_sys L_sys v p hvn k s)) w
          rw [hw_c, norm_mul, mul_comm B_a ‖θ‖]
          exact mul_le_mul (Catlin.Cited.cramer_cn_coord_norm_le θ s)
            (ha_bd k s hk (Finset.mem_filter.mp hs).2 w hw) (norm_nonneg _) (norm_nonneg θ)
      _ ≤ (n : ℝ) * (B_a * ‖θ‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val)).card : ℝ) ≤
              (n : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by linarith) (norm_nonneg θ))
      _ = (n : ℝ) * B_a * ‖θ‖ := by ring
  · have heq : (lThetaOf S_sys L_sys v p hvn θ).coeff k = fun _ => θ k := by
      funext y; simp [lThetaOf, hk]
    rw [heq]
    by_cases h0 : midxAbs α + midxAbs β = 0
    · have hα0 : α = 0 := by
        ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs α = 0) i (Finset.mem_univ i)
      have hβ0 : β = 0 := by
        ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs β = 0) i (Finset.mem_univ i)
      subst hα0; subst hβ0
      simp only [wirt_zero]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le v) hvn : 0 < n)
      calc ‖θ k‖ ≤ ‖θ‖ := Catlin.Cited.cramer_cn_coord_norm_le θ k
        _ = 1 * ‖θ‖ := by ring
        _ ≤ ((n : ℝ) * B_a) * ‖θ‖ := by
            have hnb : 1 ≤ (n : ℝ) * B_a := by nlinarith
            exact mul_le_mul_of_nonneg_right hnb (norm_nonneg θ)
        _ = (n : ℝ) * B_a * ‖θ‖ := by ring
    · have hpos : 0 < midxAbs α + midxAbs β := Nat.pos_of_ne_zero h0
      rw [Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero _ hpos w, norm_zero]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hBa0 : 0 ≤ B_a := by linarith
      exact mul_nonneg (mul_nonneg hn0 hBa0) (norm_nonneg θ)

private theorem lThetaOf_mulVec {n v p : ℕ} (hvn : v < n)
    (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (θ : Cn n) {w : Cn n} (hdet : (sysMatrix S_sys L_sys v p hvn w).det ≠ 0) :
    (sysMatrix S_sys L_sys v p hvn w).mulVec
        (fun k : Fin v => (lThetaOf S_sys L_sys v p hvn θ).coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w) =
      sysRHS S_sys L_sys v p hvn θ w := by
  refine (Catlin.Cited.cramer_mulVec_eq_iff hdet _ _).mpr ?_
  funext k
  simp [lThetaOf, k.isLt]

private theorem lThetaOf_unique {n v p : ℕ} (hvn : v < n)
    (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
    (θ : Cn n) {w : Cn n} (hdet : (sysMatrix S_sys L_sys v p hvn w).det ≠ 0)
    {L' : VField n} (htail : ∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s)
    (hmv : (sysMatrix S_sys L_sys v p hvn w).mulVec
        (fun k : Fin v => L'.coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w) =
      sysRHS S_sys L_sys v p hvn θ w) :
    L' w = lThetaOf S_sys L_sys v p hvn θ w := by
  have hsol := (Catlin.Cited.cramer_mulVec_eq_iff hdet _ _).mp hmv
  ext k
  change L'.coeff k w = (lThetaOf S_sys L_sys v p hvn θ).coeff k w
  by_cases hk : k.val < v
  · have hcomp := congrFun hsol ⟨k.val, hk⟩
    simpa [lThetaOf, hk] using hcomp
  · have hk_ge : v ≤ k.val := Nat.le_of_not_lt hk
    rw [htail k hk_ge]
    simp [lThetaOf, hk]

/-! ### Step 10 helpers: quantitative `C^m` stability `(d)` -/

private theorem wirt_zero_const {n : ℕ} (α β : Fin n → ℕ) (w : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) w = 0 := by
  by_cases h0 : midxAbs α + midxAbs β = 0
  · have hα0 : α = 0 := by
      ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs α = 0) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs β = 0) i (Finset.mem_univ i)
    subst hα0; subst hβ0; simp [wirt_zero]
  · exact Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero 0 (Nat.pos_of_ne_zero h0) w

private theorem wirt_sub_on {n : ℕ} (α β : Fin n → ℕ) {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) {x : Cn n} (hx : x ∈ U) :
    wirt α β (f - g) x = wirt α β f x - wirt α β g x := by
  have heq : f - g = f + (fun y => (-1 : ℂ) * g y) := by
    funext y; simp [sub_eq_add_neg]
  rw [heq, wirt_add_on α β hf (contDiffOn_const.mul hg) hU (by simp) hx,
    congrFun (wirt_const_mul α β (-1 : ℂ) g) x]
  ring

private theorem norm_wirt_le_fullCTnormScalar_closedHalf {n T : ℕ} {g : Cn n → ℂ}
    (hg : ContDiffOn ℝ ∞ g (unitPolydisc n))
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ T)
    {z : Cn n} (hz : z ∈ closedPolydiscR n (1 / 2)) :
    ‖wirt α β g z‖ ≤ fullCTnormScalar T (closedPolydiscR n (1 / 2)) g := by
  have hsub : closedPolydiscR n (1 / 2) ⊆ unitPolydisc n :=
    closedPolydiscR_subset_polydiscR_of_lt (by norm_num)
  have hbdd : BddAbove ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n (1 / 2)) :=
    bddAbove_wirt_image_of_contDiffOn (isCompact_closedPolydiscR (1 / 2)) isOpen_unitPolydisc
      hsub (hg.of_le (by simp))
  have hle_sup : ‖wirt α β g z‖ ≤
      sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n (1 / 2)) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n (1 / 2)) :=
    (norm_nonneg _).trans hle_sup
  have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n T :=
    Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
  have h1 : Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n (1 / 2))) ≤
      (Catlin.Standard.Calculus.biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' closedPolydiscR n (1 / 2))) :=
    Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' closedPolydiscR n (1 / 2)))) hmem
  have hcoe :
      (Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' closedPolydiscR n (1 / 2))) : ℝ) ≤
        fullCTnormScalar T (closedPolydiscR n (1 / 2)) g := by
    exact_mod_cast h1
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

private theorem fullCTnormScalar_le_of_bound {n T : ℕ} {K_set : Set (Cn n)} {g : Cn n → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T → ∀ z ∈ K_set, ‖wirt α β g z‖ ≤ M) :
    fullCTnormScalar T K_set g ≤ M := by
  unfold fullCTnormScalar
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [Catlin.Standard.Calculus.mem_biMidxLe] at hp
  apply Real.toNNReal_le_iff_le_coe.mpr
  rcases K_set.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using hM0
  · refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hM p.1 p.2 hp z hz

private noncomputable def C_E (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (n + 1 : ℝ) * (2 : ℝ) ^ m * (3 * K (m + 2))

private noncomputable def B_M2 (n : ℕ) (K : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 * B_M n K r

private noncomputable def B_det2 (n : ℕ) (K : ℕ → ℝ) (r : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((2 : ℝ) ^ r * B_M2 n K r) ^ n

private noncomputable def B_inv1 (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  B_detInv (4 * K 0) (B_det n K) m

private noncomputable def B_inv2 (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  B_detInv (8 * K 0) (B_det2 n K) m

private noncomputable def C_det_sub (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) * ((2 : ℝ) ^ m * B_M2 n K m) ^ n

private noncomputable def C_inv_sub (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (4 : ℝ) ^ m * (C_det_sub n K m * C_E n K m) * B_inv2 n K m * B_inv1 n K m

private noncomputable def C_ab_term (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * (C_det_sub n K m * C_E n K m) * ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m) +
    (2 : ℝ) ^ m * B_det n K m *
      ((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m + (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m)

private noncomputable def C_stab (n : ℕ) (K : ℕ → ℝ) (m : ℕ) : ℝ :=
  (n + 1 : ℝ) * C_ab_term n K m

private theorem one_le_C_E {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K) (m : ℕ) :
    1 ≤ C_E n K m := by
  unfold C_E
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hk : 1 ≤ K (m + 2) := one_le_K_of_isPackageSeq hK (m + 2)
  have hp1 : 1 ≤ (n + 1 : ℝ) * (2 : ℝ) ^ m := by nlinarith
  nlinarith

private theorem monotone_C_E (n : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    Monotone (C_E n K) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold C_E
  have hn0 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by gcongr; norm_num; exact Nat.le_succ m
  have hkle : 3 * K (m + 2) ≤ 3 * K (m + 3) := by linarith [hK.1 (Nat.le_succ (m + 2))]
  have hk0 : 0 ≤ 3 * K (m + 2) := by linarith [one_le_K_of_isPackageSeq hK (m + 2)]
  gcongr

private theorem one_le_B_M2 {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K) (r : ℕ) :
    1 ≤ B_M2 n K r := by
  unfold B_M2; linarith [one_le_B_M (n := n) hK r]

private theorem monotone_B_M2 (n : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    Monotone (B_M2 n K) := fun _ _ h => by
  unfold B_M2; linarith [monotone_B_M n hK h]

private theorem one_le_B_det2 {n : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K) (r : ℕ) :
    1 ≤ B_det2 n K r := by
  unfold B_det2
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hbase : 1 ≤ (2 : ℝ) ^ r * B_M2 n K r := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hbm : 1 ≤ B_M2 n K r := one_le_B_M2 hK r
    nlinarith
  have hpow : 1 ≤ ((2 : ℝ) ^ r * B_M2 n K r) ^ n := one_le_pow₀ hbase
  nlinarith

private theorem monotone_B_det2 (n : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    Monotone (B_det2 n K) := by
  refine monotone_nat_of_le_succ fun r => ?_
  unfold B_det2
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  have hbm0 : 0 ≤ B_M2 n K r := by linarith [one_le_B_M2 (n := n) hK r]
  have h2le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := by gcongr; norm_num; exact Nat.le_succ r
  have hbmle : B_M2 n K r ≤ B_M2 n K (r + 1) := monotone_B_M2 n hK (Nat.le_succ r)
  have hm1 : (2 : ℝ) ^ r * B_M2 n K r ≤ (2 : ℝ) ^ (r + 1) * B_M2 n K (r + 1) :=
    mul_le_mul h2le hbmle hbm0 (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hbm0) hm1 n) hfac

private theorem sysEntry_sub_wirt_bound {n v p m : ℕ} (hvn : v < n)
    {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {S_sys s' : Fin n → Cn n → ℝ} {L_sys L' : Fin n → VField n}
    {U : Set (Cn n)} (hU : IsOpen U)
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U)
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) U)
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) U)
    (hS'0 : ContDiffOn ℝ ∞ (s' ⟨0, Nat.zero_lt_of_lt hvn⟩) U)
    (hS'i : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (s' i) U)
    (hL' : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L' j) U)
    (hKs : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β))
    (hKb : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U, ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β))
    {δ_c : ℝ} (hδ0 : 0 ≤ δ_c) (hδ1 : δ_c ≤ 1)
    (hds : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m + 2 → ∀ w ∈ U,
        ‖wirt α β (cplx (s' i) - cplx (S_sys i)) w‖ ≤ δ_c)
    (hdL : ∀ j r : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m + 2 → ∀ w ∈ U,
        ‖wirt α β ((L' j).coeff r - (L_sys j).coeff r) w‖ ≤ δ_c)
    {i col : Fin n} (hi : i.val < v) (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m)
    {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => sysEntry s' L' p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y -
        sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y) w‖ ≤
      C_E n K m * δ_c := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  have hCE1 : 1 ≤ C_E n K m := one_le_C_E hK m
  have hKm2_pos : 0 ≤ K (m + 2) := by linarith [one_le_K_of_isPackageSeq hK (m + 2)]
  by_cases hi0 : i.val = 0
  · have heq : (fun y => sysEntry s' L' p i0 i col y - sysEntry S_sys L_sys p i0 i col y) =ᶠ[nhds w]
        dz col (cplx (s' i0) - cplx (S_sys i0)) := by
      filter_upwards [hU.mem_nhds hw] with y hy
      simp only [sysEntry, hi0, ↓reduceIte]
      have hd1 : DifferentiableAt ℝ (cplx (s' i0)) y :=
        (hS'0.cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (cplx (S_sys i0)) y :=
        (hS0.cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      exact (dz_sub col hd1 hd2).symm
    have hdiff_cd : ContDiffOn ℝ ∞ (cplx (s' i0) - cplx (S_sys i0)) U := hS'0.cplx.sub hS0.cplx
    rw [wirt_congr_of_eventuallyEq α β heq, wirt_dz_on col α β hdiff_cd hU (by simp) hw]
    have hidx : midxAbs (α + unitMidx col) + midxAbs β ≤ m + 2 := by
      rw [midxAbs_add, midxAbs_unitMidx]; omega
    have hbd := hds i0 (Or.inl rfl) (α + unitMidx col) β hidx w hw
    exact hbd.trans (le_mul_of_one_le_left hδ0 hCE1)
  · by_cases hip : i.val ≤ p
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have heq_sum : (fun y => sysEntry s' L' p i0 i col y - sysEntry S_sys L_sys p i0 i col y) =
          fun y => ∑ r : Fin n,
            (dz col (dzbar r (cplx (s' i0))) y * conj ((L' i).coeff r y) -
              dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) := by
        funext y
        simp only [sysEntry, hi0, ↓reduceIte, hip, ddbar_coord_ofBar_eq_sum, Finset.sum_sub_distrib]
      rw [heq_sum]
      have hterm_cd : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          ContDiffOn ℝ ∞ (fun y =>
            dz col (dzbar r (cplx (s' i0))) y * conj ((L' i).coeff r y) -
              dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) U := by
        intro r _
        have h1' := (hS'0.cplx.dzbar hU r).dz hU col
        have h2' := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r)
        have h1 := (hS0.cplx.dzbar hU r).dz hU col
        have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
        exact (h1'.mul h2').sub (h1.mul h2)
      rw [wirt_sum_on α β Finset.univ hterm_cd hU (by simp) hw]
      calc ‖∑ r : Fin n, wirt α β (fun y =>
              dz col (dzbar r (cplx (s' i0))) y * conj ((L' i).coeff r y) -
                dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) w‖
          ≤ ∑ r : Fin n, ‖wirt α β (fun y =>
              dz col (dzbar r (cplx (s' i0))) y * conj ((L' i).coeff r y) -
                dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c := by
            refine Finset.sum_le_sum fun r _ => ?_
            let df : Cn n → ℂ := dz col (dzbar r (cplx (s' i0) - cplx (S_sys i0)))
            let f : Cn n → ℂ := dz col (dzbar r (cplx (S_sys i0)))
            let g' : Cn n → ℂ := fun y => conj ((L' i).coeff r y)
            let dg : Cn n → ℂ := fun y => conj (((L' i).coeff r - (L_sys i).coeff r) y)
            have hdf_cd : ContDiffOn ℝ ∞ df U := ((hS'0.cplx.sub hS0.cplx).dzbar hU r).dz hU col
            have hf_cd : ContDiffOn ℝ ∞ f U := (hS0.cplx.dzbar hU r).dz hU col
            have hg'_cd : ContDiffOn ℝ ∞ g' U :=
              (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
                ((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r)
            have hdg_cd : ContDiffOn ℝ ∞ dg U :=
              (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
                (((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r).sub
                  ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r))
            have hev_r : (fun y => dz col (dzbar r (cplx (s' i0))) y * conj ((L' i).coeff r y) -
                  dz col (dzbar r (cplx (S_sys i0))) y * conj ((L_sys i).coeff r y)) =ᶠ[nhds w]
                df * g' + f * dg := by
              filter_upwards [hU.mem_nhds hw] with y hy
              have hdb' : DifferentiableAt ℝ (dzbar r (cplx (s' i0))) y :=
                ((hS'0.cplx.dzbar hU r).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
              have hdb : DifferentiableAt ℝ (dzbar r (cplx (S_sys i0))) y :=
                ((hS0.cplx.dzbar hU r).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
              have hs' : DifferentiableAt ℝ (cplx (s' i0)) y :=
                (hS'0.cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
              have hs : DifferentiableAt ℝ (cplx (S_sys i0)) y :=
                (hS0.cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
              have hdzbar_eq : dzbar r (cplx (s' i0) - cplx (S_sys i0)) =ᶠ[nhds y]
                  dzbar r (cplx (s' i0)) - dzbar r (cplx (S_sys i0)) := by
                filter_upwards [hU.mem_nhds hy] with z hz
                have hs'z : DifferentiableAt ℝ (cplx (s' i0)) z :=
                  (hS'0.cplx.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
                have hsz : DifferentiableAt ℝ (cplx (S_sys i0)) z :=
                  (hS0.cplx.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
                exact dzbar_sub r hs'z hsz
              have hdf_eq : df y = dz col (dzbar r (cplx (s' i0))) y - f y := by
                dsimp [df, f]
                rw [dz_congr_of_eventuallyEq hdzbar_eq col, dz_sub col hdb' hdb]
              have hdg_eq : dg y = g' y - conj ((L_sys i).coeff r y) := by
                dsimp [dg, g']
                simp [map_sub]
              simp only [Pi.add_apply, Pi.mul_apply, hdf_eq, hdg_eq]
              ring
            have hdfg'_cd : ContDiffOn ℝ ∞ (df * g') U := hdf_cd.mul hg'_cd
            have hfdg_cd : ContDiffOn ℝ ∞ (f * dg) U := hf_cd.mul hdg_cd
            rw [wirt_congr_of_eventuallyEq α β hev_r,
              wirt_add_on α β hdfg'_cd hfdg_cd hU (by simp) hw]
            have h1_mul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hdf_cd hg'_cd α β (by simp) hw
            have h2_mul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hf_cd hdg_cd α β (by simp) hw
            have hterm1 : ‖wirt α β (df * g') w‖ ≤ (2 : ℝ) ^ m * (2 * K (m + 2) * δ_c) := by
              refine h1_mul.trans ?_
              calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                      (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                        ‖wirt μ κ df w‖ * ‖wirt (α - μ) (β - κ) g' w‖
                  ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                      (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * (2 * K (m + 2) * δ_c) := by
                    refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
                    have hμ_le := Finset.mem_Iic.mp hμ
                    have hκ_le := Finset.mem_Iic.mp hκ
                    have hdf_bd : ‖wirt μ κ df w‖ ≤ δ_c := by
                      have hsub_cd : ContDiffOn ℝ ∞ (cplx (s' i0) - cplx (S_sys i0)) U :=
                        hS'0.cplx.sub hS0.cplx
                      dsimp [df]
                      rw [wirt_dz_on col μ κ (hsub_cd.dzbar hU r) hU (by simp) hw]
                      change ‖wirt (μ + unitMidx col) κ (dzbar r (cplx (s' i0) - cplx (S_sys i0))) w‖ ≤ δ_c
                      rw [wirt_dzbar_on r (μ + unitMidx col) κ hsub_cd hU (by simp) hw]
                      have hidx : midxAbs (μ + unitMidx col) + midxAbs (κ + unitMidx r) ≤ m + 2 := by
                        rw [midxAbs_add, midxAbs_add, midxAbs_unitMidx, midxAbs_unitMidx]
                        have := midxAbs_le_of_le hμ_le
                        have := midxAbs_le_of_le hκ_le
                        omega
                      exact hds i0 (Or.inl rfl) (μ + unitMidx col) (κ + unitMidx r) hidx w hw
                    have hg'_bd : ‖wirt (α - μ) (β - κ) g' w‖ ≤ 2 * K (m + 2) := by
                      have hLdiff_cd : ContDiffOn ℝ ∞ ((L' i).coeff r - (L_sys i).coeff r) U :=
                        ((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r).sub
                          ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
                      dsimp only [g']
                      rw [Catlin.Cited.leibnizWirtinger_wirt_conj_on hU
                        ((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r)
                        (α - μ) (β - κ) (by simp) hw, RCLike.norm_conj]
                      have hsplit : (L' i).coeff r =
                          ((L' i).coeff r - (L_sys i).coeff r) + (L_sys i).coeff r := by
                        funext y; simp
                      rw [hsplit, wirt_add_on (β - κ) (α - μ) hLdiff_cd
                        ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r) hU (by simp) hw]
                      have hidx1 : midxAbs (β - κ) + midxAbs (α - μ) ≤ m + 2 := by
                        have := midxAbs_tsub_le α μ; have := midxAbs_tsub_le β κ; omega
                      have hidx2 : midxAbs (β - κ) + midxAbs (α - μ) ≤ m + 2 := hidx1
                      have hd := hdL i r hi1 hi (β - κ) (α - μ) hidx1 w hw
                      have hb := (hKb i r hi1 hi (β - κ) (α - μ) w hw).trans (hK.1 hidx2)
                      have hk1 : 1 ≤ K (m + 2) := one_le_K_of_isPackageSeq hK (m + 2)
                      calc ‖wirt (β - κ) (α - μ) ((L' i).coeff r - (L_sys i).coeff r) w +
                              wirt (β - κ) (α - μ) ((L_sys i).coeff r) w‖
                          ≤ ‖wirt (β - κ) (α - μ) ((L' i).coeff r - (L_sys i).coeff r) w‖ +
                              ‖wirt (β - κ) (α - μ) ((L_sys i).coeff r) w‖ := norm_add_le _ _
                        _ ≤ δ_c + K (m + 2) := add_le_add hd hb
                        _ ≤ 2 * K (m + 2) := by linarith
                    have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
                    have hab : ‖wirt μ κ df w‖ * ‖wirt (α - μ) (β - κ) g' w‖ ≤
                        2 * K (m + 2) * δ_c := by
                      calc ‖wirt μ κ df w‖ * ‖wirt (α - μ) (β - κ) g' w‖
                          ≤ δ_c * (2 * K (m + 2)) :=
                            mul_le_mul hdf_bd hg'_bd (norm_nonneg _) hδ0
                        _ = 2 * K (m + 2) * δ_c := by ring
                    calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                            ‖wirt μ κ df w‖ * ‖wirt (α - μ) (β - κ) g' w‖
                        = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                            (‖wirt μ κ df w‖ * ‖wirt (α - μ) (β - κ) g' w‖) := by ring
                      _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (2 * K (m + 2) * δ_c) := by
                          gcongr
                _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                        (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (2 * K (m + 2) * δ_c) :=
                    sum_Iic_mul_right α β _ _
                _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * (2 * K (m + 2) * δ_c) := by
                    rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
                _ ≤ (2 : ℝ) ^ m * (2 * K (m + 2) * δ_c) :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
            have hterm2 : ‖wirt α β (f * dg) w‖ ≤ (2 : ℝ) ^ m * (K (m + 2) * δ_c) := by
              refine h2_mul.trans ?_
              calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                      (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                        ‖wirt μ κ f w‖ * ‖wirt (α - μ) (β - κ) dg w‖
                  ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                      (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * (K (m + 2) * δ_c) := by
                    refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
                    have hμ_le := Finset.mem_Iic.mp hμ
                    have hκ_le := Finset.mem_Iic.mp hκ
                    have hf_bd : ‖wirt μ κ f w‖ ≤ K (m + 2) := by
                      dsimp [f]
                      rw [wirt_dz_on col μ κ (hS0.cplx.dzbar hU r) hU (by simp) hw]
                      change ‖wirt (μ + unitMidx col) κ (dzbar r (cplx (S_sys i0))) w‖ ≤ K (m + 2)
                      rw [wirt_dzbar_on r (μ + unitMidx col) κ hS0.cplx hU (by simp) hw]
                      have hidx : midxAbs (μ + unitMidx col) + midxAbs (κ + unitMidx r) ≤ m + 2 := by
                        rw [midxAbs_add, midxAbs_add, midxAbs_unitMidx, midxAbs_unitMidx]
                        have := midxAbs_le_of_le hμ_le; have := midxAbs_le_of_le hκ_le; omega
                      exact (hKs i0 (Or.inl rfl) (μ + unitMidx col) (κ + unitMidx r) w hw).trans
                        (hK.1 hidx)
                    have hdg_bd : ‖wirt (α - μ) (β - κ) dg w‖ ≤ δ_c := by
                      have hLdiff_cd : ContDiffOn ℝ ∞ ((L' i).coeff r - (L_sys i).coeff r) U :=
                        ((VField.contDiffOn_iff_coeff _ _).mp (hL' i hi1 hi) r).sub
                          ((VField.contDiffOn_iff_coeff _ _).mp (hL i hi1 hi) r)
                      dsimp only [dg]
                      rw [Catlin.Cited.leibnizWirtinger_wirt_conj_on hU hLdiff_cd
                        (α - μ) (β - κ) (by simp) hw, RCLike.norm_conj]
                      have hidx : midxAbs (β - κ) + midxAbs (α - μ) ≤ m + 2 := by
                        have := midxAbs_tsub_le α μ; have := midxAbs_tsub_le β κ; omega
                      exact hdL i r hi1 hi (β - κ) (α - μ) hidx w hw
                    have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
                    have hab := mul_le_mul hf_bd hdg_bd (norm_nonneg _) hKm2_pos
                    calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                            ‖wirt μ κ f w‖ * ‖wirt (α - μ) (β - κ) dg w‖
                        = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                            (‖wirt μ κ f w‖ * ‖wirt (α - μ) (β - κ) dg w‖) := by ring
                      _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (K (m + 2) * δ_c) := by
                          gcongr
                _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                        (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (K (m + 2) * δ_c) :=
                    sum_Iic_mul_right α β _ _
                _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * (K (m + 2) * δ_c) := by
                    rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
                _ ≤ (2 : ℝ) ^ m * (K (m + 2) * δ_c) :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
            calc ‖wirt α β (df * g') w + wirt α β (f * dg) w‖
                ≤ ‖wirt α β (df * g') w‖ + ‖wirt α β (f * dg) w‖ := norm_add_le _ _
              _ ≤ (2 : ℝ) ^ m * (2 * K (m + 2) * δ_c) + (2 : ℝ) ^ m * (K (m + 2) * δ_c) :=
                  add_le_add hterm1 hterm2
              _ = (2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c := by ring
        _ = (n : ℝ) * ((2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c) := by simp
        _ ≤ C_E n K m * δ_c := by
            unfold C_E
            have hnle : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
            have hr_nn : 0 ≤ (2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c := by positivity
            calc (n : ℝ) * ((2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c)
                ≤ (n + 1 : ℝ) * ((2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c) :=
                  mul_le_mul_of_nonneg_right hnle hr_nn
              _ = (n + 1 : ℝ) * (2 : ℝ) ^ m * (3 * K (m + 2)) * δ_c := by ring
    · have hip1 : p + 1 ≤ i.val := by omega
      have heq : (fun y => sysEntry s' L' p i0 i col y - sysEntry S_sys L_sys p i0 i col y) =ᶠ[nhds w]
          dz col (cplx (s' i) - cplx (S_sys i)) := by
        filter_upwards [hU.mem_nhds hw] with y hy
        simp only [sysEntry, hi0, ↓reduceIte, hip]
        have hd1 : DifferentiableAt ℝ (cplx (s' i)) y :=
          ((hS'i i hip1 hi).cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (cplx (S_sys i)) y :=
          ((hSi i hip1 hi).cplx.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        exact (dz_sub col hd1 hd2).symm
      have hdiff_cd : ContDiffOn ℝ ∞ (cplx (s' i) - cplx (S_sys i)) U :=
        (hS'i i hip1 hi).cplx.sub (hSi i hip1 hi).cplx
      rw [wirt_congr_of_eventuallyEq α β heq, wirt_dz_on col α β hdiff_cd hU (by simp) hw]
      have hidx : midxAbs (α + unitMidx col) + midxAbs β ≤ m + 2 := by
        rw [midxAbs_add, midxAbs_unitMidx]; omega
      have hbd := hds i (Or.inr ⟨hip1, hi⟩) (α + unitMidx col) β hidx w hw
      exact hbd.trans (le_mul_of_one_le_left hδ0 hCE1)

private theorem wirt_fin_prod_sub_bound {n t m : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f' f : Fin t → Cn n → ℂ}
    (hf' : ∀ i : Fin t, ContDiffOn ℝ ∞ (f' i) U)
    (hf : ∀ i : Fin t, ContDiffOn ℝ ∞ (f i) U)
    {B Δ : ℝ} (hB : 1 ≤ B) (hΔ : 0 ≤ Δ)
    (hbd' : ∀ i : Fin t, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (f' i) w‖ ≤ B)
    (hbd : ∀ i : Fin t, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (f i) w‖ ≤ B)
    (hdiff : ∀ i : Fin t, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (f' i - f i) w‖ ≤ Δ)
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => ∏ i : Fin t, f' i y - ∏ i : Fin t, f i y) w‖ ≤
      (t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ := by
  induction t generalizing α β with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self, Nat.cast_zero, zero_mul]
    rw [wirt_zero_const, norm_zero]
  | succ t ih =>
    let p' : Cn n → ℂ := fun y => ∏ i : Fin t, f' i.castSucc y
    let p : Cn n → ℂ := fun y => ∏ i : Fin t, f i.castSucc y
    let l' : Cn n → ℂ := f' (Fin.last t)
    let l : Cn n → ℂ := f (Fin.last t)
    have hp'_cd : ContDiffOn ℝ ∞ p' U := contDiffOn_prod fun i _ => hf' i.castSucc
    have hp_cd : ContDiffOn ℝ ∞ p U := contDiffOn_prod fun i _ => hf i.castSucc
    have hl'_cd : ContDiffOn ℝ ∞ l' U := hf' (Fin.last t)
    have hl_cd : ContDiffOn ℝ ∞ l U := hf (Fin.last t)
    have heq : (fun y => ∏ i : Fin (t + 1), f' i y - ∏ i : Fin (t + 1), f i y) =
        (l' - l) * p' + l * (p' - p) := by
      funext y
      simp only [Fin.prod_univ_castSucc, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, p', p, l', l]
      ring
    have hcd1 : ContDiffOn ℝ ∞ ((l' - l) * p') U := (hl'_cd.sub hl_cd).mul hp'_cd
    have hcd2 : ContDiffOn ℝ ∞ (l * (p' - p)) U := hl_cd.mul (hp'_cd.sub hp_cd)
    rw [heq, wirt_add_on α β hcd1 hcd2 hU (by simp) hw]
    have hmul1 := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU (hl'_cd.sub hl_cd) hp'_cd α β
      (by simp) hw
    have hmul2 := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU hl_cd (hp'_cd.sub hp_cd) α β
      (by simp) hw
    have hbase_nn : 0 ≤ (2 : ℝ) ^ m * B := by positivity
    have hterm1 : ‖wirt α β ((l' - l) * p') w‖ ≤ ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ := by
      refine hmul1.trans ?_
      calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
              (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                ‖wirt μ κ (l' - l) w‖ * ‖wirt (α - μ) (β - κ) p' w‖
          ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
              (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * (Δ * ((2 : ℝ) ^ m * B) ^ t) := by
            refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
            have hμ_le := Finset.mem_Iic.mp hμ
            have hκ_le := Finset.mem_Iic.mp hκ
            have hm1 : midxAbs μ + midxAbs κ ≤ m :=
              (add_le_add (midxAbs_le_of_le hμ_le) (midxAbs_le_of_le hκ_le)).trans hαβ
            have hm2 : midxAbs (α - μ) + midxAbs (β - κ) ≤ m :=
              (add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ
            have hd := hdiff (Fin.last t) μ κ hm1 w hw
            have hp_bd := wirt_fin_prod_bound hU (fun i => hf' i.castSucc) hB
              (fun i => hbd' i.castSucc) (α - μ) (β - κ) hm2 hw
            have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
            have hab := mul_le_mul hd hp_bd (norm_nonneg _) hΔ
            calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                    ‖wirt μ κ (l' - l) w‖ * ‖wirt (α - μ) (β - κ) p' w‖
                = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                    (‖wirt μ κ (l' - l) w‖ * ‖wirt (α - μ) (β - κ) p' w‖) := by ring
              _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                    (Δ * ((2 : ℝ) ^ m * B) ^ t) := by gcongr
        _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) * (Δ * ((2 : ℝ) ^ m * B) ^ t) :=
            sum_Iic_mul_right α β _ _
        _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * (Δ * ((2 : ℝ) ^ m * B) ^ t) := by
            rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
        _ ≤ (2 : ℝ) ^ m * (Δ * ((2 : ℝ) ^ m * B) ^ t) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
        _ ≤ (2 : ℝ) ^ m * B * ((2 : ℝ) ^ m * B) ^ t * Δ := by
            have hfac : ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * B) ^ t) * Δ ≤
                (((2 : ℝ) ^ m * B) * ((2 : ℝ) ^ m * B) ^ t) * Δ := by
              have hle1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * B := le_mul_of_one_le_right (by positivity) hB
              have hle2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * B) ^ t ≤
                  (2 : ℝ) ^ m * B * ((2 : ℝ) ^ m * B) ^ t := by gcongr
              exact mul_le_mul_of_nonneg_right hle2 hΔ
            calc (2 : ℝ) ^ m * (Δ * ((2 : ℝ) ^ m * B) ^ t)
                = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * B) ^ t) * Δ := by ring
              _ ≤ ((2 : ℝ) ^ m * B * ((2 : ℝ) ^ m * B) ^ t) * Δ := hfac
        _ = ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ := by rw [pow_succ']
    have hterm2 : ‖wirt α β (l * (p' - p)) w‖ ≤
        (t : ℝ) * ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ := by
      refine hmul2.trans ?_
      calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
              (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                ‖wirt μ κ l w‖ * ‖wirt (α - μ) (β - κ) (p' - p) w‖
          ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
              (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                (B * ((t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ)) := by
            refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
            have hμ_le := Finset.mem_Iic.mp hμ
            have hκ_le := Finset.mem_Iic.mp hκ
            have hm1 : midxAbs μ + midxAbs κ ≤ m :=
              (add_le_add (midxAbs_le_of_le hμ_le) (midxAbs_le_of_le hκ_le)).trans hαβ
            have hm2 : midxAbs (α - μ) + midxAbs (β - κ) ≤ m :=
              (add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ
            have hl_bd := hbd (Fin.last t) μ κ hm1 w hw
            have hih := ih (fun i => hf' i.castSucc) (fun i => hf i.castSucc)
              (fun i => hbd' i.castSucc) (fun i => hbd i.castSucc) (fun i => hdiff i.castSucc)
              (α - μ) (β - κ) hm2
            have hc : 0 ≤ (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) := by positivity
            have hB0 : 0 ≤ B := by linarith
            have hab := mul_le_mul hl_bd hih (norm_nonneg _) hB0
            calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                    ‖wirt μ κ l w‖ * ‖wirt (α - μ) (β - κ) (p' - p) w‖
                = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                    (‖wirt μ κ l w‖ * ‖wirt (α - μ) (β - κ) (p' - p) w‖) := by ring
              _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                    (B * ((t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ)) :=
                  mul_le_mul_of_nonneg_left hab (by positivity)
        _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
              (B * ((t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ)) :=
            sum_Iic_mul_right α β _ _
        _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) *
              (B * ((t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ)) := by
            rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
        _ ≤ (2 : ℝ) ^ m * (B * ((t : ℝ) * ((2 : ℝ) ^ m * B) ^ t * Δ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
        _ = (t : ℝ) * ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ := by rw [pow_succ']; ring
    calc ‖wirt α β ((l' - l) * p') w + wirt α β (l * (p' - p)) w‖
        ≤ ‖wirt α β ((l' - l) * p') w‖ + ‖wirt α β (l * (p' - p)) w‖ := norm_add_le _ _
      _ ≤ ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ + (t : ℝ) * ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ :=
          add_le_add hterm1 hterm2
      _ = ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * B) ^ (t + 1) * Δ := by push_cast; ring

private theorem det_sub_wirt_bound {n v m : ℕ} (hvn : v ≤ n) {U : Set (Cn n)} (hU : IsOpen U)
    {M' M : Cn n → Matrix (Fin v) (Fin v) ℂ}
    (hM' : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M' w i j) U)
    (hM : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M w i j) U)
    {B Δ : ℝ} (hB : 1 ≤ B) (hΔ : 0 ≤ Δ)
    (hbd' : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M' y i j) w‖ ≤ B)
    (hbd : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M y i j) w‖ ≤ B)
    (hdiff : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M' y i j - M y i j) w‖ ≤ Δ)
    (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => (M' y).det - (M y).det) w‖ ≤
      (n.factorial : ℝ) * (n : ℝ) * ((2 : ℝ) ^ m * B) ^ n * Δ := by
  have heq : (fun y => (M' y).det - (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin v),
        (Equiv.Perm.sign σ : ℂ) * (∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i) := by
    funext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [heq]
  have hterm_cd : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin v))),
      ContDiffOn ℝ ∞ (fun y => (Equiv.Perm.sign σ : ℂ) *
        (∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i)) U := by
    intro σ _
    exact contDiffOn_const.mul ((contDiffOn_prod fun i _ => hM' (σ i) i).sub
      (contDiffOn_prod fun i _ => hM (σ i) i))
  rw [wirt_sum_on α β Finset.univ hterm_cd hU (by simp) hw]
  have h1_base : 1 ≤ (2 : ℝ) ^ m * B := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow_le : ((2 : ℝ) ^ m * B) ^ v ≤ ((2 : ℝ) ^ m * B) ^ n := pow_le_pow_right₀ h1_base hvn
  have hfac_le : (v.factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hvn
  have hv_le : (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvn
  calc ‖∑ σ : Equiv.Perm (Fin v),
          wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) *
            (∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i)) w‖
      ≤ ∑ σ : Equiv.Perm (Fin v),
          ‖wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) *
            (∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i)) w‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin v), (v : ℝ) * ((2 : ℝ) ^ m * B) ^ v * Δ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hw_c :
            wirt α β (fun y => (Equiv.Perm.sign σ : ℂ) *
                (∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i)) w =
              (Equiv.Perm.sign σ : ℂ) *
                wirt α β (fun y => ∏ i : Fin v, M' y (σ i) i - ∏ i : Fin v, M y (σ i) i) w :=
          congrFun (wirt_const_mul α β (Equiv.Perm.sign σ : ℂ) _) w
        rw [hw_c, norm_mul]
        have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        exact wirt_fin_prod_sub_bound hU (fun i => hM' (σ i) i) (fun i => hM (σ i) i) hB hΔ
          (fun i => hbd' (σ i) i) (fun i => hbd (σ i) i) (fun i => hdiff (σ i) i) α β hαβ hw
    _ = (v.factorial : ℝ) * ((v : ℝ) * ((2 : ℝ) ^ m * B) ^ v * Δ) := by
        simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (n.factorial : ℝ) * (n : ℝ) * ((2 : ℝ) ^ m * B) ^ n * Δ := by
        calc (v.factorial : ℝ) * ((v : ℝ) * ((2 : ℝ) ^ m * B) ^ v * Δ)
            = (v.factorial : ℝ) * (v : ℝ) * ((2 : ℝ) ^ m * B) ^ v * Δ := by ring
          _ ≤ (n.factorial : ℝ) * (n : ℝ) * ((2 : ℝ) ^ m * B) ^ n * Δ := by gcongr

private theorem adjugate_sub_wirt_bound {n v m : ℕ} (hvn : v ≤ n) {U : Set (Cn n)} (hU : IsOpen U)
    {M' M : Cn n → Matrix (Fin v) (Fin v) ℂ}
    (hM' : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M' w i j) U)
    (hM : ∀ i j : Fin v, ContDiffOn ℝ ∞ (fun w => M w i j) U)
    {B Δ : ℝ} (hB : 1 ≤ B) (hΔ : 0 ≤ Δ)
    (hbd' : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M' y i j) w‖ ≤ B)
    (hbd : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M y i j) w‖ ≤ B)
    (hdiff : ∀ i j : Fin v, ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U,
      ‖wirt α β (fun y => M' y i j - M y i j) w‖ ≤ Δ)
    (i j : Fin v) (α β : Fin n → ℕ) (hαβ : midxAbs α + midxAbs β ≤ m)
    {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun y => (M' y).adjugate i j - (M y).adjugate i j) w‖ ≤
      (n.factorial : ℝ) * (n : ℝ) * ((2 : ℝ) ^ m * B) ^ n * Δ := by
  have heq : (fun y => (M' y).adjugate i j - (M y).adjugate i j) =
      fun y => ((M' y).updateRow j (Pi.single i (1 : ℂ))).det -
        ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext y; simp [Matrix.adjugate_apply]
  rw [heq]
  refine det_sub_wirt_bound hvn hU (fun r c => ?_) (fun r c => ?_) hB hΔ
    (fun r c μ κ hμκ y hy => ?_) (fun r c μ κ hμκ y hy => ?_) (fun r c μ κ hμκ y hy => ?_)
    α β hαβ hw
  · by_cases hr : r = j
    · subst hr; simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simpa only [Matrix.updateRow_ne hr] using hM' r c
  · by_cases hr : r = j
    · subst hr; simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simpa only [Matrix.updateRow_ne hr] using hM r c
  · by_cases hr : r = j
    · subst hr
      have hconst : (fun y : Cn n => ((M' y).updateRow r (Pi.single i (1 : ℂ))) r c) =
          (fun _ : Cn n => (Pi.single i (1 : ℂ) : Fin v → ℂ) c) := by
        funext y; simp [Matrix.updateRow_self]
      rw [hconst]
      by_cases h0 : midxAbs μ + midxAbs κ = 0
      · have hμ0 : μ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs μ = 0) k (Finset.mem_univ k)
        have hκ0 : κ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs κ = 0) k (Finset.mem_univ k)
        subst hμ0; subst hκ0; simp only [wirt_zero]
        by_cases hci : c = i
        · subst hci; simp only [Pi.single_eq_same, norm_one]; exact hB
        · simp only [Pi.single_eq_of_ne hci, norm_zero]; linarith
      · rw [Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero _ (Nat.pos_of_ne_zero h0) y, norm_zero]
        linarith
    · simpa only [Matrix.updateRow_ne hr] using hbd' r c μ κ hμκ y hy
  · by_cases hr : r = j
    · subst hr
      have hconst : (fun y : Cn n => ((M y).updateRow r (Pi.single i (1 : ℂ))) r c) =
          (fun _ : Cn n => (Pi.single i (1 : ℂ) : Fin v → ℂ) c) := by
        funext y; simp [Matrix.updateRow_self]
      rw [hconst]
      by_cases h0 : midxAbs μ + midxAbs κ = 0
      · have hμ0 : μ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs μ = 0) k (Finset.mem_univ k)
        have hκ0 : κ = 0 := by
          ext k; exact Finset.sum_eq_zero_iff.mp (by omega : midxAbs κ = 0) k (Finset.mem_univ k)
        subst hμ0; subst hκ0; simp only [wirt_zero]
        by_cases hci : c = i
        · subst hci; simp only [Pi.single_eq_same, norm_one]; exact hB
        · simp only [Pi.single_eq_of_ne hci, norm_zero]; linarith
      · rw [Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero _ (Nat.pos_of_ne_zero h0) y, norm_zero]
        linarith
    · simpa only [Matrix.updateRow_ne hr] using hbd r c μ κ hμκ y hy
  · by_cases hr : r = j
    · subst hr
      have hconst : (fun y : Cn n =>
          ((M' y).updateRow r (Pi.single i (1 : ℂ))) r c -
            ((M y).updateRow r (Pi.single i (1 : ℂ))) r c) =
          fun _ => (0 : ℂ) := by
        funext y; simp [Matrix.updateRow_self]
      rw [hconst, wirt_zero_const, norm_zero]
      exact hΔ
    · simpa only [Matrix.updateRow_ne hr] using hdiff r c μ κ hμκ y hy

private theorem step10_shared {n v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS0 : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hSi : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hKs : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β))
    (hKb : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β))
    (hdet_U : ∀ w ∈ U_theta_set n K, (4 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn w).det‖)
    (hl_eqs : ∀ {s' : Fin n → Cn n → ℝ} {L' : Fin n → VField n} {θ : Cn n} {w : Cn n},
      (sysMatrix s' L' v p hvn w).det ≠ 0 →
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        (lThetaOf s' L' v p hvn θ).apply (cplx (s' i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        CVField.ddbar (cplx (s' ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (lThetaOf s' L' v p hvn θ)) (CVField.ofBar (L' j)) w = 0))
    {m : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ δ_c : ℝ, 0 < δ_c ∧
      ∀ {s' : Fin n → Cn n → ℝ} {L' : Fin n → VField n},
        ContDiffOn ℝ ∞ (s' ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (s' i) (unitPolydisc n)) →
        (∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L' j) (unitPolydisc n)) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2)) (cplx (s' i - S_sys i)) < δ_c) →
        (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
          fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
            ((L' j).coeff k - (L_sys j).coeff k) < δ_c) →
        ∃ L'_fn : Cn n → VField n,
          ∀ θ : Cn n,
            ContDiffOn ℝ ∞ (L'_fn θ) (U_theta_set n K) ∧
            (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_theta_set n K, (L'_fn θ).coeff s w = θ s) ∧
            (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
              ∀ w ∈ U_theta_set n K, (L'_fn θ).apply (cplx (s' i)) w = 0) ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
              ∀ w ∈ U_theta_set n K,
                CVField.ddbar (cplx (s' ⟨0, Nat.zero_lt_of_lt hvn⟩))
                  (CVField.ofHol (L'_fn θ)) (CVField.ofBar (L' j)) w = 0) ∧
            (∀ k : Fin n,
              fullCTnormScalar m (closedPolydiscR n (rho0_const n K))
                ((L'_fn θ).coeff k - (lThetaOf S_sys L_sys v p hvn θ).coeff k) ≤
                  η * ‖θ‖) := by
  have hn_pos : 0 < n := by omega
  have hK0 : 1 ≤ K 0 := hK.2
  have hCE1 : 1 ≤ C_E n K m := one_le_C_E hK m
  have hBM2_1 : 1 ≤ B_M2 n K m := one_le_B_M2 hK m
  have hBdet2_1 : 1 ≤ B_det2 n K m := one_le_B_det2 hK m
  have hBdet1 : 1 ≤ B_det n K m := one_le_B_det hK m
  have hBinv1_1 : 1 ≤ B_inv1 n K m := one_le_B_detInv (by linarith) m
  have hBinv2_1 : 1 ≤ B_inv2 n K m := one_le_B_detInv (by linarith) m
  have hCdet_sub_pos : 0 < C_det_sub n K m := by
    unfold C_det_sub
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hbm2 : (0 : ℝ) < B_M2 n K m := by linarith
    positivity
  have hCinv_sub_pos : 0 < C_inv_sub n K m := by
    unfold C_inv_sub
    have hce : 0 < C_E n K m := by linarith
    have hi1 : 0 < B_inv1 n K m := by linarith
    have hi2 : 0 < B_inv2 n K m := by linarith
    positivity
  have hCab_pos : 0 < C_ab_term n K m := by
    unfold C_ab_term
    have hce : 0 < C_E n K m := by linarith
    have hbm2 : 0 < B_M2 n K m := by linarith
    have hi2 : 0 < B_inv2 n K m := by linarith
    positivity
  have hCstab_pos : 0 < C_stab n K m := by
    unfold C_stab
    positivity
  let D_det0 : ℝ := (n.factorial : ℝ) * (n : ℝ) * (2 * B_M n K 0) ^ n * C_E n K m
  have hDdet0_pos : 0 < D_det0 := by
    dsimp [D_det0]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hbm0 : 0 < B_M n K 0 := by linarith [one_le_B_M (n := n) hK 0]
    have hce : 0 < C_E n K m := by linarith
    positivity
  let δ_c : ℝ := min 1 (min (C_E n K m)⁻¹
    (min (8 * K 0 * D_det0)⁻¹ (η / ((n + 1 : ℝ) * C_stab n K m))))
  have hδ_pos : 0 < δ_c := by
    dsimp [δ_c]
    have h1 : 0 < (C_E n K m)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < (8 * K 0 * D_det0)⁻¹ := inv_pos.mpr (by positivity)
    have h3 : 0 < η / ((n + 1 : ℝ) * C_stab n K m) := div_pos hη (by positivity)
    positivity
  have hδ_le1 : δ_c ≤ 1 := min_le_left _ _
  have hδ_CE : δ_c ≤ (C_E n K m)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_det0 : δ_c ≤ (8 * K 0 * D_det0)⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_η : δ_c ≤ η / ((n + 1 : ℝ) * C_stab n K m) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ_c, hδ_pos, ?_⟩
  intro s' L' hS'0 hS'i hL' hds_norm hdL_norm
  have hrhoU_pos : 0 < rhoU_const n K := by
    unfold rhoU_const
    have hCrho : 0 < C_rho n K := by
      unfold C_rho
      have hK0p : 0 < K 0 := by linarith
      have hBM0p : 0 < B_M n K 0 := by linarith [one_le_B_M (n := n) hK 0]
      have hBM1p : 0 < B_M n K 1 := by linarith [one_le_B_M (n := n) hK 1]
      positivity
    positivity
  have hrhoU_le_half : rhoU_const n K ≤ 1 / 2 := min_le_left _ _
  have hU_open : IsOpen (U_theta_set n K) := isOpen_polydiscR _
  have hU_sub : U_theta_set n K ⊆ unitPolydisc n := fun w hw j =>
    lt_of_lt_of_le (hw j) (hrhoU_le_half.trans (by norm_num))
  have hU_sub_half : U_theta_set n K ⊆ closedPolydiscR n (1 / 2) := fun w hw j =>
    (hw j).le.trans hrhoU_le_half
  have hrho0_pos : 0 < rho0_const n K := half_pos hrhoU_pos
  have hrho0_sub : closedPolydiscR n (rho0_const n K) ⊆ U_theta_set n K :=
    closedPolydiscR_subset_polydiscR_of_lt (by unfold rho0_const; linarith)
  have hS0U := hS0.mono hU_sub
  have hSiU : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (S_sys i) (U_theta_set n K) :=
    fun i hi1 hiv => (hSi i hi1 hiv).mono hU_sub
  have hLU : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L_sys j) (U_theta_set n K) :=
    fun j hj1 hjv => (hL j hj1 hjv).mono hU_sub
  have hS'0U := hS'0.mono hU_sub
  have hS'iU : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (s' i) (U_theta_set n K) :=
    fun i hi1 hiv => (hS'i i hi1 hiv).mono hU_sub
  have hL'U : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L' j) (U_theta_set n K) :=
    fun j hj1 hjv => (hL' j hj1 hjv).mono hU_sub
  have hKsU : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U_theta_set n K,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β) :=
    fun i hi α β w hw => hKs i hi α β w (hU_sub hw)
  have hKbU : ∀ j k : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, ∀ w ∈ U_theta_set n K,
        ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β) :=
    fun j k hj1 hjv α β w hw => hKb j k hj1 hjv α β w (hU_sub hw)
  have hdsU : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m + 2 → ∀ w ∈ U_theta_set n K,
        ‖wirt α β (cplx (s' i) - cplx (S_sys i)) w‖ ≤ δ_c := by
    intro i hi α β hαβ w hw
    have hsm : ContDiffOn ℝ ∞ (cplx (s' i) - cplx (S_sys i)) (unitPolydisc n) := by
      rcases hi with hi0 | ⟨hi1, hiv⟩
      · have heq : i = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext hi0
        subst heq; exact hS'0.cplx.sub hS0.cplx
      · exact (hS'i i hi1 hiv).cplx.sub (hSi i hi1 hiv).cplx
    have hcplx_eq : cplx (s' i - S_sys i) = cplx (s' i) - cplx (S_sys i) := by
      funext y; simp [cplx, Pi.sub_apply]
    rw [← hcplx_eq] at hsm ⊢
    exact (norm_wirt_le_fullCTnormScalar_closedHalf hsm hαβ (hU_sub_half hw)).trans
      (hds_norm i hi).le
  have hdLU : ∀ j r : Fin n, 1 ≤ j.val → j.val < v →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m + 2 → ∀ w ∈ U_theta_set n K,
        ‖wirt α β ((L' j).coeff r - (L_sys j).coeff r) w‖ ≤ δ_c := by
    intro j r hj1 hjv α β hαβ w hw
    have hcd : ContDiffOn ℝ ∞ ((L' j).coeff r - (L_sys j).coeff r) (unitPolydisc n) :=
      ((VField.contDiffOn_iff_coeff _ _).mp (hL' j hj1 hjv) r).sub
        ((VField.contDiffOn_iff_coeff _ _).mp (hL j hj1 hjv) r)
    exact (norm_wirt_le_fullCTnormScalar_closedHalf hcd hαβ (hU_sub_half hw)).trans
      (hdL_norm j r hj1 hjv).le
  have hM_cd : ∀ i j : Fin v,
      ContDiffOn ℝ ∞ (fun y => sysMatrix S_sys L_sys v p hvn y i j) (U_theta_set n K) :=
    fun i j => by
      rw [sysMatrix_eq_sysEntry]; exact sysEntry_contDiffOn hpv hvn hU_open hS0U hSiU hLU i.isLt
  have hM'_cd : ∀ i j : Fin v,
      ContDiffOn ℝ ∞ (fun y => sysMatrix s' L' v p hvn y i j) (U_theta_set n K) :=
    fun i j => by
      rw [sysMatrix_eq_sysEntry]; exact sysEntry_contDiffOn hpv hvn hU_open hS'0U hS'iU hL'U i.isLt
  have hg_cd : ∀ s : Fin n, ∀ j : Fin v,
      ContDiffOn ℝ ∞ (fun y => sysRHSBasis S_sys L_sys v p hvn s y j) (U_theta_set n K) :=
    fun s j => by
      rw [sysRHSBasis_eq_sysEntry]; exact sysEntry_contDiffOn hpv hvn hU_open hS0U hSiU hLU j.isLt
  have hg'_cd : ∀ s : Fin n, ∀ j : Fin v,
      ContDiffOn ℝ ∞ (fun y => sysRHSBasis s' L' v p hvn s y j) (U_theta_set n K) :=
    fun s j => by
      rw [sysRHSBasis_eq_sysEntry]; exact sysEntry_contDiffOn hpv hvn hU_open hS'0U hS'iU hL'U j.isLt
  have hEntry_diff : ∀ {r : ℕ}, r ≤ m → ∀ (i col : Fin n), i.val < v →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ r → ∀ w ∈ U_theta_set n K,
        ‖wirt α β (fun y => sysEntry s' L' p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y -
            sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y) w‖ ≤
          C_E n K r * δ_c := by
    intro r hr i col hi α β hαβ w hw
    have hds_r : ∀ i', (i'.val = 0 ∨ (p + 1 ≤ i'.val ∧ i'.val < v)) →
        ∀ μ κ, midxAbs μ + midxAbs κ ≤ r + 2 → ∀ y ∈ U_theta_set n K,
          ‖wirt μ κ (cplx (s' i') - cplx (S_sys i')) y‖ ≤ δ_c :=
      fun i' hi' μ κ hμκ y hy => hdsU i' hi' μ κ (hμκ.trans (Nat.add_le_add_right hr 2)) y hy
    have hdL_r : ∀ j' s', 1 ≤ j'.val → j'.val < v →
        ∀ μ κ, midxAbs μ + midxAbs κ ≤ r + 2 → ∀ y ∈ U_theta_set n K,
          ‖wirt μ κ ((L' j').coeff s' - (L_sys j').coeff s') y‖ ≤ δ_c :=
      fun j' s' hj'1 hj'v μ κ hμκ y hy =>
        hdLU j' s' hj'1 hj'v μ κ (hμκ.trans (Nat.add_le_add_right hr 2)) y hy
    exact sysEntry_sub_wirt_bound hvn hK hU_open hS0U hSiU hLU hS'0U hS'iU hL'U hKsU hKbU
      hδ_pos.le hδ_le1 hds_r hdL_r hi α β hαβ hw
  have hEntry_bd' : ∀ {r : ℕ}, r ≤ m → ∀ (i col : Fin n), i.val < v →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ r → ∀ w ∈ U_theta_set n K,
        ‖wirt α β (sysEntry s' L' p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col) w‖ ≤ B_M2 n K r := by
    intro r hr i col hi α β hαβ w hw
    have hcd' := sysEntry_contDiffOn hpv hvn hU_open hS'0U hS'iU hL'U (col := col) hi
    have hcd := sysEntry_contDiffOn hpv hvn hU_open hS0U hSiU hLU (col := col) hi
    have hsplit : sysEntry s' L' p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col =
        (fun y => sysEntry s' L' p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y -
          sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col y) +
        sysEntry S_sys L_sys p ⟨0, Nat.zero_lt_of_lt hvn⟩ i col := by
      funext y; simp
    rw [hsplit, wirt_add_on α β (hcd'.sub hcd) hcd hU_open (by simp) hw]
    have hd := hEntry_diff hr i col hi α β hαβ w hw
    have hCE_r_le : C_E n K r * δ_c ≤ 1 := by
      have h1 : C_E n K r ≤ C_E n K m := monotone_C_E n hK hr
      have h2 : C_E n K m * δ_c ≤ 1 := by
        calc C_E n K m * δ_c ≤ C_E n K m * (C_E n K m)⁻¹ :=
              mul_le_mul_of_nonneg_left hδ_CE (by linarith)
          _ = 1 := mul_inv_cancel₀ (by linarith)
      exact (mul_le_mul_of_nonneg_right h1 hδ_pos.le).trans h2
    have hbd := (sysEntry_wirt_bound hpv hvn hK hU_open hS0U hSiU hLU hKsU hKbU (col := col) hi α β hw).trans
      (monotone_B_M n hK hαβ)
    have hBM1 : 1 ≤ B_M n K r := one_le_B_M hK r
    calc ‖wirt α β (fun y => sysEntry s' L' p ⟨0, _⟩ i col y -
            sysEntry S_sys L_sys p ⟨0, _⟩ i col y) w +
            wirt α β (sysEntry S_sys L_sys p ⟨0, _⟩ i col) w‖
        ≤ ‖wirt α β (fun y => sysEntry s' L' p ⟨0, _⟩ i col y -
            sysEntry S_sys L_sys p ⟨0, _⟩ i col y) w‖ +
            ‖wirt α β (sysEntry S_sys L_sys p ⟨0, _⟩ i col) w‖ := norm_add_le _ _
      _ ≤ 1 + B_M n K r := add_le_add (hd.trans hCE_r_le) hbd
      _ ≤ B_M2 n K r := by unfold B_M2; linarith
  have hdet'_ge : ∀ w ∈ U_theta_set n K,
      (8 * K 0)⁻¹ ≤ ‖(sysMatrix s' L' v p hvn w).det‖ := by
    intro w hw
    have hdiff0 := det_sub_wirt_bound hvn.le hU_open hM'_cd hM_cd (one_le_B_M2 hK 0)
      (Δ := C_E n K 0 * δ_c)
      (mul_nonneg (by linarith [one_le_C_E (n := n) hK 0]) hδ_pos.le)
      (fun i j μ κ hμκ y hy => by
        rw [sysMatrix_eq_sysEntry]; exact hEntry_bd' (Nat.zero_le m) _ _ i.isLt μ κ hμκ y hy)
      (fun i j μ κ hμκ y hy => by
        rw [sysMatrix_eq_sysEntry]
        exact (sysEntry_wirt_bound hpv hvn hK hU_open hS0U hSiU hLU hKsU hKbU
          i.isLt μ κ hy).trans (monotone_B_M n hK hμκ |>.trans (by unfold B_M2; linarith [one_le_B_M (n := n) hK 0])))
      (fun i j μ κ hμκ y hy => by
        change ‖wirt μ κ ((fun z => sysMatrix s' L' v p hvn z i j) -
          (fun z => sysMatrix S_sys L_sys v p hvn z i j)) y‖ ≤ _
        rw [sysMatrix_eq_sysEntry, sysMatrix_eq_sysEntry]
        exact hEntry_diff (Nat.zero_le m) _ _ i.isLt μ κ hμκ y hy)
      0 0 (by simp) hw
    simp only [wirt_zero, pow_zero, one_mul] at hdiff0
    have hCE0 : C_E n K 0 ≤ C_E n K m := monotone_C_E n hK (Nat.zero_le m)
    have hdiff_le : ‖(sysMatrix s' L' v p hvn w).det - (sysMatrix S_sys L_sys v p hvn w).det‖ ≤
        (8 * K 0)⁻¹ := by
      have h1 : (n.factorial : ℝ) * (n : ℝ) * (B_M2 n K 0) ^ n * (C_E n K 0 * δ_c) ≤
          D_det0 * δ_c := by
        have hBM0_nn : 0 ≤ 2 * B_M n K 0 := by linarith [one_le_B_M (n := n) hK 0]
        calc (n.factorial : ℝ) * (n : ℝ) * (B_M2 n K 0) ^ n * (C_E n K 0 * δ_c)
            = ((n.factorial : ℝ) * (n : ℝ) * (2 * B_M n K 0) ^ n * C_E n K 0) * δ_c := by
              dsimp [B_M2]; ring
          _ ≤ ((n.factorial : ℝ) * (n : ℝ) * (2 * B_M n K 0) ^ n * C_E n K m) * δ_c := by
              gcongr
          _ = D_det0 * δ_c := by dsimp [D_det0]
      have h2 : D_det0 * δ_c ≤ (8 * K 0)⁻¹ := by
        calc D_det0 * δ_c ≤ D_det0 * (8 * K 0 * D_det0)⁻¹ :=
              mul_le_mul_of_nonneg_left hδ_det0 hDdet0_pos.le
          _ = (8 * K 0)⁻¹ := by
              have hK0ne : K 0 ≠ 0 := by linarith
              field_simp [hK0ne, hDdet0_pos.ne']
      exact (hdiff0.trans h1).trans h2
    have htri : ‖(sysMatrix S_sys L_sys v p hvn w).det‖ ≤
        ‖(sysMatrix s' L' v p hvn w).det‖ +
          ‖(sysMatrix s' L' v p hvn w).det - (sysMatrix S_sys L_sys v p hvn w).det‖ := by
      calc ‖(sysMatrix S_sys L_sys v p hvn w).det‖
          = ‖(sysMatrix s' L' v p hvn w).det -
              ((sysMatrix s' L' v p hvn w).det - (sysMatrix S_sys L_sys v p hvn w).det)‖ := by
            abel_nf
        _ ≤ _ := norm_sub_le _ _
    have hK0ne : K 0 ≠ 0 := by linarith
    have h48 : (8 * K 0)⁻¹ = (4 * K 0)⁻¹ - (8 * K 0)⁻¹ := by field_simp [hK0ne]; ring
    linarith [hdet_U w hw]
  have hdet'_ne : ∀ w ∈ U_theta_set n K, (sysMatrix s' L' v p hvn w).det ≠ 0 := fun w hw =>
    norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hdet'_ge w hw))
  have ha'_cd : ∀ (k s : Fin n), k.val < v → v ≤ s.val →
      ContDiffOn ℝ ∞ (aBasisOf s' L' v p hvn k s) (U_theta_set n K) := by
    intro k s hk _
    have heq : aBasisOf s' L' v p hvn k s =
        fun y => -(((sysMatrix s' L' v p hvn y)⁻¹.mulVec
          (sysRHSBasis s' L' v p hvn s y)) ⟨k.val, hk⟩) := by
      funext y; simp [aBasisOf, hk]
    rw [heq]
    exact (Catlin.Cited.cramer_contDiffOn_inv_mulVec hM'_cd (hg'_cd s) hdet'_ne ⟨k.val, hk⟩).neg
  have ha_diff_bd : ∀ (k s : Fin n), k.val < v → v ≤ s.val →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m → ∀ w ∈ U_theta_set n K,
        ‖wirt α β (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) w‖ ≤
          C_stab n K m * δ_c := by
    intro k s hk _ α β hαβ w hw
    have hM_det_cd : ContDiffOn ℝ ∞ (fun y => (sysMatrix S_sys L_sys v p hvn y).det)
        (U_theta_set n K) := Catlin.Cited.cramer_contDiffOn_det hM_cd
    have hM'_det_cd : ContDiffOn ℝ ∞ (fun y => (sysMatrix s' L' v p hvn y).det)
        (U_theta_set n K) := Catlin.Cited.cramer_contDiffOn_det hM'_cd
    have hdet_ne : ∀ y ∈ U_theta_set n K, (sysMatrix S_sys L_sys v p hvn y).det ≠ 0 := fun y hy =>
      norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hdet_U y hy))
    have hdinv_cd : ContDiffOn ℝ ∞ (fun y => ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹)
        (U_theta_set n K) := hM_det_cd.inv hdet_ne
    have hdinv'_cd : ContDiffOn ℝ ∞ (fun y => ((sysMatrix s' L' v p hvn y).det)⁻¹)
        (U_theta_set n K) := hM'_det_cd.inv hdet'_ne
    have hdinv_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U_theta_set n K,
        ‖wirt μ κ (fun z => ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹) y‖ ≤ B_inv1 n K m := by
      intro μ κ hμκ y hy
      have hBdet0 : 0 ≤ B_det n K 0 := by linarith [one_le_B_det (n := n) hK 0]
      refine (detInv_wirt_bound hU_open hM_det_cd (by linarith : 0 < 4 * K 0) hdet_U
        (monotone_B_det n hK) hBdet0 (fun μ' κ' hμ'κ' z hz => by
          unfold B_det
          refine det_wirt_bound hvn.le hU_open hM_cd (one_le_B_M hK _)
            (fun i j a b hab u hu => by
              rw [sysMatrix_eq_sysEntry]
              exact (sysEntry_wirt_bound hpv hvn hK hU_open hS0U hSiU hLU hKsU hKbU
                i.isLt a b hu).trans (monotone_B_M n hK hab))
            μ' κ' le_rfl hz)
        μ κ hμκ hy).trans (monotone_B_detInv (4 * K 0) (B_det n K) hμκ)
    have hdinv'_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U_theta_set n K,
        ‖wirt μ κ (fun z => ((sysMatrix s' L' v p hvn z).det)⁻¹) y‖ ≤ B_inv2 n K m := by
      intro μ κ hμκ y hy
      have hBdet2_0 : 0 ≤ B_det2 n K 0 := by linarith [one_le_B_det2 (n := n) hK 0]
      refine (detInv_wirt_bound hU_open hM'_det_cd (by linarith : 0 < 8 * K 0) hdet'_ge
        (monotone_B_det2 n hK) hBdet2_0 (fun μ' κ' hμ'κ' z hz => by
          unfold B_det2
          refine det_wirt_bound hvn.le hU_open hM'_cd (one_le_B_M2 hK _)
            (fun i j a b hab u hu => by
              rw [sysMatrix_eq_sysEntry]
              exact hEntry_bd' hμ'κ' _ _ i.isLt a b hab u hu)
            μ' κ' le_rfl hz)
        μ κ hμκ hy).trans (monotone_B_detInv (8 * K 0) (B_det2 n K) hμκ)
    have hM_bd_m : ∀ i j : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
        ∀ y ∈ U_theta_set n K, ‖wirt μ κ (fun z => sysMatrix S_sys L_sys v p hvn z i j) y‖ ≤ B_M2 n K m := by
      intro i j μ κ hμκ y hy
      rw [sysMatrix_eq_sysEntry]
      exact (sysEntry_wirt_bound hpv hvn hK hU_open hS0U hSiU hLU hKsU hKbU
        i.isLt μ κ hy).trans ((monotone_B_M n hK hμκ).trans (by unfold B_M2; linarith [one_le_B_M (n := n) hK m]))
    have hM'_bd_m : ∀ i j : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
        ∀ y ∈ U_theta_set n K, ‖wirt μ κ (fun z => sysMatrix s' L' v p hvn z i j) y‖ ≤ B_M2 n K m :=
      fun i j μ κ hμκ y hy => by
        rw [sysMatrix_eq_sysEntry]; exact hEntry_bd' le_rfl _ _ i.isLt μ κ (hμκ.trans le_rfl) y hy
    have hM_diff_m : ∀ i j : Fin v, ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
        ∀ y ∈ U_theta_set n K,
          ‖wirt μ κ (fun z => sysMatrix s' L' v p hvn z i j - sysMatrix S_sys L_sys v p hvn z i j) y‖ ≤
            C_E n K m * δ_c :=
      fun i j μ κ hμκ y hy => by
        change ‖wirt μ κ ((fun z => sysMatrix s' L' v p hvn z i j) -
          (fun z => sysMatrix S_sys L_sys v p hvn z i j)) y‖ ≤ C_E n K m * δ_c
        rw [sysMatrix_eq_sysEntry, sysMatrix_eq_sysEntry]
        exact hEntry_diff le_rfl _ _ i.isLt μ κ hμκ y hy
    have hdet_diff_m : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U_theta_set n K,
        ‖wirt μ κ (fun z => (sysMatrix s' L' v p hvn z).det - (sysMatrix S_sys L_sys v p hvn z).det) y‖ ≤
          C_det_sub n K m * (C_E n K m * δ_c) :=
      fun μ κ hμκ y hy =>
        det_sub_wirt_bound hvn.le hU_open hM'_cd hM_cd hBM2_1
          (mul_nonneg (by linarith) hδ_pos.le) hM'_bd_m hM_bd_m hM_diff_m μ κ hμκ hy
    have hdinv_diff_m : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m → ∀ y ∈ U_theta_set n K,
        ‖wirt μ κ (fun z => ((sysMatrix s' L' v p hvn z).det)⁻¹ -
            ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹) y‖ ≤ C_inv_sub n K m * δ_c := by
      intro μ κ hμκ y hy
      let df_det : Cn n → ℂ := fun z =>
        (sysMatrix S_sys L_sys v p hvn z).det - (sysMatrix s' L' v p hvn z).det
      let prod_inv : Cn n → ℂ := fun z =>
        ((sysMatrix s' L' v p hvn z).det)⁻¹ * ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹
      have heq_inv : (fun z => ((sysMatrix s' L' v p hvn z).det)⁻¹ -
            ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹) =ᶠ[nhds y] df_det * prod_inv := by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        have h1 := hdet'_ne z hz
        have h2 := hdet_ne z hz
        dsimp [df_det, prod_inv]
        field_simp [h1, h2]
      have hdf_det_cd : ContDiffOn ℝ ∞ df_det (U_theta_set n K) := hM_det_cd.sub hM'_det_cd
      have hprod_inv_cd : ContDiffOn ℝ ∞ prod_inv (U_theta_set n K) := hdinv'_cd.mul hdinv_cd
      rw [wirt_congr_of_eventuallyEq μ κ heq_inv]
      have hmul := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open hdf_det_cd hprod_inv_cd
        μ κ (by simp) hy
      refine hmul.trans ?_
      have hprod_bd : ∀ a b : Fin n → ℕ, midxAbs a + midxAbs b ≤ m →
          ‖wirt a b prod_inv y‖ ≤ (2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m := by
        intro a b hab
        have hm := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open hdinv'_cd hdinv_cd a b (by simp) hy
        refine hm.trans ?_
        calc ∑ μ' ∈ Finset.Iic a, ∑ κ' ∈ Finset.Iic b,
                (midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ) *
                  ‖wirt μ' κ' (fun z => ((sysMatrix s' L' v p hvn z).det)⁻¹) y‖ *
                  ‖wirt (a - μ') (b - κ') (fun z => ((sysMatrix S_sys L_sys v p hvn z).det)⁻¹) y‖
            ≤ ∑ μ' ∈ Finset.Iic a, ∑ κ' ∈ Finset.Iic b,
                (midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ) * (B_inv2 n K m * B_inv1 n K m) := by
              refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
              have h1 := hdinv'_bd μ' κ'
                ((add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ'))
                  (midxAbs_le_of_le (Finset.mem_Iic.mp hκ'))).trans hab) y hy
              have h2 := hdinv_bd (a - μ') (b - κ')
                ((add_le_add (midxAbs_tsub_le a μ') (midxAbs_tsub_le b κ')).trans hab) y hy
              have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
              calc (midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ) *
                      ‖wirt μ' κ' _ y‖ * ‖wirt (a - μ') (b - κ') _ y‖
                  = ((midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ)) *
                      (‖wirt μ' κ' _ y‖ * ‖wirt (a - μ') (b - κ') _ y‖) := by ring
                _ ≤ ((midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ)) * (B_inv2 n K m * B_inv1 n K m) := by
                    gcongr
          _ = (∑ μ' ∈ Finset.Iic a, ∑ κ' ∈ Finset.Iic b,
                  (midxChoose a μ' : ℝ) * (midxChoose b κ' : ℝ)) * (B_inv2 n K m * B_inv1 n K m) :=
              sum_Iic_mul_right a b _ _
          _ = (2 : ℝ) ^ (midxAbs a + midxAbs b) * (B_inv2 n K m * B_inv1 n K m) := by
              rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) a b]
          _ ≤ (2 : ℝ) ^ m * (B_inv2 n K m * B_inv1 n K m) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) (by positivity)
          _ = (2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m := by ring
      calc ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
              (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                ‖wirt μ' κ' df_det y‖ * ‖wirt (μ - μ') (κ - κ') prod_inv y‖
          ≤ ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
              (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                ((C_det_sub n K m * (C_E n K m * δ_c)) * ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m)) := by
            refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
            have hm1 := (add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ'))
              (midxAbs_le_of_le (Finset.mem_Iic.mp hκ'))).trans hμκ
            have hm2 := (add_le_add (midxAbs_tsub_le μ μ') (midxAbs_tsub_le κ κ')).trans hμκ
            have h1 : ‖wirt μ' κ' df_det y‖ ≤ C_det_sub n K m * (C_E n K m * δ_c) := by
              have hcongr : df_det = fun z => (-1 : ℂ) * ((sysMatrix s' L' v p hvn z).det -
                  (sysMatrix S_sys L_sys v p hvn z).det) := by
                funext z; dsimp [df_det]; ring
              rw [hcongr, congrFun (wirt_const_mul μ' κ' (-1 : ℂ) _) y, norm_mul, norm_neg, norm_one, one_mul]
              exact hdet_diff_m μ' κ' hm1 y hy
            have h2 := hprod_bd (μ - μ') (κ - κ') hm2
            have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            calc (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    ‖wirt μ' κ' df_det y‖ * ‖wirt (μ - μ') (κ - κ') prod_inv y‖
                = ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                    (‖wirt μ' κ' df_det y‖ * ‖wirt (μ - μ') (κ - κ') prod_inv y‖) := by ring
              _ ≤ ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                    ((C_det_sub n K m * (C_E n K m * δ_c)) * ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m)) := by
                  gcongr
        _ = (∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
              ((C_det_sub n K m * (C_E n K m * δ_c)) * ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m)) :=
            sum_Iic_mul_right μ κ _ _
        _ = (2 : ℝ) ^ (midxAbs μ + midxAbs κ) *
              ((C_det_sub n K m * (C_E n K m * δ_c)) * ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m)) := by
            rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) μ κ]
        _ ≤ (2 : ℝ) ^ m *
              ((C_det_sub n K m * (C_E n K m * δ_c)) * ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hμκ) (by positivity)
        _ = C_inv_sub n K m * δ_c := by
            have h24 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
            dsimp [C_inv_sub]
            calc (2 : ℝ) ^ m * ((C_det_sub n K m * (C_E n K m * δ_c)) *
                    ((2 : ℝ) ^ m * B_inv2 n K m * B_inv1 n K m))
                = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (C_det_sub n K m * C_E n K m) *
                    B_inv2 n K m * B_inv1 n K m * δ_c := by ring
              _ = _ := by rw [h24]
    let term : Fin v → Cn n → ℂ := fun r y => (-1 : ℂ) *
      ((((sysMatrix s' L' v p hvn y).adjugate ⟨k.val, hk⟩ r -
          (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r) *
          (((sysMatrix s' L' v p hvn y).det)⁻¹ * sysRHSBasis s' L' v p hvn s y r)) +
        (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r *
          (((((sysMatrix s' L' v p hvn y).det)⁻¹ -
              ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹) *
              sysRHSBasis s' L' v p hvn s y r) +
            ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹ *
              (sysRHSBasis s' L' v p hvn s y r - sysRHSBasis S_sys L_sys v p hvn s y r)))
    have heq_ab : (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) =
        fun y => ∑ r : Fin v, term r y := by
      funext y
      rw [Pi.sub_apply, aBasisOf_eq_sum hvn s' L' hk y, aBasisOf_eq_sum hvn S_sys L_sys hk y,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [term]; ring
    rw [heq_ab]
    have hterm_cd : ∀ r ∈ (Finset.univ : Finset (Fin v)),
        ContDiffOn ℝ ∞ (term r) (U_theta_set n K) := by
      intro r _
      have hadj' := Catlin.Cited.cramer_contDiffOn_adjugate hM'_cd ⟨k.val, hk⟩ r
      have hadj := Catlin.Cited.cramer_contDiffOn_adjugate hM_cd ⟨k.val, hk⟩ r
      exact contDiffOn_const.mul (((hadj'.sub hadj).mul (hdinv'_cd.mul (hg'_cd s r))).add
        (hadj.mul (((hdinv'_cd.sub hdinv_cd).mul (hg'_cd s r)).add
          (hdinv_cd.mul ((hg'_cd s r).sub (hg_cd s r))))))
    have hterm_bd : ∀ r : Fin v, ‖wirt α β (term r) w‖ ≤ C_ab_term n K m * δ_c := by
      intro r
      let A' : Cn n → ℂ := fun y => (sysMatrix s' L' v p hvn y).adjugate ⟨k.val, hk⟩ r
      let A : Cn n → ℂ := fun y => (sysMatrix S_sys L_sys v p hvn y).adjugate ⟨k.val, hk⟩ r
      let dinv' : Cn n → ℂ := fun y => ((sysMatrix s' L' v p hvn y).det)⁻¹
      let dinv : Cn n → ℂ := fun y => ((sysMatrix S_sys L_sys v p hvn y).det)⁻¹
      let g' : Cn n → ℂ := fun y => sysRHSBasis s' L' v p hvn s y r
      let g : Cn n → ℂ := fun y => sysRHSBasis S_sys L_sys v p hvn s y r
      let inner : Cn n → ℂ := (dinv' - dinv) * g' + dinv * (g' - g)
      have hA'_cd : ContDiffOn ℝ ∞ A' (U_theta_set n K) :=
        Catlin.Cited.cramer_contDiffOn_adjugate hM'_cd ⟨k.val, hk⟩ r
      have hA_cd : ContDiffOn ℝ ∞ A (U_theta_set n K) :=
        Catlin.Cited.cramer_contDiffOn_adjugate hM_cd ⟨k.val, hk⟩ r
      have hdinv'1 : ContDiffOn ℝ ∞ dinv' (U_theta_set n K) := hdinv'_cd
      have hdinv1 : ContDiffOn ℝ ∞ dinv (U_theta_set n K) := hdinv_cd
      have hg'1 : ContDiffOn ℝ ∞ g' (U_theta_set n K) := hg'_cd s r
      have hg1 : ContDiffOn ℝ ∞ g (U_theta_set n K) := hg_cd s r
      have h12_cd : ContDiffOn ℝ ∞ ((A' - A) * (dinv' * g')) (U_theta_set n K) :=
        (hA'_cd.sub hA_cd).mul (hdinv'1.mul hg'1)
      have hinnerA_cd : ContDiffOn ℝ ∞ ((dinv' - dinv) * g') (U_theta_set n K) :=
        (hdinv'1.sub hdinv1).mul hg'1
      have hinnerB_cd : ContDiffOn ℝ ∞ (dinv * (g' - g)) (U_theta_set n K) :=
        hdinv1.mul (hg'1.sub hg1)
      have hinner_cd : ContDiffOn ℝ ∞ inner (U_theta_set n K) :=
        hinnerA_cd.add hinnerB_cd
      have h34_cd : ContDiffOn ℝ ∞ (A * inner) (U_theta_set n K) :=
        hA_cd.mul hinner_cd
      have hterm_eq : term r = fun y => (-1 : ℂ) * (((A' - A) * (dinv' * g') + A * inner) y) :=
        rfl
      rw [hterm_eq, congrFun (wirt_const_mul α β (-1 : ℂ) ((A' - A) * (dinv' * g') + A * inner)) w,
        norm_mul, norm_neg, norm_one, one_mul,
        wirt_add_on α β h12_cd h34_cd hU_open (by simp) hw]
      have hdig'_bd : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
          ‖wirt μ κ (dinv' * g') w‖ ≤ (2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m := by
        intro μ κ hμκ
        have hm := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open hdinv'1 hg'1
          μ κ (by simp) hw
        refine hm.trans ?_
        calc ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                  ‖wirt μ' κ' dinv' w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖
            ≤ ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) * (B_inv2 n K m * B_M2 n K m) := by
              refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
              have h1 := hdinv'_bd μ' κ'
                ((add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ'))
                  (midxAbs_le_of_le (Finset.mem_Iic.mp hκ'))).trans hμκ) w hw
              have h2 : ‖wirt (μ - μ') (κ - κ') g' w‖ ≤ B_M2 n K m := by
                dsimp [g']; rw [sysRHSBasis_eq_sysEntry]
                exact hEntry_bd' le_rfl _ _ r.isLt (μ - μ') (κ - κ')
                  ((add_le_add (midxAbs_tsub_le μ μ') (midxAbs_tsub_le κ κ')).trans hμκ) w hw
              have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
              calc (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                      ‖wirt μ' κ' dinv' w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖
                  = ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                      (‖wirt μ' κ' dinv' w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖) := by ring
                _ ≤ ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                      (B_inv2 n K m * B_M2 n K m) := by gcongr
          _ = (∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) * (B_inv2 n K m * B_M2 n K m) :=
              sum_Iic_mul_right μ κ _ _
          _ = (2 : ℝ) ^ (midxAbs μ + midxAbs κ) * (B_inv2 n K m * B_M2 n K m) := by
              rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) μ κ]
          _ ≤ (2 : ℝ) ^ m * (B_inv2 n K m * B_M2 n K m) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hμκ) (by positivity)
          _ = (2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m := by ring
      have hP1 : ‖wirt α β ((A' - A) * (dinv' * g')) w‖ ≤
          (2 : ℝ) ^ m * (C_det_sub n K m * C_E n K m) *
            ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m) * δ_c := by
        have hm := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open (hA'_cd.sub hA_cd)
          (hdinv'1.mul hg'1) α β (by simp) hw
        refine hm.trans ?_
        calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  ‖wirt μ κ (A' - A) w‖ * ‖wirt (α - μ) (β - κ) (dinv' * g') w‖
            ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  ((C_det_sub n K m * (C_E n K m * δ_c)) *
                    ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m)) := by
              refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
              have h1 := adjugate_sub_wirt_bound hvn.le hU_open hM'_cd hM_cd hBM2_1
                (mul_nonneg (by linarith) hδ_pos.le) hM'_bd_m hM_bd_m hM_diff_m ⟨k.val, hk⟩ r μ κ
                ((add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ))
                  (midxAbs_le_of_le (Finset.mem_Iic.mp hκ))).trans hαβ) hw
              have h2 := hdig'_bd (α - μ) (β - κ)
                ((add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ)
              have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                      ‖wirt μ κ (A' - A) w‖ * ‖wirt (α - μ) (β - κ) (dinv' * g') w‖
                  = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      (‖wirt μ κ (A' - A) w‖ * ‖wirt (α - μ) (β - κ) (dinv' * g') w‖) := by ring
                _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      ((C_det_sub n K m * (C_E n K m * δ_c)) *
                        ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m)) :=
                    mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                  (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                ((C_det_sub n K m * (C_E n K m * δ_c)) *
                  ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m)) := sum_Iic_mul_right α β _ _
          _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) *
                ((C_det_sub n K m * (C_E n K m * δ_c)) *
                  ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m)) := by
              rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
          _ ≤ (2 : ℝ) ^ m * ((C_det_sub n K m * (C_E n K m * δ_c)) *
                ((2 : ℝ) ^ m * B_inv2 n K m * B_M2 n K m)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
          _ = _ := by ring
      have hP2_in : ∀ μ κ : Fin n → ℕ, midxAbs μ + midxAbs κ ≤ m →
          ‖wirt μ κ inner w‖ ≤
            ((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
              (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c := by
        intro μ κ hμκ
        dsimp [inner]
        rw [wirt_add_on μ κ hinnerA_cd hinnerB_cd hU_open (by simp) hw]
        have hmA := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open
          (hdinv'1.sub hdinv1) hg'1 μ κ (by simp) hw
        have hmB := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open
          hdinv1 (hg'1.sub hg1) μ κ (by simp) hw
        have hA_bd : ‖wirt μ κ ((dinv' - dinv) * g') w‖ ≤
            (2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m * δ_c := by
          refine hmA.trans ?_
          calc ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    ‖wirt μ' κ' (dinv' - dinv) w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖
              ≤ ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    ((C_inv_sub n K m * δ_c) * B_M2 n K m) := by
                refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
                have h1 := hdinv_diff_m μ' κ'
                  ((add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ'))
                    (midxAbs_le_of_le (Finset.mem_Iic.mp hκ'))).trans hμκ) w hw
                have h2 : ‖wirt (μ - μ') (κ - κ') g' w‖ ≤ B_M2 n K m := by
                  dsimp [g']; rw [sysRHSBasis_eq_sysEntry]
                  exact hEntry_bd' le_rfl _ _ r.isLt (μ - μ') (κ - κ')
                    ((add_le_add (midxAbs_tsub_le μ μ') (midxAbs_tsub_le κ κ')).trans hμκ) w hw
                have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                calc (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                        ‖wirt μ' κ' (dinv' - dinv) w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖
                    = ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        (‖wirt μ' κ' (dinv' - dinv) w‖ * ‖wirt (μ - μ') (κ - κ') g' w‖) := by ring
                  _ ≤ ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        ((C_inv_sub n K m * δ_c) * B_M2 n K m) :=
                      mul_le_mul_of_nonneg_left h12 (by positivity)
            _ = (∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                    (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                  ((C_inv_sub n K m * δ_c) * B_M2 n K m) := sum_Iic_mul_right μ κ _ _
            _ = (2 : ℝ) ^ (midxAbs μ + midxAbs κ) * ((C_inv_sub n K m * δ_c) * B_M2 n K m) := by
                rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) μ κ]
            _ ≤ (2 : ℝ) ^ m * ((C_inv_sub n K m * δ_c) * B_M2 n K m) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hμκ) (by positivity)
            _ = _ := by ring
        have hB_bd : ‖wirt μ κ (dinv * (g' - g)) w‖ ≤
            (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m * δ_c := by
          refine hmB.trans ?_
          calc ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    ‖wirt μ' κ' dinv w‖ * ‖wirt (μ - μ') (κ - κ') (g' - g) w‖
              ≤ ∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                  (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                    (B_inv1 n K m * (C_E n K m * δ_c)) := by
                refine Finset.sum_le_sum fun μ' hμ' => Finset.sum_le_sum fun κ' hκ' => ?_
                have h1 := hdinv_bd μ' κ'
                  ((add_le_add (midxAbs_le_of_le (Finset.mem_Iic.mp hμ'))
                    (midxAbs_le_of_le (Finset.mem_Iic.mp hκ'))).trans hμκ) w hw
                have h2 : ‖wirt (μ - μ') (κ - κ') (g' - g) w‖ ≤ C_E n K m * δ_c := by
                  dsimp [g', g]; rw [sysRHSBasis_eq_sysEntry, sysRHSBasis_eq_sysEntry]
                  exact hEntry_diff le_rfl _ _ r.isLt (μ - μ') (κ - κ')
                    ((add_le_add (midxAbs_tsub_le μ μ') (midxAbs_tsub_le κ κ')).trans hμκ) w hw
                have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                calc (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ) *
                        ‖wirt μ' κ' dinv w‖ * ‖wirt (μ - μ') (κ - κ') (g' - g) w‖
                    = ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        (‖wirt μ' κ' dinv w‖ * ‖wirt (μ - μ') (κ - κ') (g' - g) w‖) := by ring
                  _ ≤ ((midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                        (B_inv1 n K m * (C_E n K m * δ_c)) := by gcongr
            _ = (∑ μ' ∈ Finset.Iic μ, ∑ κ' ∈ Finset.Iic κ,
                    (midxChoose μ μ' : ℝ) * (midxChoose κ κ' : ℝ)) *
                  (B_inv1 n K m * (C_E n K m * δ_c)) := sum_Iic_mul_right μ κ _ _
            _ = (2 : ℝ) ^ (midxAbs μ + midxAbs κ) * (B_inv1 n K m * (C_E n K m * δ_c)) := by
                rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) μ κ]
            _ ≤ (2 : ℝ) ^ m * (B_inv1 n K m * (C_E n K m * δ_c)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hμκ) (by positivity)
            _ = _ := by ring
        calc ‖wirt μ κ ((dinv' - dinv) * g') w + wirt μ κ (dinv * (g' - g)) w‖
            ≤ ‖wirt μ κ ((dinv' - dinv) * g') w‖ + ‖wirt μ κ (dinv * (g' - g)) w‖ := norm_add_le _ _
          _ ≤ _ := add_le_add hA_bd hB_bd
          _ = _ := by ring
      have hP2 : ‖wirt α β (A * inner) w‖ ≤
          (2 : ℝ) ^ m * B_det n K m *
            ((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
              (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c := by
        have hm := Catlin.Cited.leibnizWirtinger_norm_mul_le_on hU_open hA_cd hinner_cd α β (by simp) hw
        refine hm.trans ?_
        calc ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  ‖wirt μ κ A w‖ * ‖wirt (α - μ) (β - κ) inner w‖
            ≤ ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
                  (B_det n K m * (((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
                    (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c)) := by
              refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun κ hκ => ?_
              have hμ_le := Finset.mem_Iic.mp hμ
              have hκ_le := Finset.mem_Iic.mp hκ
              have h1 : ‖wirt μ κ A w‖ ≤ B_det n K m := by
                dsimp [A]; unfold B_det
                refine adjugate_wirt_bound hvn.le hU_open hM_cd (one_le_B_M hK m)
                  (fun i j a b hab u hu => by
                    rw [sysMatrix_eq_sysEntry]
                    exact (sysEntry_wirt_bound hpv hvn hK hU_open hS0U hSiU hLU hKsU hKbU
                      i.isLt a b hu).trans (monotone_B_M n hK hab))
                  ⟨k.val, hk⟩ r μ κ
                  ((add_le_add (midxAbs_le_of_le hμ_le) (midxAbs_le_of_le hκ_le)).trans hαβ) hw
              have h2 := hP2_in (α - μ) (β - κ)
                ((add_le_add (midxAbs_tsub_le α μ) (midxAbs_tsub_le β κ)).trans hαβ)
              have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
              calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * ‖wirt μ κ A w‖ *
                      ‖wirt (α - μ) (β - κ) inner w‖
                  = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      (‖wirt μ κ A w‖ * ‖wirt (α - μ) (β - κ) inner w‖) := by ring
                _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                      (B_det n K m * (((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
                        (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c)) := by gcongr
          _ = (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
                  (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
                (B_det n K m * (((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
                  (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c)) := sum_Iic_mul_right α β _ _
          _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) *
                (B_det n K m * (((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
                  (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c)) := by
              rw [Catlin.Cited.leibnizWirtinger_choose_sum_cast (R := ℝ) α β]
          _ ≤ (2 : ℝ) ^ m *
                (B_det n K m * (((2 : ℝ) ^ m * C_inv_sub n K m * B_M2 n K m +
                  (2 : ℝ) ^ m * B_inv1 n K m * C_E n K m) * δ_c)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαβ) (by positivity)
          _ = _ := by ring
      calc ‖wirt α β ((A' - A) * (dinv' * g')) w + wirt α β (A * inner) w‖
          ≤ ‖wirt α β ((A' - A) * (dinv' * g')) w‖ + ‖wirt α β (A * inner) w‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hP1 hP2
        _ = C_ab_term n K m * δ_c := by dsimp [C_ab_term]; ring
    rw [wirt_sum_on α β Finset.univ hterm_cd hU_open (by simp) hw]
    calc ‖∑ r : Fin v, wirt α β (term r) w‖
        ≤ ∑ r : Fin v, ‖wirt α β (term r) w‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin v, C_ab_term n K m * δ_c := Finset.sum_le_sum fun r _ => hterm_bd r
      _ = (v : ℝ) * (C_ab_term n K m * δ_c) := by simp
      _ ≤ C_stab n K m * δ_c := by
          have hvle : (v : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : v ≤ n + 1)
          have hr_nn : 0 ≤ C_ab_term n K m * δ_c := mul_nonneg hCab_pos.le hδ_pos.le
          calc (v : ℝ) * (C_ab_term n K m * δ_c)
              ≤ (n + 1 : ℝ) * (C_ab_term n K m * δ_c) := mul_le_mul_of_nonneg_right hvle hr_nn
            _ = C_stab n K m * δ_c := by dsimp [C_stab]; ring
  refine ⟨lThetaOf s' L' v p hvn, fun θ => ?_⟩
  refine ⟨lThetaOf_contDiffOn hvn ha'_cd θ, ?_, ?_, ?_, ?_⟩
  · intro s hs w _; simp [lThetaOf, Nat.not_lt_of_ge hs]
  · intro i hi w hw
    exact (hl_eqs (s' := s') (L' := L') (θ := θ) (hdet'_ne w hw)).1 i hi
  · intro j hj1 hjp w hw
    exact (hl_eqs (s' := s') (L' := L') (θ := θ) (hdet'_ne w hw)).2 j hj1 hjp
  · intro k
    refine fullCTnormScalar_le_of_bound (mul_nonneg hη.le (norm_nonneg θ)) ?_
    intro α β hαβ w hw
    by_cases hk : k.val < v
    · have ha_cd : ∀ k' s : Fin n, k'.val < v → v ≤ s.val →
          ContDiffOn ℝ ∞ (aBasisOf S_sys L_sys v p hvn k' s) (U_theta_set n K) := by
        intro k' s hk' _
        have heq : aBasisOf S_sys L_sys v p hvn k' s =
            fun y => -(((sysMatrix S_sys L_sys v p hvn y)⁻¹.mulVec
              (sysRHSBasis S_sys L_sys v p hvn s y)) ⟨k'.val, hk'⟩) := by
          funext y; simp [aBasisOf, hk']
        rw [heq]
        have hdet_ne : ∀ y ∈ U_theta_set n K, (sysMatrix S_sys L_sys v p hvn y).det ≠ 0 :=
          fun y hy => norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hdet_U y hy))
        exact (Catlin.Cited.cramer_contDiffOn_inv_mulVec hM_cd (hg_cd s) hdet_ne ⟨k'.val, hk'⟩).neg
      have hdiff_eq : (lThetaOf s' L' v p hvn θ).coeff k - (lThetaOf S_sys L_sys v p hvn θ).coeff k =
          fun y => ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            θ s * (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) y := by
        funext y
        rw [Pi.sub_apply, lThetaOf_coeff_eq_sum hvn s' L' θ hk y,
          lThetaOf_coeff_eq_sum hvn S_sys L_sys θ hk y, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Pi.sub_apply]; ring
      rw [hdiff_eq]
      have hwU : w ∈ U_theta_set n K := hrho0_sub hw
      have hterm_cd : ∀ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
          ContDiffOn ℝ ∞ (fun y =>
            θ s * (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) y)
            (U_theta_set n K) := by
        intro s hs
        exact contDiffOn_const.mul ((ha'_cd k s hk (Finset.mem_filter.mp hs).2).sub
          (ha_cd k s hk (Finset.mem_filter.mp hs).2))
      rw [wirt_sum_on α β _ hterm_cd hU_open (by simp) hwU]
      calc ‖∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
              wirt α β (fun y =>
                θ s * (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) y) w‖
          ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
              ‖wirt α β (fun y =>
                θ s * (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s) y) w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
              (C_stab n K m * δ_c) * ‖θ‖ := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hwc := congrFun (wirt_const_mul α β (θ s)
              (aBasisOf s' L' v p hvn k s - aBasisOf S_sys L_sys v p hvn k s)) w
            rw [hwc, norm_mul, mul_comm (C_stab n K m * δ_c) ‖θ‖]
            exact mul_le_mul (Catlin.Cited.cramer_cn_coord_norm_le θ s)
              (ha_diff_bd k s hk (Finset.mem_filter.mp hs).2 α β hαβ w hwU)
              (norm_nonneg _) (norm_nonneg θ)
        _ ≤ (n : ℝ) * ((C_stab n K m * δ_c) * ‖θ‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (((Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val)).card : ℝ) ≤
                (n : ℝ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (n : ℝ) * ((η / (n + 1 : ℝ)) * ‖θ‖) := by
            have hstab_le : C_stab n K m * δ_c ≤ η / (n + 1 : ℝ) := by
              calc C_stab n K m * δ_c ≤ C_stab n K m * (η / ((n + 1 : ℝ) * C_stab n K m)) :=
                    mul_le_mul_of_nonneg_left hδ_η hCstab_pos.le
                _ = η / (n + 1 : ℝ) := by field_simp [hCstab_pos.ne']
            gcongr
        _ ≤ η * ‖θ‖ := by
            have hfrac : (n : ℝ) * (η / (n + 1 : ℝ)) ≤ η := by
              have hn1p : (0 : ℝ) < n + 1 := by positivity
              rw [mul_div_assoc', div_le_iff₀ hn1p]
              nlinarith
            calc (n : ℝ) * ((η / (n + 1 : ℝ)) * ‖θ‖)
                = ((n : ℝ) * (η / (n + 1 : ℝ))) * ‖θ‖ := by ring
              _ ≤ η * ‖θ‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg θ)
    · have hzero : (lThetaOf s' L' v p hvn θ).coeff k - (lThetaOf S_sys L_sys v p hvn θ).coeff k =
          fun _ => (0 : ℂ) := by
        funext y; simp [lThetaOf, hk]
      rw [hzero, wirt_zero_const, norm_zero]
      exact mul_nonneg hη.le (norm_nonneg θ)
/-- [c87:aux:W7b-Ltheta] Existence, uniqueness, `C^m` bounds, origin properties `(b)`–`(c)`, continuous dependence, and limit-system extension `(d)` of the smooth `(1, 0)` field `L_θ` near `P̄_{ρ₀}` for systems in `𝒮(v, p, Λ_{v+1}, K, ε)` (`ε ≤ ε_1`) and limit systems (`ε = 0`). -/
theorem Ltheta (n T : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    ∃ (ε₁ ρ₀ : ℝ) (U_θ : Set (Cn n)) (K'' : ℕ → ℝ),
      ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      IsOpen U_θ ∧
      U_θ ⊆ closedPolydiscR n (1 / 2) ∧
      U_θ ⊆ unitPolydisc n ∧
      closedPolydiscR n ρ₀ ⊆ U_θ ∧
      (∀ m : ℕ, 0 < K'' m) ∧
      IsPackageSeq K'' ∧
      (∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ ε₁ →
        ∃ (a_basis : Fin n → Fin n → Cn n → ℂ) (Lθ_fn : Cn n → VField n),
          (∀ (k s : Fin n), k.val < v → v ≤ s.val →
            ContDiffOn ℝ ∞ (a_basis k s) U_θ ∧
            ∀ (α β : Fin n → ℕ), ∀ w ∈ U_θ,
              ‖wirt α β (a_basis k s) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
          ∀ θ : Cn n,
            ContDiffOn ℝ ∞ (Lθ_fn θ) U_θ ∧
            (∀ k : Fin n, k.val < v → ∀ w ∈ U_θ,
              (Lθ_fn θ).coeff k w =
                ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
                  θ s * a_basis k s w) ∧
            (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (Lθ_fn θ).coeff s w = θ s) ∧
            (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
              ∀ w ∈ U_θ, (Lθ_fn θ).apply (cplx (sys.rSys i)) w = 0) ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
              ∀ w ∈ U_θ,
                CVField.ddbar (cplx sys.s1)
                  (CVField.ofHol (Lθ_fn θ)) (CVField.ofBar (sys.L j)) w = 0) ∧
            (∀ (L' : VField n), ∀ w ∈ U_θ,
              (∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) →
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                L'.apply (cplx (sys.rSys i)) w = 0) →
              (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                CVField.ddbar (cplx sys.s1)
                  (CVField.ofHol L') (CVField.ofBar (sys.L j)) w = 0) →
              L' w = Lθ_fn θ w) ∧
            (∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
              ‖wirt α β ((Lθ_fn θ).coeff k) w‖ ≤
                (n : ℝ) * K'' (midxAbs α + midxAbs β) * ‖θ‖) ∧
            (Lθ_fn θ).coeff ⟨0, sys.n_pos⟩ 0 = 0 ∧
            (3 ≤ sys.lamNext → ∀ k : Fin n, k.val < v →
              ‖(Lθ_fn θ).coeff k 0‖ ≤ K'' 0 * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖)) ∧
      (∀ {v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n) {Λ_ext : _root_.List ℝ}
        (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
        (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
        (hΛ_ge3 : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
          3 ≤ Λ_ext[i]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv))
        {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n},
        ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n)) →
        (∀ j : Fin n, 1 ≤ j.val → j.val < v →
          ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n)) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β)) →
        (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β)) →
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 →
        (∃ R₁ : Cn n → ℝ,
          ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
          R₁ 0 = 0 ∧
          fderiv ℝ R₁ 0 = 0 ∧
          (∀ w ∈ unitPolydisc n,
            S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
              2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
                (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
          (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
            1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
          (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
            midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
            wirt α 0 (dzbar j (cplx R₁)) 0 = 0) ∧
          (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β))) →
        (∃ Rk : Fin n → Cn n → ℝ,
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
            S_sys i w = 2 * (w i).re + Rk i w) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
              (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
              ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β))) →
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
          (K 0)⁻¹ ≤
            (CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol (L_sys k)) (CVField.ofBar (L_sys k)) 0).re) →
        (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖ →
        (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
          ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0) →
        (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
          ∀ w ∈ unitPolydisc n,
            CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0) →
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          (K 0)⁻¹ ≤ ‖(L_sys k).apply (cplx (S_sys k)) 0‖) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i)) →
        (∀ j : Fin n, 1 ≤ j.val → j.val < v →
          L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j)) →
        ∃ (a_lim : Fin n → Fin n → Cn n → ℂ) (L_lim : Cn n → VField n),
          (∀ (k s : Fin n), k.val < v → v ≤ s.val →
            ContDiffOn ℝ ∞ (a_lim k s) U_θ ∧
            ∀ (α β : Fin n → ℕ), ∀ w ∈ U_θ,
              ‖wirt α β (a_lim k s) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
          (∀ θ : Cn n,
            ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
            (∀ k : Fin n, k.val < v → ∀ w ∈ U_θ,
              (L_lim θ).coeff k w =
                ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
                  θ s * a_lim k s w) ∧
            (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
            (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
              ∀ w ∈ U_θ, (L_lim θ).apply (cplx (S_sys i)) w = 0) ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
              ∀ w ∈ U_θ,
                CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                  (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j)) w = 0) ∧
            (∀ (L' : VField n), ∀ w ∈ U_θ,
              (∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) →
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                L'.apply (cplx (S_sys i)) w = 0) →
              (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                  (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0) →
              L' w = L_lim θ w) ∧
            (L_lim θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 ∧
            (3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) →
              ∀ k : Fin n, k.val < v → (L_lim θ).coeff k 0 = 0)) ∧
          (∀ (m : ℕ) {η : ℝ}, 0 < η →
            ∃ δ_c : ℝ, 0 < δ_c ∧
              ∀ {s' : Fin n → Cn n → ℝ} {L' : Fin n → VField n},
                ContDiffOn ℝ ∞ (s' ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
                (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
                  ContDiffOn ℝ ∞ (s' i) (unitPolydisc n)) →
                (∀ j : Fin n, 1 ≤ j.val → j.val < v →
                  ContDiffOn ℝ ∞ (L' j) (unitPolydisc n)) →
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
                    (cplx (s' i - S_sys i)) < δ_c) →
                (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
                  fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
                    ((L' j).coeff k - (L_sys j).coeff k) < δ_c) →
                ∃ L'_fn : Cn n → VField n,
                  ∀ θ : Cn n,
                    ContDiffOn ℝ ∞ (L'_fn θ) U_θ ∧
                    (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L'_fn θ).coeff s w = θ s) ∧
                    (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                      ∀ w ∈ U_θ, (L'_fn θ).apply (cplx (s' i)) w = 0) ∧
                    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                      ∀ w ∈ U_θ,
                        CVField.ddbar (cplx (s' ⟨0, Nat.zero_lt_of_lt hvn⟩))
                          (CVField.ofHol (L'_fn θ)) (CVField.ofBar (L' j)) w = 0) ∧
                    (∀ k : Fin n,
                      fullCTnormScalar m (closedPolydiscR n ρ₀)
                        ((L'_fn θ).coeff k - (L_lim θ).coeff k) ≤ η * ‖θ‖))) := by
  -- Basic properties of `eps1_const`, `rho0_const`, `U_theta_set`, `K_double_prime`
  have hconst_props :
      eps1_const n K ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      rho0_const n K ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      IsOpen (U_theta_set n K) ∧
      U_theta_set n K ⊆ closedPolydiscR n (1 / 2) ∧
      U_theta_set n K ⊆ unitPolydisc n ∧
      closedPolydiscR n (rho0_const n K) ⊆ U_theta_set n K ∧
      (∀ m : ℕ, 0 < K_double_prime n K m) ∧
      IsPackageSeq (K_double_prime n K) := by
    have hK0 : 1 ≤ K 0 := hK.2
    have hK1 : 1 ≤ K 1 := one_le_K_of_isPackageSeq hK 1
    have hK2 : 1 ≤ K 2 := one_le_K_of_isPackageSeq hK 2
    have hCS_pos : 0 < C_S n K := by
      unfold C_S
      positivity
    have heps1_pos : 0 < eps1_const n K := by
      unfold eps1_const
      positivity
    have heps1_le : eps1_const n K ≤ 1 / 2 := min_le_left _ _
    have hBM0 : 1 ≤ B_M n K 0 := one_le_B_M hK 0
    have hBM1 : 1 ≤ B_M n K 1 := one_le_B_M hK 1
    have hCrho_pos : 0 < C_rho n K := by
      unfold C_rho
      have hK0p : 0 < K 0 := by linarith
      have hBM0p : 0 < B_M n K 0 := by linarith
      have hBM1p : 0 < B_M n K 1 := by linarith
      positivity
    have hrhoU_pos : 0 < rhoU_const n K := by
      unfold rhoU_const
      positivity
    have hrhoU_le : rhoU_const n K ≤ 1 / 2 := min_le_left _ _
    have hrho0_pos : 0 < rho0_const n K := half_pos hrhoU_pos
    have hrho0_le : rho0_const n K ≤ 1 / 2 := by
      unfold rho0_const
      linarith
    have hKdp_pos : ∀ m : ℕ, 0 < K_double_prime n K m := fun m => by
      have h1 : 1 ≤ K_double_prime n K m := by
        unfold K_double_prime
        refine le_max_of_le_right ?_
        have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hbd : 1 ≤ B_det n K m := one_le_B_det hK m
        have hbdi : 1 ≤ B_detInv (4 * K 0) (B_det n K) m :=
          one_le_B_detInv (by linarith) m
        have hbm : 1 ≤ B_M n K m := one_le_B_M hK m
        have hp1 : 1 ≤ (n + 1 : ℝ) * (4 : ℝ) ^ m := by nlinarith
        have hp2 : 1 ≤ (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K m := by nlinarith
        have hp3 : 1 ≤ (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K m * B_detInv (4 * K 0) (B_det n K) m := by
          nlinarith
        nlinarith
      linarith
    have hKdp_pkg : IsPackageSeq (K_double_prime n K) := by
      refine ⟨monotone_nat_of_le_succ fun m => ?_, ?_⟩
      · unfold K_double_prime
        refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
        have hn0 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
        have h40 : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
        have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) := by gcongr; norm_num; exact Nat.le_succ m
        have hbd0 : 0 ≤ B_det n K m := by linarith [one_le_B_det (n := n) hK m]
        have hbd1 : 0 ≤ B_det n K (m + 1) := by linarith [one_le_B_det (n := n) hK (m + 1)]
        have hbdle : B_det n K m ≤ B_det n K (m + 1) := monotone_B_det n hK (Nat.le_succ m)
        have hbdi0 : 0 ≤ B_detInv (4 * K 0) (B_det n K) m := by
          linarith [one_le_B_detInv (c_inv := 4 * K 0) (Bd := B_det n K) (by linarith) m]
        have hbdi1 : 0 ≤ B_detInv (4 * K 0) (B_det n K) (m + 1) := by
          linarith [one_le_B_detInv (c_inv := 4 * K 0) (Bd := B_det n K) (by linarith) (m + 1)]
        have hbdile : B_detInv (4 * K 0) (B_det n K) m ≤ B_detInv (4 * K 0) (B_det n K) (m + 1) :=
          monotone_B_detInv _ _ (Nat.le_succ m)
        have hbm0 : 0 ≤ B_M n K m := by linarith [one_le_B_M (n := n) hK m]
        have hbmle : B_M n K m ≤ B_M n K (m + 1) := monotone_B_M n hK (Nat.le_succ m)
        have hm1 : (n + 1 : ℝ) * (4 : ℝ) ^ m ≤ (n + 1 : ℝ) * (4 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h4le hn0
        have hm2 : (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K m ≤
            (n + 1 : ℝ) * (4 : ℝ) ^ (m + 1) * B_det n K (m + 1) :=
          mul_le_mul hm1 hbdle hbd0 (mul_nonneg hn0 (by positivity))
        have hm3 : (n + 1 : ℝ) * (4 : ℝ) ^ m * B_det n K m * B_detInv (4 * K 0) (B_det n K) m ≤
            (n + 1 : ℝ) * (4 : ℝ) ^ (m + 1) * B_det n K (m + 1) * B_detInv (4 * K 0) (B_det n K) (m + 1) :=
          mul_le_mul hm2 hbdile hbdi0 (mul_nonneg (mul_nonneg hn0 (by positivity)) hbd1)
        exact mul_le_mul hm3 hbmle hbm0
          (mul_nonneg (mul_nonneg (mul_nonneg hn0 (by positivity)) hbd1) hbdi1)
      · unfold K_double_prime
        refine le_max_of_le_right ?_
        have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hbd : 1 ≤ B_det n K 0 := one_le_B_det hK 0
        have hbdi : 1 ≤ B_detInv (4 * K 0) (B_det n K) 0 := one_le_B_detInv (by linarith) 0
        have hbm : 1 ≤ B_M n K 0 := one_le_B_M hK 0
        simp only [pow_zero, mul_one]
        have hp1 : 1 ≤ (n + 1 : ℝ) * B_det n K 0 := by nlinarith
        have hp2 : 1 ≤ (n + 1 : ℝ) * B_det n K 0 * B_detInv (4 * K 0) (B_det n K) 0 := by nlinarith
        nlinarith
    refine ⟨⟨heps1_pos, heps1_le⟩, ⟨hrho0_pos, hrho0_le⟩, isOpen_polydiscR _, ?_, ?_, ?_,
      hKdp_pos, hKdp_pkg⟩
    · intro w hw j
      exact (hw j).le.trans hrhoU_le
    · intro w hw j
      exact lt_of_lt_of_le (hw j) (hrhoU_le.trans (by norm_num))
    · exact closedPolydiscR_subset_polydiscR_of_lt (by unfold rho0_const; linarith)
  -- Step 1: Linear-system equivalence `M(w) a(w) = -g_θ(w)`
  have step1_lin :
      ∀ {v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
        (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n)
        (θ : Cn n) (L' : VField n) (w : Cn n),
        ((∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) ∧
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            L'.apply (cplx (S_sys i)) w = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0)) ↔
        ((∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) ∧
          (sysMatrix S_sys L_sys v p hvn w).mulVec
            (fun k : Fin v => L'.coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w) =
            sysRHS S_sys L_sys v p hvn θ w) := by
    intro v p hpv hvn S_sys L_sys θ L' w
    refine and_congr_right fun htail => ?_
    let a : Fin v → ℂ := fun k => L'.coeff ⟨k.val, Nat.lt_trans k.isLt hvn⟩ w
    have hrow0 :
        L'.apply (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w = 0 ↔
          (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨0, Nat.zero_lt_of_lt hpv⟩ =
            sysRHS S_sys L_sys v p hvn θ w ⟨0, Nat.zero_lt_of_lt hpv⟩ := by
      have happ :
          L'.apply (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w =
            (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨0, Nat.zero_lt_of_lt hpv⟩ -
              sysRHS S_sys L_sys v p hvn θ w ⟨0, Nat.zero_lt_of_lt hpv⟩ := by
        rw [VField.apply_def]
        change (∑ k : Fin n, L'.coeff k w * dz k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) w) = _
        rw [sum_fin_split_v hvn]
        simp only [Matrix.mulVec, dotProduct, sysMatrix, Matrix.of_apply, ↓reduceIte,
          sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sysRHSBasis,
          sub_neg_eq_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        · refine Finset.sum_congr rfl fun s hs => ?_
          rw [htail s (Finset.mem_filter.mp hs).2]
      rw [happ, sub_eq_zero]
    have hrow_lev :
        ∀ (j : Fin n) (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p),
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0 ↔
            (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨j.val, by omega⟩ =
              sysRHS S_sys L_sys v p hvn θ w ⟨j.val, by omega⟩ := by
      intro j hj1 hjp
      have hdd :
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol L') (CVField.ofBar (L_sys j)) w =
            (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨j.val, by omega⟩ -
              sysRHS S_sys L_sys v p hvn θ w ⟨j.val, by omega⟩ := by
        rw [ddbar_ofHol_ofBar_sum]
        have hswap :
            (∑ k : Fin n, ∑ m : Fin n,
                dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) w *
                  L'.coeff k w * conj ((L_sys j).coeff m w)) =
              ∑ k : Fin n, L'.coeff k w *
                CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                  (CVField.ofHol (VField.coord k)) (CVField.ofBar (L_sys j)) w := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ddbar_coord_ofBar_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          change _ = L'.coeff k w * _
          ring
        rw [hswap, sum_fin_split_v hvn]
        have hj0 : j.val ≠ 0 := by omega
        simp only [Matrix.mulVec, dotProduct, sysMatrix, Matrix.of_apply, hj0, ↓reduceIte, hjp,
          sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sysRHSBasis,
          sub_neg_eq_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        · refine Finset.sum_congr rfl fun s hs => ?_
          rw [htail s (Finset.mem_filter.mp hs).2]
      rw [hdd, sub_eq_zero]
    have hrow_tail :
        ∀ (i : Fin n) (hi1 : p + 1 ≤ i.val) (hiv : i.val < v),
          L'.apply (cplx (S_sys i)) w = 0 ↔
            (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨i.val, hiv⟩ =
              sysRHS S_sys L_sys v p hvn θ w ⟨i.val, hiv⟩ := by
      intro i hi1 hiv
      have happ :
          L'.apply (cplx (S_sys i)) w =
            (sysMatrix S_sys L_sys v p hvn w).mulVec a ⟨i.val, hiv⟩ -
              sysRHS S_sys L_sys v p hvn θ w ⟨i.val, hiv⟩ := by
        rw [VField.apply_def]
        change (∑ k : Fin n, L'.coeff k w * dz k (cplx (S_sys i)) w) = _
        rw [sum_fin_split_v hvn]
        have hi0 : i.val ≠ 0 := by omega
        have hip : ¬ i.val ≤ p := by omega
        simp only [Matrix.mulVec, dotProduct, sysMatrix, Matrix.of_apply, hi0, ↓reduceIte, hip,
          sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sysRHSBasis,
          sub_neg_eq_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        · refine Finset.sum_congr rfl fun s hs => ?_
          rw [htail s (Finset.mem_filter.mp hs).2]
      rw [happ, sub_eq_zero]
    constructor
    · rintro ⟨hs_eq, hdd⟩
      funext i
      have hi_lt : i.val < v := i.isLt
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hpv⟩ := Fin.ext hi0
        rw [hi_eq]
        exact hrow0.mp (hs_eq ⟨0, Nat.zero_lt_of_lt hvn⟩ (Or.inl rfl))
      · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        by_cases hip : i.val ≤ p
        · exact (hrow_lev ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hi1 hip).mp
            (hdd ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hi1 hip)
        · have hip1 : p + 1 ≤ i.val := by omega
          exact (hrow_tail ⟨i.val, Nat.lt_trans hi_lt hvn⟩ hip1 hi_lt).mp
            (hs_eq ⟨i.val, Nat.lt_trans hi_lt hvn⟩ (Or.inr ⟨hip1, hi_lt⟩))
    · intro hmv
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases hi with hi0 | ⟨hi1, hiv⟩
        · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext hi0
          rw [hi_eq]
          exact hrow0.mpr (congrFun hmv ⟨0, Nat.zero_lt_of_lt hpv⟩)
        · exact (hrow_tail i hi1 hiv).mpr (congrFun hmv ⟨i.val, hiv⟩)
      · intro j hj1 hjp
        exact (hrow_lev j hj1 hjp).mpr (congrFun hmv ⟨j.val, by omega⟩)
  -- Step 2: Origin derivatives from `(S2)`, `(S3)`, `(S5)`, and reality of `R₁`
  have step2_origin :
      ∀ {v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n) {Λ_ext : _root_.List ℝ}
        (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
        {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n} {R₁ : Cn n → ℝ} {Rk : Fin n → Cn n → ℝ},
        ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
        ContDiffOn ℝ ∞ R₁ (unitPolydisc n) →
        fderiv ℝ R₁ 0 = 0 →
        (∀ w ∈ unitPolydisc n,
          S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
            2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
              (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) →
        (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
          midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
          wirt α 0 (dzbar j (cplx R₁)) 0 = 0) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
          S_sys i w = 2 * (w i).re + Rk i w) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
            (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) →
        (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
          ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0) →
        (∀ k : Fin n, dz k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0 =
          if k.val = 0 then 1 else 0) ∧
        (∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → i ≤ k →
          dz k (cplx (S_sys i)) 0 = if k = i then 1 else 0) ∧
        (∀ k m : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ m.val → m.val ≤ p →
          dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 =
            if k = m then 1 else 0) ∧
        (∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
          dz k (dzbar m (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0 ∧
          dz m (dzbar k (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))) 0 = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val < v → (L_sys j).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0) := by
    intro v p hpv hvn Λ_ext hΛ_len hΛ_mem S_sys L_sys R₁ Rk hs1_sm hR1_sm hR1_df hs1_eq
      hR1_vb hR1_vc hRk_sm hSi_eq hRk_via hRk_vib hS5
    have hT2 : 2 ≤ T := by
      have h1lt : 1 < Λ_ext.length := by omega
      have h2 := (hΛ_mem.2.2.2.1 1 h1lt le_rfl).2
      exact_mod_cast (hΛ_mem.2.2.2.1 1 h1lt le_rfl).1.trans h2
    let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
    have hR1_diff : DifferentiableAt ℝ (cplx R₁) 0 :=
      (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hR1_df_cplx : fderiv ℝ (cplx R₁) 0 = 0 := by
      have hd : DifferentiableAt ℝ R₁ 0 :=
        (hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
          (by simp)
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
      change fderiv ℝ (cplx R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ R₁ 0) at hc
      rw [hc, hR1_df]
      ext w; simp
    have hdz_R1 : ∀ k : Fin n, dz k (cplx R₁) 0 = 0 := fun k => by
      simp [dz, dzDir, hR1_df_cplx]
    have hs1_ev : cplx (S_sys i0) =ᶠ[nhds 0]
        cplx (fun w : Cn n => 2 * (w i0).re) +
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
          cplx R₁ := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      rw [cplx_apply, hs1_eq w hw]
      simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    have hre_cd : ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w i0).re)) := by
      rw [cplx_two_re_eq]
      have h1 : ContDiff ℝ ∞ (fun w : Cn n => w i0) :=
        ((EuclideanSpace.proj i0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
      have h2 : ContDiff ℝ ∞ (fun w : Cn n => conj (w i0)) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1
      exact h1.add h2
    have hnorm_cd : ∀ r : Fin n, ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w r‖ ^ 2)) := fun r => by
      rw [cplx_normSq_eq]
      have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
        ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
      have h2 : ContDiff ℝ ∞ (fun w : Cn n => conj (w r)) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1
      exact h1.mul h2
    have hquad_cd : ContDiff ℝ ∞
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) := by
      have hfn :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n,
              (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
        funext w; simp
      rw [hfn]
      exact ContDiff.sum fun r _ => by
        by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
        · simp only [hr, and_self, ↓reduceIte]; exact hnorm_cd r
        · simp only [hr, ↓reduceIte]; exact contDiff_const
    have hdz_s1 : ∀ k : Fin n, dz k (cplx (S_sys i0)) 0 = if k.val = 0 then 1 else 0 := by
      intro k
      rw [dz_congr_of_eventuallyEq hs1_ev k]
      rw [dz_add k ((hre_cd.contDiffAt.differentiableAt (by simp)).add
          (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_diff,
        dz_add k (hre_cd.contDiffAt.differentiableAt (by simp))
          (hquad_cd.contDiffAt.differentiableAt (by simp)),
        hdz_R1 k, add_zero, dz_two_re k i0 0]
      have hquad0 :
          dz k (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
        have hsum_eq :
            (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
              fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) w := by
          funext w; simp
        rw [hsum_eq, ← wirt_unitMidx_left k,
          wirt_sum_on (unitMidx k) 0 Finset.univ (fun r _ => by
            split_ifs
            · exact (hnorm_cd r).contDiffOn
            · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [wirt_unitMidx_left k]
        split_ifs
        · exact dz_norm_sq_zero k r
        · exact dz_const k 0 0
      rw [hquad0, add_zero]
      by_cases hk : k.val = 0
      · have hkeq : i0 = k := Fin.ext hk.symm
        simp [hk, hkeq]
      · have hkne : i0 ≠ k := fun h => hk (congrArg Fin.val h.symm)
        simp [hk, hkne]
    have hR1_conj : ∀ a b : Fin n, conj (dz a (dzbar b (cplx R₁)) 0) = dz b (dzbar a (cplx R₁)) 0 := by
      intro a b
      have h1 : dz a (dzbar b (cplx R₁)) 0 = wirt (unitMidx a) (unitMidx b) (cplx R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : dz b (dzbar a (cplx R₁)) 0 = wirt (unitMidx b) (unitMidx a) (cplx R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hR1_sm
        (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
    have hdzbar_s1 : ∀ k m : Fin n, 1 ≤ m.val → m.val ≤ p →
        dz k (dzbar m (cplx (S_sys i0))) 0 =
          (if k = m then 1 else 0) + dz k (dzbar m (cplx R₁)) 0 := by
      intro k m hm1 hmp
      have hdzbar_ev : dzbar m (cplx (S_sys i0)) =ᶠ[nhds 0]
          dzbar m (cplx (fun w : Cn n => 2 * (w i0).re)) +
            dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
            dzbar m (cplx R₁) := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
        have hR1_w : DifferentiableAt ℝ (cplx R₁) w :=
          (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds hw)).differentiableAt (by simp)
        have hev_w : cplx (S_sys i0) =ᶠ[nhds w]
            cplx (fun w : Cn n => 2 * (w i0).re) +
              (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
              cplx R₁ := by
          filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with y hy
          rw [cplx_apply, hs1_eq y hy]
          simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
          congr 2
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
        rw [dzbar_congr_of_eventuallyEq hev_w m]
        simp only [Pi.add_apply]
        rw [dzbar_add m ((hre_cd.contDiffAt.differentiableAt (by simp)).add
            (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_w,
          dzbar_add m (hre_cd.contDiffAt.differentiableAt (by simp))
            (hquad_cd.contDiffAt.differentiableAt (by simp))]
      rw [dz_congr_of_eventuallyEq hdzbar_ev k]
      have h1 : DifferentiableAt ℝ (dzbar m (cplx (fun w : Cn n => 2 * (w i0).re))) 0 :=
        ((hre_cd.contDiffOn.dzbar isOpen_univ m).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ 0))).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0)) 0 :=
        ((hquad_cd.contDiffOn.dzbar isOpen_univ m).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ 0))).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ (dzbar m (cplx R₁)) 0 :=
        ((hR1_sm.cplx.dzbar isOpen_unitPolydisc m).contDiffAt
          (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
      rw [dz_add k (h1.add h2) h3, dz_add k h1 h2]
      have hre0 : dz k (dzbar m (cplx (fun w : Cn n => 2 * (w i0).re))) 0 = 0 := by
        have hconst : dzbar m (cplx (fun w : Cn n => 2 * (w i0).re)) =
            fun _ => if i0 = m then (1 : ℂ) else 0 := by
          funext w; exact dzbar_two_re m i0 w
        rw [hconst, dz_const]
      have hquad1 : dz k (dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0)) 0 = if k = m then 1 else 0 := by
        have hsum_eq : dzbar m (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
              dzbar m (cplx (fun w : Cn n => ‖w r‖ ^ 2)) else 0) w := by
          funext w
          have hfn' :
              (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
                fun y => ∑ r : Fin n,
                  (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun z : Cn n => ‖z r‖ ^ 2) else 0) y := by
            funext y; simp
          rw [hfn', ← wirt_unitMidx_right m,
            wirt_sum_on 0 (unitMidx m) Finset.univ (fun r _ => by
              split_ifs
              · exact (hnorm_cd r).contDiffOn
              · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ w)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [wirt_unitMidx_right m]
          split_ifs
          · rfl
          · exact dzbar_const m 0 w
        rw [hsum_eq, ← wirt_unitMidx_left k,
          wirt_sum_on (unitMidx k) 0 Finset.univ (fun r _ => by
            split_ifs
            · exact (hnorm_cd r).contDiffOn.dzbar isOpen_univ m
            · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        have hsingle : ∀ r : Fin n,
            wirt (unitMidx k) 0 (if 1 ≤ r.val ∧ r.val ≤ p then
              dzbar m (cplx (fun w : Cn n => ‖w r‖ ^ 2)) else 0) 0 =
              if r = m ∧ k = m then (1 : ℂ) else 0 := by
          intro r
          rw [wirt_unitMidx_left k]
          by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
          · simp only [hr, and_self, ↓reduceIte, dz_dzbar_norm_sq]
            by_cases hrm : r = m <;> by_cases hkm : k = m
            · subst hrm; subst hkm; simp
            · subst hrm; simp [hkm, Ne.symm hkm]
            · subst hkm; simp [hrm]
            · simp [hrm, hkm]
          · simp only [hr, ↓reduceIte]
            by_cases hrm : r = m
            · subst hrm; exact absurd ⟨hm1, hmp⟩ hr
            · simp only [hrm, false_and, ↓reduceIte]
              exact dz_const k (0 : ℂ) 0
        simp_rw [hsingle]
        rw [Finset.sum_eq_single m]
        · by_cases hkm : k = m <;> simp [hkm]
        · intro r _ hrm
          simp [hrm]
        · intro hm_mem
          exact False.elim (hm_mem (Finset.mem_univ m))
      rw [hre0, zero_add, hquad1]
    have hR1_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → m < k →
        dz k (dzbar m (cplx R₁)) 0 = 0 := by
      intro m k hm1 hmp hmk
      have hzero : ∀ i : Fin n, i ≤ m → unitMidx k i = 0 := fun i him =>
        unitMidx_ne (ne_of_lt (lt_of_le_of_lt him hmk))
      have habs : midxAbs (unitMidx k) ≤ T - 1 := by
        rw [midxAbs_unitMidx]; omega
      have hvc := hR1_vc m (unitMidx k) hm1 hmp habs hzero
      rwa [wirt_unitMidx_left] at hvc
    refine ⟨hdz_s1, ?_, ?_, ?_, ?_⟩
    · intro i k hi1 hiv hik
      have hRki_sm := hRk_sm i hi1 hiv
      have hre_i_cd : ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w i).re)) := by
        rw [cplx_two_re_eq]
        have h1 : ContDiff ℝ ∞ (fun w : Cn n => w i) :=
          ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
        exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
      have hsi_ev : cplx (S_sys i) =ᶠ[nhds 0]
          cplx (fun w : Cn n => 2 * (w i).re) + cplx (Rk i) := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
        simp only [Pi.add_apply, cplx_apply, hSi_eq i hi1 hiv w hw]
        push_cast; rfl
      rw [dz_congr_of_eventuallyEq hsi_ev k,
        dz_add k (hre_i_cd.contDiffAt.differentiableAt (by simp))
          ((hRki_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)),
        dz_two_re k i 0]
      rcases eq_or_lt_of_le hik with rfl | hlt
      · rw [hRk_vib i hi1 hiv]; simp
      · have hzero : ∀ m : Fin n, m ≤ i → unitMidx k m = 0 := fun m hmi =>
          unitMidx_ne (ne_of_lt (lt_of_le_of_lt hmi hlt))
        have hvia := hRk_via i hi1 hiv (unitMidx k) (by rw [midxAbs_unitMidx])
          (by rw [midxAbs_unitMidx]; omega) hzero
        rw [wirt_unitMidx_left] at hvia
        rw [hvia]
        simp [hlt.ne', hlt.ne]
    · intro k m hk1 hkp hm1 hmp
      rw [hdzbar_s1 k m hm1 hmp]
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hmk0 := hR1_off k m hk1 hkp hkm
        have hkm0 : dz k (dzbar m (cplx R₁)) 0 = 0 := by
          rw [← Complex.conj_conj (dz k (dzbar m (cplx R₁)) 0), hR1_conj k m, hmk0, map_zero]
        simp [ne_of_lt hkm, hkm0]
      · simp [hR1_vb k hk1 hkp]
      · simp [ne_of_gt hmk, hR1_off m k hm1 hmp hmk]
    · intro m k hm1 hmp hpk
      have hmk : m < k := Nat.lt_of_le_of_lt hmp hpk
      have hmk0 := hR1_off m k hm1 hmp hmk
      have hne_km : k ≠ m := ne_of_gt hmk
      have h1 : dz k (dzbar m (cplx (S_sys i0))) 0 = 0 := by
        rw [hdzbar_s1 k m hm1 hmp, hmk0]
        simp [hne_km]
      have h2 : dz m (dzbar k (cplx (S_sys i0))) 0 = 0 := by
        have hc1 := Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hs1_sm
          (unitMidx k) (unitMidx m) (by simp) zero_mem_unitPolydisc
        rw [wirt_single_bar_eq, wirt_unitMidx_left, wirt_single_bar_eq, wirt_unitMidx_left] at hc1
        rw [← hc1, h1, map_zero]
      exact ⟨h1, h2⟩
    · intro j hj1 hjv
      have hjpos : i0 < j := hj1
      have htang := hS5 j i0 hj1 hjv (Or.inl rfl) hjpos 0 zero_mem_unitPolydisc
      rw [VField.apply_def] at htang
      simp_rw [hdz_s1] at htang
      rw [Finset.sum_eq_single i0] at htang
      · simpa [i0] using htang
      · intro k _ hki0
        have hk0 : k.val ≠ 0 := fun h => hki0 (Fin.ext h)
        simp [hk0]
      · intro hi0_mem
        exact False.elim (hi0_mem (Finset.mem_univ i0))
  -- Step 3-5, 6-9, 3-10 remaining
  have step3_to_5_rescaled :
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ eps1_const n K →
        (2 * K 0)⁻¹ ≤ ‖(sysMatrix sys.rSys sys.L v p sys.hvn 0).det‖ := by
    intro v p Λ_ext ε sys hε
    have hpv := sys.hpv
    have hvn := sys.hvn
    have hr0 : sys.rSys ⟨0, sys.n_pos⟩ = sys.s1 := rfl
    rcases step2_origin sys.hpv sys.hvn sys.hΛ_len sys.hΛ_mem sys.smooth_s1 sys.s2_smooth
        sys.s2_R1_dzero sys.s2_eq sys.s2_vb sys.s2_vc sys.s3_smooth sys.s3_eq sys.s3_via
        sys.s3_vib sys.s5_tang with
      ⟨hdz_s1, hdz_si, hdzbar_diag, hdzbar_off, hb_zero⟩
    have hdzbar_off_s1 : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → p < k.val →
        dz k (dzbar m (cplx sys.s1)) 0 = 0 ∧ dz m (dzbar k (cplx sys.s1)) 0 = 0 := hdzbar_off
    have hS1_s_tail : ∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → 1 ≤ k.val → k.val < v →
        ‖dz k (cplx (sys.rSys i)) 0‖ ≤ K 1 := by
      intro i k hi1 hiv hk1 hkv
      have hsub := sys.s1_bound_s i (Or.inr ⟨hi1, hiv⟩) (unitMidx k) 0 0 zero_mem_unitPolydisc
      have hw : wirt (unitMidx k) 0 (cplx (sys.rSys i)) 0 = dz k (cplx (sys.rSys i)) 0 := by
        rw [wirt_unitMidx_left]
      rw [midxAbs_unitMidx, midxAbs_zero, add_zero] at hsub
      simpa [hw] using hsub
    have hS1_b_lev : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        ‖(sys.L j).coeff k 0‖ ≤ K 0 := by
      intro j k hj1 hjp hk1 hkp
      have hjv : j.val < v := by omega
      have hsub := sys.s1_bound_b j k hj1 hjv 0 0 0 zero_mem_unitPolydisc
      simpa [wirt_zero] using hsub
    have hK0p : 0 ≤ K 0 := by linarith [hK.2]
    have hK2p : 0 ≤ K 2 := by linarith [one_le_K_of_isPackageSeq hK 2]
    let S_bd : ℝ := (n : ℝ) * K 0 * K 2 * Real.rpow ε ((1 : ℝ) / 3)
    have hS_bd_nn : 0 ≤ S_bd := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK0p) hK2p)
        (Real.rpow_nonneg sys.ε_pos.le _)
    have hS_bd : ∀ (j : Fin p) (k : Fin (v - 1 - p)),
        ‖sysMatrix sys.rSys sys.L v p sys.hvn 0 ⟨j.val + 1, by omega⟩
          ⟨k.val + p + 1, by omega⟩‖ ≤ S_bd := by
      intro j k
      have hj_lt : j.val < p := j.isLt
      have hk_lt : k.val < v - 1 - p := k.isLt
      let j' : Fin n := ⟨j.val + 1, by omega⟩
      let k' : Fin n := ⟨k.val + p + 1, by omega⟩
      have hjp : j.val + 1 ≤ p := by omega
      have heq : sysMatrix sys.rSys sys.L v p sys.hvn 0 ⟨j.val + 1, by omega⟩
            ⟨k.val + p + 1, by omega⟩ =
          CVField.ddbar (cplx sys.s1) (CVField.ofHol (VField.coord k'))
            (CVField.ofBar (sys.L j')) 0 := by
        simp [sysMatrix, Matrix.of_apply, hjp, hr0, j', k']
      rw [heq]
      have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
      have hj'p : j'.val ≤ p := by dsimp [j']; omega
      have hk'1 : p + 1 ≤ k'.val := by dsimp [k']; omega
      have hk'v : k'.val < v := by dsimp [k']; omega
      exact lev_entry_bound_rescaled sys hdzbar_off_s1 hb_zero hj'1 hj'p hk'1 (Or.inl hk'v)
    have hS_small : (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) *
        S_bd ≤ 1 / 2 := by
      have hCS_pos : 0 < C_S n K := by
        have hK0 : 1 ≤ K 0 := hK.2
        have hK1 : 1 ≤ K 1 := one_le_K_of_isPackageSeq hK 1
        have hK2 : 1 ≤ K 2 := one_le_K_of_isPackageSeq hK 2
        unfold C_S
        positivity
      have hε_ub : ε ≤ ((2 * C_S n K)⁻¹) ^ 3 := hε.trans (min_le_right _ _)
      have hrpow_ub : Real.rpow ε ((1 : ℝ) / 3) ≤ (2 * C_S n K)⁻¹ := by
        have hx : 0 < (2 * C_S n K)⁻¹ := inv_pos.mpr (by linarith)
        have h1 := Real.rpow_le_rpow sys.ε_pos.le hε_ub (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h2 : Real.rpow (((2 * C_S n K)⁻¹) ^ (3 : ℕ)) ((1 : ℝ) / 3) = (2 * C_S n K)⁻¹ := by
          change (((2 * C_S n K)⁻¹ ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = (2 * C_S n K)⁻¹
          rw [← Real.rpow_natCast ((2 * C_S n K)⁻¹) 3, ← Real.rpow_mul hx.le]
          norm_num
        exact h1.trans_eq h2
      have hK1 : 1 ≤ K 1 := one_le_K_of_isPackageSeq hK 1
      calc (n + 1 : ℝ) ^ 3 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ n * (K 1 + 1) ^ (n + 2) * S_bd
          = ((n + 1 : ℝ) ^ 3 * (n : ℝ) * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (n + 1) *
              (K 1 + 1) ^ (n + 2) * K 2) * Real.rpow ε ((1 : ℝ) / 3) := by
              dsimp [S_bd]; ring
        _ ≤ C_S n K * (2 * C_S n K)⁻¹ := by
              have hfac1 : ((n + 1 : ℝ) ^ 3 * (n : ℝ) * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (n + 1) *
                  (K 1 + 1) ^ (n + 2) * K 2) ≤ C_S n K := by
                unfold C_S
                have hpow4 : (n + 1 : ℝ) ^ 3 * (n : ℝ) ≤ (n + 1 : ℝ) ^ 4 := by
                  have hn_le : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
                  calc (n + 1 : ℝ) ^ 3 * (n : ℝ) ≤ (n + 1 : ℝ) ^ 3 * (n + 1 : ℝ) := by gcongr
                    _ = (n + 1 : ℝ) ^ 4 := by ring
                gcongr
              exact mul_le_mul hfac1 hrpow_ub (Real.rpow_nonneg sys.ε_pos.le _) hCS_pos.le
        _ = 1 / 2 := by
              field_simp [hCS_pos.ne']
    exact det_sysMatrix_zero_ge hK sys.hpv sys.hvn hdz_s1 hdz_si hdzbar_diag hdzbar_off hb_zero
      hS1_s_tail hS1_b_lev sys.s4_det hS_bd_nn hS_bd hS_small
  have step6_to_9_rescaled :
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ eps1_const n K →
        (∀ w ∈ U_theta_set n K, (4 * K 0)⁻¹ ≤ ‖(sysMatrix sys.rSys sys.L v p sys.hvn w).det‖) ∧
        (∀ (k s : Fin n), k.val < v → v ≤ s.val →
          ContDiffOn ℝ ∞ (aBasisOf sys.rSys sys.L v p sys.hvn k s) (U_theta_set n K) ∧
          ∀ (α β : Fin n → ℕ), ∀ w ∈ U_theta_set n K,
            ‖wirt α β (aBasisOf sys.rSys sys.L v p sys.hvn k s) w‖ ≤
              K_double_prime n K (midxAbs α + midxAbs β)) ∧
        (∀ θ : Cn n,
          (lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff ⟨0, sys.n_pos⟩ 0 = 0 ∧
          (3 ≤ sys.lamNext → ∀ k : Fin n, k.val < v →
            ‖(lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff k 0‖ ≤
              K_double_prime n K 0 * Real.rpow ε ((1 : ℝ) / 3) * ‖θ‖)) := by
    intro v p Λ_ext ε sys hε
    rcases step2_origin sys.hpv sys.hvn sys.hΛ_len sys.hΛ_mem sys.smooth_s1 sys.s2_smooth
        sys.s2_R1_dzero sys.s2_eq sys.s2_vb sys.s2_vc sys.s3_smooth sys.s3_eq sys.s3_via
        sys.s3_vib sys.s5_tang with
      ⟨hdz_s1, hdz_si, _, hdzbar_off, hb_zero⟩
    have hdet0 := step3_to_5_rescaled sys hε
    rcases step6_to_9_shared sys.hpv sys.hvn hK sys.smooth_s1 sys.smooth_si sys.smooth_L
        sys.s1_bound_s sys.s1_bound_b hdet0 hdz_s1 with
      ⟨hdet_U, ha_props, h0_eq⟩
    refine ⟨hdet_U, ha_props, fun θ => ⟨h0_eq θ, fun h3v k hk => ?_⟩⟩
    exact step9c_rescaled sys hdet0 hdz_s1 hdz_si hdzbar_off hb_zero h3v θ hk
  have step3_to_10_limit :
      ∀ {v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n) {Λ_ext : _root_.List ℝ}
        (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
        (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
        (hΛ_ge3 : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
          3 ≤ Λ_ext[i]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv))
        {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n},
        ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n)) →
        (∀ j : Fin n, 1 ≤ j.val → j.val < v →
          ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n)) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β)) →
        (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
          ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β ((L_sys j).coeff k) w‖ ≤ K (midxAbs α + midxAbs β)) →
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 →
        (∃ R₁ : Cn n → ℝ,
          ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧ R₁ 0 = 0 ∧ fderiv ℝ R₁ 0 = 0 ∧
          (∀ w ∈ unitPolydisc n,
            S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
              2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
                (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
          (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
            1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
          (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
            midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
            wirt α 0 (dzbar j (cplx R₁)) 0 = 0) ∧
          (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
            ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β))) →
        (∃ Rk : Fin n → Cn n → ℝ,
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
            S_sys i w = 2 * (w i).re + Rk i w) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
              (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
              ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β))) →
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
          (K 0)⁻¹ ≤
            (CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol (L_sys k)) (CVField.ofBar (L_sys k)) 0).re) →
        (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖ →
        (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
          ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0) →
        (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
          ∀ w ∈ unitPolydisc n,
            CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0) →
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          (K 0)⁻¹ ≤ ‖(L_sys k).apply (cplx (S_sys k)) 0‖) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i)) →
        (∀ j : Fin n, 1 ≤ j.val → j.val < v →
          L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j)) →
        (∀ w ∈ U_theta_set n K, (4 * K 0)⁻¹ ≤ ‖(sysMatrix S_sys L_sys v p hvn w).det‖) ∧
        (∀ (k s : Fin n), k.val < v → v ≤ s.val →
          ContDiffOn ℝ ∞ (aBasisOf S_sys L_sys v p hvn k s) (U_theta_set n K) ∧
          ∀ (α β : Fin n → ℕ), ∀ w ∈ U_theta_set n K,
            ‖wirt α β (aBasisOf S_sys L_sys v p hvn k s) w‖ ≤
              K_double_prime n K (midxAbs α + midxAbs β)) ∧
        (∀ θ : Cn n,
          (lThetaOf S_sys L_sys v p hvn θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 ∧
          (3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) →
            ∀ k : Fin n, k.val < v → (lThetaOf S_sys L_sys v p hvn θ).coeff k 0 = 0)) ∧
        (∀ (m : ℕ) {η : ℝ}, 0 < η →
          ∃ δ_c : ℝ, 0 < δ_c ∧
            ∀ {s' : Fin n → Cn n → ℝ} {L' : Fin n → VField n},
              ContDiffOn ℝ ∞ (s' ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) →
              (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
                ContDiffOn ℝ ∞ (s' i) (unitPolydisc n)) →
              (∀ j : Fin n, 1 ≤ j.val → j.val < v →
                ContDiffOn ℝ ∞ (L' j) (unitPolydisc n)) →
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
                  (cplx (s' i - S_sys i)) < δ_c) →
              (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
                fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
                  ((L' j).coeff k - (L_sys j).coeff k) < δ_c) →
              ∃ L'_fn : Cn n → VField n,
                ∀ θ : Cn n,
                  ContDiffOn ℝ ∞ (L'_fn θ) (U_theta_set n K) ∧
                  (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_theta_set n K, (L'_fn θ).coeff s w = θ s) ∧
                  (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                    ∀ w ∈ U_theta_set n K, (L'_fn θ).apply (cplx (s' i)) w = 0) ∧
                  (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                    ∀ w ∈ U_theta_set n K,
                      CVField.ddbar (cplx (s' ⟨0, Nat.zero_lt_of_lt hvn⟩))
                        (CVField.ofHol (L'_fn θ)) (CVField.ofBar (L' j)) w = 0) ∧
                  (∀ k : Fin n,
                    fullCTnormScalar m (closedPolydiscR n (rho0_const n K))
                      ((L'_fn θ).coeff k - (lThetaOf S_sys L_sys v p hvn θ).coeff k) ≤
                        η * ‖θ‖)) := by
    intro v p hpv hvn Λ_ext hΛ_len hΛ_mem _hΛ_two hΛ_ge3 S_sys L_sys
      hS1_smooth hSi_smooth hL_smooth hS1_s hS1_b _hS2_zero hS2_R1 hS3_Rk
      _hS4_levi hS4_det hS5_tang _hS5_orth _hS7_piv hS8_s _hS8_b
    rcases hS2_R1 with ⟨R₁, hR1_sm, _, hR1_df, hs1_eq, _, hR1_vb, hR1_vc, _⟩
    rcases hS3_Rk with ⟨Rk, hRk_sm, hSi_eq, hRk_via, hRk_vib, _⟩
    rcases step2_origin hpv hvn hΛ_len hΛ_mem hS1_smooth hR1_sm hR1_df hs1_eq hR1_vb hR1_vc
        hRk_sm hSi_eq hRk_via hRk_vib hS5_tang with
      ⟨hdz_s1, hdz_si, hdzbar_diag, hdzbar_off, hb_zero⟩
    have hS1_s_tail : ∀ i k : Fin n, p + 1 ≤ i.val → i.val < v → 1 ≤ k.val → k.val < v →
        ‖dz k (cplx (S_sys i)) 0‖ ≤ K 1 := by
      intro i k hi1 hiv hk1 hkv
      have hsub := hS1_s i (Or.inr ⟨hi1, hiv⟩) (unitMidx k) 0 0 zero_mem_unitPolydisc
      rw [wirt_unitMidx_left, midxAbs_unitMidx, midxAbs_zero, add_zero] at hsub
      exact hsub
    have hS1_b_lev : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        ‖(L_sys j).coeff k 0‖ ≤ K 0 := by
      intro j k hj1 hjp hk1 hkp
      have hjv : j.val < v := by omega
      have hsub := hS1_b j k hj1 hjv 0 0 0 zero_mem_unitPolydisc
      simpa [wirt_zero] using hsub
    have hS_bd_zero : ∀ (j : Fin p) (k : Fin (v - 1 - p)),
        ‖sysMatrix S_sys L_sys v p hvn 0 ⟨j.val + 1, by omega⟩
          ⟨k.val + p + 1, by omega⟩‖ ≤ 0 := by
      intro j k
      have hj_lt := j.isLt
      have hk_lt := k.isLt
      let j' : Fin n := ⟨j.val + 1, by omega⟩
      let k' : Fin n := ⟨k.val + p + 1, by omega⟩
      have hjp : j.val + 1 ≤ p := by omega
      have heq : sysMatrix S_sys L_sys v p hvn 0 ⟨j.val + 1, by omega⟩
            ⟨k.val + p + 1, by omega⟩ =
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (VField.coord k')) (CVField.ofBar (L_sys j')) 0 := by
        simp [sysMatrix, Matrix.of_apply, hjp, j', k']
      rw [heq]
      have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
      have hj'p : j'.val ≤ p := by dsimp [j']; omega
      have hk'1 : p + 1 ≤ k'.val := by dsimp [k']; omega
      have hk'v : k'.val < v := by dsimp [k']; omega
      rw [lev_entry_zero_limit hpv hvn hΛ_len hΛ_mem hΛ_ge3
        (hS8_s ⟨0, Nat.zero_lt_of_lt hvn⟩ (Or.inl rfl)) hdzbar_off hb_zero
        hj'1 hj'p hk'1 (Or.inl hk'v), norm_zero]
    have hdet0 := det_sysMatrix_zero_ge hK hpv hvn hdz_s1 hdz_si hdzbar_diag hdzbar_off hb_zero
      hS1_s_tail hS1_b_lev hS4_det le_rfl hS_bd_zero (by norm_num)
    rcases step6_to_9_shared hpv hvn hK hS1_smooth hSi_smooth hL_smooth hS1_s hS1_b
        hdet0 hdz_s1 with
      ⟨hdet_U, ha_props, h0_eq⟩
    refine ⟨hdet_U, ha_props, fun θ => ⟨h0_eq θ, fun h3v k hk => ?_⟩, fun m {η} hη => ?_⟩
    · have hrhs0 : sysRHS S_sys L_sys v p hvn θ 0 = 0 := by
        funext j
        have hj_lt := j.isLt
        simp only [sysRHS, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, neg_eq_zero]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hsv : v ≤ s.val := (Finset.mem_filter.mp hs).2
        have hg0 : sysRHSBasis S_sys L_sys v p hvn s 0 j = 0 := by
          by_cases hj0 : j.val = 0
          · have hs0 : s.val ≠ 0 := by omega
            simp [sysRHSBasis, hj0, hdz_s1 s, hs0]
          · by_cases hjp : j.val ≤ p
            · let j' : Fin n := ⟨j.val, by omega⟩
              have heq : sysRHSBasis S_sys L_sys v p hvn s 0 j =
                  CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                    (CVField.ofHol (VField.coord s)) (CVField.ofBar (L_sys j')) 0 := by
                simp [sysRHSBasis, hj0, hjp, j']
              rw [heq]
              have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
              have hj'p : j'.val ≤ p := by dsimp [j']; omega
              have hs1 : p + 1 ≤ s.val := by omega
              exact lev_entry_zero_limit hpv hvn hΛ_len hΛ_mem hΛ_ge3
                (hS8_s ⟨0, Nat.zero_lt_of_lt hvn⟩ (Or.inl rfl)) hdzbar_off hb_zero
                hj'1 hj'p hs1 (Or.inr h3v)
            · let j' : Fin n := ⟨j.val, by omega⟩
              have hj'1 : p + 1 ≤ j'.val := by dsimp [j']; omega
              have hj'v : j'.val < v := by dsimp [j']; omega
              have hjs : j' ≤ s := by change j.val ≤ s.val; omega
              have hjne : s ≠ j' := by intro h; have := Fin.mk.inj h; omega
              have heq : sysRHSBasis S_sys L_sys v p hvn s 0 j = dz s (cplx (S_sys j')) 0 := by
                simp [sysRHSBasis, hj0, hjp, j']
              rw [heq, hdz_si j' s hj'1 hj'v hjs]
              simp [hjne]
        rw [hg0, mul_zero]
      simp [lThetaOf, hk, hrhs0]
    · refine step10_shared hpv hvn hK hS1_smooth hSi_smooth hL_smooth hS1_s hS1_b hdet_U ?_ hη
      intro s' L' θ w hdet'
      have hlin := (step1_lin hpv hvn s' L' θ (lThetaOf s' L' v p hvn θ) w).mpr
        ⟨fun s hs => by simp [lThetaOf, Nat.not_lt_of_ge hs],
          lThetaOf_mulVec hvn s' L' θ hdet'⟩
      exact hlin.2
  refine ⟨eps1_const n K, rho0_const n K, U_theta_set n K, K_double_prime n K,
    hconst_props.1, hconst_props.2.1, hconst_props.2.2.1, hconst_props.2.2.2.1,
    hconst_props.2.2.2.2.1, hconst_props.2.2.2.2.2.1, hconst_props.2.2.2.2.2.2.1,
    hconst_props.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro v p Λ_ext ε sys hε
    rcases step6_to_9_rescaled sys hε with ⟨hdet_U, ha_props, h0_9c⟩
    refine ⟨aBasisOf sys.rSys sys.L v p sys.hvn, lThetaOf sys.rSys sys.L v p sys.hvn, ha_props, ?_⟩
    intro θ
    have hLθ_cd : ContDiffOn ℝ ∞ (lThetaOf sys.rSys sys.L v p sys.hvn θ) (U_theta_set n K) :=
      lThetaOf_contDiffOn sys.hvn (fun k s hk hs => (ha_props k s hk hs).1) θ
    have hcoeff_sum : ∀ k : Fin n, k.val < v → ∀ w ∈ U_theta_set n K,
        (lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff k w =
          ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            θ s * aBasisOf sys.rSys sys.L v p sys.hvn k s w :=
      fun k hk w _ => lThetaOf_coeff_eq_sum sys.hvn sys.rSys sys.L θ hk w
    have htail : ∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_theta_set n K,
        (lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff s w = θ s := by
      intro s hs w _; simp [lThetaOf, Nat.not_lt_of_ge hs]
    have hdet_ne : ∀ w ∈ U_theta_set n K,
        (sysMatrix sys.rSys sys.L v p sys.hvn w).det ≠ 0 := fun w hw =>
      norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith [hK.2] : 0 < 4 * K 0)) (hdet_U w hw))
    have heqs : ∀ w ∈ U_theta_set n K,
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          (lThetaOf sys.rSys sys.L v p sys.hvn θ).apply (cplx (sys.rSys i)) w = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx sys.s1) (CVField.ofHol (lThetaOf sys.rSys sys.L v p sys.hvn θ))
            (CVField.ofBar (sys.L j)) w = 0) := by
      intro w hw
      have hlin := (step1_lin sys.hpv sys.hvn sys.rSys sys.L θ
        (lThetaOf sys.rSys sys.L v p sys.hvn θ) w).mpr
        ⟨fun s hs => htail s hs w hw, lThetaOf_mulVec sys.hvn sys.rSys sys.L θ (hdet_ne w hw)⟩
      exact hlin.2
    have huniq : ∀ (L' : VField n) (w : Cn n), w ∈ U_theta_set n K →
        (∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          L'.apply (cplx (sys.rSys i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx sys.s1) (CVField.ofHol L') (CVField.ofBar (sys.L j)) w = 0) →
        L' w = lThetaOf sys.rSys sys.L v p sys.hvn θ w := by
      intro L' w hw htail' htang' hlev'
      have hmv' := ((step1_lin sys.hpv sys.hvn sys.rSys sys.L θ L' w).mp
        ⟨htail', htang', hlev'⟩).2
      exact lThetaOf_unique sys.hvn sys.rSys sys.L θ (hdet_ne w hw) htail' hmv'
    have hcm_bd : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_theta_set n K,
        ‖wirt α β ((lThetaOf sys.rSys sys.L v p sys.hvn θ).coeff k) w‖ ≤
          (n : ℝ) * K_double_prime n K (midxAbs α + midxAbs β) * ‖θ‖ := by
      intro k α β w hw
      have hKdp : 1 ≤ K_double_prime n K (midxAbs α + midxAbs β) :=
        hconst_props.2.2.2.2.2.2.2.2.trans
          (hconst_props.2.2.2.2.2.2.2.1 (Nat.zero_le _))
      exact lThetaOf_wirt_bound sys.hvn hconst_props.2.2.1
        (fun k s hk hs => (ha_props k s hk hs).1) hKdp α β
        (fun k s hk hs y hy => (ha_props k s hk hs).2 α β y hy) θ k hw
    exact ⟨hLθ_cd, hcoeff_sum, htail, fun i hi w hw => (heqs w hw).1 i hi,
      fun j hj1 hjp w hw => (heqs w hw).2 j hj1 hjp, huniq, hcm_bd,
      (h0_9c θ).1, (h0_9c θ).2⟩
  · intro v p hpv hvn Λ_ext hΛ_len hΛ_mem hΛ_two hΛ_ge3 S_sys L_sys
      hS1_smooth hSi_smooth hL_smooth hS1_s hS1_b hS2_zero hS2_R1 hS3_Rk
      hS4_levi hS4_det hS5_tang hS5_orth hS7_piv hS8_s hS8_b
    rcases step3_to_10_limit hpv hvn hΛ_len hΛ_mem hΛ_two hΛ_ge3 hS1_smooth hSi_smooth
        hL_smooth hS1_s hS1_b hS2_zero hS2_R1 hS3_Rk hS4_levi hS4_det hS5_tang hS5_orth
        hS7_piv hS8_s hS8_b with
      ⟨hdet_U, ha_props, h0_lim, hstab⟩
    refine ⟨aBasisOf S_sys L_sys v p hvn, lThetaOf S_sys L_sys v p hvn, ha_props, ?_, hstab⟩
    intro θ
    have hLθ_cd : ContDiffOn ℝ ∞ (lThetaOf S_sys L_sys v p hvn θ) (U_theta_set n K) :=
      lThetaOf_contDiffOn hvn (fun k s hk hs => (ha_props k s hk hs).1) θ
    have hcoeff_sum : ∀ k : Fin n, k.val < v → ∀ w ∈ U_theta_set n K,
        (lThetaOf S_sys L_sys v p hvn θ).coeff k w =
          ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => v ≤ s.val),
            θ s * aBasisOf S_sys L_sys v p hvn k s w :=
      fun k hk w _ => lThetaOf_coeff_eq_sum hvn S_sys L_sys θ hk w
    have htail : ∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_theta_set n K,
        (lThetaOf S_sys L_sys v p hvn θ).coeff s w = θ s := by
      intro s hs w _; simp [lThetaOf, Nat.not_lt_of_ge hs]
    have hdet_ne : ∀ w ∈ U_theta_set n K,
        (sysMatrix S_sys L_sys v p hvn w).det ≠ 0 := fun w hw =>
      norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith [hK.2] : 0 < 4 * K 0)) (hdet_U w hw))
    have heqs : ∀ w ∈ U_theta_set n K,
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          (lThetaOf S_sys L_sys v p hvn θ).apply (cplx (S_sys i)) w = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (lThetaOf S_sys L_sys v p hvn θ))
            (CVField.ofBar (L_sys j)) w = 0) := by
      intro w hw
      have hlin := (step1_lin hpv hvn S_sys L_sys θ
        (lThetaOf S_sys L_sys v p hvn θ) w).mpr
        ⟨fun s hs => htail s hs w hw, lThetaOf_mulVec hvn S_sys L_sys θ (hdet_ne w hw)⟩
      exact hlin.2
    have huniq : ∀ (L' : VField n) (w : Cn n), w ∈ U_theta_set n K →
        (∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          L'.apply (cplx (S_sys i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol L') (CVField.ofBar (L_sys j)) w = 0) →
        L' w = lThetaOf S_sys L_sys v p hvn θ w := by
      intro L' w hw htail' htang' hlev'
      have hmv' := ((step1_lin hpv hvn S_sys L_sys θ L' w).mp
        ⟨htail', htang', hlev'⟩).2
      exact lThetaOf_unique hvn S_sys L_sys θ (hdet_ne w hw) htail' hmv'
    exact ⟨hLθ_cd, hcoeff_sum, htail, fun i hi w hw => (heqs w hw).1 i hi,
      fun j hj1 hjp w hw => (heqs w hw).2 j hj1 hjp, huniq,
      (h0_lim θ).1, (h0_lim θ).2⟩

end Catlin.C87.W7b
