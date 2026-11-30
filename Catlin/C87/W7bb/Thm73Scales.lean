import Catlin.C87.W7bb.Thm73Setting
import Catlin.C87.W7bb.Thm73E
import Catlin.C87.W7ba.Def41Bridge
import Catlin.C87.W7ba.DeltaMonotone
import Catlin.Cited.BlockTriangularDet

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul ha hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private theorem holJacMatrix_comp {n : ℕ} {F G : Cn n → Cn n} {z : Cn n}
    (hF : DifferentiableAt ℂ F (G z)) (hG : DifferentiableAt ℂ G z) :
    Catlin.holJacMatrix (F ∘ G) z =
      Catlin.holJacMatrix F (G z) * Catlin.holJacMatrix G z := by
  rw [← clmMatrix_fderiv_eq_holJacMatrix (hF.comp z hG),
    fderiv_comp z hF hG, clmMatrix_comp,
    clmMatrix_fderiv_eq_holJacMatrix hF, clmMatrix_fderiv_eq_holJacMatrix hG]

private theorem det_holJacMatrix_diag {n : ℕ} (c : Fin n → ℂ) (w : Cn n) :
    (Catlin.holJacMatrix (fun z : Cn n => Cn.mk fun j => c j * z j) w).det = ∏ j : Fin n, c j := by
  have hmat : Catlin.holJacMatrix (fun z : Cn n => Cn.mk fun j => c j * z j) w =
      Matrix.diagonal c := by
    ext i j
    simp only [holJacMatrix_apply, dz_const_mul, dz_coord, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

private theorem det_holJacMatrix_tailLinear {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) (w : Cn n) :
    (Catlin.holJacMatrix (tailLinear k A) w).det = A.det := by
  let M := Catlin.holJacMatrix (tailLinear k A) w
  have hM_ge : ∀ (i j : Fin n) (hi : k ≤ i),
      M i j = if hj : k ≤ j then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 := by
    intro i j hi
    have hfn : (fun z : Cn n => tailLinear k A z i) =
        fun z => ∑ m : {s : Fin n // k ≤ s}, A ⟨i, hi⟩ m * z m.1 := by
      funext z; simp [tailLinear, hi]
    change dz j (fun z => tailLinear k A z i) w = _
    rw [hfn, dz_finset_sum Finset.univ (F := fun m (z : Cn n) => A ⟨i, hi⟩ m * z m.1)
      (fun m _ => (((differentiable_const (A ⟨i, hi⟩ m)).mul
        (EuclideanSpace.proj m.1 : Cn n →L[ℂ] ℂ).differentiable).differentiableAt).restrictScalars ℝ) j]
    simp only [dz_const_mul, dz_coord]
    by_cases hj : k ≤ j
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro m _ hm
        have hne : m.1 ≠ j := fun h => hm (Subtype.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ (⟨j, hj⟩ : {s : Fin n // k ≤ s})) hmem
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : m.1 ≠ j := fun h => hj (h ▸ m.2)
      simp [hne]
  have hM_lt : ∀ (i j : Fin n), ¬ k ≤ i → M i j = if i = j then 1 else 0 := by
    intro i j hni
    have hfn : (fun z : Cn n => tailLinear k A z i) = fun z => z i := by
      funext z; simp [tailLinear, hni]
    change dz j (fun z => tailLinear k A z i) w = _
    rw [hfn, dz_coord]
  have hlower : ∀ i j : Fin n, k ≤ i → ¬ k ≤ j → M i j = 0 := by
    intro i j hi hnj
    rw [hM_ge i j hi]
    simp [hnj]
  have hdet := Catlin.Cited.det_twoBlock_lower M (fun i : Fin n => k ≤ i) hlower
  have hblk1 : M.toSquareBlockProp (fun i : Fin n => k ≤ i) = A := by
    ext i j
    change M i.1 j.1 = A i j
    rw [hM_ge i.1 j.1 i.2]
    simp [j.2]
  have hblk2 : M.toSquareBlockProp (fun i : Fin n => ¬ k ≤ i) = 1 := by
    ext i j
    change M i.1 j.1 = (1 : Matrix _ _ ℂ) i j
    rw [hM_lt i.1 j.1 i.2, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hval]
  rw [hblk1, hblk2, Matrix.det_one, mul_one] at hdet
  exact hdet

private theorem det_holJacMatrix_coordShear {n : ℕ} (k : Fin n) (a : ℂ) {h : Cn n → ℂ}
    (hh_poly : IsHolPolyFn h)
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k.val < i.val → z i = w i) → h z = h w)
    (w : Cn n) :
    (Catlin.holJacMatrix (coordShear k a h) w).det = a := by
  let N := Catlin.holJacMatrix (coordShear k a h) w
  have hdz_h : ∀ (j : Fin n), j.val ≤ k.val → ∀ x : Cn n, dz j h x = 0 := by
    intro j hj x
    refine congrFun (Catlin.dz_eq_zero_of_indep fun y c => hh_strict _ _ fun i hi => ?_) x
    have hij : i ≠ j := fun heq => by subst heq; omega
    simp [hij]
  have hN_ne : ∀ (i j : Fin n), i ≠ k → N i j = if i = j then 1 else 0 := by
    intro i j hik
    have hfn : (fun u : Cn n => coordShear k a h u i) = fun u => u i :=
      funext fun u => coordShear_apply_ne hik a h u
    change dz j (fun u => coordShear k a h u i) w = _
    rw [hfn, dz_coord]
  have hN_eq : ∀ j : Fin n, N k j = a * (if k = j then 1 else 0) + dz j h w := by
    intro j
    have hfn : (fun u : Cn n => coordShear k a h u k) = (fun u => a * u k) + h := by
      funext u; simp [coordShear]
    have hd1 : DifferentiableAt ℝ (fun u : Cn n => a * u k) w :=
      (((differentiable_const a).mul
        (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable).differentiableAt).restrictScalars ℝ
    have hd2 : DifferentiableAt ℝ h w := hh_poly.differentiable.differentiableAt.restrictScalars ℝ
    change dz j (fun u => coordShear k a h u k) w = _
    rw [hfn, dz_add j hd1 hd2, dz_const_mul, dz_coord]
  have hupper : N.IsUpperTriangular := by
    intro i j hji
    by_cases hik : i = k
    · subst hik
      have hj_le : j.val ≤ i.val := hji.le
      have hne : i ≠ j := hji.ne'
      rw [hN_eq j, hdz_h j hj_le w]
      simp [hne]
    · have hne : i ≠ j := hji.ne'
      rw [hN_ne i j hik]
      simp [hne]
  rw [Catlin.Cited.detLeibniz_upperTriangular hupper]
  rw [Finset.prod_eq_single k]
  · rw [hN_eq k, hdz_h k le_rfl w]
    simp
  · intro i _ hik
    rw [hN_ne i i hik]
    simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem det_holJacMatrix_E {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) (z : Cn n) :
    (Catlin.holJacMatrix st.E z).det =
      (∏ j : Fin n, (st.phiScale j : ℂ)) * st.A.det * st.chiDiag *
        (∏ j : Fin n, (st.deltaKappaScale j : ℂ)) := by
  have hΦ : Differentiable ℂ st.Φ := st.isPolyAutomorphism_Φ.differentiable
  have hΓ : Differentiable ℂ st.Γ := st.admissible_Γ.differentiable
  have hχ : Differentiable ℂ st.χ := st.admissible_χ.1.differentiable
  have hΔ : Differentiable ℂ st.DeltaKappa := st.isPolyAutomorphism_DeltaKappa.differentiable
  have hG : Differentiable ℂ st.G := st.admissible_G.differentiable
  have hE1 : Catlin.holJacMatrix st.E z =
      Catlin.holJacMatrix st.Φ (st.G (st.DeltaKappa z)) *
        Catlin.holJacMatrix st.G (st.DeltaKappa z) *
        Catlin.holJacMatrix st.DeltaKappa z := by
    change Catlin.holJacMatrix (st.Φ ∘ (st.G ∘ st.DeltaKappa)) z = _
    rw [holJacMatrix_comp (hΦ _) (hG.comp hΔ z),
      holJacMatrix_comp (hG _) (hΔ z), mul_assoc]
    rfl
  have hG1 : Catlin.holJacMatrix st.G (st.DeltaKappa z) =
      Catlin.holJacMatrix st.Γ (st.χ (st.DeltaKappa z)) *
        Catlin.holJacMatrix st.χ (st.DeltaKappa z) := by
    change Catlin.holJacMatrix (st.Γ ∘ st.χ) (st.DeltaKappa z) = _
    exact holJacMatrix_comp (hΓ _) (hχ _)
  rw [hE1, hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  have dΦ : (Catlin.holJacMatrix st.Φ (st.G (st.DeltaKappa z))).det =
      ∏ j : Fin n, (st.phiScale j : ℂ) := by
    change (Catlin.holJacMatrix (fun w : Cn n => Cn.mk fun j => (st.phiScale j : ℂ) * w j) _).det = _
    exact det_holJacMatrix_diag (fun j => (st.phiScale j : ℂ)) _
  have dΔ : (Catlin.holJacMatrix st.DeltaKappa z).det =
      ∏ j : Fin n, (st.deltaKappaScale j : ℂ) := by
    change (Catlin.holJacMatrix (fun w : Cn n => Cn.mk fun j => (st.deltaKappaScale j : ℂ) * w j) z).det = _
    exact det_holJacMatrix_diag (fun j => (st.deltaKappaScale j : ℂ)) z
  have dΓ : (Catlin.holJacMatrix st.Γ (st.χ (st.DeltaKappa z))).det = st.A.det :=
    det_holJacMatrix_tailLinear st.vIdx st.A _
  have dχ : (Catlin.holJacMatrix st.χ (st.DeltaKappa z)).det = st.chiDiag :=
    det_holJacMatrix_coordShear st.vIdx st.chiDiag st.hchiShear_poly st.hchiShear_strict _
  rw [dΦ, dΓ, dχ, dΔ]
  ring

private theorem sys_M_pos {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ : ℝ}
    (sys : ApproxBoundarySystemOnR R₀ S B p v) (j : Fin n) :
    0 < sys.M j := by
  have hM0 : 0 < sys.M ⟨0, S.n_pos⟩ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (S.delta_pos _) _) sys.cl_iii_a.1
  have hle : sys.M ⟨0, S.n_pos⟩ ≤ B.C_ord * sys.M j :=
    sys.cl_iii_c ⟨0, S.n_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
  have hCord_pos : 0 < B.C_ord := lt_of_lt_of_le zero_lt_one B.one_le_C_ord
  exact pos_of_mul_pos_right (lt_of_lt_of_le hM0 hle) hCord_pos.le

private theorem MPlus_eq_prod {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
    {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) (j : Fin n) :
    sys.M j * st.phiScale j * st.deltaKappaScale j = st.MPlus j := by
  have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  by_cases hj : j.val < v
  · have hj_len : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
    have hphi : st.phiScale j = Real.rpow st.γ (1 / st.tildeWeight j) := by
      simp [thm73Setting.phiScale, phiScaleOf, hj_len, st.tildeWeight_of_lt hj]
    have hdk : st.deltaKappaScale j = Real.rpow st.κ (1 / st.tildeWeight j) := rfl
    simp only [thm73Setting.MPlus, hj, ↓reduceIte, hphi, hdk]
    rw [mul_assoc]
    simp only [hrp, ← Real.mul_rpow st.γ_pos.le st.κ_pos.le]
  · have hge : v ≤ j.val := not_lt.mp hj
    have hnj_len : ¬ j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
    have hphi : st.phiScale j = st.Dγ := by
      simp [thm73Setting.phiScale, phiScaleOf, hnj_len]
    have hdk : st.deltaKappaScale j = Real.rpow st.κ (1 / st.lam_next) := by
      simp [thm73Setting.deltaKappaScale, st.tildeWeight_of_ge hge]
    have hM_eq : sys.M j = sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ :=
      sys.cl_iii_b j (by omega)
    simp only [thm73Setting.MPlus, hj, ↓reduceIte, hphi, hdk, hM_eq]

private theorem MPlus_lower_bound {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys)
    (hκ_ge : Real.rpow S.δ₀ ((1 : ℝ) / 5) ≤ st.κ) :
    Real.rpow (S.delta (seqPlus S.T st.Λ_ext)) ((1 : ℝ) / 4) ≤ st.MPlus ⟨0, S.n_pos⟩ := by
  let δ_plus : ℝ := S.delta (seqPlus S.T st.Λ_ext)
  have hδp_pos : 0 < δ_plus := S.delta_pos _
  have hδp_lt : δ_plus < 1 := S.delta_lt_one _
  have hmem_plus : seqPlus S.T st.Λ_ext ∈ GammaT n S.q S.T :=
    seqPlus_mem_GammaT st.hΛ_ext_mem
  have hmem_prev : seqPlus S.T sys.Λ ∈ GammaT n S.q S.T :=
    seqPlus_mem_GammaT sys.cl_i_mem
  have hmono := deltaMonotone S
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hδp_le_pow_γ : δ_plus ≤ st.γ ^ (S.T ^ (n + 1)) := by
    have h1 : δ_plus ≤ st.δ' ^ (S.T ^ (2 * n)) :=
      (hmono.1 hmem_plus st.hΛ_prime_mem st.seqPlus_Λ_ext_lt_Λ_prime).1
    have h2n : n - 1 + (n + 1) = 2 * n := by have := S.two_le_n; omega
    have hpow_eq : st.δ' ^ (S.T ^ (2 * n)) = st.γ ^ (S.T ^ (n + 1)) := by
      change st.δ' ^ (S.T ^ (2 * n)) = (st.δ' ^ (S.T ^ (n - 1))) ^ (S.T ^ (n + 1))
      rw [← pow_mul, ← pow_add, h2n]
    exact h1.trans_eq hpow_eq
  let a : ℝ := (S.T : ℝ) ^ (n + 1)
  have ha_pos : 0 < a := pow_pos hT_pos _
  have hγ_lb : Real.rpow δ_plus a⁻¹ ≤ st.γ := by
    have hr := Real.rpow_le_rpow hδp_pos.le hδp_le_pow_γ (inv_nonneg.mpr ha_pos.le)
    rw [← Real.rpow_natCast st.γ (S.T ^ (n + 1)), ← Real.rpow_mul st.γ_pos.le] at hr
    push_cast at hr
    have ha_eq : (S.T : ℝ) ^ (n + 1) * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
    rw [ha_eq, Real.rpow_one] at hr
    exact hr
  have hlam_lt_T : st.lam_next < (S.T : ℝ) := by
    have h1 : st.lam_next ≤ (S.T₀ + v : ℝ) := st.hlam_le_T0v
    have h2 : (S.T₀ + v : ℝ) < (S.T : ℝ) := by exact_mod_cast st.T0_add_v_lt_T
    exact lt_of_le_of_lt h1 h2
  have hlt_prev : seqPlus S.T st.Λ_ext < seqPlus S.T sys.Λ :=
    ((hmono.2 sys.Λ st.hlam_lt_succ).2.1 hlam_lt_T)
  have hδp_le_pow_prev : δ_plus ≤ (S.delta (seqPlus S.T sys.Λ)) ^ (S.T ^ (2 * n)) :=
    (hmono.1 hmem_plus hmem_prev hlt_prev).1
  let b : ℝ := (S.T : ℝ) ^ (2 * n)
  have hb_pos : 0 < b := pow_pos hT_pos _
  have h4b_pos : 0 < 4 * b := by positivity
  have hM1_lb : Real.rpow δ_plus (4 * b)⁻¹ ≤ sys.M ⟨0, S.n_pos⟩ := by
    have hr := Real.rpow_le_rpow hδp_pos.le hδp_le_pow_prev (inv_nonneg.mpr h4b_pos.le)
    have hprev_nn : 0 ≤ S.delta (seqPlus S.T sys.Λ) := (S.delta_pos _).le
    rw [← Real.rpow_natCast (S.delta (seqPlus S.T sys.Λ)) (S.T ^ (2 * n)),
      ← Real.rpow_mul hprev_nn] at hr
    have h4b_eq : ((S.T ^ (2 * n) : ℕ) : ℝ) * (4 * b)⁻¹ = (1 : ℝ) / 4 := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      push_cast [b]
      field_simp
    rw [h4b_eq] at hr
    exact hr.trans sys.cl_iii_a.1
  have ha_ge : (27 : ℝ) ≤ a := by
    have hn3 : 3 ≤ n + 1 := by have := S.two_le_n; omega
    have hnat : 3 ^ 3 ≤ S.T ^ (n + 1) :=
      (Nat.pow_le_pow_right (by norm_num) hn3).trans (Nat.pow_le_pow_left S.three_le_T _)
    have hr : ((3 ^ 3 : ℕ) : ℝ) ≤ ((S.T ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [a] using hr
  have hb_ge : (81 : ℝ) ≤ b := by
    have hn4 : 4 ≤ 2 * n := by have := S.two_le_n; omega
    have hnat : 3 ^ 4 ≤ S.T ^ (2 * n) :=
      (Nat.pow_le_pow_right (by norm_num) hn4).trans (Nat.pow_le_pow_left S.three_le_T _)
    have hr : ((3 ^ 4 : ℕ) : ℝ) ≤ ((S.T ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [b] using hr
  have hexp_le : (4 * b)⁻¹ + a⁻¹ ≤ (1 : ℝ) / 20 := by
    have h1 : (4 * b)⁻¹ ≤ (324 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h2 : a⁻¹ ≤ (27 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha_ge
    linarith
  have h20_le : Real.rpow δ_plus ((1 : ℝ) / 20) ≤ sys.M ⟨0, S.n_pos⟩ * st.γ := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge hδp_pos hδp_lt.le hexp_le
    rw [Real.rpow_add hδp_pos] at hpow
    have hmul : Real.rpow δ_plus (4 * b)⁻¹ * Real.rpow δ_plus a⁻¹ ≤
        sys.M ⟨0, S.n_pos⟩ * st.γ :=
      mul_le_mul hM1_lb hγ_lb (Real.rpow_nonneg hδp_pos.le _) (sys_M_pos sys ⟨0, S.n_pos⟩).le
    exact hpow.trans hmul
  have h5_le : Real.rpow δ_plus ((1 : ℝ) / 5) ≤ st.κ := by
    have h1 : Real.rpow δ_plus ((1 : ℝ) / 5) ≤ Real.rpow S.δ₀ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hδp_pos.le (S.delta_le_δ₀ _) (by norm_num)
    exact h1.trans hκ_ge
  have hMPlus0 : st.MPlus ⟨0, S.n_pos⟩ = sys.M ⟨0, S.n_pos⟩ * st.γ * st.κ := by
    have hv0 : (⟨0, S.n_pos⟩ : Fin n).val < v := st.one_le_v
    simp only [thm73Setting.MPlus, hv0, ↓reduceIte, st.tildeWeight_zero, div_one]
    change sys.M ⟨0, S.n_pos⟩ * (st.γ * st.κ) ^ (1 : ℝ) = _
    rw [Real.rpow_one, mul_assoc]
  calc Real.rpow δ_plus ((1 : ℝ) / 4)
      = Real.rpow δ_plus ((1 : ℝ) / 20 + (1 : ℝ) / 5) := by norm_num
    _ = Real.rpow δ_plus ((1 : ℝ) / 20) * Real.rpow δ_plus ((1 : ℝ) / 5) := Real.rpow_add hδp_pos _ _
    _ ≤ (sys.M ⟨0, S.n_pos⟩ * st.γ) * st.κ :=
        mul_le_mul h20_le h5_le (Real.rpow_nonneg hδp_pos.le _)
          (mul_nonneg (sys_M_pos sys ⟨0, S.n_pos⟩).le st.γ_pos.le)
    _ = st.MPlus ⟨0, S.n_pos⟩ := hMPlus0.symm

private theorem MPlus_le_one {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) (j : Fin n) :
    st.MPlus j ≤ 1 := by
  by_cases hj : j.val < v
  · simp only [thm73Setting.MPlus, hj, ↓reduceIte]
    have hgk_nn : 0 ≤ st.γ * st.κ := mul_nonneg st.γ_pos.le st.κ_pos.le
    have hgk_le : st.γ * st.κ ≤ 1 :=
      mul_le_one_of_nonneg st.γ_lt_one.le st.κ_pos.le st.κ_lt_one.le
    have hr_le : Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) ≤ 1 :=
      Real.rpow_le_one hgk_nn hgk_le (one_div_nonneg.mpr (st.tildeWeight_pos j).le)
    exact mul_le_one_of_nonneg (sys.cl_iii_a.2 j) (Real.rpow_nonneg hgk_nn _) hr_le
  · simp only [thm73Setting.MPlus, hj, ↓reduceIte]
    have hlam_pos : 0 < st.lam_next := lt_of_lt_of_le zero_lt_two st.hlam_ge_two
    have hr_le : Real.rpow st.κ (1 / st.lam_next) ≤ 1 :=
      Real.rpow_le_one st.κ_pos.le st.κ_lt_one.le (one_div_nonneg.mpr hlam_pos.le)
    have h12 : sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ * st.Dγ ≤ 1 :=
      mul_le_one_of_nonneg (sys.cl_iii_a.2 ⟨v - 1, st.v_sub_one_lt_n⟩) st.Dγ_pos.le st.Dγ_lt_one.le
    exact mul_le_one_of_nonneg h12 (Real.rpow_nonneg st.κ_pos.le _) hr_le

private theorem MPlus_step_le {n T : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) (hST : S.T = T)
    (i : ℕ) (hi : i + 1 < v + 1) :
    st.MPlus ⟨i, by have := st.v_lt_n; omega⟩ ≤
      max B.C_ord (B.mScale n T)⁻¹ * st.MPlus ⟨i + 1, by have := st.v_lt_n; omega⟩ := by
  have hi_lt : i < v := by omega
  have hgk_pos : 0 < st.γ * st.κ := mul_pos st.γ_pos st.κ_pos
  have hgk_le : st.γ * st.κ ≤ 1 :=
    mul_le_one_of_nonneg st.γ_lt_one.le st.κ_pos.le st.κ_lt_one.le
  by_cases hi1 : i + 1 < v
  · simp only [thm73Setting.MPlus, hi_lt, hi1, ↓reduceIte]
    have hM_le : sys.M ⟨i, by have := st.v_lt_n; omega⟩ ≤
        max B.C_ord (B.mScale n T)⁻¹ * sys.M ⟨i + 1, by have := st.v_lt_n; omega⟩ := by
      have h1 := sys.cl_iii_c ⟨i, by have := st.v_lt_n; omega⟩
        ⟨i + 1, by have := st.v_lt_n; omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ i))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sys_M_pos sys _).le)
    have hw_le : st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩ ≤
        st.tildeWeight ⟨i + 1, by have := st.v_lt_n; omega⟩ := by
      rw [st.tildeWeight_of_lt hi_lt, st.tildeWeight_of_lt hi1]
      exact mono_of_mem_GammaPrime sys.cl_i_mem _ _ (Nat.le_succ i)
    have hexp : 1 / st.tildeWeight ⟨i + 1, by have := st.v_lt_n; omega⟩ ≤
        1 / st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩ :=
      one_div_le_one_div_of_le (st.tildeWeight_pos _) hw_le
    have hr_le : Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩) ≤
        Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i + 1, by have := st.v_lt_n; omega⟩) :=
      Real.rpow_le_rpow_of_exponent_ge hgk_pos hgk_le hexp
    calc sys.M ⟨i, _⟩ * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i, _⟩)
        ≤ (max B.C_ord (B.mScale n T)⁻¹ * sys.M ⟨i + 1, _⟩) *
            Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i + 1, _⟩) :=
          mul_le_mul hM_le hr_le (Real.rpow_nonneg hgk_pos.le _) (by
            have hm_pos : 0 < B.mScale n T := B.mScale_pos n T
            have hC_nn : 0 ≤ max B.C_ord (B.mScale n T)⁻¹ :=
              le_trans (inv_nonneg.mpr hm_pos.le) (le_max_right _ _)
            exact mul_nonneg hC_nn (sys_M_pos sys _).le)
      _ = max B.C_ord (B.mScale n T)⁻¹ *
            (sys.M ⟨i + 1, _⟩ * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i + 1, _⟩)) := by ring
  · have hi_eq : i = v - 1 := by omega
    have hnot : ¬ i + 1 < v := hi1
    simp only [thm73Setting.MPlus, hi_lt, hnot, ↓reduceIte]
    have hi_idx : (⟨i, by have := st.v_lt_n; omega⟩ : Fin n) = ⟨v - 1, st.v_sub_one_lt_n⟩ :=
      Fin.ext hi_eq
    have hw_le : st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩ ≤ st.lam_next := by
      rw [st.tildeWeight_of_lt hi_lt]
      have hlen : sys.Λ.length = v := sys.cl_i_len
      have hne : sys.Λ ≠ [] := ne_nil_of_mem_GammaPrime sys.cl_i_mem
      have heq_last : sys.Λ[i]'(by rw [hlen]; exact hi_lt) = sys.Λ.getLast hne := by
        rw [_root_.List.getLast_eq_getElem hne]
        congr 1
        omega
      rw [heq_last]
      exact st.hlam_ge_prev
    have hexp : 1 / st.lam_next ≤ 1 / st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩ :=
      one_div_le_one_div_of_le (st.tildeWeight_pos _) hw_le
    have hr_le : Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩) ≤
        Real.rpow (st.γ * st.κ) (1 / st.lam_next) :=
      Real.rpow_le_rpow_of_exponent_ge hgk_pos hgk_le hexp
    have hm_pos : 0 < B.mScale n T := B.mScale_pos n T
    have hDγ_lb : B.mScale n T * Real.rpow st.γ (1 / st.lam_next) ≤ st.Dγ := by
      have h := st.hDγ_lower
      change B.mScale n S.T * Real.rpow st.γ (1 / st.lam_next) ≤ st.Dγ at h
      rw [hST] at h
      exact h
    have hγ_le : Real.rpow st.γ (1 / st.lam_next) ≤ max B.C_ord (B.mScale n T)⁻¹ * st.Dγ := by
      have h1 : Real.rpow st.γ (1 / st.lam_next) ≤ (B.mScale n T)⁻¹ * st.Dγ := by
        rw [← inv_mul_cancel_left₀ hm_pos.ne' (Real.rpow st.γ (1 / st.lam_next))]
        exact mul_le_mul_of_nonneg_left hDγ_lb (inv_nonneg.mpr hm_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) st.Dγ_pos.le)
    have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
    rw [hi_idx]
    calc sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ *
          Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨v - 1, st.v_sub_one_lt_n⟩)
        = sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ *
            Real.rpow (st.γ * st.κ) (1 / st.tildeWeight ⟨i, by have := st.v_lt_n; omega⟩) := by
          rw [hi_idx]
      _ ≤ sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ * Real.rpow (st.γ * st.κ) (1 / st.lam_next) :=
          mul_le_mul_of_nonneg_left hr_le (sys_M_pos sys _).le
      _ = sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ *
            (Real.rpow st.γ (1 / st.lam_next) * Real.rpow st.κ (1 / st.lam_next)) := by
          simp only [hrp, Real.mul_rpow st.γ_pos.le st.κ_pos.le]
      _ ≤ sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ *
            ((max B.C_ord (B.mScale n T)⁻¹ * st.Dγ) * Real.rpow st.κ (1 / st.lam_next)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sys_M_pos sys _).le
          exact mul_le_mul_of_nonneg_right hγ_le (Real.rpow_nonneg st.κ_pos.le _)
      _ = max B.C_ord (B.mScale n T)⁻¹ *
            (sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ * st.Dγ * Real.rpow st.κ (1 / st.lam_next)) := by ring

private theorem norm_dz_ψNext_le {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) {C_G_max : ℝ} (hCG_le : st.C_Gchi ≤ C_G_max)
    {i j : Fin n} {z : Cn n} (hz : z ∈ polydiscR n R) :
    ‖dz j (fun w => st.ψNext w i) z‖ ≤
      max B.C_iii ((n : ℝ) * B.C_iii * C_G_max) * st.MPlus j := by
  have hz2 : z ∈ closedPolydiscR n 2 :=
    closedPolydiscR_mono st.hR.2 (polydiscR_subset_closedPolydiscR R hz)
  have hz4 : z ∈ closedPolydiscR n 4 :=
    closedPolydiscR_mono (by norm_num : (2 : ℝ) ≤ 4) hz2
  have hE := thm73E st
  have hEz_half : st.E z ∈ polydiscR n (1 / 2) :=
    hE.2.2.2.2.2.2.2.2 (hE.2.2.2.2.2.2.2.1 (hE.2.2.2.2.2.2.1 hz2))
  have hEz_R₀ : st.E z ∈ polydiscR n R₀ :=
    polydiscR_mono (by linarith [st.hR₀.1]) hEz_half
  have hψ_comp : (fun w => st.ψNext w i) = (fun u => sys.ψ u i) ∘ st.E := rfl
  have hψi_diff : DifferentiableAt ℝ (fun u => sys.ψ u i) (st.E z) :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp sys.cl_ii_hol_ψ (st.E z)).restrictScalars ℝ
  have hdz_chain := dz_comp_holomorphic hψi_diff (st.differentiable_E z) j
  rw [hψ_comp, hdz_chain]
  by_cases hj : j.val < v
  · have hsum : (∑ m : Fin n, dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z) =
        dz j (fun u => sys.ψ u i) (st.E z) *
          (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · have hEj : (fun w => st.E w j) =
            fun w => (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) * w j :=
          funext (hE.2.2.1 j hj)
        rw [hEj, dz_const_mul, dz_coord]
        simp
      · intro m _ hmj
        by_cases hm : m.val < v
        · have hEm : (fun w => st.E w m) =
              fun w => (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight m) : ℂ) * w m :=
            funext (hE.2.2.1 m hm)
          rw [hEm, dz_const_mul, dz_coord]
          have hne : m ≠ j := hmj
          simp [hne]
        · have hdep : DependsOnTailFrom st.vIdx (fun w => st.E w m) :=
            (hE.2.2.2.1 m (not_lt.mp hm)).2
          have hj_idx : j < st.vIdx := hj
          rw [hdep.dz_zero_of_lt hj_idx z, mul_zero]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    have hrp_nn : 0 ≤ Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) :=
      Real.rpow_nonneg (mul_nonneg st.γ_pos.le st.κ_pos.le) _
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp_nn]
    have hψ_bd := sys.cl_iii_d i j (st.E z) hEz_R₀
    have hM_eq : st.MPlus j = sys.M j * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) := by
      simp [thm73Setting.MPlus, hj]
    calc ‖dz j (fun u => sys.ψ u i) (st.E z)‖ * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j)
        ≤ (B.C_iii * sys.M j) * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) :=
          mul_le_mul_of_nonneg_right hψ_bd (Real.rpow_nonneg (mul_nonneg st.γ_pos.le st.κ_pos.le) _)
      _ = B.C_iii * st.MPlus j := by rw [hM_eq]; ring
      _ ≤ max B.C_iii ((n : ℝ) * B.C_iii * C_G_max) * st.MPlus j := by
          refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
          rw [hM_eq]
          exact mul_nonneg (sys_M_pos sys j).le (Real.rpow_nonneg (mul_nonneg st.γ_pos.le st.κ_pos.le) _)
  · have hge : v ≤ j.val := not_lt.mp hj
    have hM_eq : st.MPlus j =
        sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ * st.Dγ * Real.rpow st.κ (1 / st.lam_next) := by
      simp [thm73Setting.MPlus, hj]
    have hMPlus_nn : 0 ≤ st.MPlus j := by
      rw [hM_eq]
      exact mul_nonneg (mul_nonneg (sys_M_pos sys _).le st.Dγ_pos.le)
        (Real.rpow_nonneg st.κ_pos.le _)
    have hterm : ∀ m : Fin n,
        ‖dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z‖ ≤
          B.C_iii * st.C_Gchi * st.MPlus j := by
      intro m
      by_cases hm : m.val < v
      · rw [hE.2.2.2.2.2.1.2 j m hge hm z, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (le_trans zero_le_one B.one_le_C_iii) st.C_Gchi_pos.le)
          hMPlus_nn
      · have hm_ge : v ≤ m.val := not_lt.mp hm
        have hψ_bd := sys.cl_iii_d i m (st.E z) hEz_R₀
        have hE_bd := hE.2.2.2.2.2.1.1 j m hge hm_ge z hz4
        have hMm_eq : sys.M m = sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ :=
          sys.cl_iii_b m (by omega)
        rw [norm_mul]
        calc ‖dz m (fun u => sys.ψ u i) (st.E z)‖ * ‖dz j (fun w => st.E w m) z‖
            ≤ (B.C_iii * sys.M m) * (st.Dγ * Real.rpow st.κ (1 / st.lam_next) * st.C_Gchi) :=
              mul_le_mul hψ_bd hE_bd (norm_nonneg _)
                (mul_nonneg (le_trans zero_le_one B.one_le_C_iii) (sys_M_pos sys m).le)
          _ = B.C_iii * st.C_Gchi * st.MPlus j := by
              rw [hM_eq, hMm_eq, one_div]
              ring
    have hsum_bd : ‖∑ m : Fin n, dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z‖ ≤
        (n : ℝ) * (B.C_iii * st.C_Gchi * st.MPlus j) := by
      calc ‖∑ m : Fin n, dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z‖
          ≤ ∑ m : Fin n, ‖dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m : Fin n, (B.C_iii * st.C_Gchi * st.MPlus j) :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = (n : ℝ) * (B.C_iii * st.C_Gchi * st.MPlus j) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hC_nn : 0 ≤ (n : ℝ) * B.C_iii :=
      mul_nonneg (Nat.cast_nonneg n) (le_trans zero_le_one B.one_le_C_iii)
    calc ‖∑ m : Fin n, dz m (fun u => sys.ψ u i) (st.E z) * dz j (fun w => st.E w m) z‖
        ≤ ((n : ℝ) * B.C_iii * st.C_Gchi) * st.MPlus j := by
          simpa [mul_assoc] using hsum_bd
      _ ≤ ((n : ℝ) * B.C_iii * C_G_max) * st.MPlus j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCG_le hC_nn) hMPlus_nn
      _ ≤ max B.C_iii ((n : ℝ) * B.C_iii * C_G_max) * st.MPlus j :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hMPlus_nn

private theorem norm_det_ψNext_ge {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) {c_chi_min : ℝ} (hc_chi_ge : c_chi_min ≤ st.c_chi)
    (hc_chi_pos : 0 < c_chi_min) {z : Cn n} (hz : z ∈ polydiscR n R) :
    B.c_iii * (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min * (∏ j : Fin n, st.MPlus j) ≤
      ‖(Catlin.holJacMatrix st.ψNext z).det‖ := by
  have hz2 : z ∈ closedPolydiscR n 2 :=
    closedPolydiscR_mono st.hR.2 (polydiscR_subset_closedPolydiscR R hz)
  have hE := thm73E st
  have hEz_half : st.E z ∈ polydiscR n (1 / 2) :=
    hE.2.2.2.2.2.2.2.2 (hE.2.2.2.2.2.2.2.1 (hE.2.2.2.2.2.2.1 hz2))
  have hEz_R₀ : st.E z ∈ polydiscR n R₀ :=
    polydiscR_mono (by linarith [st.hR₀.1]) hEz_half
  have hψ_det_lb : B.c_iii * (∏ j : Fin n, sys.M j) ≤ ‖(Catlin.holJacMatrix sys.ψ (st.E z)).det‖ :=
    (sys.cl_iii_e (st.E z) hEz_R₀).1
  have hcomp : Catlin.holJacMatrix st.ψNext z =
      Catlin.holJacMatrix sys.ψ (st.E z) * Catlin.holJacMatrix st.E z :=
    holJacMatrix_comp (sys.cl_ii_hol_ψ (st.E z)) (st.differentiable_E z)
  have hdet_eq : ‖(Catlin.holJacMatrix st.ψNext z).det‖ =
      ‖(Catlin.holJacMatrix sys.ψ (st.E z)).det‖ *
        ((∏ j : Fin n, st.phiScale j) * ‖st.A.det‖ * ‖st.chiDiag‖ *
          (∏ j : Fin n, st.deltaKappaScale j)) := by
    rw [hcomp, Matrix.det_mul, norm_mul, det_holJacMatrix_E st z]
    simp only [norm_mul, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg (st.phiScale_pos _).le,
      Real.norm_of_nonneg (st.deltaKappaScale_pos _).le]
  have hmax_eq : max n 1 = n := max_eq_left S.one_le_n
  have hA_lb : (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ ≤ ‖st.A.det‖ := by
    rw [hmax_eq]
    exact st.hA_det
  have hchi_lb : c_chi_min ≤ ‖st.chiDiag‖ := hc_chi_ge.trans st.hchiDiag_ge
  have hsqrt_nn : 0 ≤ (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hphi_prod_pos : 0 < ∏ j : Fin n, st.phiScale j :=
    Finset.prod_pos fun j _ => st.phiScale_pos j
  have hdk_prod_pos : 0 < ∏ j : Fin n, st.deltaKappaScale j :=
    Finset.prod_pos fun j _ => st.deltaKappaScale_pos j
  have hM_prod_pos : 0 < ∏ j : Fin n, sys.M j :=
    Finset.prod_pos fun j _ => sys_M_pos sys j
  have hconst_lb :
      (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min ≤ ‖st.A.det‖ * ‖st.chiDiag‖ :=
    mul_le_mul hA_lb hchi_lb hc_chi_pos.le (norm_nonneg _)
  have hE_det_lb :
      (∏ j : Fin n, st.phiScale j) * ((Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min) *
          (∏ j : Fin n, st.deltaKappaScale j) ≤
        (∏ j : Fin n, st.phiScale j) * ‖st.A.det‖ * ‖st.chiDiag‖ *
          (∏ j : Fin n, st.deltaKappaScale j) := by
    have h1 : (∏ j : Fin n, st.phiScale j) * ((Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min) ≤
        (∏ j : Fin n, st.phiScale j) * (‖st.A.det‖ * ‖st.chiDiag‖) :=
      mul_le_mul_of_nonneg_left hconst_lb hphi_prod_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 hdk_prod_pos.le
    simpa [mul_assoc] using h2
  have hprod_MPlus :
      (∏ j : Fin n, sys.M j) * (∏ j : Fin n, st.phiScale j) *
          (∏ j : Fin n, st.deltaKappaScale j) =
        ∏ j : Fin n, st.MPlus j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => MPlus_eq_prod st j
  rw [hdet_eq]
  have hfull := mul_le_mul hψ_det_lb hE_det_lb
    (mul_nonneg (mul_nonneg hphi_prod_pos.le (mul_nonneg hsqrt_nn hc_chi_pos.le)) hdk_prod_pos.le)
    (norm_nonneg _)
  calc B.c_iii * (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min * (∏ j : Fin n, st.MPlus j)
      = B.c_iii * (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min *
          ((∏ j : Fin n, sys.M j) * (∏ j : Fin n, st.phiScale j) *
            (∏ j : Fin n, st.deltaKappaScale j)) := by rw [hprod_MPlus]
    _ = (B.c_iii * (∏ j : Fin n, sys.M j)) *
          ((∏ j : Fin n, st.phiScale j) * ((Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min) *
            (∏ j : Fin n, st.deltaKappaScale j)) := by ring
    _ ≤ ‖(Catlin.holJacMatrix sys.ψ (st.E z)).det‖ *
          ((∏ j : Fin n, st.phiScale j) * ‖st.A.det‖ * ‖st.chiDiag‖ *
            (∏ j : Fin n, st.deltaKappaScale j)) := hfull

/-- [c87:aux:W7b-73-scales] Verification of Definition 4.1 Clause `(iii)` on `P_R` for `ψ_{v+1} = ψ_v ∘ E` and the extended coordinate scales `M^+_j` under `δ₀^{1/5} ≤ κ`. -/
theorem thm73Scales (n T : ℕ) (B : BoundDatum) {C_G_max c_chi_min : ℝ}
    (hCG : 0 < C_G_max) (hc_chi : 0 < c_chi_min) :
    ∃ (C_ord_plus C_iii_plus c_iii_plus : ℝ),
      1 ≤ C_ord_plus ∧
      1 ≤ C_iii_plus ∧
      c_iii_plus ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ {S : StandingData n} {p v : ℕ} {R₀ R : ℝ}
        {sys : ApproxBoundarySystemOnR R₀ S B p v}
        (st : thm73Setting S B p v R₀ R sys),
        S.T = T →
        st.C_Gchi ≤ C_G_max →
        c_chi_min ≤ st.c_chi →
        Real.rpow S.δ₀ ((1 : ℝ) / 5) ≤ st.κ →
        (Real.rpow (S.delta (seqPlus S.T st.Λ_ext)) ((1 : ℝ) / 4) ≤ st.MPlus ⟨0, S.n_pos⟩ ∧
          ∀ j : Fin n, st.MPlus j ≤ 1) ∧
        (∀ j : Fin n, v ≤ j.val → st.MPlus j = st.MPlus st.vIdx) ∧
        (∀ i j : Fin n, i ≤ j → st.MPlus i ≤ C_ord_plus * st.MPlus j) ∧
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
          ‖dz j (fun w => st.ψNext w i) z‖ ≤ C_iii_plus * st.MPlus j) ∧
        (∀ z ∈ polydiscR n R,
          c_iii_plus * (∏ j : Fin n, st.MPlus j) ≤ ‖(Catlin.holJacMatrix st.ψNext z).det‖ ∧
          ‖(Catlin.holJacMatrix st.ψNext z).det‖ ≤ C_iii_plus * (∏ j : Fin n, st.MPlus j)) := by
  let _ := hCG
  let C_step : ℝ := max B.C_ord (B.mScale n T)⁻¹
  let C_ord_plus : ℝ := C_step ^ n
  let C' : ℝ := max B.C_iii ((n : ℝ) * B.C_iii * C_G_max)
  let C_iii_plus : ℝ := max C' ((n.factorial : ℝ) * C' ^ n)
  let c_det : ℝ := B.c_iii * (Real.sqrt ((max n 1 : ℕ) : ℝ))⁻¹ * c_chi_min
  let c_iii_plus : ℝ := min c_det 1
  have hC_step : 1 ≤ C_step := le_max_of_le_left B.one_le_C_ord
  have hC_ord : 1 ≤ C_ord_plus := one_le_pow₀ hC_step
  have hC' : 1 ≤ C' := le_max_of_le_left B.one_le_C_iii
  have hC_iii : 1 ≤ C_iii_plus := hC'.trans (le_max_left _ _)
  have hmax_pos : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
  have hc_det_pos : 0 < c_det :=
    mul_pos (mul_pos B.c_iii_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmax_pos))) hc_chi
  have hc_iii : c_iii_plus ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hc_det_pos zero_lt_one, min_le_right _ _⟩
  refine ⟨C_ord_plus, C_iii_plus, c_iii_plus, hC_ord, hC_iii, hc_iii, ?_⟩
  intro S p v R₀ R sys st hST hCG_le hc_chi_ge hκ_ge
  have hbridge :=
    (def41Bridge st.pPlus_add_one_le_v_add_one st.v_add_one_le_n st.hR).2.1
      S st.Λ_ext st.ψNext st.MPlus
      st.differentiable_ψNext.differentiableOn
      hC_step
      (MPlus_lower_bound st hκ_ge)
      (MPlus_le_one st)
      (fun j hj => by
        have hjv : v ≤ j.val := by omega
        simp [thm73Setting.MPlus, not_lt.mpr hjv])
      (fun i hi => MPlus_step_le st hST i hi)
      (fun i j z hz => norm_dz_ψNext_le st hCG_le hz)
      (fun z hz => norm_det_ψNext_ge st hc_chi_ge hc_chi hz)
  rcases hbridge with ⟨_, _, h1, h2, h3, h4, h5⟩
  refine ⟨h1, fun j hj => ?_, h3, h4, h5⟩
  exact h2 j (by omega)

end Catlin.C87.W7b
