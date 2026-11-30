import Catlin.C87.W8a.Setting
import Catlin.C87.W8a.Strip
import Catlin.Cited.MeanValue

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

section CollarLeviHelpers

open scoped ContDiff ComplexConjugate

private noncomputable def gradVec {n : ℕ} (r : Cn n → ℝ) (x : Cn n) : Cn n :=
  Cn.mk fun j => conj (dz j (cplx r) x)

private lemma norm_sq_gradVec {n : ℕ} (r : Cn n → ℝ) (x : Cn n) :
    ‖gradVec r x‖ ^ 2 = ∑ j : Fin n, ‖dz j (cplx r) x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [gradVec]

private lemma dReal_gradVec {n : ℕ} (r : Cn n → ℝ) (x : Cn n) :
    dReal r x (gradVec r x) = ((‖gradVec r x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dReal, dAt_def]
  have hterm : ∀ j : Fin n,
      dz j (cplx r) x * (gradVec r x) j = ((‖dz j (cplx r) x‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    change dz j (cplx r) x * conj (dz j (cplx r) x) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum, ← norm_sq_gradVec]

private lemma gradVec_norm_pos {n : ℕ} {r : Cn n → ℝ} {x : Cn n}
    (hr_diff : DifferentiableAt ℝ r x) (hdr : fderiv ℝ r x ≠ 0) :
    0 < ‖gradVec r x‖ := by
  by_contra hle
  have hle0 : ‖gradVec r x‖ ≤ 0 := not_lt.mp hle
  have hnorm0 : ‖gradVec r x‖ = 0 := le_antisymm hle0 (norm_nonneg _)
  have hsum0 : ∑ j : Fin n, ‖dz j (cplx r) x‖ ^ 2 = 0 := by
    rw [← norm_sq_gradVec, hnorm0]
    norm_num
  have hdz0 : ∀ j : Fin n, dz j (cplx r) x = 0 := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖dz k (cplx r) x‖)).mp
      hsum0 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hfd0 : fderiv ℝ r x = 0 := by
    ext v
    rw [Catlin.Standard.Calculus.MeanValue.fderiv_real_apply_eq_two_re_dAt hr_diff v]
    have hd0 : dAt (cplx r) x v = 0 := by
      simp [dAt_def, hdz0]
    simp [hd0]
  exact hdr hfd0

private lemma exists_uniform_bound_on_compact {α : Type*} [Finite α] {n : ℕ}
    {K : Set (Cn n)} (hK : IsCompact K)
    (F : α → Cn n → ℂ) (hF : ∀ i, ContinuousOn (F i) K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, ∀ x ∈ K, ‖F i x‖ ≤ M := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  choose C hC using fun i => hK.exists_bound_of_continuousOn (hF i)
  refine ⟨max 1 (∑ i : α, |C i|), le_max_left _ _, fun i x hx => ?_⟩
  have h1 : ‖F i x‖ ≤ |C i| := (hC i x hx).trans (le_abs_self (C i))
  have h2 : |C i| ≤ ∑ j : α, |C j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
  exact (h1.trans h2).trans (le_max_right _ _)

private lemma exists_collar_bounds {n : ℕ} (S : Setting n) {R : ℝ} (hR : 0 ≤ R)
    (hK_sub : Metric.closedBall S.z₀ R ⊆ S.U₀) :
    ∃ γ₁ C₂ : ℝ, 0 < γ₁ ∧ 1 ≤ C₂ ∧
      (∀ x ∈ Metric.closedBall S.z₀ R, γ₁ ≤ ‖gradVec S.r x‖) ∧
      (∀ x ∈ Metric.closedBall S.z₀ R, ∀ s t : Cn n,
        ‖hessian S.r x s t‖ ≤ C₂ * ‖s‖ * ‖t‖) ∧
      (∀ x ∈ Metric.closedBall S.z₀ R, ∀ y ∈ Metric.closedBall S.z₀ R, ∀ t : Cn n,
        ‖dReal S.r x t - dReal S.r y t‖ ≤ C₂ * ‖x - y‖ * ‖t‖) ∧
      (∀ x ∈ Metric.closedBall S.z₀ R, ∀ y ∈ Metric.closedBall S.z₀ R, ∀ s t : Cn n,
        ‖hessian S.r x s t - hessian S.r y s t‖ ≤ C₂ * ‖x - y‖ * ‖s‖ * ‖t‖) := by
  let K : Set (Cn n) := Metric.closedBall S.z₀ R
  let φ : Cn n → ℂ := cplx S.r
  have hφ : ContDiffOn ℝ ∞ φ S.U₀ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn S.smooth_r
  have hdz₁ : ∀ a : Fin n, ContDiffOn ℝ ∞ (dz a φ) S.U₀ := fun a => hφ.dz S.isOpen_U₀ a
  have hdzbar₁ : ∀ b : Fin n, ContDiffOn ℝ ∞ (dzbar b φ) S.U₀ := fun b => hφ.dzbar S.isOpen_U₀ b
  have hdz_dzbar : ∀ a b : Fin n, ContDiffOn ℝ ∞ (dz a (dzbar b φ)) S.U₀ :=
    fun a b => (hdzbar₁ b).dz S.isOpen_U₀ a
  have hK_cpt : IsCompact K := isCompact_closedBall S.z₀ R
  have hK_ne : K.Nonempty := ⟨S.z₀, Metric.mem_closedBall_self hR⟩
  have hK_conv : Convex ℝ K := convex_closedBall S.z₀ R
  have hnorm_cont : ContinuousOn (fun x => ∑ j : Fin n, ‖dz j φ x‖ ^ 2) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ((hdz₁ j).continuousOn.mono hK_sub).norm.pow 2
  obtain ⟨x_min, hx_min, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hnorm_cont
  have hx_min_U₀ : x_min ∈ S.U₀ := hK_sub hx_min
  have hr_diff_min : DifferentiableAt ℝ S.r x_min :=
    (S.smooth_r.differentiableOn (by simp)).differentiableAt (S.isOpen_U₀.mem_nhds hx_min_U₀)
  have hγ₁_pos : 0 < ‖gradVec S.r x_min‖ :=
    gradVec_norm_pos hr_diff_min (S.dr_ne hx_min_U₀)
  let γ₁ : ℝ := ‖gradVec S.r x_min‖
  have hγ₁_le : ∀ x ∈ K, γ₁ ≤ ‖gradVec S.r x‖ := by
    intro x hx
    have hsq : γ₁ ^ 2 ≤ ‖gradVec S.r x‖ ^ 2 := by
      dsimp [γ₁]
      rw [norm_sq_gradVec, norm_sq_gradVec]
      exact hmin hx
    have hγ₁_nn : 0 ≤ γ₁ := hγ₁_pos.le
    rw [← abs_of_nonneg hγ₁_nn, ← abs_of_nonneg (norm_nonneg (gradVec S.r x)), ← sq_le_sq]
    exact hsq
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_uniform_bound_on_compact hK_cpt
    (fun (p : Fin n × Fin n) x => dz p.1 (dzbar p.2 φ) x)
    (fun p => (hdz_dzbar p.1 p.2).continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂_ge, hM₂⟩ := exists_uniform_bound_on_compact hK_cpt
    (fun (p : Fin n × Fin n) x => dz p.1 (dz p.2 φ) x)
    (fun p => ((hdz₁ p.2).dz S.isOpen_U₀ p.1).continuousOn.mono hK_sub)
  obtain ⟨M₃, hM₃_ge, hM₃⟩ := exists_uniform_bound_on_compact hK_cpt
    (fun (p : Fin n × Fin n) x => dzbar p.1 (dz p.2 φ) x)
    (fun p => ((hdz₁ p.2).dzbar S.isOpen_U₀ p.1).continuousOn.mono hK_sub)
  obtain ⟨M₄, hM₄_ge, hM₄⟩ := exists_uniform_bound_on_compact hK_cpt
    (fun (p : Fin n × Fin n × Fin n) x => dz p.1 (dz p.2.1 (dzbar p.2.2 φ)) x)
    (fun p => ((hdz_dzbar p.2.1 p.2.2).dz S.isOpen_U₀ p.1).continuousOn.mono hK_sub)
  obtain ⟨M₅, hM₅_ge, hM₅⟩ := exists_uniform_bound_on_compact hK_cpt
    (fun (p : Fin n × Fin n × Fin n) x => dzbar p.1 (dz p.2.1 (dzbar p.2.2 φ)) x)
    (fun p => ((hdz_dzbar p.2.1 p.2.2).dzbar S.isOpen_U₀ p.1).continuousOn.mono hK_sub)
  let M : ℝ := max M₁ (max M₂ (max M₃ (max M₄ M₅)))
  have hM_ge : 1 ≤ M := hM₁_ge.trans (le_max_left _ _)
  have hM_nonneg : 0 ≤ M := by linarith
  have hb₁ : ∀ a b : Fin n, ∀ x ∈ K, ‖dz a (dzbar b φ) x‖ ≤ M := fun a b x hx =>
    (hM₁ (a, b) x hx).trans (le_max_left _ _)
  have hb₂ : ∀ j a : Fin n, ∀ x ∈ K, ‖dz j (dz a φ) x‖ ≤ M := fun j a x hx =>
    (hM₂ (j, a) x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb₃ : ∀ j a : Fin n, ∀ x ∈ K, ‖dzbar j (dz a φ) x‖ ≤ M := fun j a x hx =>
    (hM₃ (j, a) x hx).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb₄ : ∀ j a b : Fin n, ∀ x ∈ K, ‖dz j (dz a (dzbar b φ)) x‖ ≤ M := fun j a b x hx =>
    (hM₄ (j, a, b) x hx).trans
      ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hb₅ : ∀ j a b : Fin n, ∀ x ∈ K, ‖dzbar j (dz a (dzbar b φ)) x‖ ≤ M := fun j a b x hx =>
    (hM₅ (j, a, b) x hx).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let C₂ : ℝ := max 1 (2 * (n : ℝ) * Real.sqrt n * M)
  have hC₂_ge : 1 ≤ C₂ := le_max_left _ _
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.one_le_n
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_ge
  have h2sqrt_ge : (1 : ℝ) ≤ 2 * Real.sqrt n := by linarith
  have hnM_le_C₂ : (n : ℝ) * M ≤ C₂ := by
    have h1 : (n : ℝ) * M ≤ (n : ℝ) * M * (2 * Real.sqrt n) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg n) hM_nonneg) h2sqrt_ge
    have h2 : (n : ℝ) * M * (2 * Real.sqrt n) = 2 * (n : ℝ) * Real.sqrt n * M := by ring
    exact (h1.trans_eq h2).trans (le_max_right _ _)
  have h2nM_le_C₂ : 2 * (n : ℝ) * M ≤ C₂ := by
    have h1 : 2 * (n : ℝ) * M ≤ 2 * (n : ℝ) * M * Real.sqrt n :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hM_nonneg)
        hsqrt_ge
    have h2 : 2 * (n : ℝ) * M * Real.sqrt n = 2 * (n : ℝ) * Real.sqrt n * M := by ring
    exact (h1.trans_eq h2).trans (le_max_right _ _)
  have h2nsqrtM_le_C₂ : 2 * (n : ℝ) * Real.sqrt n * M ≤ C₂ := le_max_right _ _
  refine ⟨γ₁, C₂, hγ₁_pos, hC₂_ge, hγ₁_le, ?_, ?_, ?_⟩
  · intro x hx s t
    have hlev := Catlin.Cited.meanValue_leviAt_le (fun a b => hb₁ a b x hx) s t
    change ‖hessian S.r x s t‖ ≤ (n : ℝ) * M * ‖s‖ * ‖t‖ at hlev
    exact hlev.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnM_le_C₂ (norm_nonneg s)) (norm_nonneg t))
  · intro x hx y hy t
    have hdiff_d : ∀ a : Fin n, ‖dz a φ x - dz a φ y‖ ≤ 2 * Real.sqrt n * M * ‖x - y‖ := by
      intro a
      exact Catlin.Cited.meanValue_wirtinger hK_conv
        (fun u hu => ((hdz₁ a).differentiableOn (by simp)).differentiableAt
          (S.isOpen_U₀.mem_nhds (hK_sub hu)))
        (fun j u hu => hb₂ j a u hu)
        (fun j u hu => hb₃ j a u hu)
        hx hy
    have hd := Catlin.Cited.meanValue_dAt_sub_le hdiff_d t
    change ‖dReal S.r x t - dReal S.r y t‖ ≤
      Real.sqrt n * (2 * Real.sqrt n * M * ‖x - y‖) * ‖t‖ at hd
    have hsq : Real.sqrt n * (2 * Real.sqrt n * M * ‖x - y‖) * ‖t‖ =
        (2 * (n : ℝ) * M) * ‖x - y‖ * ‖t‖ := by
      calc
        Real.sqrt n * (2 * Real.sqrt n * M * ‖x - y‖) * ‖t‖
            = 2 * (Real.sqrt n * Real.sqrt n) * M * ‖x - y‖ * ‖t‖ := by ring
        _ = (2 * (n : ℝ) * M) * ‖x - y‖ * ‖t‖ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [hsq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2nM_le_C₂ (norm_nonneg _)) (norm_nonneg t))
  · intro x hx y hy s t
    have hdiff_h : ∀ a b : Fin n,
        ‖dz a (dzbar b φ) x - dz a (dzbar b φ) y‖ ≤ 2 * Real.sqrt n * M * ‖x - y‖ := by
      intro a b
      exact Catlin.Cited.meanValue_wirtinger hK_conv
        (fun u hu => ((hdz_dzbar a b).differentiableOn (by simp)).differentiableAt
          (S.isOpen_U₀.mem_nhds (hK_sub hu)))
        (fun j u hu => hb₄ j a b u hu)
        (fun j u hu => hb₅ j a b u hu)
        hx hy
    have hl := Catlin.Cited.meanValue_leviAt_sub_le hdiff_h s t
    change ‖hessian S.r x s t - hessian S.r y s t‖ ≤
      (n : ℝ) * (2 * Real.sqrt n * M * ‖x - y‖) * ‖s‖ * ‖t‖ at hl
    have heq : (n : ℝ) * (2 * Real.sqrt n * M * ‖x - y‖) * ‖s‖ * ‖t‖ =
        (2 * (n : ℝ) * Real.sqrt n * M) * ‖x - y‖ * ‖s‖ * ‖t‖ := by ring
    rw [heq] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2nsqrtM_le_C₂ (norm_nonneg _)) (norm_nonneg s))
      (norm_nonneg t))

private lemma ortho_decomp_bounds {n : ℕ} (r : Cn n → ℝ) (p t : Cn n) {γ₁ : ℝ}
    (hγ₁_pos : 0 < γ₁) (hγ₁_le : γ₁ ≤ ‖gradVec r p‖) :
    let ν := gradVec r p
    let t_N := (dReal r p t / ((‖ν‖ ^ 2 : ℝ) : ℂ)) • ν
    let t_T := t - t_N
    dReal r p t_T = 0 ∧ ‖t_T‖ ≤ ‖t‖ ∧ ‖t_N‖ ≤ ‖t‖ ∧ ‖t_N‖ ≤ ‖dReal r p t‖ / γ₁ := by
  intro ν t_N t_T
  have hν_pos : 0 < ‖ν‖ := lt_of_lt_of_le hγ₁_pos hγ₁_le
  have hν_sq_pos : 0 < ‖ν‖ ^ 2 := sq_pos_of_pos hν_pos
  have hν_sq_ne : ((‖ν‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν_sq_pos.ne'
  have htT_tan : dReal r p t_T = 0 := by
    change dReal r p (t - (dReal r p t / ((‖ν‖ ^ 2 : ℝ) : ℂ)) • ν) = 0
    rw [sub_eq_add_neg, dReal_add_vec, ← neg_smul, dReal_smul_vec, dReal_gradVec]
    rw [neg_mul, div_mul_cancel₀ _ hν_sq_ne, add_neg_cancel]
  have hpt : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
    intro a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have horth_sum : ∑ j : Fin n, t_T j * conj (t_N j) = 0 := by
    let α : ℂ := dReal r p t / ((‖ν‖ ^ 2 : ℝ) : ℂ)
    have hterm : ∀ j : Fin n, t_T j * conj (t_N j) = conj α * (dz j (cplx r) p * t_T j) := by
      intro j
      change t_T j * conj ((α • ν) j) = _
      simp only [PiLp.smul_apply, smul_eq_mul, ν, gradVec, map_mul,
        Complex.conj_conj]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : ∑ j : Fin n, dz j (cplx r) p * t_T j = dReal r p t_T := rfl
    rw [hsum, htT_tan, mul_zero]
  have hpyth : ‖t‖ ^ 2 = ‖t_T‖ ^ 2 + ‖t_N‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ j : Fin n, t j = t_T j + t_N j := fun j => by
      dsimp [t_T]
      simp [sub_add_cancel]
    calc
      ∑ j : Fin n, ‖t j‖ ^ 2
          = ∑ j : Fin n, ‖t_T j + t_N j‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [hcoord j]
      _ = ∑ j : Fin n, (‖t_T j‖ ^ 2 + ‖t_N j‖ ^ 2 + 2 * (t_T j * conj (t_N j)).re) :=
            Finset.sum_congr rfl fun j _ => hpt (t_T j) (t_N j)
      _ = (∑ j : Fin n, ‖t_T j‖ ^ 2) + (∑ j : Fin n, ‖t_N j‖ ^ 2) +
            2 * (∑ j : Fin n, t_T j * conj (t_N j)).re := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
      _ = (∑ j : Fin n, ‖t_T j‖ ^ 2) + (∑ j : Fin n, ‖t_N j‖ ^ 2) := by
            rw [horth_sum, Complex.zero_re, mul_zero, add_zero]
  have htT_le : ‖t_T‖ ≤ ‖t‖ := by
    have hsq : ‖t_T‖ ^ 2 ≤ ‖t‖ ^ 2 := by linarith [sq_nonneg ‖t_N‖]
    rwa [← abs_of_nonneg (norm_nonneg t_T), ← abs_of_nonneg (norm_nonneg t), ← sq_le_sq]
  have htN_le : ‖t_N‖ ≤ ‖t‖ := by
    have hsq : ‖t_N‖ ^ 2 ≤ ‖t‖ ^ 2 := by linarith [sq_nonneg ‖t_T‖]
    rwa [← abs_of_nonneg (norm_nonneg t_N), ← abs_of_nonneg (norm_nonneg t), ← sq_le_sq]
  have htN_bd : ‖t_N‖ ≤ ‖dReal r p t‖ / γ₁ := by
    have hnorm : ‖t_N‖ = ‖dReal r p t‖ / ‖ν‖ := by
      dsimp [t_N]
      rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hν_sq_pos.le]
      field_simp [hν_pos.ne']
    rw [hnorm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hγ₁_pos hγ₁_le
  exact ⟨htT_tan, htT_le, htN_le, htN_bd⟩

end CollarLeviHelpers

/-- [c87:aux:W8-collar-levi] Lower bound on the complex Hessian `Hr(z; t)` in the boundary collar `closure Ω ∩ B_{ρ_π}(z₀)`. -/
theorem collarLevi {n : ℕ} (S : Setting n) {ρ_π C_π : ℝ}
    (hρ_pos : 0 < ρ_π) (hρ_le : ρ_π ≤ 1) (hC_π : 1 ≤ C_π)
    (hball : Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀)
    (hpi : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
      S.pi z ∈ frontier S.Ω ∩ Metric.ball S.z₀ (3 * ρ_π) ∧
      ‖z - S.pi z‖ ≤ C_π * |S.r z|) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π, ∀ t : Cn n,
        -C₀ * (|S.r z| * ‖t‖ ^ 2 + ‖dReal S.r z t‖ * ‖t‖) ≤
          hessianDiag S.r z t := by
  have _ := hρ_le
  have h3ρ_nonneg : 0 ≤ 3 * ρ_π := by linarith
  have hK_sub : Metric.closedBall S.z₀ (3 * ρ_π) ⊆ S.U₀ := by
    intro x hx
    exact hball (Metric.closedBall_subset_closedBall (by linarith) hx)
  obtain ⟨γ₁, C₂, hγ₁_pos, hC₂_ge, hγ₁_le, hH_bd, hd_lip, hH_lip⟩ :=
    exists_collar_bounds S h3ρ_nonneg hK_sub
  let C₀ : ℝ := max 1 (3 * C₂ / γ₁ + 3 * C₂ ^ 2 * C_π / γ₁ + C₂ * C_π)
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro z hz t
  have hz_mem_K : z ∈ Metric.closedBall S.z₀ (3 * ρ_π) := by
    have hz_lt : dist z S.z₀ < ρ_π := Metric.mem_ball.mp hz.2
    exact Metric.mem_closedBall.mpr (by linarith)
  obtain ⟨⟨hp_front, hp_ball⟩, hzp_le⟩ := hpi z hz
  let p : Cn n := S.pi z
  have hp_mem_K : p ∈ Metric.closedBall S.z₀ (3 * ρ_π) :=
    Metric.ball_subset_closedBall hp_ball
  have hp_mem_U₀ : p ∈ S.U₀ := hK_sub hp_mem_K
  obtain ⟨htT_tan, htT_le, htN_le, htN_bd⟩ :=
    ortho_decomp_bounds S.r p t hγ₁_pos (hγ₁_le p hp_mem_K)
  let ν := gradVec S.r p
  let t_N := (dReal S.r p t / ((‖ν‖ ^ 2 : ℝ) : ℂ)) • ν
  let t_T := t - t_N
  have hp_psc : 0 ≤ hessianDiag S.r p t_T :=
    (leviPscOn_iff_frontier S.isDefiningOn).mp S.leviPscOn p ⟨hp_front, hp_mem_U₀⟩ t_T htT_tan
  have ht_decomp : t = t_T + t_N := by
    dsimp [t_T]
    abel
  have hH_split : hessianDiag S.r p t =
      hessianDiag S.r p t_T + (hessian S.r p t_T t_N).re +
        (hessian S.r p t_N t_T).re + hessianDiag S.r p t_N := by
    unfold hessianDiag
    conv_lhs => rw [ht_decomp]
    change (hessian S.r p (t_T + t_N) (t_T + t_N)).re = _
    rw [hessian_add_left, hessian_add_right, hessian_add_right]
    simp only [Complex.add_re]
    ring
  have hC₂_nonneg : 0 ≤ C₂ := by linarith
  have hTN_bd : -((C₂ * ‖t‖) * ‖t_N‖) ≤ (hessian S.r p t_T t_N).re := by
    have h1 : |(hessian S.r p t_T t_N).re| ≤ ‖hessian S.r p t_T t_N‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖hessian S.r p t_T t_N‖ ≤ C₂ * ‖t_T‖ * ‖t_N‖ := hH_bd p hp_mem_K t_T t_N
    have h3 : C₂ * ‖t_T‖ * ‖t_N‖ ≤ (C₂ * ‖t‖) * ‖t_N‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT_le hC₂_nonneg) (norm_nonneg _)
    exact neg_le_of_abs_le (h1.trans (h2.trans h3))
  have hNT_bd : -((C₂ * ‖t‖) * ‖t_N‖) ≤ (hessian S.r p t_N t_T).re := by
    have h1 : |(hessian S.r p t_N t_T).re| ≤ ‖hessian S.r p t_N t_T‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖hessian S.r p t_N t_T‖ ≤ C₂ * ‖t_N‖ * ‖t_T‖ := hH_bd p hp_mem_K t_N t_T
    have h3 : C₂ * ‖t_N‖ * ‖t_T‖ ≤ (C₂ * ‖t‖) * ‖t_N‖ := by
      have hmul : C₂ * ‖t_N‖ * ‖t_T‖ = (C₂ * ‖t_T‖) * ‖t_N‖ := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT_le hC₂_nonneg) (norm_nonneg _)
    exact neg_le_of_abs_le (h1.trans (h2.trans h3))
  have hNN_bd : -((C₂ * ‖t‖) * ‖t_N‖) ≤ hessianDiag S.r p t_N := by
    have h1 : |hessianDiag S.r p t_N| ≤ ‖hessian S.r p t_N t_N‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖hessian S.r p t_N t_N‖ ≤ C₂ * ‖t_N‖ * ‖t_N‖ := hH_bd p hp_mem_K t_N t_N
    have h3 : C₂ * ‖t_N‖ * ‖t_N‖ ≤ (C₂ * ‖t‖) * ‖t_N‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htN_le hC₂_nonneg) (norm_nonneg _)
    exact neg_le_of_abs_le (h1.trans (h2.trans h3))
  have hHp_lb1 : -(3 * C₂ * ‖t‖ * ‖t_N‖) ≤ hessianDiag S.r p t := by
    linarith [hH_split, hp_psc, hTN_bd, hNT_bd, hNN_bd]
  have hdp_le : ‖dReal S.r p t‖ ≤ ‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖ := by
    have htri : ‖dReal S.r p t‖ ≤ ‖dReal S.r z t‖ + ‖dReal S.r p t - dReal S.r z t‖ := by
      calc ‖dReal S.r p t‖
          = ‖dReal S.r z t + (dReal S.r p t - dReal S.r z t)‖ := by congr 1; abel
        _ ≤ ‖dReal S.r z t‖ + ‖dReal S.r p t - dReal S.r z t‖ := norm_add_le _ _
    have hdiff : ‖dReal S.r p t - dReal S.r z t‖ ≤ C₂ * C_π * |S.r z| * ‖t‖ := by
      have h1 : ‖dReal S.r p t - dReal S.r z t‖ ≤ C₂ * ‖p - z‖ * ‖t‖ :=
        hd_lip p hp_mem_K z hz_mem_K t
      have h2 : ‖p - z‖ ≤ C_π * |S.r z| := by
        rw [norm_sub_rev]
        exact hzp_le
      have h3 : C₂ * ‖p - z‖ * ‖t‖ ≤ C₂ * (C_π * |S.r z|) * ‖t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₂_nonneg) (norm_nonneg t)
      linarith
    linarith
  have hHp_lb2 : -(3 * C₂ / γ₁ * ‖dReal S.r z t‖ * ‖t‖ +
      3 * C₂ ^ 2 * C_π / γ₁ * |S.r z| * ‖t‖ ^ 2) ≤ hessianDiag S.r p t := by
    have hcoeff_nonneg : 0 ≤ 3 * C₂ / γ₁ := by positivity
    have hmul_t : 3 * C₂ * ‖t‖ * ‖t_N‖ ≤
        3 * C₂ / γ₁ * (‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖) * ‖t‖ := by
      have h1 : 3 * C₂ * ‖t‖ * ‖t_N‖ ≤ 3 * C₂ * ‖t‖ * (‖dReal S.r p t‖ / γ₁) :=
        mul_le_mul_of_nonneg_left htN_bd (mul_nonneg (mul_nonneg (by norm_num) hC₂_nonneg) (norm_nonneg t))
      have h2 : 3 * C₂ * ‖t‖ * (‖dReal S.r p t‖ / γ₁) = (3 * C₂ / γ₁ * ‖dReal S.r p t‖) * ‖t‖ := by
        ring
      have h3 : (3 * C₂ / γ₁ * ‖dReal S.r p t‖) * ‖t‖ ≤
          (3 * C₂ / γ₁ * (‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖)) * ‖t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp_le hcoeff_nonneg) (norm_nonneg t)
      have h4 : (3 * C₂ / γ₁ * (‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖)) * ‖t‖ =
          3 * C₂ / γ₁ * (‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖) * ‖t‖ := by ring
      exact h1.trans (h2.symm ▸ (h3.trans_eq h4))
    have hexp : 3 * C₂ / γ₁ * (‖dReal S.r z t‖ + C₂ * C_π * |S.r z| * ‖t‖) * ‖t‖ =
        3 * C₂ / γ₁ * ‖dReal S.r z t‖ * ‖t‖ + 3 * C₂ ^ 2 * C_π / γ₁ * |S.r z| * ‖t‖ ^ 2 := by
      ring
    linarith
  have hHz_Hp : hessianDiag S.r p t - hessianDiag S.r z t ≤ C₂ * C_π * |S.r z| * ‖t‖ ^ 2 := by
    have h1 : hessianDiag S.r p t - hessianDiag S.r z t =
        (hessian S.r p t t - hessian S.r z t t).re := by
      unfold hessianDiag
      rw [Complex.sub_re]
    have h2 : |(hessian S.r p t t - hessian S.r z t t).re| ≤
        ‖hessian S.r p t t - hessian S.r z t t‖ :=
      Complex.abs_re_le_norm _
    have h3 : ‖hessian S.r p t t - hessian S.r z t t‖ ≤ C₂ * ‖p - z‖ * ‖t‖ * ‖t‖ :=
      hH_lip p hp_mem_K z hz_mem_K t t
    have h4 : C₂ * ‖p - z‖ * ‖t‖ * ‖t‖ ≤ C₂ * (C_π * |S.r z|) * ‖t‖ * ‖t‖ := by
      have hpz : ‖p - z‖ ≤ C_π * |S.r z| := by
        rw [norm_sub_rev]
        exact hzp_le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpz hC₂_nonneg) (norm_nonneg t))
        (norm_nonneg t)
    have h5 : C₂ * (C_π * |S.r z|) * ‖t‖ * ‖t‖ = C₂ * C_π * |S.r z| * ‖t‖ ^ 2 := by ring
    linarith [le_abs_self (hessian S.r p t t - hessian S.r z t t).re]
  have ha_le : 3 * C₂ / γ₁ ≤ C₀ := by
    have h1 : 0 ≤ 3 * C₂ ^ 2 * C_π / γ₁ := by positivity
    have h2 : 0 ≤ C₂ * C_π := by positivity
    exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl h1) h2).trans (le_max_right _ _)
  have hb_le : 3 * C₂ ^ 2 * C_π / γ₁ + C₂ * C_π ≤ C₀ := by
    have h1 : 0 ≤ 3 * C₂ / γ₁ := by positivity
    have h2 : 3 * C₂ ^ 2 * C_π / γ₁ + C₂ * C_π ≤
        3 * C₂ / γ₁ + 3 * C₂ ^ 2 * C_π / γ₁ + C₂ * C_π := by linarith
    exact h2.trans (le_max_right _ _)
  have hterm1 : (3 * C₂ ^ 2 * C_π / γ₁ + C₂ * C_π) * (|S.r z| * ‖t‖ ^ 2) ≤
      C₀ * (|S.r z| * ‖t‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hb_le (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hterm2 : (3 * C₂ / γ₁) * (‖dReal S.r z t‖ * ‖t‖) ≤
      C₀ * (‖dReal S.r z t‖ * ‖t‖) :=
    mul_le_mul_of_nonneg_right ha_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith

end Catlin.C87.W8
