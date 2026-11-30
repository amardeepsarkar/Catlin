import Catlin.C87.W7a3.ScaledJet
import Catlin.C87.W7a3.ScaledJetCalculus
import Catlin.Cited.DetLeibniz
import Catlin.Cited.SmoothReciprocal

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87

private theorem fin_prod_mem_scaledJet {n N : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ (k : ℕ) (f : Fin k → Cn n → ℂ),
      (∀ ρ : Fin k, f ρ ∈ ScaledJet d N 1 K) →
      (fun z => ∏ ρ : Fin k, f ρ z) ∈ ScaledJet d N 1 ((2 : ℝ) ^ (N * (k - 1)) * K ^ k)
  | 0, f, _ => by
    simp only [Nat.zero_sub, mul_zero, pow_zero, one_mul, Fintype.prod_empty]
    exact ScaledJet.const_mem hd.nonneg N (by norm_num) (1 : ℂ) (by norm_num)
  | k + 1, f, hf => by
    cases k with
    | zero =>
      have hprod : (fun z => ∏ ρ : Fin 1, f ρ z) = f 0 := by
        funext z
        exact Fin.prod_univ_one (fun ρ => f ρ z)
      rw [hprod]
      simpa using hf 0
    | succ k' =>
      have hprod : (fun z => ∏ ρ : Fin (k' + 2), f ρ z) =
          (f 0) * (fun z => ∏ ρ : Fin (k' + 1), f ρ.succ z) := by
        funext z
        exact Fin.prod_univ_succ (fun ρ => f ρ z)
      have htail : (fun z => ∏ ρ : Fin (k' + 1), f ρ.succ z) ∈
          ScaledJet d N 1 ((2 : ℝ) ^ (N * k') * K ^ (k' + 1)) := by
        simpa using fin_prod_mem_scaledJet hd hK (k' + 1) (fun ρ => f ρ.succ) (fun ρ => hf ρ.succ)
      have hmul := (scaledJetCalculus hd N one_pos one_pos hK (by positivity)).2.2.2.1
        (hf 0) htail
      have heq : (2 : ℝ) ^ N * K * ((2 : ℝ) ^ (N * k') * K ^ (k' + 1)) =
          (2 : ℝ) ^ (N * (k' + 1)) * K ^ (k' + 2) := by
        have hp2 : (2 : ℝ) ^ N * (2 : ℝ) ^ (N * k') = (2 : ℝ) ^ (N * (k' + 1)) := by
          rw [← pow_add, Nat.mul_succ, add_comm]
        have hpK : K * K ^ (k' + 1) = K ^ (k' + 2) := by
          calc K * K ^ (k' + 1) = K ^ 1 * K ^ (k' + 1) := by rw [pow_one]
            _ = K ^ (1 + (k' + 1)) := by rw [← pow_add]
            _ = K ^ (k' + 2) := by congr 1; omega
        calc (2 : ℝ) ^ N * K * ((2 : ℝ) ^ (N * k') * K ^ (k' + 1))
            = ((2 : ℝ) ^ N * (2 : ℝ) ^ (N * k')) * (K * K ^ (k' + 1)) := by ring
          _ = (2 : ℝ) ^ (N * (k' + 1)) * K ^ (k' + 2) := by rw [hp2, hpK]
      rw [hprod]
      simpa [heq] using hmul

private theorem finset_sum_mem_scaledJet {n N : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Cn n → ℂ)
    (hg : ∀ i ∈ s, g i ∈ ScaledJet d N A C) :
    (fun z => ∑ i ∈ s, g i z) ∈ ScaledJet d N A ((s.card : ℝ) * C) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ScaledJet.zero_mem hd.nonneg N (by simp)
  | @insert a s ha ih =>
    have hsum : (fun z => ∑ i ∈ insert a s, g i z) =
        g a + (fun z => ∑ i ∈ s, g i z) := by
      funext z
      exact Finset.sum_insert ha
    have hga := hg a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hadd := ((scaledJetCalculus hd N hA hA hC (by positivity)).2.1
      (1 : ℂ) hga hs).1
    have hcard : C + (s.card : ℝ) * C = ((insert a s).card : ℝ) * C := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      ring
    rw [hsum, ← hcard]
    exact hadd

private theorem det_mem_scaledJet {n N : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (M : Cn n → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ ρ l : Fin m, (fun z => M z ρ l) ∈ ScaledJet d N 1 K) :
    (fun z => (M z).det) ∈
      ScaledJet d N 1 ((m.factorial : ℝ) * (2 : ℝ) ^ (N * (m - 1)) * K ^ m) := by
  have hdet_eq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ ρ : Fin m, M z ρ (σ ρ) := by
    funext z
    rw [Catlin.Cited.detLeibniz.1 (M z)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  let C : ℝ := (2 : ℝ) ^ (N * (m - 1)) * K ^ m
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      (fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ ρ : Fin m, M z ρ (σ ρ)) ∈
        ScaledJet d N 1 C := by
    intro σ _
    have hprod := fin_prod_mem_scaledJet hd hK m (fun ρ z => M z ρ (σ ρ)) (fun ρ => hM ρ (σ ρ))
    have hsmul := ((scaledJetCalculus hd N one_pos one_pos hC hC).2.1
      ((Equiv.Perm.sign σ : ℤ) : ℂ) hprod hprod).2
    have hnorm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hnorm, one_mul] at hsmul
    exact hsmul
  have hsum := finset_sum_mem_scaledJet hd one_pos hC Finset.univ
    (fun σ z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ ρ : Fin m, M z ρ (σ ρ)) hterm
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin m))).card : ℝ) * C =
      (m.factorial : ℝ) * (2 : ℝ) ^ (N * (m - 1)) * K ^ m := by
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, C]
    ring
  rw [hdet_eq, ← hcard]
  exact hsum

private theorem adjugate_mem_scaledJet {n N : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (M : Cn n → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ ρ l : Fin m, (fun z => M z ρ l) ∈ ScaledJet d N 1 K) (l ρ : Fin m) :
    (fun z => (M z).adjugate l ρ) ∈
      ScaledJet d N 1 (max 1 (((m - 1).factorial : ℝ) * (2 : ℝ) ^ (N * (m - 2)) * K ^ (m - 1))) := by
  cases m with
  | zero => exact Fin.elim0 l
  | succ m' =>
    have hadj_eq : (fun z => (M z).adjugate l ρ) =
        fun z => (-1 : ℂ) ^ (l.val + ρ.val) *
          ((M z).submatrix ρ.succAbove l.succAbove).det := by
      funext z
      exact Catlin.Cited.detLeibniz.2.2.1 (M z) l ρ
    have hsub : (fun z => ((M z).submatrix ρ.succAbove l.succAbove).det) ∈
        ScaledJet d N 1 ((m'.factorial : ℝ) * (2 : ℝ) ^ (N * (m' - 1)) * K ^ m') :=
      det_mem_scaledJet hd hK m'
        (fun z => (M z).submatrix ρ.succAbove l.succAbove)
        (fun r s => hM (ρ.succAbove r) (l.succAbove s))
    have hC_nn : 0 ≤ (m'.factorial : ℝ) * (2 : ℝ) ^ (N * (m' - 1)) * K ^ m' := by positivity
    have hmul := ((scaledJetCalculus hd N one_pos one_pos hC_nn hC_nn).2.1
      ((-1 : ℂ) ^ (l.val + ρ.val)) hsub hsub).2
    have hnorm : ‖(-1 : ℂ) ^ (l.val + ρ.val)‖ *
        ((m'.factorial : ℝ) * (2 : ℝ) ^ (N * (m' - 1)) * K ^ m') =
        (m'.factorial : ℝ) * (2 : ℝ) ^ (N * (m' - 1)) * K ^ m' := by
      simp [norm_pow]
    rw [hnorm] at hmul
    have hle : (m'.factorial : ℝ) * (2 : ℝ) ^ (N * (m' - 1)) * K ^ m' ≤
        max 1 ((((m' + 1 - 1).factorial : ℝ) * (2 : ℝ) ^ (N * (m' + 1 - 2)) * K ^ (m' + 1 - 1))) := by
      have hm1 : m' + 1 - 1 = m' := by omega
      have hm2 : m' + 1 - 2 = m' - 1 := by omega
      rw [hm1, hm2]
      exact le_max_right _ _
    rw [hadj_eq]
    exact (scaledJetCalculus hd N one_pos one_pos hC_nn hC_nn).1.1 le_rfl le_rfl hle hmul

private theorem contDiffOn_det {n m : ℕ} {U : Set (Cn n)}
    (M : Cn n → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ ρ l : Fin m, ContDiffOn ℝ ∞ (fun z => M z ρ l) U) :
    ContDiffOn ℝ ∞ (fun z => (M z).det) U := by
  have hdet_eq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ ρ : Fin m, M z ρ (σ ρ) := by
    funext z
    rw [Catlin.Cited.detLeibniz.1 (M z)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ => ?_
  refine contDiffOn_const.mul ?_
  exact contDiffOn_prod fun ρ _ => hM ρ (σ ρ)

private theorem contDiffOn_adjugate {n m : ℕ} {U : Set (Cn n)}
    (M : Cn n → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ ρ l : Fin m, ContDiffOn ℝ ∞ (fun z => M z ρ l) U) (l ρ : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (M z).adjugate l ρ) U := by
  cases m with
  | zero => exact Fin.elim0 l
  | succ m' =>
    have hadj_eq : (fun z => (M z).adjugate l ρ) =
        fun z => (-1 : ℂ) ^ (l.val + ρ.val) *
          ((M z).submatrix ρ.succAbove l.succAbove).det := by
      funext z
      exact Catlin.Cited.detLeibniz.2.2.1 (M z) l ρ
    rw [hadj_eq]
    exact contDiffOn_const.mul
      (contDiffOn_det (fun z => (M z).submatrix ρ.succAbove l.succAbove)
        (fun r s => hM (ρ.succAbove r) (l.succAbove s)))

/-- [c87:aux:W7a-jet-inverse] Local invertibility, smoothness of inverse entries, and scaled jet bounds `(G⁻¹)_{lρ} ∈ 𝓙^N_d(e_l / e_ρ; K^{inv}(m, N, K, c))` for an `m × m` matrix of smooth functions with `G_{ρl} ∈ 𝓙^N_d(e_ρ / e_l; K)` and `‖det G(0)‖ ≥ c > 0`. -/
theorem scaledMatrixInverse (m N : ℕ) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ K_inv : ℝ, 0 ≤ K_inv ∧
      ∀ ⦃n : ℕ⦄ {d : Fin n → ℝ}, IsScaleVec d →
      ∀ {e : Fin m → ℝ}, (∀ ρ : Fin m, 0 < e ρ) →
      ∀ (G : Cn n → Matrix (Fin m) (Fin m) ℂ),
        (∀ ρ l : Fin m, (fun z => G z ρ l) ∈ ScaledJet d N (e ρ / e l) K) →
        c ≤ ‖(G 0).det‖ →
        (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
          (∀ z ∈ U, IsUnit (G z)) ∧
          (∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ l ρ) U)) ∧
        (∀ l ρ : Fin m, (fun z => (G z)⁻¹ l ρ) ∈ ScaledJet d N (e l / e ρ) K_inv) := by
  let K_det : ℝ := (m.factorial : ℝ) * (2 : ℝ) ^ (N * (m - 1)) * K ^ m
  let K_cof : ℝ := max 1 (((m - 1).factorial : ℝ) * (2 : ℝ) ^ (N * (m - 2)) * K ^ (m - 1))
  let K_rec : ℕ → ℝ := fun j =>
    Nat.rec (1 / c) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K_det * prev / c)) j
  let K_inv : ℝ := (2 : ℝ) ^ N * K_cof * K_rec N
  have hK_det_nn : 0 ≤ K_det := by positivity
  have hK_cof_nn : 0 ≤ K_cof := le_trans zero_le_one (le_max_left _ _)
  have hK_rec_pos : ∀ j : ℕ, 0 < K_rec j := by
    intro j
    induction j with
    | zero => exact one_div_pos.mpr hc
    | succ k ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  have hK_inv_nn : 0 ≤ K_inv := mul_nonneg (mul_nonneg (by positivity) hK_cof_nn) (hK_rec_pos N).le
  refine ⟨K_inv, hK_inv_nn, fun {n} {d} hd {e} he G hG hdet0 => ?_⟩
  let eC : Fin m → ℂ := fun ρ => (e ρ : ℂ)
  let Gtilde : Cn n → Matrix (Fin m) (Fin m) ℂ :=
    fun z => Matrix.of fun ρ l => (eC l / eC ρ) * G z ρ l
  -- Step 1: Rescaled matrix G̃_{ρl} = (e_l / e_ρ) G_{ρl} ∈ 𝓙^N_d(1; K) and det G̃ = det G
  have step1 :
      (∀ ρ l : Fin m, (fun z => Gtilde z ρ l) ∈ ScaledJet d N 1 K) ∧
      (∀ z : Cn n, (Gtilde z).det = (G z).det) := by
    have heC : ∀ ρ : Fin m, eC ρ ≠ 0 := fun ρ => Complex.ofReal_ne_zero.mpr (he ρ).ne'
    refine ⟨fun ρ l => ?_, fun z => ?_⟩
    · have hA1 : 0 < e ρ / e l := div_pos (he ρ) (he l)
      have hres := (scaledJetCalculus hd N one_pos one_pos hK hK).1.2 hA1
      have hG_scaled : (fun z => G z ρ l) ∈ ScaledJet d N 1 ((e ρ / e l) * K) := by
        have hmem : (fun z => G z ρ l) ∈ ScaledJet d N ((e ρ / e l) * 1) K := by
          simpa using hG ρ l
        rwa [hres] at hmem
      have hK_scaled_nn : 0 ≤ (e ρ / e l) * K := mul_nonneg hA1.le hK
      have hmul := ((scaledJetCalculus hd N one_pos one_pos hK_scaled_nn hK_scaled_nn).2.1
        (eC l / eC ρ) hG_scaled hG_scaled).2
      have hnorm : ‖eC l / eC ρ‖ * ((e ρ / e l) * K) = K := by
        have hpos : 0 < e l / e ρ := div_pos (he l) (he ρ)
        have heC_eq : eC l / eC ρ = ((e l / e ρ : ℝ) : ℂ) := by
          simp [eC, Complex.ofReal_div]
        rw [heC_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        have hne_ρ : e ρ ≠ 0 := (he ρ).ne'
        have hne_l : e l ≠ 0 := (he l).ne'
        field_simp [hne_ρ, hne_l]
      rw [hnorm] at hmul
      exact hmul
    · exact Catlin.Cited.detLeibniz_det_scale_div (G z) heC
  -- Step 2: Leibniz formula bounds det G̃ ∈ 𝓙^N_d(1; K_det) and (adj G̃)_{lρ} ∈ 𝓙^N_d(1; K_cof)
  have step2 :
      (fun z => (Gtilde z).det) ∈ ScaledJet d N 1 K_det ∧
      (∀ l ρ : Fin m, (fun z => (Gtilde z).adjugate l ρ) ∈ ScaledJet d N 1 K_cof) :=
    ⟨det_mem_scaledJet hd hK m Gtilde step1.1,
     fun l ρ => adjugate_mem_scaledJet hd hK m Gtilde step1.1 l ρ⟩
  -- Step 3: Nonvanishing neighborhood U where entries/cofactors are smooth, det G̃ ≠ 0, and 1 / det G̃ ∈ 𝓙^N_d(1; K_rec N)
  have step3 :
      (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
        (∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (Gtilde z).adjugate l ρ) U) ∧
        (∀ z ∈ U, (Gtilde z).det ≠ 0) ∧
        ContDiffOn ℝ ∞ (1 / fun z => (Gtilde z).det) U) ∧
      (1 / fun z => (Gtilde z).det) ∈ ScaledJet d N 1 (K_rec N) := by
    have hV_ex : ∀ p : Fin m × Fin m,
        ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ∞ (fun z => Gtilde z p.1 p.2) V :=
      fun p => (step1.1 p.1 p.2).1
    choose V hV_open h0V hV_cd using hV_ex
    let U₀ : Set (Cn n) := ⋂ p : Fin m × Fin m, V p
    have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hV_open
    have h0U₀ : (0 : Cn n) ∈ U₀ := Set.mem_iInter.mpr h0V
    have hGtilde_cd_U₀ : ∀ ρ l : Fin m, ContDiffOn ℝ ∞ (fun z => Gtilde z ρ l) U₀ :=
      fun ρ l => (hV_cd (ρ, l)).mono (Set.iInter_subset V (ρ, l))
    have hdet_cd_U₀ : ContDiffOn ℝ ∞ (fun z => (Gtilde z).det) U₀ :=
      contDiffOn_det Gtilde hGtilde_cd_U₀
    have hdet0_ge : c * 1 ≤ ‖(Gtilde 0).det‖ := by
      simpa [step1.2 0] using hdet0
    have hdet0_ne : (Gtilde 0).det ≠ 0 := by
      intro hz
      have hle : c * 1 ≤ 0 := by simpa [hz] using hdet0_ge
      linarith
    obtain ⟨U, hU_open, h0U, hUU₀, hne, hinv_cd⟩ :=
      Catlin.Cited.smoothReciprocal hU₀_open hdet_cd_U₀ h0U₀ hdet0_ne
    have hadj_cd_U : ∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (Gtilde z).adjugate l ρ) U :=
      fun l ρ => contDiffOn_adjugate Gtilde (fun r s => (hGtilde_cd_U₀ r s).mono hUU₀) l ρ
    have hrec_jet := ((scaledJetCalculus hd N one_pos one_pos hK_det_nn hK_det_nn).2.2.2.2.2.2
      hc step2.1 hdet0_ge).2
    have hrec_jet' : (1 / fun z => (Gtilde z).det) ∈ ScaledJet d N 1 (K_rec N) := by
      simpa [K_rec] using hrec_jet
    exact ⟨⟨U, hU_open, h0U, hadj_cd_U, hne, hinv_cd⟩, hrec_jet'⟩
  -- Step 4: Cramer/adjugate formula gives smoothness of G̃⁻¹ and (G̃⁻¹)_{lρ} ∈ 𝓙^N_d(1; K_inv)
  have step4 :
      (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
        (∀ z ∈ U, IsUnit (Gtilde z)) ∧
        (∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (Gtilde z)⁻¹ l ρ) U)) ∧
      (∀ l ρ : Fin m, (fun z => (Gtilde z)⁻¹ l ρ) ∈ ScaledJet d N 1 K_inv) := by
    obtain ⟨⟨U, hU_open, h0U, hadj_cd, hne, hinv_cd⟩, hrec_jet⟩ := step3
    have hinv_eq : ∀ l ρ : Fin m, (fun z => (Gtilde z)⁻¹ l ρ) =
        (fun z => (Gtilde z).adjugate l ρ) * (1 / fun z => (Gtilde z).det) := by
      intro l ρ
      funext z
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      simp [Pi.mul_apply, one_div, mul_comm]
    refine ⟨⟨U, hU_open, h0U, fun z hz => ?_, fun l ρ => ?_⟩, fun l ρ => ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact hne z hz
    · rw [hinv_eq l ρ]
      exact (hadj_cd l ρ).mul hinv_cd
    · rw [hinv_eq l ρ]
      have hmul := (scaledJetCalculus hd N one_pos one_pos hK_cof_nn (hK_rec_pos N).le).2.2.2.1
        (step2.2 l ρ) hrec_jet
      simpa [K_inv] using hmul
  -- Step 5: Recover G⁻¹ = E G̃⁻¹ E⁻¹ and (G⁻¹)_{lρ} = (e_l / e_ρ) (G̃⁻¹)_{lρ} ∈ 𝓙^N_d(e_l / e_ρ; K_inv)
  have step5 :
      (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧
        (∀ z ∈ U, IsUnit (G z)) ∧
        (∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ l ρ) U)) ∧
      (∀ l ρ : Fin m, (fun z => (G z)⁻¹ l ρ) ∈ ScaledJet d N (e l / e ρ) K_inv) := by
    have heC : ∀ ρ : Fin m, eC ρ ≠ 0 := fun ρ => Complex.ofReal_ne_zero.mpr (he ρ).ne'
    have hinv_recov : ∀ l ρ : Fin m, (fun z => (G z)⁻¹ l ρ) =
        fun z => (eC l / eC ρ) * (Gtilde z)⁻¹ l ρ := by
      intro l ρ
      funext z
      exact Catlin.Cited.detLeibniz_inv_apply_scale_div (G z) heC l ρ
    obtain ⟨⟨U, hU_open, h0U, hunit_tilde, hcd_tilde⟩, hjet_tilde⟩ := step4
    refine ⟨⟨U, hU_open, h0U, fun z hz => ?_, fun l ρ => ?_⟩, fun l ρ => ?_⟩
    · have hdet_tilde_ne : (Gtilde z).det ≠ 0 := by
        have hu := hunit_tilde z hz
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
        exact hu
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← step1.2 z]
      exact hdet_tilde_ne
    · rw [hinv_recov l ρ]
      exact contDiffOn_const.mul (hcd_tilde l ρ)
    · rw [hinv_recov l ρ]
      have hA_pos : 0 < e l / e ρ := div_pos (he l) (he ρ)
      have hmul := ((scaledJetCalculus hd N one_pos one_pos hK_inv_nn hK_inv_nn).2.1
        (eC l / eC ρ) (hjet_tilde l ρ) (hjet_tilde l ρ)).2
      have heC_eq : eC l / eC ρ = ((e l / e ρ : ℝ) : ℂ) := by
        simp [eC, Complex.ofReal_div]
      have hnorm : ‖eC l / eC ρ‖ = e l / e ρ := by
        rw [heC_eq, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
      rw [hnorm] at hmul
      have hres := (scaledJetCalculus hd N one_pos one_pos hK_inv_nn hK_inv_nn).1.2 hA_pos
      have hmul' : (fun z => (eC l / eC ρ) * (Gtilde z)⁻¹ l ρ) ∈
          ScaledJet d N ((e l / e ρ) * 1) K_inv := by
        rwa [hres]
      simpa using hmul'
  exact step5

end Catlin.C87
