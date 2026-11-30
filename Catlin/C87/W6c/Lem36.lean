import Catlin.Standard.Algebra.CramerAux
import Catlin.Standard.Holomorphic.InverseFunction

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate

namespace Catlin.C87

private theorem matrixToCLM_mul {l m n : ℕ} (B : Matrix (Fin n) (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin l) ℂ) :
    matrixToCLM (B * A) = (matrixToCLM B).comp (matrixToCLM A) := by
  have h : clmMatrix ((matrixToCLM B).comp (matrixToCLM A)) = B * A := by
    rw [clmMatrix_comp, clmMatrix_matrixToCLM, clmMatrix_matrixToCLM]
  rw [← h, matrixToCLM_clmMatrix]

private theorem norm_matrixToCLM_apply_le_sqrt {p m : ℕ}
    (B : Matrix (Fin p) (Fin m) ℂ) (hB : ∀ i : Fin p, ∀ l : Fin m, ‖B i l‖ ≤ 1)
    (u : Cn m) :
    ‖matrixToCLM B u‖ ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) * ‖u‖ := by
  have hnonneg : 0 ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) * ‖u‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.norm_sq_eq]
  have hsum_u : (∑ l : Fin m, ‖u l‖) ^ 2 ≤ (m : ℝ) * ‖u‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin m => (1 : ℝ)) (g := fun l : Fin m => ‖u l‖)
    simpa [EuclideanSpace.norm_sq_eq, one_mul] using hcs
  have hrow : ∀ i : Fin p, ‖matrixToCLM B u i‖ ^ 2 ≤ (m : ℝ) * ‖u‖ ^ 2 := fun i => by
    have hlin : ‖matrixToCLM B u i‖ ≤ ∑ l : Fin m, ‖u l‖ := by
      rw [matrixToCLM_apply]
      calc
        ‖∑ l : Fin m, B i l * u l‖
          ≤ ∑ l : Fin m, ‖B i l * u l‖ := norm_sum_le _ _
        _ = ∑ l : Fin m, ‖B i l‖ * ‖u l‖ :=
            Finset.sum_congr rfl fun l _ => norm_mul _ _
        _ ≤ ∑ l : Fin m, 1 * ‖u l‖ :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_right (hB i l) (norm_nonneg _)
        _ = ∑ l : Fin m, ‖u l‖ := by simp
    have hsq : ‖matrixToCLM B u i‖ ^ 2 ≤ (∑ l : Fin m, ‖u l‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr hlin
    exact hsq.trans hsum_u
  calc
    ∑ i : Fin p, ‖matrixToCLM B u i‖ ^ 2
      ≤ ∑ _i : Fin p, (m : ℝ) * ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ((p : ℝ) * (m : ℝ)) * ‖u‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = (Real.sqrt ((p : ℝ) * (m : ℝ)) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]

private theorem norm_conjTranspose_ge_of_preimage {p m : ℕ}
    (R : Matrix (Fin p) (Fin m) ℂ) {c : ℝ} (hc : 0 < c) {y : Cn p} {x : Cn m}
    (hxR : matrixToCLM R x = y) (hxc : c * ‖x‖ ≤ ‖y‖) :
    c * ‖y‖ ≤ ‖matrixToCLM R.conjTranspose y‖ := by
  by_cases hy : y = 0
  · rw [hy, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let s : ℂ := ∑ i : Fin p, matrixToCLM R x i * conj (y i)
    have hs_eq : s = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [s]
      rw [hxR, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hs_adj : s = ∑ l : Fin m, x l * conj (matrixToCLM R.conjTranspose y l) := by
      dsimp [s]
      simp only [matrixToCLM_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hnorm_s : ‖s‖ = ‖y‖ ^ 2 := by
      rw [hs_eq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖y‖)]
    have hlin : ‖y‖ ^ 2 ≤ ∑ l : Fin m, ‖x l‖ * ‖matrixToCLM R.conjTranspose y l‖ := by
      rw [← hnorm_s, hs_adj]
      calc
        ‖∑ l : Fin m, x l * conj (matrixToCLM R.conjTranspose y l)‖
          ≤ ∑ l : Fin m, ‖x l * conj (matrixToCLM R.conjTranspose y l)‖ := norm_sum_le _ _
        _ = ∑ l : Fin m, ‖x l‖ * ‖matrixToCLM R.conjTranspose y l‖ := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [norm_mul, RCLike.norm_conj]
    have hsq : (‖y‖ ^ 2) ^ 2 ≤ (‖x‖ * ‖matrixToCLM R.conjTranspose y‖) ^ 2 := by
      have h1 : (‖y‖ ^ 2) ^ 2 ≤
          (∑ l : Fin m, ‖x l‖ * ‖matrixToCLM R.conjTranspose y l‖) ^ 2 :=
        (sq_le_sq₀ (sq_nonneg ‖y‖)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hlin
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun l : Fin m => ‖x l‖)
        (g := fun l : Fin m => ‖matrixToCLM R.conjTranspose y l‖)
      calc
        (‖y‖ ^ 2) ^ 2
          ≤ (∑ l : Fin m, ‖x l‖ * ‖matrixToCLM R.conjTranspose y l‖) ^ 2 := h1
        _ ≤ (∑ l : Fin m, ‖x l‖ ^ 2) * (∑ l : Fin m, ‖matrixToCLM R.conjTranspose y l‖ ^ 2) := h2
        _ = ‖x‖ ^ 2 * ‖matrixToCLM R.conjTranspose y‖ ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
        _ = (‖x‖ * ‖matrixToCLM R.conjTranspose y‖) ^ 2 := (mul_pow _ _ 2).symm
    have hy2 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖matrixToCLM R.conjTranspose y‖ :=
      (sq_le_sq₀ (sq_nonneg ‖y‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    have hmul : ‖y‖ * (c * ‖y‖) ≤ ‖y‖ * ‖matrixToCLM R.conjTranspose y‖ := by
      calc
        ‖y‖ * (c * ‖y‖) = c * ‖y‖ ^ 2 := by ring
        _ ≤ c * (‖x‖ * ‖matrixToCLM R.conjTranspose y‖) :=
            mul_le_mul_of_nonneg_left hy2 hc.le
        _ = (c * ‖x‖) * ‖matrixToCLM R.conjTranspose y‖ := by ring
        _ ≤ ‖y‖ * ‖matrixToCLM R.conjTranspose y‖ :=
            mul_le_mul_of_nonneg_right hxc (norm_nonneg _)
    exact le_of_mul_le_mul_left hmul hy_pos

private theorem exists_submatrix_det_ne_zero_of_surjective {p m : ℕ}
    (R : Matrix (Fin p) (Fin m) ℂ) (hsurj : Function.Surjective (matrixToCLM R)) :
    ∃ j₀ : Fin p → Fin m, (R.submatrix id j₀).det ≠ 0 := by
  have hspan : Submodule.span ℂ (Set.range R.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro w
    obtain ⟨x, hx⟩ := hsurj (Cn.mk w)
    refine ⟨fun l => x l, funext fun i => ?_⟩
    have hi := congrArg (fun u : Cn p => u i) hx
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ R.col
  have : Finite κ := Finite.of_injective a ha_inj
  let : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ ℂ (Fin p → ℂ) := Module.Basis.mk ha_li (by rw [ha_span, hspan])
  have hcard : Fintype.card κ = Fintype.card (Fin p) := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  let e : Fin p ≃ κ := Fintype.equivOfCardEq hcard.symm
  let j₀ : Fin p → Fin m := a ∘ e
  refine ⟨j₀, ?_⟩
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hcomb : ∑ k : Fin p, v k • R.col (j₀ k) = 0 := by
    ext i
    have hi := congrFun hv_mul i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
    rw [← hi]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv0 : ∀ k : Fin p, v k = 0 :=
    Fintype.linearIndependent_iff.mp (ha_li.comp e e.injective) v hcomb
  exact hv_ne (funext hv0)

private theorem mul_permMatrix_apply {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℂ)
    (σ : Equiv.Perm (Fin m)) (i : Fin p) (q : Fin m) :
    (M * Matrix.of (fun r l => if r = σ l then (1 : ℂ) else 0)) i q = M i (σ q) := by
  simp [Matrix.mul_apply]

private theorem matrixToCLM_permMatrix_comp_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Cn m) :
    matrixToCLM (Matrix.of (fun r l => if r = σ l then (1 : ℂ) else 0))
      (Cn.mk (fun l => x (σ l))) = x := by
  apply Cn.ext
  intro r
  rw [matrixToCLM_apply]
  rw [Finset.sum_eq_single (σ.symm r)]
  · simp
  · intro l _ hl
    have hne : r ≠ σ l := fun h => hl (by rw [h, σ.symm_apply_apply])
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem norm_cn_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Cn m) :
    ‖(Cn.mk (fun l => x (σ l)) : Cn m)‖ = ‖x‖ := by
  have hsq : ‖(Cn.mk (fun l => x (σ l)) : Cn m)‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp σ (fun r => ‖x r‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- [c87:lem:3.6] Bounded column-pivoted elimination for R ∈ ℂ^{p × m} (p ≤ m) coercive on a p-plane S ⊆ ℂ^m: A R P = [I_p | C'] with |C'_{ij}| ≤ 1, ‖A‖ ≤ √(pm) / c, and |A_{ik}| ≤ 1 when R contains I_p. -/
theorem lem36 {p m : ℕ} (hpm : p ≤ m) (R : Matrix (Fin p) (Fin m) ℂ)
    (S : Submodule ℂ (Cn m)) (hS_dim : Module.finrank ℂ S = p)
    {c : ℝ} (hc : 0 < c) (hR_lower : ∀ x ∈ S, c * ‖x‖ ≤ ‖matrixToCLM R x‖) :
    ∃ (A : Matrix (Fin p) (Fin p) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
      (C' : Matrix (Fin p) (Fin (m - p)) ℂ),
      IsUnit A ∧
      (∃ σ : Equiv.Perm (Fin m), P = Matrix.of fun r l => if r = σ l then (1 : ℂ) else 0) ∧
      (∀ i k : Fin p, (A * R * P) i (Fin.castLE hpm k) = if i = k then 1 else 0) ∧
      (∀ (i : Fin p) (l : Fin (m - p)),
        (A * R * P) i ⟨p + l.val, by omega⟩ = C' i l) ∧
      (∀ (i : Fin p) (l : Fin (m - p)), ‖C' i l‖ ≤ 1) ∧
      ‖matrixToCLM A‖ ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) / c ∧
      ((∃ j₀ : Fin p → Fin m, R.submatrix id j₀ = 1) → ∀ i k : Fin p, ‖A i k‖ ≤ 1) := by
  have step1 :
      (∀ y : Cn p, ∃ x ∈ S, matrixToCLM R x = y ∧ ‖x‖ ≤ ‖y‖ / c) ∧
      (∀ y : Cn p, c * ‖y‖ ≤ ‖matrixToCLM R.conjTranspose y‖) ∧
      ∃ j_init : Fin p → Fin m, (R.submatrix id j_init).det ≠ 0 := by
    let L : S →ₗ[ℂ] Cn p := (matrixToCLM R).toLinearMap.domRestrict S
    have hL_inj : Function.Injective L := by
      intro u v huv
      have hdiff : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hlow := hR_lower ((u - v : S) : Cn m) (u - v).2
      change c * ‖((u - v : S) : Cn m)‖ ≤ ‖L (u - v)‖ at hlow
      rw [hdiff, norm_zero] at hlow
      have hnorm0 : ‖((u - v : S) : Cn m)‖ ≤ 0 :=
        nonpos_of_mul_nonpos_right hlow hc
      have huv0 : ((u - v : S) : Cn m) = 0 :=
        norm_le_zero_iff.mp hnorm0
      exact sub_eq_zero.mp (Subtype.ext huv0)
    have hdim : Module.finrank ℂ S = Module.finrank ℂ (Cn p) := by
      rw [hS_dim, finrank_euclideanSpace_fin]
    have hL_surj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj
    have hpre : ∀ y : Cn p, ∃ x ∈ S, matrixToCLM R x = y ∧ ‖x‖ ≤ ‖y‖ / c := by
      intro y
      obtain ⟨xs, hxs⟩ := hL_surj y
      have hxR : matrixToCLM R (xs : Cn m) = y := hxs
      have hxc : c * ‖(xs : Cn m)‖ ≤ ‖y‖ := by
        simpa only [hxR] using hR_lower (xs : Cn m) xs.2
      exact ⟨(xs : Cn m), xs.2, hxR, (le_div_iff₀ hc).mpr (by linarith)⟩
    have hadj : ∀ y : Cn p, c * ‖y‖ ≤ ‖matrixToCLM R.conjTranspose y‖ := by
      intro y
      obtain ⟨x, _, hxR, hxc⟩ := hpre y
      have hxc' : c * ‖x‖ ≤ ‖y‖ := by
        rw [mul_comm]
        exact (le_div_iff₀ hc).mp hxc
      exact norm_conjTranspose_ge_of_preimage R hc hxR hxc'
    have hR_surj : Function.Surjective (matrixToCLM R) := by
      intro y
      obtain ⟨x, _, hxR, _⟩ := hpre y
      exact ⟨x, hxR⟩
    exact ⟨hpre, hadj, exists_submatrix_det_ne_zero_of_surjective R hR_surj⟩
  have step2 :
      ∃ (A : Matrix (Fin p) (Fin p) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
        (σ : Equiv.Perm (Fin m)) (C' : Matrix (Fin p) (Fin (m - p)) ℂ),
        IsUnit A ∧
        P = Matrix.of (fun r l => if r = σ l then (1 : ℂ) else 0) ∧
        (∀ i k : Fin p, (A * R * P) i (Fin.castLE hpm k) = if i = k then 1 else 0) ∧
        (∀ (i : Fin p) (l : Fin (m - p)),
          (A * R * P) i ⟨p + l.val, by omega⟩ = C' i l) ∧
        (∀ (i : Fin p) (l : Fin (m - p)), ‖C' i l‖ ≤ 1) ∧
        (∀ (i : Fin p) (r : Fin m), ‖(A * R) i r‖ ≤ 1) := by
    obtain ⟨_, _, ⟨j_init, hj_init⟩⟩ := step1
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
      (fun j' : Fin p → Fin m => ‖(R.submatrix id j').det‖) ⟨j_init, Finset.mem_univ j_init⟩
    let RJ : Matrix (Fin p) (Fin p) ℂ := R.submatrix id j
    have hRJ_det_pos : 0 < ‖RJ.det‖ :=
      (norm_pos_iff.mpr hj_init).trans_le (hj_max j_init (Finset.mem_univ j_init))
    have hRJ_det : RJ.det ≠ 0 := norm_pos_iff.mp hRJ_det_pos
    have hj_inj : Function.Injective j := by
      intro k₁ k₂ hk
      by_contra hne
      have h0 : RJ.det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun i => by simp [RJ, hk])
      exact hRJ_det h0
    let A : Matrix (Fin p) (Fin p) ℂ := RJ⁻¹
    have hA_RJ : A * RJ = 1 := Standard.Algebra.inv_mul_cancel_of_det_ne_zero hRJ_det
    have hRJ_A : RJ * A = 1 := Standard.Algebra.mul_inv_cancel_of_det_ne_zero hRJ_det
    have hA_unit : IsUnit A := ⟨⟨A, RJ, hA_RJ, hRJ_A⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Fin.castLE hpm) j (Fin.castLE_injective hpm) hj_inj
    let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r l => if r = σ l then (1 : ℂ) else 0
    have hARP_apply : ∀ (i : Fin p) (q : Fin m), (A * R * P) i q = (A * R) i (σ q) :=
      fun i q => mul_permMatrix_apply (A * R) σ i q
    have hARP_id : ∀ i k : Fin p, (A * R * P) i (Fin.castLE hpm k) = if i = k then 1 else 0 := by
      intro i k
      rw [hARP_apply, hσ k]
      have hentry : (A * R) i (j k) = (A * RJ) i k := by
        simp [Matrix.mul_apply, RJ]
      rw [hentry, hA_RJ, Matrix.one_apply]
    have hAR_le : ∀ (i : Fin p) (r : Fin m), ‖(A * R) i r‖ ≤ 1 := by
      intro i r
      have hmul : (A * R) i r = (RJ⁻¹.mulVec (fun s : Fin p => R s r)) i := by
        simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmul, Standard.Algebra.inv_mulVec_apply_eq_cramer_div_det]
      have hupd : RJ.updateCol i (fun s : Fin p => R s r) =
          R.submatrix id (Function.update j i r) := by
        ext s q
        by_cases hqi : q = i
        · subst hqi
          simp [RJ]
        · simp [RJ, hqi]
      rw [hupd, norm_div]
      exact (div_le_one hRJ_det_pos).mpr (hj_max (Function.update j i r) (Finset.mem_univ _))
    let C' : Matrix (Fin p) (Fin (m - p)) ℂ :=
      Matrix.of fun i l => (A * R * P) i ⟨p + l.val, by omega⟩
    have hARP_C' : ∀ (i : Fin p) (l : Fin (m - p)),
        (A * R * P) i ⟨p + l.val, by omega⟩ = C' i l :=
      fun i l => rfl
    have hC'_le : ∀ (i : Fin p) (l : Fin (m - p)), ‖C' i l‖ ≤ 1 := by
      intro i l
      change ‖(A * R * P) i ⟨p + l.val, by omega⟩‖ ≤ 1
      rw [hARP_apply]
      exact hAR_le i (σ ⟨p + l.val, by omega⟩)
    exact ⟨A, P, σ, C', hA_unit, rfl, hARP_id, hARP_C', hC'_le, hAR_le⟩
  obtain ⟨A, P, σ, C', hA_unit, hP_def, hARP_id, hARP_C', hC'_le, hAR_le⟩ := step2
  have step3 : ‖matrixToCLM A‖ ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) / c := by
    let B : Matrix (Fin p) (Fin m) ℂ := A * R * P
    have hB_le : ∀ (i : Fin p) (q : Fin m), ‖B i q‖ ≤ 1 := by
      intro i q
      dsimp [B]
      rw [hP_def, mul_permMatrix_apply]
      exact hAR_le i (σ q)
    refine (matrixToCLM A).opNorm_le_bound (by positivity) fun v => ?_
    obtain ⟨x, _, hxR, hxc⟩ := step1.1 v
    let u : Cn m := Cn.mk (fun l => x (σ l))
    have hPu : matrixToCLM P u = x := by
      rw [hP_def]
      exact matrixToCLM_permMatrix_comp_apply σ x
    have hu_norm : ‖u‖ = ‖x‖ := norm_cn_comp_perm σ x
    have hBu : matrixToCLM B u = matrixToCLM A v := by
      dsimp [B]
      rw [matrixToCLM_mul, matrixToCLM_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hPu, hxR]
    calc
      ‖matrixToCLM A v‖
        = ‖matrixToCLM B u‖ := congrArg norm hBu.symm
      _ ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) * ‖u‖ := norm_matrixToCLM_apply_le_sqrt B hB_le u
      _ = Real.sqrt ((p : ℝ) * (m : ℝ)) * ‖x‖ := by rw [hu_norm]
      _ ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) * (‖v‖ / c) :=
          mul_le_mul_of_nonneg_left hxc (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((p : ℝ) * (m : ℝ)) / c) * ‖v‖ := by ring
  have step4 : (∃ j₀ : Fin p → Fin m, R.submatrix id j₀ = 1) → ∀ i k : Fin p, ‖A i k‖ ≤ 1 := by
    rintro ⟨j₀, hj₀⟩ i k
    have hcol : A i k = (A * R) i (j₀ k) := by
      have hmat : A * R.submatrix id j₀ = (A * R).submatrix id j₀ := by
        ext r s
        simp [Matrix.mul_apply]
      have hik := congrFun (congrFun hmat i) k
      rw [hj₀, mul_one] at hik
      exact hik
    rw [hcol]
    exact hAR_le i (j₀ k)
  exact ⟨A, P, C', hA_unit, ⟨σ, hP_def⟩, hARP_id, hARP_C', hC'_le, step3, step4⟩

end Catlin.C87
