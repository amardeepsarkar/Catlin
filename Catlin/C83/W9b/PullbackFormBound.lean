import Catlin.C83.W9b.Small

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate BigOperators

namespace Catlin.C83.W9

/-- [c83:aux:W9-pullback-forms] Coefficient bound `∑_M |c_M| ≤ C_ι := q! max(1, C_1')^{q-1} 2^{2q-1}` on `B^q_{3 c_1 σ}(0)` for the real `(2q - 1)`-forms `ι_0^*(d z̄_K) ∧ dw'` (`|K| = q - 1`). -/
theorem pullbackFormBound {n p q : ℕ} (fs : familyStanding n p q) {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    (tSigma : ℝ) :
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    let iota0 : Cn q → Cn n := fun w' => Φ (joinSplit w' aSigma)
    let eR (m : Fin (2 * q)) : Cn q :=
      if m.val % 2 = 0 then
        Cn.e ⟨m.val / 2, by omega⟩
      else
        Complex.I • Cn.e ⟨m.val / 2, by omega⟩
    let rowForm (K : MultiIdx n (q - 1)) (w' : Cn q) (a : Fin (2 * q - 1)) (u : Cn q) : ℂ :=
      if ha : a.val < q - 1 then
        conj ((fderiv ℝ iota0 w' u) (K.toTuple ⟨a.val, ha⟩))
      else
        u ⟨a.val - (q - 1), by have := fs.st.hq_pos; omega⟩
    let cCoeff (K : MultiIdx n (q - 1)) (w' : Cn q)
        (M : MultiIdx (2 * q) (2 * q - 1)) : ℂ :=
      (Matrix.of fun a b : Fin (2 * q - 1) => rowForm K w' a (eR (M.toTuple b))).det
    let CIota : ℝ := (q.factorial : ℝ) * (max 1 fs.C1Prime) ^ (q - 1) * (2 : ℝ) ^ (2 * q - 1)
    ∀ (K : MultiIdx n (q - 1)) (w' : Cn q),
      w' ∈ Metric.ball (0 : Cn q) (3 * fs.c1 * σ) →
        (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖cCoeff K w' M‖) ≤ CIota := by
  intro e_last aSigma Φ iota0 eR rowForm cCoeff CIota K w' hw'
  let joinSplitLeftCLM (n q : ℕ) : Cn q →L[ℂ] Cn n :=
    ({ toFun := fun w' => joinSplit w' 0
       map_add' := fun x y => by
         apply Cn.ext
         intro j
         by_cases hj : j.val < q <;> simp [joinSplit, hj]
       map_smul' := fun c x => by
         apply Cn.ext
         intro j
         by_cases hj : j.val < q <;> simp [joinSplit, hj] } : Cn q →ₗ[ℂ] Cn n).toContinuousLinearMap

  let joinSplitRightCLM (n q : ℕ) : Cn (n - q) →L[ℂ] Cn n :=
    ({ toFun := fun w'' => joinSplit 0 w''
       map_add' := fun x y => by
         apply Cn.ext
         intro j
         by_cases hj : j.val < q <;> simp [joinSplit, hj]
       map_smul' := fun c x => by
         apply Cn.ext
         intro j
         by_cases hj : j.val < q <;> simp [joinSplit, hj] } : Cn (n - q) →ₗ[ℂ] Cn n).toContinuousLinearMap

  let basisER (q : ℕ) (m : Fin (2 * q)) : Cn q :=
    if m.val % 2 = 0 then
      Cn.e ⟨m.val / 2, by omega⟩
    else
      Complex.I • Cn.e ⟨m.val / 2, by omega⟩

  have basisER_apply (q : ℕ) (m : Fin (2 * q)) (k : Fin q) :
      basisER q m k =
        (if m = ⟨2 * k.val, by omega⟩ then (1 : ℂ) else 0) +
          (if m = ⟨2 * k.val + 1, by omega⟩ then Complex.I else 0) := by
    by_cases hm : m.val % 2 = 0
    · have hm0 : m = ⟨2 * k.val, by omega⟩ ↔ (⟨m.val / 2, by omega⟩ : Fin q) = k := by
        simp only [Fin.ext_iff]
        omega
      have hm1 : m ≠ ⟨2 * k.val + 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      simp only [basisER, hm, ↓reduceIte, Cn.e_apply, hm0, hm1, add_zero]
      simp [eq_comm]
    · have hm0 : m ≠ ⟨2 * k.val, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      have hm1 : m = ⟨2 * k.val + 1, by omega⟩ ↔ (⟨m.val / 2, by omega⟩ : Fin q) = k := by
        simp only [Fin.ext_iff]
        omega
      simp only [basisER, hm, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, hm0, hm1,
        zero_add]
      simp only [eq_comm]
      split_ifs <;> simp

  let matJ {q : ℕ} (hq : 1 ≤ q) (j : Fin (q - 1) → Fin q)
      (M : MultiIdx (2 * q) (2 * q - 1)) :
      Matrix (Fin (2 * q - 1)) (Fin (2 * q - 1)) ℂ :=
    Matrix.of fun a b =>
      if ha : a.val < q - 1 then
        conj (basisER q (M.toTuple b) (j ⟨a.val, ha⟩))
      else
        basisER q (M.toTuple b) ⟨a.val - (q - 1), by omega⟩

  have sum_norm_det_deltaRow_le (N d : ℕ) (mVec : Fin d → Fin N) :
      (∑ M : MultiIdx N d,
        ‖(Matrix.of fun a b : Fin d => if M.toTuple b = mVec a then (1 : ℂ) else 0).det‖) ≤ 1 := by
    by_cases hm : Function.Injective mVec
    · let M₀ : MultiIdx N d := MultiIdx.ofTuple hm
      have hzero : ∀ M : MultiIdx N d, M ≠ M₀ →
          (Matrix.of fun a b : Fin d => if M.toTuple b = mVec a then (1 : ℂ) else 0).det = 0 := by
        intro M hM
        have hnot_sub : ¬ (M₀.1 ⊆ M.1) := by
          intro hsub
          apply hM
          apply MultiIdx.ext
          exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨x, hxM₀, hxM⟩ := hnot_sub
        obtain ⟨a, ha⟩ := (MultiIdx.mem_ofTuple hm x).mp hxM₀
        refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
        have hmem : M.toTuple b ∈ M.1 := M.toTuple_mem b
        have hne : M.toTuple b ≠ mVec a := fun heq => hxM (ha ▸ heq ▸ hmem)
        simp [hne]
      rw [Finset.sum_eq_single M₀
        (fun M _ hM => by simp [hzero M hM])
        (fun h => False.elim (h (Finset.mem_univ M₀)))]
      let π : Equiv.Perm (Fin d) := sortPerm hm
      rw [Matrix.det_apply]
      have hperm_eq : ∀ σ : Equiv.Perm (Fin d),
          (∏ i : Fin d, (Matrix.of fun a b : Fin d =>
              if M₀.toTuple b = mVec a then (1 : ℂ) else 0) (σ i) i) =
            if σ = π.symm then 1 else 0 := by
        intro σ
        by_cases hσ : σ = π.symm
        · subst hσ
          simp only [↓reduceIte, Matrix.of_apply]
          refine Finset.prod_eq_one fun i _ => ?_
          have hi : mVec (π.symm i) = M₀.toTuple i := by
            simpa [π] using (toTuple_sortPerm_apply hm (π.symm i)).symm
          simp [hi]
        · simp only [hσ, ↓reduceIte, Matrix.of_apply]
          have hex : ∃ i : Fin d, σ i ≠ π.symm i := by
            by_contra hall
            push Not at hall
            exact hσ (Equiv.Perm.ext hall)
          obtain ⟨i, hi⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hne : M₀.toTuple i ≠ mVec (σ i) := by
            intro heq
            have h1 : M₀.toTuple (π (σ i)) = mVec (σ i) := toTuple_sortPerm_apply hm (σ i)
            have h2 : M₀.toTuple i = M₀.toTuple (π (σ i)) := heq.trans h1.symm
            have h3 : i = π (σ i) := M₀.injective_toTuple h2
            apply hi
            calc
              σ i = π.symm (π (σ i)) := (π.symm_apply_apply (σ i)).symm
              _ = π.symm i := by rw [← h3]
          simp [hne]
      simp_rw [hperm_eq]
      rw [Finset.sum_eq_single π.symm
        (fun σ _ hσ => by simp [hσ])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, Units.smul_def, zsmul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h1 | h1 <;> simp [h1]
    · have hex : ∃ a₁ a₂ : Fin d, a₁ ≠ a₂ ∧ mVec a₁ = mVec a₂ := by
        by_contra hall
        push Not at hall
        exact hm fun a₁ a₂ h => by_contra fun hne => hall a₁ a₂ hne h
      obtain ⟨a₁, a₂, hne, heq⟩ := hex
      have hzero : ∀ M : MultiIdx N d,
          (Matrix.of fun a b : Fin d => if M.toTuple b = mVec a then (1 : ℂ) else 0).det = 0 := by
        intro M
        refine Matrix.det_zero_of_row_eq hne ?_
        funext b
        simp [heq]
      simp [hzero]

  have det_matJ_sum_le {q : ℕ} (hq : 1 ≤ q) (j : Fin (q - 1) → Fin q) :
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖(matJ hq j M).det‖) ≤ (2 : ℝ) ^ (2 * q - 1) := by
    let coordQ (a : Fin (2 * q - 1)) : Fin q :=
      if ha : a.val < q - 1 then j ⟨a.val, ha⟩ else ⟨a.val - (q - 1), by omega⟩
    let mChoice (a : Fin (2 * q - 1)) (ε : Fin 2) : Fin (2 * q) :=
      if ε = 0 then ⟨2 * (coordQ a).val, by omega⟩ else ⟨2 * (coordQ a).val + 1, by omega⟩
    let sCoeff (a : Fin (2 * q - 1)) (ε : Fin 2) : ℂ :=
      if ε = 0 then 1 else if a.val < q - 1 then -Complex.I else Complex.I
    let deltaRow (m : Fin (2 * q)) (M : MultiIdx (2 * q) (2 * q - 1)) :
        Fin (2 * q - 1) → ℂ :=
      fun b => if M.toTuple b = m then 1 else 0
    have hrow_eq : ∀ (M : MultiIdx (2 * q) (2 * q - 1)) (a : Fin (2 * q - 1)),
        matJ hq j M a = ∑ ε : Fin 2, sCoeff a ε • deltaRow (mChoice a ε) M := by
      intro M a
      funext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
      by_cases ha : a.val < q - 1
      · simp only [matJ, Matrix.of_apply, ha, ↓reduceDIte, basisER_apply, sCoeff, ↓reduceIte,
          deltaRow, mChoice, coordQ, one_ne_zero, one_mul]
        split_ifs <;> simp
      · simp only [matJ, Matrix.of_apply, ha, ↓reduceDIte, basisER_apply, sCoeff, ↓reduceIte,
          deltaRow, mChoice, coordQ, one_ne_zero, one_mul]
        split_ifs <;> simp
    have hdet_expand : ∀ M : MultiIdx (2 * q) (2 * q - 1),
        (matJ hq j M).det =
          ∑ ε : Fin (2 * q - 1) → Fin 2,
            (∏ a : Fin (2 * q - 1), sCoeff a (ε a)) *
              (Matrix.of fun a b => deltaRow (mChoice a (ε a)) M b).det := by
      intro M
      have hmat_eq : matJ hq j M = fun a => ∑ ε : Fin 2, sCoeff a ε • deltaRow (mChoice a ε) M :=
        funext (hrow_eq M)
      change Matrix.detRowAlternating.toMultilinearMap (matJ hq j M) = _
      rw [hmat_eq, MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      change Matrix.detRowAlternating (fun a => sCoeff a (ε a) • deltaRow (mChoice a (ε a)) M) = _
      rw [Matrix.detRowAlternating.map_smul_univ, smul_eq_mul]
      rfl
    have hs_norm : ∀ (a : Fin (2 * q - 1)) (ε : Fin 2), ‖sCoeff a ε‖ = 1 := by
      intro a ε
      fin_cases ε <;> simp [sCoeff]
      split_ifs <;> simp
    have hbound_M : ∀ M : MultiIdx (2 * q) (2 * q - 1),
        ‖(matJ hq j M).det‖ ≤
          ∑ ε : Fin (2 * q - 1) → Fin 2,
            ‖(Matrix.of fun a b => deltaRow (mChoice a (ε a)) M b).det‖ := by
      intro M
      rw [hdet_expand M]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ε _ => ?_)
      rw [norm_mul, norm_prod]
      simp [hs_norm]
    calc
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖(matJ hq j M).det‖)
        ≤ ∑ M : MultiIdx (2 * q) (2 * q - 1), ∑ ε : Fin (2 * q - 1) → Fin 2,
            ‖(Matrix.of fun a b => deltaRow (mChoice a (ε a)) M b).det‖ :=
          Finset.sum_le_sum fun M _ => hbound_M M
      _ = ∑ ε : Fin (2 * q - 1) → Fin 2, ∑ M : MultiIdx (2 * q) (2 * q - 1),
            ‖(Matrix.of fun a b => deltaRow (mChoice a (ε a)) M b).det‖ := Finset.sum_comm
      _ ≤ ∑ _ε : Fin (2 * q - 1) → Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum fun ε _ =>
            sum_norm_det_deltaRow_le (2 * q) (2 * q - 1) (fun a => mChoice a (ε a))
      _ = (2 : ℝ) ^ (2 * q - 1) := by
          simp [Finset.sum_const]


  have _ := hσ.σ_pos
  let coeffZ (k : Fin n) (j : Fin q) : ℂ :=
    conj ((fderiv ℂ iota0 w' (Cn.e j)) k)
  -- Step 1: Pullback of `d z̄_k` by `ι_0` and bound `|c_{k,j}| ≤ max(1, C_1')`.
  have hStep1 :
      (∀ (k : Fin n) (u : Cn q),
        conj ((fderiv ℝ iota0 w' u) k) = ∑ j : Fin q, coeffZ k j * conj (u j)) ∧
      (∀ (k : Fin n) (j : Fin q), ‖coeffZ k j‖ ≤ max 1 fs.C1Prime) := by
    have hq_le : q ≤ n := by have := fs.pos_n_sub_q; omega
    have hw'_shift : w' + fs.wPrime σ ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw'
    have hγ_diff : DifferentiableAt ℂ γ (w' + fs.wPrime σ) :=
      hγ_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hw'_shift)
    let Lγ : Cn q →L[ℂ] Cn (n - q) := fderiv ℂ γ (w' + fs.wPrime σ)
    let L_iota : Cn q →L[ℂ] Cn n :=
      (joinSplitLeftCLM n q) + (joinSplitRightCLM n q).comp Lγ
    have hiota0_eq : iota0 = fun x : Cn q =>
        joinSplitLeftCLM n q (x + fs.wPrime σ) +
          joinSplitRightCLM n q (aSigma + γ (x + fs.wPrime σ)) := by
      funext x
      dsimp only [iota0, Φ]
      rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit]
      apply Cn.ext
      intro j
      change joinSplit (x + fs.wPrime σ) (aSigma + γ (x + fs.wPrime σ)) j =
        joinSplit (x + fs.wPrime σ) 0 j + joinSplit 0 (aSigma + γ (x + fs.wPrime σ)) j
      by_cases hj : j.val < q <;> simp [joinSplit, hj]
    have hshift : HasFDerivAt (fun x : Cn q => x + fs.wPrime σ)
        (ContinuousLinearMap.id ℂ (Cn q)) w' :=
      (hasFDerivAt_id w').add_const (fs.wPrime σ)
    have h1 : HasFDerivAt (fun x : Cn q => joinSplitLeftCLM n q (x + fs.wPrime σ))
        (joinSplitLeftCLM n q) w' := by
      have h := (joinSplitLeftCLM n q).hasFDerivAt.comp w' hshift
      rwa [ContinuousLinearMap.comp_id] at h
    have hγ_at : HasFDerivAt (fun x : Cn q => aSigma + γ (x + fs.wPrime σ)) Lγ w' := by
      have h := (hγ_diff.hasFDerivAt.comp w' hshift).const_add aSigma
      rwa [ContinuousLinearMap.comp_id] at h
    have h2 : HasFDerivAt (fun x : Cn q => joinSplitRightCLM n q (aSigma + γ (x + fs.wPrime σ)))
        ((joinSplitRightCLM n q).comp Lγ) w' :=
      (joinSplitRightCLM n q).hasFDerivAt.comp w' hγ_at
    have hiota0_fderiv : HasFDerivAt iota0 L_iota w' := by
      rw [hiota0_eq]
      exact h1.add h2
    have hfderiv_C : fderiv ℂ iota0 w' = L_iota := hiota0_fderiv.fderiv
    have hfderiv_R : fderiv ℝ iota0 w' = L_iota.restrictScalars ℝ :=
      (hiota0_fderiv.restrictScalars ℝ).fderiv
    have hsum_apply : ∀ (k : Fin n) (s : Finset (Fin q)) (g : Fin q → Cn n),
        (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
      intro k s g
      induction s using Finset.induction_on with
      | empty => simp [PiLp.zero_apply]
      | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
    refine ⟨fun k u => ?_, fun k j => ?_⟩
    · have hreal_eq : fderiv ℝ iota0 w' u = fderiv ℂ iota0 w' u := by
        rw [hfderiv_R, hfderiv_C]
        rfl
      rw [hreal_eq]
      have hu : u = ∑ j : Fin q, u j • (Cn.e j : Cn q) := Cn.eq_sum_smul_e u
      conv_lhs => rw [hu]
      rw [map_sum]
      simp only [map_smul]
      have heval : (∑ j : Fin q, u j • (fderiv ℂ iota0 w' (Cn.e j))) k =
          ∑ j : Fin q, u j * (fderiv ℂ iota0 w' (Cn.e j)) k := by
        rw [hsum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
      rw [heval, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_comm]
    · have hL_apply : ∀ v : Cn q, L_iota v = joinSplit v (Lγ v) := by
        intro v
        apply Cn.ext
        intro i
        change joinSplitLeftCLM n q v i + joinSplitRightCLM n q (Lγ v) i = joinSplit v (Lγ v) i
        change joinSplit v 0 i + joinSplit 0 (Lγ v) i = joinSplit v (Lγ v) i
        by_cases hi : i.val < q <;> simp [joinSplit, hi]
      rw [RCLike.norm_conj, hfderiv_C, hL_apply (Cn.e j)]
      by_cases hk : k.val < q
      · simp only [joinSplit, hk, ↓reduceDIte, Cn.e_apply]
        split_ifs <;> simp
      · simp only [joinSplit, hk, ↓reduceDIte]
        have hcoord_le : ‖Lγ (Cn.e j) ⟨k.val - q, by omega⟩‖ ≤ ‖Lγ (Cn.e j)‖ :=
          PiLp.norm_apply_le _ _
        have hop_le : ‖Lγ (Cn.e j)‖ ≤ ‖Lγ‖ * ‖(Cn.e j : Cn q)‖ := Lγ.le_opNorm _
        have he_norm : ‖(Cn.e j : Cn q)‖ = 1 := by
          simp [Cn.e, PiLp.norm_single]
        have hlip : ‖Lγ‖ ≤ fs.C1Prime := hγ_lip _ hw'_shift
        calc
          ‖Lγ (Cn.e j) ⟨k.val - q, by omega⟩‖ ≤ ‖Lγ‖ * 1 := by
            rw [← he_norm]; exact hcoord_le.trans hop_le
          _ ≤ fs.C1Prime := by simpa using hlip
          _ ≤ max 1 fs.C1Prime := le_max_right _ _
  -- Step 2: Multilinear expansion of `c_M` over injective `j : Fin (q - 1) ↪ Fin q`.
  have hStep2 :
      (∀ M : MultiIdx (2 * q) (2 * q - 1),
        cCoeff K w' M =
          ∑ j : Fin (q - 1) ↪ Fin q,
            (∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a)) *
              (matJ fs.st.hq_pos j M).det) ∧
      (∀ j : Fin (q - 1) ↪ Fin q,
        ‖∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a)‖ ≤
          (max 1 fs.C1Prime) ^ (q - 1)) := by
    refine ⟨fun M => ?_, fun j => ?_⟩
    · let j0 : Fin q := ⟨0, fs.st.hq_pos⟩
      let A : Fin (2 * q - 1) → Finset (Fin q) := fun a =>
        if a.val < q - 1 then Finset.univ else {j0}
      let cRow (a : Fin (2 * q - 1)) (j : Fin q) : ℂ :=
        if ha : a.val < q - 1 then coeffZ (K.toTuple ⟨a.val, ha⟩) j else 1
      let baseRow (a : Fin (2 * q - 1)) (j : Fin q) (b : Fin (2 * q - 1)) : ℂ :=
        if ha : a.val < q - 1 then
          conj (eR (M.toTuple b) j)
        else
          eR (M.toTuple b) ⟨a.val - (q - 1), by have := fs.st.hq_pos; omega⟩
      let termRow (a : Fin (2 * q - 1)) (j : Fin q) : Fin (2 * q - 1) → ℂ :=
        cRow a j • baseRow a j
      have hmat_eq : (Matrix.of fun a b : Fin (2 * q - 1) => rowForm K w' a (eR (M.toTuple b))) =
          fun a => ∑ j ∈ A a, termRow a j := by
        funext a b
        simp only [Matrix.of_apply, Finset.sum_apply]
        by_cases ha : a.val < q - 1
        · simp only [A, ha, ↓reduceIte]
          dsimp only [rowForm]
          simp only [ha, ↓reduceDIte, hStep1.1]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [termRow, cRow, baseRow, ha]
        · simp only [A, ha, ↓reduceIte, Finset.sum_singleton]
          dsimp only [rowForm]
          simp [ha, termRow, cRow, baseRow]
      have hdet_sum : cCoeff K w' M =
          ∑ r ∈ Fintype.piFinset A,
            (∏ a : Fin (2 * q - 1), cRow a (r a)) *
              (Matrix.of fun a b => baseRow a (r a) b).det := by
        change Matrix.detRowAlternating.toMultilinearMap
            (Matrix.of fun a b : Fin (2 * q - 1) => rowForm K w' a (eR (M.toTuple b))) = _
        rw [hmat_eq, MultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsmul : (fun a => termRow a (r a)) = fun a => cRow a (r a) • baseRow a (r a) := rfl
        change Matrix.detRowAlternating (fun a => termRow a (r a)) = _
        rw [hsmul, Matrix.detRowAlternating.map_smul_univ, smul_eq_mul]
        rfl
      let ofTop (j : Fin (q - 1) → Fin q) : Fin (2 * q - 1) → Fin q :=
        fun a => if ha : a.val < q - 1 then j ⟨a.val, ha⟩ else j0
      have hsum_top : (∑ r ∈ Fintype.piFinset A,
            (∏ a : Fin (2 * q - 1), cRow a (r a)) *
              (Matrix.of fun a b => baseRow a (r a) b).det) =
          ∑ j : Fin (q - 1) → Fin q,
            (∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a)) *
              (matJ fs.st.hq_pos j M).det := by
        symm
        refine Finset.sum_bij (fun j _ => ofTop j) ?_ ?_ ?_ ?_
        · intro j _
          rw [Fintype.mem_piFinset]
          intro a
          by_cases ha : a.val < q - 1
          · simp [A, ha]
          · simp [A, ofTop, ha]
        · intro j₁ _ j₂ _ heq
          funext a
          have ha : (⟨a.val, by have := a.isLt; omega⟩ : Fin (2 * q - 1)).val < q - 1 := a.isLt
          have h1 := congrFun heq ⟨a.val, by have := a.isLt; omega⟩
          simpa [ofTop, ha] using h1
        · intro r hr
          rw [Fintype.mem_piFinset] at hr
          refine ⟨fun a => r ⟨a.val, by have := a.isLt; omega⟩, Finset.mem_univ _, ?_⟩
          funext a
          by_cases ha : a.val < q - 1
          · simp [ofTop, ha]
          · have hra := hr a
            simp only [A, ha, ↓reduceIte, Finset.mem_singleton] at hra
            simp [ofTop, ha, hra]
        · intro j _
          have hprod : (∏ a : Fin (2 * q - 1), cRow a (ofTop j a)) =
              ∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a) := by
            let eFin : Fin (q - 1) ⊕ Fin q ≃ Fin (2 * q - 1) :=
              { toFun := Sum.elim
                  (fun a => ⟨a.val, by have := a.isLt; omega⟩)
                  (fun b => ⟨(q - 1) + b.val, by have := b.isLt; omega⟩)
                invFun := fun a =>
                  if ha : a.val < q - 1 then Sum.inl ⟨a.val, ha⟩
                  else Sum.inr ⟨a.val - (q - 1), by have := a.isLt; omega⟩
                left_inv := by
                  rintro (a | b)
                  · simp [a.isLt]
                  · have hnot : ¬ ((q - 1) + b.val < q - 1) := by omega
                    simp [hnot]
                right_inv := by
                  intro a
                  by_cases ha : a.val < q - 1
                  · simp [ha]
                  · simp only [ha, ↓reduceDIte, Sum.elim_inr]
                    ext; dsimp; omega }
            rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
            have hleft : (∏ a : Fin (q - 1), cRow (eFin (Sum.inl a)) (ofTop j (eFin (Sum.inl a)))) =
                ∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a) := by
              refine Finset.prod_congr rfl fun a _ => ?_
              simp [cRow, ofTop, eFin]
            have hright : (∏ b : Fin q, cRow (eFin (Sum.inr b)) (ofTop j (eFin (Sum.inr b)))) = 1 := by
              refine Finset.prod_eq_one fun b _ => ?_
              have hnot : ¬ ((eFin (Sum.inr b)).val < q - 1) := by
                change ¬ ((q - 1 + b.val) < q - 1)
                omega
              simp [cRow, hnot]
            rw [hleft, hright, mul_one]
          have hmat_j : (Matrix.of fun a b => baseRow a (ofTop j a) b) = matJ fs.st.hq_pos j M := by
            ext a b
            by_cases ha : a.val < q - 1
            · simp [baseRow, ofTop, matJ, ha, eR, basisER]
            · simp [baseRow, matJ, ha, eR, basisER]
          rw [hprod, hmat_j]
      rw [hdet_sum, hsum_top]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (q - 1) → Fin q))
        Function.Injective]
      have hnoninj : (∑ j ∈ Finset.univ.filter (fun j : Fin (q - 1) → Fin q => ¬ Function.Injective j),
            (∏ a : Fin (q - 1), coeffZ (K.toTuple ⟨a.val, a.isLt⟩) (j a)) *
              (matJ fs.st.hq_pos j M).det) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hex : ∃ a₁ a₂ : Fin (q - 1), a₁ ≠ a₂ ∧ j a₁ = j a₂ := by
          by_contra hall
          push Not at hall
          exact hj fun a₁ a₂ h => by_contra fun hne => hall a₁ a₂ hne h
        obtain ⟨a₁, a₂, hne, heq⟩ := hex
        let i₁ : Fin (2 * q - 1) := ⟨a₁.val, by have := a₁.isLt; omega⟩
        let i₂ : Fin (2 * q - 1) := ⟨a₂.val, by have := a₂.isLt; omega⟩
        have hine : i₁ ≠ i₂ := by
          intro h
          apply hne
          exact Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h)
        have hrow : matJ fs.st.hq_pos j M i₁ = matJ fs.st.hq_pos j M i₂ := by
          funext b
          have h1 : i₁.val < q - 1 := a₁.isLt
          have h2 : i₂.val < q - 1 := a₂.isLt
          simp only [matJ, Matrix.of_apply, h1, h2, ↓reduceDIte]
          have hj_eq : j ⟨i₁.val, h1⟩ = j ⟨i₂.val, h2⟩ := by
            simpa [i₁, i₂] using heq
          rw [hj_eq]
        rw [Matrix.det_zero_of_row_eq hine hrow, mul_zero]
      rw [hnoninj, add_zero]
      symm
      refine Finset.sum_bij (fun (j : Fin (q - 1) ↪ Fin q) _ => (j : Fin (q - 1) → Fin q))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _
        simp [j.injective]
      · intro j₁ _ j₂ _ h
        exact DFunLike.coe_injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
    · rw [norm_prod]
      have hcard : (max 1 fs.C1Prime) ^ (q - 1) = ∏ _a : Fin (q - 1), max 1 fs.C1Prime := by
        simp [Finset.prod_const]
      rw [hcard]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => hStep1.2 _ _
  -- Step 3: For each `j`, `∑ M, ‖det (matJ j M)‖ ≤ 2^(2q - 1)` by expansion in `dx_m`.
  have hStep3 :
      ∀ j : Fin (q - 1) ↪ Fin q,
        (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖(matJ fs.st.hq_pos j M).det‖) ≤
          (2 : ℝ) ^ (2 * q - 1) :=
    fun j => det_matJ_sum_le fs.st.hq_pos j
  -- Step 4: Combine Steps 2 and 3 via triangle inequality.
  have hStep4 :
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖cCoeff K w' M‖) ≤ CIota := by
    have hcard_emb : Fintype.card (Fin (q - 1) ↪ Fin q) = q.factorial := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      have hmul := Nat.factorial_mul_descFactorial (Nat.sub_le q 1)
      have hsub : q - (q - 1) = 1 := by have := fs.st.hq_pos; omega
      rw [hsub, Nat.factorial_one, one_mul] at hmul
      exact hmul
    have hbound_M : ∀ M : MultiIdx (2 * q) (2 * q - 1),
        ‖cCoeff K w' M‖ ≤
          ∑ j : Fin (q - 1) ↪ Fin q,
            (max 1 fs.C1Prime) ^ (q - 1) * ‖(matJ fs.st.hq_pos j M).det‖ := by
      intro M
      rw [hStep2.1 M]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hStep2.2 j) (norm_nonneg _)
    calc
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖cCoeff K w' M‖)
        ≤ ∑ M : MultiIdx (2 * q) (2 * q - 1),
            ∑ j : Fin (q - 1) ↪ Fin q,
              (max 1 fs.C1Prime) ^ (q - 1) * ‖(matJ fs.st.hq_pos j M).det‖ :=
          Finset.sum_le_sum fun M _ => hbound_M M
      _ = ∑ j : Fin (q - 1) ↪ Fin q,
            (max 1 fs.C1Prime) ^ (q - 1) *
              (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖(matJ fs.st.hq_pos j M).det‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ _j : Fin (q - 1) ↪ Fin q, (max 1 fs.C1Prime) ^ (q - 1) * (2 : ℝ) ^ (2 * q - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hStep3 j) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      _ = CIota := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_emb, nsmul_eq_mul, CIota]
          ring
  exact hStep4

end Catlin.C83.W9
