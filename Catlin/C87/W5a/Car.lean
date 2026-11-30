import Catlin.C87.W5a.FrameCoeff

set_option autoImplicit false

open Catlin

namespace Catlin.C87

open scoped ComplexConjugate

/-! ### Private helpers for `car` -/

private theorem car_frameCoeff_injective {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) {x y : FormFiber n p q}
    (h : frameCoeff L x = frameCoeff L y) : x = y := by
  have hdet := hL.det_frameMatrix_ne_zero
  calc x = ofFrameCoeff L (frameCoeff L x) := (ofFrameCoeff_frameCoeff hdet x).symm
    _ = ofFrameCoeff L (frameCoeff L y) := by rw [h]
    _ = y := ofFrameCoeff_frameCoeff hdet y

private theorem car_frameCoeff_createBar {n p q : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) (j : Fin n) (f : FormFiber n p q) :
    frameCoeff L (createBar L j f) = createBarCoeff j (frameCoeff L f) :=
  frameCoeff_ofFrameCoeff hdet _

private theorem car_frameCoeff_annihilateBar {n p q : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) (j : Fin n) (f : FormFiber n p q) :
    frameCoeff L (annihilateBar L j f) = annihilateBarCoeff j (frameCoeff L f) :=
  frameCoeff_ofFrameCoeff hdet _

private theorem car_frameCoeff_annihilateBarSucc {n p q : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) (k : Fin n) (f : FormFiber n p (q + 1)) :
    frameCoeff (q := q) L (annihilateBar L k f) = annihilateBarCoeffSucc k (frameCoeff L f) :=
  frameCoeff_ofFrameCoeff hdet _

private theorem car_frameCoeff_createBar_annihilateBar {n p r : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) (j k : Fin n) (f : FormFiber n p (r + 1)) :
    frameCoeff (q := r + 1) L (createBar L j (annihilateBar L k f)) =
      createBarCoeff j (annihilateBarCoeffSucc k (frameCoeff L f)) := by
  unfold createBar
  exact (frameCoeff_ofFrameCoeff hdet _).trans
    (congrArg (createBarCoeff j) (car_frameCoeff_annihilateBarSucc hdet k f))

private theorem car_createBar_coeff {n p q : ℕ} (j : Fin n) (c : FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n (q + 1)) :
    FormFiber.coeff (createBarCoeff j c) I J =
      if hj : j ∈ J.1 then
        koszulSign p * wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erase J j hj)
      else 0 := rfl

private theorem car_annSucc_coeff {n p q : ℕ} (k : Fin n) (c : FormFiber n p (q + 1))
    (I : MultiIdx n p) (K : MultiIdx n q) :
    FormFiber.coeff (annihilateBarCoeffSucc k c) I K =
      if hk : k ∈ K.1 then 0
      else koszulSign p * wedgeSign K.1 k * FormFiber.coeff c I (MultiIdx.insert k K hk) := by
  show koszulSign p * prependCoeff (FormFiber.coeff c I) k K = _
  rw [prependCoeff_succ]
  by_cases hk : k ∈ K.1
  · rw [dif_pos hk, formCoeffExt_of_mem _ hk, mul_zero]
  · rw [dif_neg hk, formCoeffExt_of_notMem _ hk]
    ring

private theorem car_T1_mem {n p q : ℕ} (j k : Fin n) (c : FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (hk : k ∈ J.1) :
    FormFiber.coeff (annihilateBarCoeffSucc k (createBarCoeff j c)) I J = 0 := by
  rw [car_annSucc_coeff, dif_pos hk]

private theorem car_T1_notMem {n p q : ℕ} (j k : Fin n) (c : FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (hk : k ∉ J.1) :
    FormFiber.coeff (annihilateBarCoeffSucc k (createBarCoeff j c)) I J =
      if hj : j ∈ (MultiIdx.insert k J hk).1 then
        wedgeSign J.1 k * wedgeSign (MultiIdx.insert k J hk).1 j *
          FormFiber.coeff c I (MultiIdx.erase (MultiIdx.insert k J hk) j hj)
      else 0 := by
  rw [car_annSucc_coeff, dif_neg hk, car_createBar_coeff]
  by_cases hj : j ∈ (MultiIdx.insert k J hk).1
  · rw [dif_pos hj, dif_pos hj]
    linear_combination (wedgeSign J.1 k * wedgeSign (MultiIdx.insert k J hk).1 j *
      FormFiber.coeff c I (MultiIdx.erase (MultiIdx.insert k J hk) j hj)) *
        koszulSign_mul_self p
  · rw [dif_neg hj, dif_neg hj, mul_zero]

private theorem car_sign_aux {n : ℕ} {J : Finset (Fin n)} {j k : Fin n} (hj : j ∈ J)
    (hk : k ∉ J) (hjk : j ≠ k) :
    wedgeSign J k * wedgeSign (insert k J) j = -(wedgeSign J j * wedgeSign (J.erase j) k) := by
  obtain ⟨K, hjK, rfl⟩ : ∃ K : Finset (Fin n), j ∉ K ∧ J = insert j K :=
    ⟨J.erase j, Finset.notMem_erase j J, (Finset.insert_erase hj).symm⟩
  have hkK : k ∉ K := fun h => hk (Finset.mem_insert_of_mem h)
  have hs := wedgeSign_insert_swap hjK hkK hjk
  rw [Finset.insert_comm k j K, wedgeSign_insert_self, wedgeSign_insert_self,
    Finset.erase_insert hjK]
  have hA := wedgeSign_mul_self K k
  have hD := wedgeSign_mul_self (insert j K) k
  linear_combination (wedgeSign K k * wedgeSign (insert j K) k) * hs -
    (wedgeSign (insert k K) j * wedgeSign (insert j K) k) * hA -
    (wedgeSign K j * wedgeSign K k) * hD

private theorem car_coeff_succ {n p r : ℕ} (j k : Fin n) (c : FormFiber n p (r + 1))
    (I : MultiIdx n p) (J : MultiIdx n (r + 1)) :
    FormFiber.coeff (annihilateBarCoeffSucc k (createBarCoeff j c)) I J +
      FormFiber.coeff (createBarCoeff j (annihilateBarCoeffSucc k c)) I J =
    if j = k then FormFiber.coeff c I J else 0 := by
  have hκ := koszulSign_mul_self p
  rw [car_createBar_coeff]
  by_cases hk : k ∈ J.1
  · rw [car_T1_mem j k c I J hk, zero_add]
    by_cases hj : j ∈ J.1
    · rw [dif_pos hj, car_annSucc_coeff]
      by_cases hjk : j = k
      · subst hjk
        rw [dif_neg (MultiIdx.notMem_erase J j hj), if_pos rfl, MultiIdx.insert_erase,
          MultiIdx.coe_erase, wedgeSign_erase_self]
        linear_combination (wedgeSign J.1 j * wedgeSign J.1 j * FormFiber.coeff c I J) * hκ +
          FormFiber.coeff c I J * wedgeSign_mul_self J.1 j
      · have hk' : k ∈ (MultiIdx.erase J j hj).1 := by
          rw [MultiIdx.coe_erase]
          exact Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩
        rw [dif_pos hk', if_neg hjk, mul_zero]
    · have hjk : j ≠ k := fun h => hj (h ▸ hk)
      rw [dif_neg hj, if_neg hjk]
  · rw [car_T1_notMem j k c I J hk]
    by_cases hjk : j = k
    · subst hjk
      rw [dif_pos (MultiIdx.mem_insert_self j J hk), dif_neg hk, if_pos rfl, add_zero,
        MultiIdx.erase_insert, MultiIdx.coe_insert, wedgeSign_insert_self, wedgeSign_mul_self,
        one_mul]
    · by_cases hj : j ∈ J.1
      · have hj' : j ∈ (MultiIdx.insert k J hk).1 := by
          rw [MultiIdx.coe_insert]
          exact Finset.mem_insert_of_mem hj
        have hk' : k ∉ (MultiIdx.erase J j hj).1 := by
          rw [MultiIdx.coe_erase]
          exact fun h => hk (Finset.mem_of_mem_erase h)
        have hidx : MultiIdx.erase (MultiIdx.insert k J hk) j hj' =
            MultiIdx.insert k (MultiIdx.erase J j hj) hk' := by
          apply MultiIdx.ext
          rw [MultiIdx.coe_erase, MultiIdx.coe_insert, MultiIdx.coe_insert, MultiIdx.coe_erase]
          exact Finset.erase_insert_of_ne (Ne.symm hjk)
        rw [dif_pos hj', dif_pos hj, car_annSucc_coeff, dif_neg hk', if_neg hjk, hidx,
          MultiIdx.coe_insert, MultiIdx.coe_erase]
        have hs := car_sign_aux hj hk hjk
        linear_combination
          FormFiber.coeff c I (MultiIdx.insert k (MultiIdx.erase J j hj) hk') * hs +
            (FormFiber.coeff c I (MultiIdx.insert k (MultiIdx.erase J j hj) hk') *
              wedgeSign J.1 j * wedgeSign (J.1.erase j) k) * hκ
      · have hj' : j ∉ (MultiIdx.insert k J hk).1 := by
          rw [MultiIdx.coe_insert, Finset.mem_insert]
          push_neg
          exact ⟨hjk, hj⟩
        rw [dif_neg hj', dif_neg hj, if_neg hjk, add_zero]

private theorem car_vec_succ {n p r : ℕ} (j k : Fin n) (c : FormFiber n p (r + 1)) :
    annihilateBarCoeffSucc k (createBarCoeff j c) + createBarCoeff j (annihilateBarCoeffSucc k c) =
      if j = k then c else 0 := by
  apply FormFiber.ext
  intro I J
  rw [FormFiber.coeff_add, car_coeff_succ]
  split_ifs <;> simp

private theorem car_vec_zero {n p : ℕ} (j k : Fin n) (c : FormFiber n p 0) :
    annihilateBarCoeffSucc k (createBarCoeff j c) = if j = k then c else 0 := by
  apply FormFiber.ext
  intro I J
  have hJ : J.1 = ∅ := Finset.card_eq_zero.mp J.2
  have hk : k ∉ J.1 := by
    rw [hJ]
    exact Finset.notMem_empty k
  rw [car_T1_notMem j k c I J hk]
  by_cases hjk : j = k
  · subst hjk
    rw [dif_pos (MultiIdx.mem_insert_self j J hk), MultiIdx.erase_insert, MultiIdx.coe_insert,
      wedgeSign_insert_self, wedgeSign_mul_self, one_mul, if_pos rfl]
  · have hj' : j ∉ (MultiIdx.insert k J hk).1 := by
      rw [MultiIdx.coe_insert, hJ]
      simp [hjk]
    rw [dif_neg hj']
    simp [hjk]

private theorem car_orthoInner_self {n p q : ℕ} (x : FormFiber n p q) :
    orthoInner x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold orthoInner
  simp only [h, FormFiber.norm_sq_eq, Complex.ofReal_sum]

private theorem car_orthoInner_add_right {n p q : ℕ} (x y z : FormFiber n p q) :
    orthoInner x (y + z) = orthoInner x y + orthoInner x z := by
  unfold orthoInner
  simp only [FormFiber.coeff_add, map_add, mul_add, Finset.sum_add_distrib]

private theorem car_orthoInner_symm {n p q : ℕ} (x y : FormFiber n p q) :
    orthoInner y x = conj (orthoInner x y) := by
  unfold orthoInner
  simp only [map_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

private theorem car_norm_sq_identity {n p r : ℕ} (j : Fin n) (c : FormFiber n p (r + 1)) :
    ‖createBarCoeff j c‖ ^ 2 + ‖annihilateBarCoeffSucc j c‖ ^ 2 = ‖c‖ ^ 2 := by
  have h1 : orthoInner (createBarCoeff j c) (createBarCoeff j c) =
      orthoInner c (annihilateBarCoeffSucc j (createBarCoeff j c)) :=
    orthoInner_createBarCoeff_left j c (createBarCoeff j c)
  have h2 : orthoInner (createBarCoeff j (annihilateBarCoeffSucc j c)) c =
      orthoInner (annihilateBarCoeffSucc j c) (annihilateBarCoeffSucc j c) :=
    orthoInner_createBarCoeff_left j (annihilateBarCoeffSucc j c) c
  have h3 : orthoInner c (annihilateBarCoeffSucc j (createBarCoeff j c)) +
      orthoInner c (createBarCoeff j (annihilateBarCoeffSucc j c)) = orthoInner c c := by
    rw [← car_orthoInner_add_right, car_vec_succ, if_pos rfl]
  have key : (((‖createBarCoeff j c‖ ^ 2 + ‖annihilateBarCoeffSucc j c‖ ^ 2 : ℝ)) : ℂ) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    calc (((‖createBarCoeff j c‖ ^ 2 + ‖annihilateBarCoeffSucc j c‖ ^ 2 : ℝ)) : ℂ)
        = orthoInner (createBarCoeff j c) (createBarCoeff j c) +
            orthoInner (annihilateBarCoeffSucc j c) (annihilateBarCoeffSucc j c) := by
          rw [Complex.ofReal_add, car_orthoInner_self, car_orthoInner_self]
      _ = orthoInner c (annihilateBarCoeffSucc j (createBarCoeff j c)) +
            conj (orthoInner (createBarCoeff j (annihilateBarCoeffSucc j c)) c) := by
          rw [h1, h2, car_orthoInner_self (annihilateBarCoeffSucc j c), Complex.conj_ofReal]
      _ = orthoInner c (annihilateBarCoeffSucc j (createBarCoeff j c)) +
            orthoInner c (createBarCoeff j (annihilateBarCoeffSucc j c)) := by
          rw [← car_orthoInner_symm]
      _ = orthoInner c c := h3
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) := car_orthoInner_self c
  exact_mod_cast key

private theorem car_sign_mem {n : ℕ} (p : ℕ) (J : Finset (Fin n)) (j : Fin n) :
    koszulSign p * wedgeSign J j ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) := by
  rcases neg_one_pow_eq_or ℂ p with h | h <;>
    rcases wedgeSign_eq_one_or_neg_one J j with h' | h' <;>
    simp [koszulSign, h, h']

private theorem car_create_sum {n p q : ℕ} (j : Fin n) (c : FormFiber n p q)
    (I' : MultiIdx n p) (J' : MultiIdx n (q + 1)) :
    FormFiber.coeff (createBarCoeff j c) I' J' =
      ∑ β : FormIdx n p q,
        (if β.1 = I' ∧ j ∉ β.2.1 ∧ J'.1 = insert j β.2.1 then
          koszulSign p * wedgeSign β.2.1 j else 0) * FormFiber.coeff c β.1 β.2 := by
  rw [car_createBar_coeff]
  by_cases hj : j ∈ J'.1
  · rw [dif_pos hj, Fintype.sum_eq_single (I', MultiIdx.erase J' j hj)]
    · split_ifs with h
      · simp only [MultiIdx.coe_erase, wedgeSign_erase_self]
      · exact (h ⟨rfl, MultiIdx.notMem_erase J' j hj, (Finset.insert_erase hj).symm⟩).elim
    · rintro ⟨I, J⟩ hne
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2, h3⟩
      apply hne
      refine Prod.ext h1 (MultiIdx.ext ?_)
      show J.1 = J'.1.erase j
      rw [h3, Finset.erase_insert h2]
  · rw [dif_neg hj]
    symm
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨_, _, h3⟩
    exact hj (by rw [h3]; exact Finset.mem_insert_self j _)

private theorem car_ann_sum {n p q : ℕ} (hq : 1 ≤ q) (j : Fin n) (c : FormFiber n p q)
    (I' : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    FormFiber.coeff (annihilateBarCoeff j c) I' K =
      ∑ β : FormIdx n p q,
        (if β.1 = I' ∧ j ∉ K.1 ∧ β.2.1 = insert j K.1 then
          koszulSign p * wedgeSign K.1 j else 0) * FormFiber.coeff c β.1 β.2 := by
  show koszulSign p * prependCoeff (FormFiber.coeff c I') j K = _
  by_cases hj : j ∈ K.1
  · rw [prependCoeff_of_mem _ hj, mul_zero]
    symm
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨_, h2, _⟩
    exact h2 hj
  · rw [prependCoeff_of_notMem hq _ hj, Fintype.sum_eq_single (I', MultiIdx.insertPred hq j K hj)]
    · split_ifs with h
      · ring
      · exact (h ⟨rfl, hj, rfl⟩).elim
    · rintro ⟨I, J⟩ hne
      rw [if_neg, zero_mul]
      rintro ⟨h1, _, h3⟩
      exact hne (Prod.ext h1 (MultiIdx.ext h3))

/-- [pde:lem:car] Pointwise coefficient formula, canonical anticommutation relations, norm bounds, and frame-independent `{-1, 0, 1}` matrix representations for `ē_j` and `ῑ_j`. -/
theorem car {n : ℕ} :
    (∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}, IsOrthonormalAt G L →
      ∀ {p : ℕ}, p ≤ n → ∀ j : Fin n,
        (∀ {q : ℕ}, 1 ≤ q → q ≤ n →
          ∀ (f : FormFiber n p q) (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
            FormFiber.coeff (frameCoeff L (annihilateBar L j f)) I K =
              koszulSign p * framePrependBar L f I j K) ∧
        (∀ f₀ : FormFiber n p 0, annihilateBar L j f₀ = 0)) ∧
    (∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}, IsOrthonormalAt G L →
      ∀ {p : ℕ}, p ≤ n → ∀ j k : Fin n,
        (∀ f : FormFiber n p 0,
          annihilateBar L k (createBar L j f) = if j = k then f else 0) ∧
        (∀ {r : ℕ}, r + 1 ≤ n → ∀ f : FormFiber n p (r + 1),
          let e₁ : FormFiber n p (r + 1) := annihilateBar L k (createBar L j f)
          let e₂ : FormFiber n p (r + 1) := createBar L j (annihilateBar L k f)
          e₁ + e₂ = if j = k then f else 0)) ∧
    (∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}, IsOrthonormalAt G L →
      ∀ {p q : ℕ}, p ≤ n → 1 ≤ q → q ≤ n →
        ∀ (f : FormFiber n p q) (j : Fin n),
          fiberMetricNorm G (createBar L j f) ≤ fiberMetricNorm G f ∧
          fiberMetricNorm G (annihilateBar L j f) ≤ fiberMetricNorm G f) ∧
    (∀ {p q : ℕ}, p ≤ n → 1 ≤ q → q ≤ n → ∀ j : Fin n,
      ∃ (Me : Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
        (Mi : Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ),
        (∀ α β, Me α β ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)) ∧
        (∀ α β, Mi α β ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)) ∧
        ∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}, IsOrthonormalAt G L →
          ∀ f : FormFiber n p q,
            (∀ (I' : MultiIdx n p) (J' : MultiIdx n (q + 1)),
              FormFiber.coeff (frameCoeff L (createBar L j f)) I' J' =
                ∑ IJ : FormIdx n p q,
                  Me (I', J') IJ * FormFiber.coeff (frameCoeff L f) IJ.1 IJ.2) ∧
            (∀ (I' : MultiIdx n p) (K : MultiIdx n (q - 1)),
              FormFiber.coeff (frameCoeff L (annihilateBar L j f)) I' K =
                ∑ IJ : FormIdx n p q,
                  Mi (I', K) IJ * FormFiber.coeff (frameCoeff L f) IJ.1 IJ.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) coefficient formula for `ῑ_j` (Steps 1–3) and `ῑ_j = 0` on `(p,0)`-forms
    intro G L hL p _ j
    have hdet := hL.det_frameMatrix_ne_zero
    refine ⟨?_, ?_⟩
    · intro q _ _ f I K
      rw [car_frameCoeff_annihilateBar hdet]
      rfl
    · intro f₀
      apply car_frameCoeff_injective hL
      rw [car_frameCoeff_annihilateBar hdet, frameCoeff_zero]
      apply FormFiber.ext
      intro I K
      show koszulSign p * prependCoeff (FormFiber.coeff (frameCoeff L f₀) I) j K = 0
      simp [prependCoeff]
  · -- (2) canonical anticommutation relations (Step 4)
    intro G L hL p _ j k
    have hdet := hL.det_frameMatrix_ne_zero
    refine ⟨?_, ?_⟩
    · intro f
      show @Eq (FormFiber n p 0) (annihilateBar L k (createBar L j f)) (if j = k then f else 0)
      apply car_frameCoeff_injective hL
      rw [car_frameCoeff_annihilateBarSucc hdet, car_frameCoeff_createBar hdet, car_vec_zero]
      split_ifs <;> simp
    · intro r _ f
      dsimp only
      apply car_frameCoeff_injective hL
      rw [frameCoeff_add, car_frameCoeff_createBar_annihilateBar hdet,
        car_frameCoeff_annihilateBarSucc hdet, car_frameCoeff_createBar hdet, car_vec_succ]
      split_ifs <;> simp
  · -- (3) norm bounds (Step 5)
    intro G L hL p q _ hq _ f j
    have hdet := hL.det_frameMatrix_ne_zero
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hid := car_norm_sq_identity j (frameCoeff L f)
    have h1 : ‖createBarCoeff j (frameCoeff L f)‖ ^ 2 ≤ ‖frameCoeff L f‖ ^ 2 := by
      nlinarith [sq_nonneg ‖annihilateBarCoeffSucc j (frameCoeff L f)‖]
    have h2 : ‖annihilateBarCoeffSucc j (frameCoeff L f)‖ ^ 2 ≤ ‖frameCoeff L f‖ ^ 2 := by
      nlinarith [sq_nonneg ‖createBarCoeff j (frameCoeff L f)‖]
    constructor
    · unfold fiberMetricNorm
      rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL, fiberMetricNormSq_eq_norm_sq_frameCoeff hL,
        car_frameCoeff_createBar hdet]
      exact Real.sqrt_le_sqrt h1
    · unfold fiberMetricNorm
      rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL, fiberMetricNormSq_eq_norm_sq_frameCoeff hL,
        car_frameCoeff_annihilateBar hdet]
      exact Real.sqrt_le_sqrt h2
  · -- (4) frame-independent `{-1, 0, 1}` matrices (Step 2)
    intro p q _ hq _ j
    refine ⟨Matrix.of fun α β =>
        if β.1 = α.1 ∧ j ∉ β.2.1 ∧ α.2.1 = insert j β.2.1 then
          koszulSign p * wedgeSign β.2.1 j else 0,
      Matrix.of fun α β =>
        if β.1 = α.1 ∧ j ∉ α.2.1 ∧ β.2.1 = insert j α.2.1 then
          koszulSign p * wedgeSign α.2.1 j else 0, ?_, ?_, ?_⟩
    · intro α β
      rw [Matrix.of_apply]
      split_ifs
      · exact car_sign_mem p _ j
      · simp
    · intro α β
      rw [Matrix.of_apply]
      split_ifs
      · exact car_sign_mem p _ j
      · simp
    · intro G L hL f
      have hdet := hL.det_frameMatrix_ne_zero
      refine ⟨fun I' J' => ?_, fun I' K => ?_⟩
      · rw [car_frameCoeff_createBar hdet]
        simp only [Matrix.of_apply]
        exact car_create_sum j (frameCoeff L f) I' J'
      · rw [car_frameCoeff_annihilateBar hdet]
        simp only [Matrix.of_apply]
        exact car_ann_sum hq j (frameCoeff L f) I' K

end Catlin.C87
