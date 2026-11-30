import Catlin.Standard.Algebra.DetLeibniz
import Catlin.Standard.Algebra.Adjugate

/-!
# Catlin.Standard.Algebra.CramerAux

Complementary algebraic and quantitative Cramer/adjugate/perturbation lemmas backing `found:cramer`
(`Catlin.Cited.cramer`) and its downstream users `c87:aux:W7b-Ltheta`, `c87:aux:W7b-Gamma`, and
`c87:aux:W7b-lift`, built on top of `Catlin.Standard.Algebra.DetLeibniz` and
`Catlin.Standard.Algebra.Adjugate`.

## Main results

1. **Universal integer polynomial representation of `Matrix.adjugate` (`adjugateIntPoly`):**
   Each entry `A.adjugate i j` (`i, j : Fin m`) is obtained by evaluating a universal homogeneous
   polynomial `adjugateIntPoly m i j : MvPolynomial (Fin m × Fin m) ℤ` of exact total degree
   `m - 1` whose coefficients lie in `{-1, 0, 1}` (hence `|coeff| ≤ 1 ≤ (m - 1)!`) and whose
   `ℓ¹` coefficient sum `∑ d ∈ support, |coeff d|` equals `(m - 1)!`.
2. **Cramer's linear system rule, uniqueness, linearity, Schur complement, and resolvent identity:**
   `mulVec` and coordinate-sum characterizations of `A x = b` when `A.det ≠ 0`, explicit Cramer
   quotient `(A.updateCol i b).det / A.det`, parameter linearity for `W7b-Ltheta`, field-level
   Schur complement `det_fromBlocks_schur₁₁` / `det_fromBlocks_schur₂₂`, and `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹`.
3. **Quantitative inverse, perturbation, Lipschitz, and column-scaled bounds:**
   `Fintype` inverse entry bounds, `W7b-Gamma` `K = 1` / `(√n)⁻¹` bound, `W7b-Ltheta` determinant
   perturbation lower bounds and `A⁻¹ - B⁻¹` Lipschitz bounds, and `W7b-lift` column-scaled
   matrix/operator-norm inverse bounds (`‖D i j‖ ≤ K * M j`, `c * ∏ j, M j ≤ ‖D.det‖`).
-/

set_option autoImplicit false

namespace Catlin.Standard.Algebra

/-! ### 1. Universal integer polynomial representation of `Matrix.adjugate` -/

/-- The generic `m × m` matrix of indeterminates `X (r, c)` over `MvPolynomial (Fin m × Fin m) ℤ`. -/
noncomputable def genericMatrix (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) ℤ) :=
  Matrix.of fun r c => MvPolynomial.X (r, c)

/-- Universal integer polynomial in the `m²` matrix entries representing `(adj A)_{i, j}`. -/
noncomputable def adjugateIntPoly (m : ℕ) (i j : Fin m) :
    MvPolynomial (Fin m × Fin m) ℤ :=
  (genericMatrix m).adjugate i j

/-- Evaluating `adjugateIntPoly m i j` on the entries of `A : Matrix (Fin m) (Fin m) R` over any
commutative ring `R` yields `A.adjugate i j`. -/
theorem eval₂_adjugateIntPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun p : Fin m × Fin m => A p.1 p.2)
      (adjugateIntPoly m i j) = A.adjugate i j := by
  let φ : MvPolynomial (Fin m × Fin m) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin m × Fin m => A p.1 p.2)
  have hmap : φ.mapMatrix (genericMatrix m) = A := by
    ext r c
    simp [φ, genericMatrix]
  have hadj := congrFun (congrFun (φ.map_adjugate (genericMatrix m)) i) j
  rw [hmap] at hadj
  simpa [φ, adjugateIntPoly] using hadj

private theorem prod_X_eq_monomial {α β : Type*} [DecidableEq α]
    (s : Finset α) (g : α → β) :
    (∏ a ∈ s, (MvPolynomial.X (g a) : MvPolynomial β ℤ)) =
      MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (g a) 1) (1 : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s' hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private noncomputable def permMonomial {m : ℕ} (j : Fin m) (σ : Equiv.Perm (Fin m)) :
    (Fin m × Fin m) →₀ ℕ :=
  ∑ r ∈ Finset.univ.erase j, Finsupp.single (r, σ r) 1

private theorem permMonomial_apply_ne {m : ℕ} {j r : Fin m} (hr : r ≠ j)
    (σ : Equiv.Perm (Fin m)) (c : Fin m) :
    permMonomial j σ (r, c) = if σ r = c then 1 else 0 := by
  unfold permMonomial
  rw [Finsupp.finsetSum_apply]
  have hmem : r ∈ (Finset.univ.erase j : Finset (Fin m)) :=
    Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
  rw [Finset.sum_eq_single r]
  · simp [Finsupp.single_apply, eq_comm]
  · intro r' _ hr'
    have hne : (r', σ r') ≠ (r, c) := fun h => hr' (congrArg Prod.fst h)
    simp [hne]
  · intro hnot
    exact absurd hmem hnot

private theorem permMonomial_injOn {m : ℕ} (i j : Fin m) :
    Set.InjOn (permMonomial j)
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i) : Set (Equiv.Perm (Fin m))) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hEq
  have h1 : σ₁ j = i := (Finset.mem_filter.mp hσ₁).2
  have h2 : σ₂ j = i := (Finset.mem_filter.mp hσ₂).2
  ext r
  by_cases hr : r = j
  · subst hr
    rw [h1, h2]
  · have eval_eq := congrArg (fun d => d (r, σ₁ r)) hEq
    rw [permMonomial_apply_ne hr σ₁ (σ₁ r), permMonomial_apply_ne hr σ₂ (σ₁ r)] at eval_eq
    simp only [↓reduceIte] at eval_eq
    by_cases hrc : σ₂ r = σ₁ r
    · exact congrArg Fin.val hrc.symm
    · simp [hrc] at eval_eq

private theorem units_zsmul_monomial {β : Type*} (u : ℤˣ) (d : β →₀ ℕ) :
    u • (MvPolynomial.monomial d (1 : ℤ)) = MvPolynomial.monomial d (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact (map_neg (MvPolynomial.monomial d) (1 : ℤ)).symm

private theorem adjugateIntPoly_eq_sum_monomial {m : ℕ} (i j : Fin m) :
    adjugateIntPoly m i j =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
        MvPolynomial.monomial (permMonomial j σ) (Equiv.Perm.sign σ : ℤ) := by
  unfold adjugateIntPoly
  rw [DetLeibniz.adjugate_eq_sum_perm_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [genericMatrix, Matrix.of_apply]
  rw [prod_X_eq_monomial, ← permMonomial, units_zsmul_monomial]

/-- Every coefficient of `adjugateIntPoly m i j` belongs to `{-1, 0, 1}`. -/
theorem coeff_adjugateIntPoly_mem {m : ℕ} (i j : Fin m)
    (d : (Fin m × Fin m) →₀ ℕ) :
    (adjugateIntPoly m i j).coeff d = -1 ∨
    (adjugateIntPoly m i j).coeff d = 0 ∨
    (adjugateIntPoly m i j).coeff d = 1 := by
  classical
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i)
  rw [adjugateIntPoly_eq_sum_monomial i j, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hex : ∃ σ ∈ S, permMonomial j σ = d
  · obtain ⟨σ₀, hσ₀, hd₀⟩ := hex
    rw [Finset.sum_eq_single σ₀]
    · simp only [hd₀, ↓reduceIte]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h
      · right; right; rw [h]; rfl
      · left; rw [h]; rfl
    · intro σ hσ hne
      have hne_d : permMonomial j σ ≠ d := fun hd =>
        hne (permMonomial_injOn i j hσ hσ₀ (hd.trans hd₀.symm))
      simp [hne_d]
    · intro hnot
      exact absurd hσ₀ hnot
  · rw [Finset.sum_eq_zero]
    · right; left; rfl
    · intro σ hσ
      have hne_d : permMonomial j σ ≠ d := fun hd => hex ⟨σ, hσ, hd⟩
      simp [hne_d]

/-- Every integer coefficient of `adjugateIntPoly m i j` has absolute value `≤ 1`. -/
theorem abs_coeff_adjugateIntPoly_le_one {m : ℕ} (i j : Fin m)
    (d : (Fin m × Fin m) →₀ ℕ) :
    |(adjugateIntPoly m i j).coeff d| ≤ 1 := by
  rcases coeff_adjugateIntPoly_mem i j d with h | h | h <;> simp [h]

/-- Every integer coefficient of `adjugateIntPoly m i j` has absolute value bounded by `(m - 1)!`. -/
theorem abs_coeff_adjugateIntPoly_le_factorial {m : ℕ} (i j : Fin m)
    (d : (Fin m × Fin m) →₀ ℕ) :
    |(adjugateIntPoly m i j).coeff d| ≤ ((m - 1).factorial : ℤ) := by
  have h1 : (1 : ℤ) ≤ ((m - 1).factorial : ℤ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  exact (abs_coeff_adjugateIntPoly_le_one i j d).trans h1

/-- The monomial support of `adjugateIntPoly m i j` is the bijective image of
`{σ : Equiv.Perm (Fin m) | σ j = i}` under `permMonomial j`. -/
theorem support_adjugateIntPoly {m : ℕ} (i j : Fin m) :
    (adjugateIntPoly m i j).support =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i)).image (permMonomial j) := by
  classical
  ext d
  rw [MvPolynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    rw [adjugateIntPoly_eq_sum_monomial i j, MvPolynomial.coeff_sum] at hne
    obtain ⟨σ, hσ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_monomial] at hterm
    split_ifs at hterm with hd
    · exact ⟨σ, hσ, hd⟩
    · exact absurd rfl hterm
  · rintro ⟨σ₀, hσ₀, rfl⟩
    rw [adjugateIntPoly_eq_sum_monomial i j, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single σ₀]
    · simp only [↓reduceIte]
      exact Units.ne_zero _
    · intro σ hσ hne
      have hne_d : permMonomial j σ ≠ permMonomial j σ₀ := fun hd =>
        hne (permMonomial_injOn i j hσ hσ₀ hd)
      simp [hne_d]
    · intro hnot
      exact absurd hσ₀ hnot

/-- The `ℓ¹` sum of absolute values of all coefficients of `adjugateIntPoly m i j` equals
`(m - 1)!`. -/
theorem sum_abs_coeff_adjugateIntPoly {m : ℕ} (i j : Fin m) :
    (∑ d ∈ (adjugateIntPoly m i j).support, |(adjugateIntPoly m i j).coeff d|) =
      ((m - 1).factorial : ℤ) := by
  classical
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i)
  rw [support_adjugateIntPoly i j, Finset.sum_image (permMonomial_injOn i j)]
  have hterm : ∀ σ ∈ S, |(adjugateIntPoly m i j).coeff (permMonomial j σ)| = 1 := by
    intro σ hσ
    rw [adjugateIntPoly_eq_sum_monomial i j, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single σ]
    · simp only [↓reduceIte]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · intro τ hτ hne
      have hne_d : permMonomial j τ ≠ permMonomial j σ := fun hd =>
        hne (permMonomial_injOn i j hτ hσ hd)
      simp [hne_d]
    · intro hnot
      exact absurd hσ hnot
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : S.card = (m - 1).factorial := by
    simpa [S, Fintype.card_fin] using DetLeibniz.card_perm_apply_eq j i
  rw [hcard]

/-- `adjugateIntPoly m i j` is homogeneous of degree `m - 1`. -/
theorem isHomogeneous_adjugateIntPoly {m : ℕ} (i j : Fin m) :
    (adjugateIntPoly m i j).IsHomogeneous (m - 1) := by
  unfold adjugateIntPoly
  rw [DetLeibniz.adjugate_eq_sum_perm_filter]
  have hcard : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsum :
      ∀ (s : Finset (Equiv.Perm (Fin m)))
        (f : Equiv.Perm (Fin m) → MvPolynomial (Fin m × Fin m) ℤ),
        (∀ σ ∈ s, (f σ).IsHomogeneous (m - 1)) →
          (∑ σ ∈ s, f σ).IsHomogeneous (m - 1) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin m × Fin m) ℤ (m - 1)
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  refine hsum _ _ fun σ _ => ?_
  have hprod :
      ∀ (t : Finset (Fin m)),
        (∏ r ∈ t, genericMatrix m r (σ r)).IsHomogeneous t.card := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m × Fin m) ℤ
    | @insert r t' hr ih =>
      rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, add_comm]
      simpa [genericMatrix] using (MvPolynomial.isHomogeneous_X ℤ (r, σ r)).mul ih
  have hp : (∏ r ∈ Finset.univ.erase j, genericMatrix m r (σ r)).IsHomogeneous (m - 1) := by
    rw [← hcard]
    exact hprod (Finset.univ.erase j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [Units.smul_def, h] using hp
  · have hneg : (-(∏ r ∈ Finset.univ.erase j, genericMatrix m r (σ r))).IsHomogeneous (m - 1) := by
      have hc1 : (MvPolynomial.C (-1 : ℤ) : MvPolynomial (Fin m × Fin m) ℤ).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin m × Fin m) (-1 : ℤ)
      simpa using hc1.mul hp
    simpa [Units.smul_def, h] using hneg

/-- `adjugateIntPoly m i j` has exact total degree `m - 1` (note `i : Fin m` forces `1 ≤ m`). -/
theorem totalDegree_adjugateIntPoly {m : ℕ} (i j : Fin m) :
    (adjugateIntPoly m i j).totalDegree = m - 1 := by
  refine (isHomogeneous_adjugateIntPoly i j).totalDegree ?_
  intro hzero
  have hsum := sum_abs_coeff_adjugateIntPoly i j
  rw [hzero, MvPolynomial.support_zero, Finset.sum_empty] at hsum
  have hpos : (0 : ℤ) < ((m - 1).factorial : ℤ) := by positivity
  linarith

/-! ### 2. Cramer's linear system rule, Schur complement, and resolvent identity -/

/-- Over a field `𝕜`, if `A.det ≠ 0`, then `A.mulVec x = b` iff `x = A⁻¹.mulVec b`. -/
theorem mulVec_eq_iff_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (x b : ι → 𝕜) :
    A.mulVec x = b ↔ x = A⁻¹.mulVec b := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, inv_mul_cancel_of_det_ne_zero hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, mul_inv_cancel_of_det_ne_zero hdet, Matrix.one_mulVec]

/-- Unique solvability of `A.mulVec x = b` over a field `𝕜` when `A.det ≠ 0`. -/
theorem existsUnique_mulVec_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (b : ι → 𝕜) :
    ∃! x : ι → 𝕜, A.mulVec x = b :=
  ⟨A⁻¹.mulVec b, (mulVec_eq_iff_eq_inv_mulVec hdet _ b).mpr rfl,
    fun _ hx => (mulVec_eq_iff_eq_inv_mulVec hdet _ b).mp hx⟩

/-- Unconditional entrywise Cramer quotient identity `(A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det`
over any field `𝕜`. -/
theorem inv_mulVec_apply_eq_cramer_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ι) :
    (A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det := by
  rw [inv_eq_inv_det_smul_adjugate, Matrix.smul_mulVec, Pi.smul_apply,
    ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, smul_eq_mul, div_eq_inv_mul]

/-- Entrywise expansion `(A⁻¹.mulVec b) i = (∑ j, A.adjugate i j * b j) / A.det` over any field `𝕜`. -/
theorem inv_mulVec_apply_eq_sum_adjugate_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ι) :
    (A⁻¹.mulVec b) i = (∑ j : ι, A.adjugate i j * b j) / A.det := by
  rw [inv_eq_inv_det_smul_adjugate, Matrix.smul_mulVec, Pi.smul_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, div_eq_inv_mul]

/-- Coordinate-sum equivalence for linear systems (`c87:aux:W7b-Ltheta` Step 1/7): when `A.det ≠ 0`,
`∀ r, ∑ k, A r k * x k = b r` holds iff `∀ k, x k = ∑ r, A⁻¹ k r * b r`. -/
theorem sum_mul_eq_iff_eq_sum_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (x b : ι → 𝕜) :
    (∀ r : ι, ∑ k : ι, A r k * x k = b r) ↔ (∀ k : ι, x k = ∑ r : ι, A⁻¹ k r * b r) := by
  have h1 : (∀ r : ι, ∑ k : ι, A r k * x k = b r) ↔ A.mulVec x = b := by
    simp [funext_iff, Matrix.mulVec, dotProduct]
  have h2 : (∀ k : ι, x k = ∑ r : ι, A⁻¹ k r * b r) ↔ x = A⁻¹.mulVec b := by
    simp [funext_iff, Matrix.mulVec, dotProduct]
  rw [h1, h2]
  exact mulVec_eq_iff_eq_inv_mulVec hdet x b

/-- Parameter linearity of `A⁻¹.mulVec` on a linear combination `∑ s, θ s • g s`
(`c87:aux:W7b-Ltheta` Step 7(a)). -/
theorem inv_mulVec_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (θ : κ → 𝕜) (g : κ → ι → 𝕜) (k : ι) :
    (A⁻¹.mulVec (∑ s : κ, θ s • g s)) k = ∑ s : κ, θ s * (A⁻¹.mulVec (g s) k) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Negated parameter linearity of `A⁻¹.mulVec` on `- ∑ s, θ s • g s`
(`M(w) a(w) = - g_θ(w)` in `c87:aux:W7b-Ltheta` Step 1/7(a)). -/
theorem inv_mulVec_neg_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (θ : κ → 𝕜) (g : κ → ι → 𝕜) (k : ι) :
    (A⁻¹.mulVec (- ∑ s : κ, θ s • g s)) k = ∑ s : κ, θ s * (-(A⁻¹.mulVec (g s) k)) := by
  rw [Matrix.mulVec_neg, Pi.neg_apply, inv_mulVec_sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Upper-left Schur complement determinant formula over a field (`c87:aux:W7b-Ltheta` Step 5 and
`c87:aux:W7b-case-l2` Step 11): if `A.det ≠ 0`, then
`(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`. -/
theorem det_fromBlocks_schur₁₁ {𝕜 : Type*} [Field 𝕜]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ 𝕜) (B : Matrix m₁ m₂ 𝕜) (C : Matrix m₂ m₁ 𝕜) (D : Matrix m₂ m₂ 𝕜)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  have hunit : IsUnit A := (isUnit_matrix_iff_det_ne_zero A).mpr hA
  let _ : Invertible A := hunit.invertible
  have hinv : (⅟A : Matrix m₁ m₁ 𝕜) = A⁻¹ :=
    (Matrix.inv_eq_left_inv (invOf_mul_self A)).symm
  rw [Matrix.det_fromBlocks₁₁ A B C D, hinv]

/-- Lower-right Schur complement determinant formula over a field: if `D.det ≠ 0`, then
`(Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det`. -/
theorem det_fromBlocks_schur₂₂ {𝕜 : Type*} [Field 𝕜]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ 𝕜) (B : Matrix m₁ m₂ 𝕜) (C : Matrix m₂ m₁ 𝕜) (D : Matrix m₂ m₂ 𝕜)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det := by
  have hunit : IsUnit D := (isUnit_matrix_iff_det_ne_zero D).mpr hD
  let _ : Invertible D := hunit.invertible
  have hinv : (⅟D : Matrix m₂ m₂ 𝕜) = D⁻¹ :=
    (Matrix.inv_eq_left_inv (invOf_mul_self D)).symm
  rw [Matrix.det_fromBlocks₂₂ A B C D, hinv, mul_comm]

/-- Resolvent difference identity `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹` over a field when `A.det ≠ 0`
and `B.det ≠ 0`. -/
theorem inv_sub_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A B : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  calc
    A⁻¹ - B⁻¹
      = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
          rw [mul_inv_cancel_of_det_ne_zero hB, inv_mul_cancel_of_det_ne_zero hA,
            mul_one, one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
          rw [mul_sub, sub_mul, mul_assoc, mul_assoc]

/-! ### 3. Quantitative inverse, perturbation, Lipschitz, and column-scaled bounds -/

/-- `Fintype` entrywise modulus bound on `A⁻¹`: if `0 ≤ K`, `‖A r c'‖ ≤ K`, and `0 < c ≤ ‖A.det‖`,
then `‖A⁻¹ i j‖ ≤ ((card ι - 1)! * K ^ (card ι - 1)) / c`. -/
theorem norm_inv_apply_fintype_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix ι ι 𝕜) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : ι, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : ι) :
    ‖A⁻¹ i j‖ ≤
      (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c := by
  rw [inv_apply_eq_adjugate_div_det, norm_div]
  have hadj : ‖A.adjugate i j‖ ≤
      ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) :=
    norm_adjugate_apply_fintype_le A hA i j
  have hnum_nonneg :
      0 ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) := by positivity
  calc
    ‖A.adjugate i j‖ / ‖A.det‖
      ≤ (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / ‖A.det‖ :=
        div_le_div_of_nonneg_right hadj (norm_nonneg _)
    _ ≤ (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c :=
        div_le_div_of_nonneg_left hnum_nonneg hc_pos hc_det

/-- Unit-entry specialization (`K = 1`) of `norm_inv_apply_fintype_le` (`c87:aux:W7b-Gamma`):
if `‖A r c'‖ ≤ 1` and `0 < c ≤ ‖A.det‖`, then `‖A⁻¹ i j‖ ≤ (card ι - 1)! / c`. -/
theorem norm_inv_apply_le_of_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix ι ι 𝕜) {c : ℝ}
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ 1)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : ι) :
    ‖A⁻¹ i j‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) / c := by
  simpa using norm_inv_apply_fintype_le A zero_le_one hA hc_pos hc_det i j

/-- Direct inverse entry bound for `c87:aux:W7b-Gamma` Step 3: if `Fintype.card ι ≤ n`, `0 < n`,
`‖A r c'‖ ≤ 1`, and `(Real.sqrt n)⁻¹ ≤ ‖A.det‖`, then `A.det ≠ 0` and every entry of `A⁻¹`
has norm `≤ (n - 1)! * √n`. -/
theorem norm_inv_apply_le_factorial_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (A : Matrix ι ι 𝕜) (hcard : Fintype.card ι ≤ n) (hn : 0 < n)
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ 1)
    (hdet : (Real.sqrt (n : ℝ))⁻¹ ≤ ‖A.det‖) :
    A.det ≠ 0 ∧ ∀ i j : ι, ‖A⁻¹ i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hinv_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.mpr hsqrt_pos
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdet
    linarith
  refine ⟨hdet_ne, fun i j => ?_⟩
  have h1 := norm_inv_apply_le_of_le_one A hA hinv_pos hdet i j
  rw [div_inv_eq_mul] at h1
  have hfact : ((Fintype.card ι - 1).factorial : ℝ) ≤ ((n - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le_sub_right hcard 1)
  exact h1.trans (mul_le_mul_of_nonneg_right hfact hsqrt_pos.le)

/-- Entrywise bound on `A⁻¹.mulVec b` (`c87:aux:W7b-Ltheta` Steps 7 & 9): if `0 ≤ K`,
`‖A r c'‖ ≤ K`, `0 < c ≤ ‖A.det‖`, `0 ≤ B_b`, and `‖b j‖ ≤ B_b`, then
`‖(A⁻¹.mulVec b) i‖ ≤ ((card ι * (card ι - 1)! * K ^ (card ι - 1)) / c) * B_b ≤ ((card ι)! * K ^ (card ι - 1) / c) * B_b`. -/
theorem norm_inv_mulVec_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix ι ι 𝕜) {b : ι → 𝕜} {K c B_b : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : ι, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖)
    (hB_nonneg : 0 ≤ B_b) (hb : ∀ j : ι, ‖b j‖ ≤ B_b) (i : ι) :
    ‖(A⁻¹.mulVec b) i‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) * B_b ∧
    ‖(A⁻¹.mulVec b) i‖ ≤
      ((((Fintype.card ι).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c) * B_b := by
  let M_inv : ℝ := (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c
  have hM_nonneg : 0 ≤ M_inv := by positivity
  have hsum : ‖(A⁻¹.mulVec b) i‖ ≤ (Fintype.card ι : ℝ) * M_inv * B_b := by
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j : ι, ‖A⁻¹ i j * b j‖ ≤ M_inv * B_b := fun j => by
      rw [norm_mul]
      exact mul_le_mul (norm_inv_apply_fintype_le A hK hA hc_pos hc_det i j) (hb j)
        (norm_nonneg _) hM_nonneg
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hfirst : ‖(A⁻¹.mulVec b) i‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) * B_b := by
    refine hsum.trans_eq ?_
    dsimp [M_inv]
    ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
  refine div_le_div_of_nonneg_right ?_ hc_pos.le
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real (Fintype.card ι)) (by positivity)

/-- Reverse-triangle determinant lower bound (`c87:aux:W7b-Ltheta` Steps 5 & 6): if `c ≤ ‖A.det‖`
and `‖B.det - A.det‖ ≤ d`, then `c - d ≤ ‖B.det‖`. -/
theorem det_norm_lower_of_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] {A B : Matrix ι ι 𝕜} {c d : ℝ}
    (hc : c ≤ ‖A.det‖) (hd : ‖B.det - A.det‖ ≤ d) :
    c - d ≤ ‖B.det‖ := by
  have htri : ‖A.det‖ ≤ ‖B.det‖ + ‖A.det - B.det‖ := norm_le_norm_add_norm_sub' A.det B.det
  rw [norm_sub_rev] at htri
  linarith

/-- Perturbation lower bound for `‖B.det‖` from entrywise closeness to `A`
(`c87:aux:W7b-Ltheta` Steps 5 & 6). -/
theorem det_norm_lower_of_entry_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A B : Matrix ι ι 𝕜) {K D c : ℝ} (hK : 0 ≤ K)
    (hA : ∀ r l : ι, ‖A r l‖ ≤ K)
    (hB : ∀ r l : ι, ‖B r l‖ ≤ K)
    (hAB : ∀ r l : ι, ‖B r l - A r l‖ ≤ D)
    (hc : c ≤ ‖A.det‖) :
    c - (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
      K ^ (Fintype.card ι - 1) * D ≤ ‖B.det‖ :=
  det_norm_lower_of_sub_le hc (DetLeibniz.norm_det_sub_det_le B A hK hB hA hAB)

/-- Quantitative Lipschitz bound for `Matrix.adjugate` on `Fin m`:
`‖A.adjugate i j - B.adjugate i j‖ ≤ (m - 1) * (m - 1)! * K ^ (m - 2) * D`. -/
theorem norm_adjugate_sub_adjugate_le {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) 𝕜) {K D : ℝ} (hK : 0 ≤ K)
    (hA : ∀ r c : Fin m, ‖A r c‖ ≤ K)
    (hB : ∀ r c : Fin m, ‖B r c‖ ≤ K)
    (hAB : ∀ r c : Fin m, ‖A r c - B r c‖ ≤ D)
    (i j : Fin m) :
    ‖A.adjugate i j - B.adjugate i j‖ ≤
      ((m - 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ) * K ^ (m - 2) * D := by
  rw [adjugate_fin_eq_det_submatrix A i j, adjugate_fin_eq_det_submatrix B i j, ← mul_sub]
  have hsign : ‖(-1 : 𝕜) ^ ((i : ℕ) + (j : ℕ))‖ = 1 := by
    rcases neg_one_pow_eq_or 𝕜 ((i : ℕ) + (j : ℕ)) with h | h <;> simp [h]
  rw [norm_mul, hsign, one_mul]
  exact DetLeibniz.norm_det_sub_det_le_fin
    (A.submatrix (finSkip j) (finSkip i))
    (B.submatrix (finSkip j) (finSkip i))
    hK
    (fun r c => hA (finSkip j r) (finSkip i c))
    (fun r c => hB (finSkip j r) (finSkip i c))
    (fun r c => hAB (finSkip j r) (finSkip i c))

/-- Quantitative entrywise Lipschitz bound for `A⁻¹ - B⁻¹` on `‖det‖ ≥ c > 0`
(`c87:aux:W7b-Ltheta` Step 10(d)). -/
theorem norm_inv_sub_inv_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A B : Matrix ι ι 𝕜) {K c D : ℝ}
    (hK : 0 ≤ K)
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ K)
    (hB : ∀ r c' : ι, ‖B r c'‖ ≤ K)
    (hc_pos : 0 < c) (hAdet : c ≤ ‖A.det‖) (hBdet : c ≤ ‖B.det‖)
    (hAB : ∀ r c' : ι, ‖A r c' - B r c'‖ ≤ D) (i j : ι) :
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) ^ 2 * D ∧
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      ((((Fintype.card ι).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c) ^ 2 * D := by
  have hA_ne : A.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hAdet; linarith
  have hB_ne : B.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hBdet; linarith
  have hD_nonneg : 0 ≤ D := (norm_nonneg (A i j - B i j)).trans (hAB i j)
  let M_inv : ℝ := (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c
  have hM_nonneg : 0 ≤ M_inv := by positivity
  have hEq : A⁻¹ i j - B⁻¹ i j = (A⁻¹ * (B - A) * B⁻¹) i j := by
    rw [← inv_sub_inv_eq hA_ne hB_ne, Matrix.sub_apply]
  have hsum : ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      ((Fintype.card ι : ℝ) * M_inv) ^ 2 * D := by
    rw [hEq, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    have houter : ∀ q : ι,
        ‖∑ p : ι, A⁻¹ i p * (B - A) p q * B⁻¹ q j‖ ≤
          (Fintype.card ι : ℝ) * (M_inv * D * M_inv) := fun q => by
      refine (norm_sum_le _ _).trans ?_
      have hinner : ∀ p : ι,
          ‖A⁻¹ i p * (B - A) p q * B⁻¹ q j‖ ≤ M_inv * D * M_inv := fun p => by
        rw [norm_mul, norm_mul, Matrix.sub_apply, norm_sub_rev]
        have h1 : ‖A⁻¹ i p‖ * ‖A p q - B p q‖ ≤ M_inv * D :=
          mul_le_mul (norm_inv_apply_fintype_le A hK hA hc_pos hAdet i p) (hAB p q)
            (norm_nonneg _) hM_nonneg
        exact mul_le_mul h1 (norm_inv_apply_fintype_le B hK hB hc_pos hBdet q j)
          (norm_nonneg _) (mul_nonneg hM_nonneg hD_nonneg)
      refine (Finset.sum_le_sum fun p _ => hinner p).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun q _ => houter q).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hfirst : ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) ^ 2 * D := by
    refine hsum.trans_eq ?_
    dsimp [M_inv]
    ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ hD_nonneg
  refine sq_le_sq₀ (by positivity) (by positivity) |>.mpr ?_
  refine div_le_div_of_nonneg_right ?_ hc_pos.le
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real (Fintype.card ι)) (by positivity)

/-- Column-scaled inverse entry bound (`c87:aux:W7b-lift` Step 1): if `D : Matrix (Fin n) (Fin n) 𝕜`
satisfies `‖D i j‖ ≤ K * M j` (`0 ≤ K`, `0 < M j`) and `c * ∏ j, M j ≤ ‖D.det‖` (`0 < c`), then
`D.det ≠ 0` and `‖D⁻¹ j i‖ ≤ (((n - 1)! * K ^ (n - 1)) / c) * (M j)⁻¹` for all `j, i : Fin n`. -/
theorem norm_inv_colScale_apply_le {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    (D : Matrix (Fin n) (Fin n) 𝕜) {M : Fin n → ℝ} {K c : ℝ}
    (hM : ∀ j : Fin n, 0 < M j)
    (hK : 0 ≤ K)
    (hD : ∀ i j : Fin n, ‖D i j‖ ≤ K * M j)
    (hc_pos : 0 < c)
    (hc_det : c * (∏ j : Fin n, M j) ≤ ‖D.det‖) :
    D.det ≠ 0 ∧
      ∀ j i : Fin n,
        ‖D⁻¹ j i‖ ≤ ((((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) * (M j)⁻¹ := by
  have hprod_pos : 0 < ∏ j : Fin n, M j := Finset.prod_pos fun j _ => hM j
  have hdet_pos : 0 < c * ∏ j : Fin n, M j := mul_pos hc_pos hprod_pos
  have hdet_ne : D.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_det
    linarith
  refine ⟨hdet_ne, fun j i => ?_⟩
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [inv_apply_eq_adjugate_div_det, norm_div, norm_adjugate_apply_eq_norm_minor_det,
      finSkip_succ, finSkip_succ]
    simp only [Nat.add_sub_cancel]
    have hminor :
        ‖(D.submatrix i.succAbove j.succAbove).det‖ ≤
          (m.factorial : ℝ) * K ^ m * ∏ k : Fin m, M (j.succAbove k) := by
      simpa only [Fintype.card_fin] using
        DetLeibniz.norm_det_le_factorial_mul_pow_mul_prod_col
          (D.submatrix i.succAbove j.succAbove)
          (C' := K) (M := fun k : Fin m => M (j.succAbove k))
          (fun r k => hD (i.succAbove r) (j.succAbove k))
    have hprod_split : (∏ l : Fin (m + 1), M l) = M j * ∏ k : Fin m, M (j.succAbove k) :=
      Fin.prod_univ_succAbove M j
    have hMj_ne : M j ≠ 0 := (hM j).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hnum_nonneg :
        0 ≤ (m.factorial : ℝ) * K ^ m * ∏ k : Fin m, M (j.succAbove k) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => (hM (j.succAbove k)).le)
    calc
      ‖(D.submatrix i.succAbove j.succAbove).det‖ / ‖D.det‖
        ≤ ((m.factorial : ℝ) * K ^ m * ∏ k : Fin m, M (j.succAbove k)) / ‖D.det‖ :=
          div_le_div_of_nonneg_right hminor (norm_nonneg _)
      _ ≤ ((m.factorial : ℝ) * K ^ m * ∏ k : Fin m, M (j.succAbove k)) /
            (c * ∏ l : Fin (m + 1), M l) :=
          div_le_div_of_nonneg_left hnum_nonneg hdet_pos hc_det
      _ = (((m.factorial : ℝ) * K ^ m) / c) * (M j)⁻¹ := by
          rw [hprod_split]
          have hsub_ne : (∏ k : Fin m, M (j.succAbove k)) ≠ 0 :=
            (Finset.prod_pos fun k _ => hM (j.succAbove k)).ne'
          field_simp [hMj_ne, hsub_ne, hc_ne]

/-- Euclidean (`Cn n →L[ℂ] Cn n`) operator-norm bound for the inverse of a column-scaled matrix
(`c87:aux:W7b-lift` Step 1): if `‖D i j‖ ≤ K * M j`, `c * ∏ j, M j ≤ ‖D.det‖`, and
`∀ j, (M j)⁻¹ ≤ B_M` (`0 ≤ B_M`, e.g. `B_M = C_ord * M₁⁻¹` when `M₁ ≤ C_ord * M_j`), then any
`L_inv : Cn n →L[ℂ] Cn n` with matrix `D⁻¹` satisfies
`‖L_inv‖ ≤ ((n * (n - 1)! * K ^ (n - 1)) / c) * B_M ≤ ((n! * K ^ (n - 1)) / c) * B_M`. -/
theorem opNorm_clm_inv_colScale_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (L_inv : Catlin.Cn n →L[ℂ] Catlin.Cn n)
    (hL_inv : ∀ v : Catlin.Cn n, ∀ j : Fin n, L_inv v j = ∑ i : Fin n, D⁻¹ j i * v i)
    {M : Fin n → ℝ} {K c B_M : ℝ}
    (hM : ∀ j : Fin n, 0 < M j)
    (hK : 0 ≤ K)
    (hD : ∀ i j : Fin n, ‖D i j‖ ≤ K * M j)
    (hc_pos : 0 < c)
    (hc_det : c * (∏ j : Fin n, M j) ≤ ‖D.det‖)
    (hBM_nonneg : 0 ≤ B_M)
    (hBM : ∀ j : Fin n, (M j)⁻¹ ≤ B_M) :
    ‖L_inv‖ ≤ (((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) * B_M ∧
    ‖L_inv‖ ≤ (((n.factorial : ℝ) * K ^ (n - 1)) / c) * B_M := by
  have hentry := (norm_inv_colScale_apply_le D hM hK hD hc_pos hc_det).2
  let C₀ : ℝ := (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hEntryBM : ∀ j i : Fin n, ‖D⁻¹ j i‖ ≤ C₀ * B_M := fun j i =>
    (hentry j i).trans (mul_le_mul_of_nonneg_left (hBM j) hC₀_nonneg)
  have h1 : ‖L_inv‖ ≤ (n : ℝ) * (C₀ * B_M) :=
    opNorm_clm_le_of_entry_norm_le D⁻¹ L_inv hL_inv (mul_nonneg hC₀_nonneg hBM_nonneg) hEntryBM
  have hfirst : ‖L_inv‖ ≤ (((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) * B_M := by
    refine h1.trans_eq ?_
    dsimp [C₀]
    ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ hBM_nonneg
  refine div_le_div_of_nonneg_right ?_ hc_pos.le
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real n) (by positivity)

/-- Coordinate (`ℓ^∞` vs Euclidean `ℓ²`) bound `‖z j‖ ≤ ‖z‖` on `Catlin.Cn n`
(`c87:aux:W7b-lift` Step 2). -/
theorem cn_coord_norm_le {n : ℕ} (z : Catlin.Cn n) (j : Fin n) :
    ‖z j‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z j

end Catlin.Standard.Algebra
