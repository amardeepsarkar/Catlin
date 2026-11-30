import Mathlib
import Catlin.C87.W5a.Forms

/-!
# Catlin.C87.W5a.FrameCoeff

Frame coefficients of `(p,q)`-forms, creation and annihilation operators, and Cauchy–Binet
isometry with `fiberMetricInner` (Definition 15.11, Catlin 1987, §2):
* `det_submatrix_mul_multiIdx`: Cauchy–Binet formula on strictly increasing multi-indices.
* `exteriorMap A B`: functorial bidegree `(p,q)` exterior-power action (`exteriorMap_comp`,
  `exteriorMap_one`).
* `IsOrthonormalAt G L`, `frameMatrix L`: pointwise `G`-orthonormality `Mᵀ G M̄ = 1`.
* `frameCoeff L f` (`[pde:def:frame-coefficients]`) and inverse `ofFrameCoeff L c`: frame
  coefficients `f_{I,J} = ⟨f, ω_I ∧ ω̄_J⟩_g`, proved invertible (`ofFrameCoeff_frameCoeff`,
  `frameCoeff_ofFrameCoeff`), functorial under change of frame (`frameCoeff_mul_matrix`), and
  isometric with `fiberMetricInner G` (`fiberMetricInner_eq_orthoInner_frameCoeff`).
* `createBarCoeff`, `annihilateBarCoeff`, `createBar`, `annihilateBar`, CAR helpers, and
  `⟨·, ·⟩_g`-adjointness.
* Form-level `formFrameCoeff`, `formFrameCoeffIJ`, `ofFormFrameCoeff`, and `C^k(W ∩ Ω̄)` regularity.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87

/-! ## Cauchy–Binet on `MultiIdx` and functorial `exteriorMap` -/

section CauchyBinet

variable {n p q : ℕ}

theorem sum_formIdx_comm
    (F : MultiIdx n p → MultiIdx n q → MultiIdx n p → MultiIdx n q → ℂ) :
    (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      F I J I' J') =
    (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      F I J I' J') := by
  calc (∑ I, ∑ J, ∑ I', ∑ J', F I J I' J')
      = ∑ I, ∑ I', ∑ J, ∑ J', F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ I', ∑ I, ∑ J, ∑ J', F I J I' J' := Finset.sum_comm
    _ = ∑ I', ∑ I, ∑ J', ∑ J, F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ I', ∑ J', ∑ I, ∑ J, F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Bijection between pairs `(K, π)` (`K : MultiIdx n r`, `π : Perm (Fin r)`) and injective tuples
`t : Fin r → Fin n` via `(K, π) ↦ K.toTuple ∘ π`. -/
noncomputable def multiIdxPermEquivInj (n r : ℕ) :
    MultiIdx n r × Equiv.Perm (Fin r) ≃ {t : Fin r → Fin n // Function.Injective t} := by
  refine Equiv.ofBijective
    (fun ⟨K, π⟩ => ⟨K.toTuple ∘ π, K.injective_toTuple.comp π.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨K₁, π₁⟩ ⟨K₂, π₂⟩ heq
    have hfn : K₁.toTuple ∘ π₁ = K₂.toTuple ∘ π₂ := Subtype.ext_iff.mp heq
    have hK : K₁ = K₂ := by
      apply MultiIdx.ext
      ext x
      rw [K₁.mem_iff_exists_toTuple, K₂.mem_iff_exists_toTuple]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨π₂ (π₁.symm i), ?_⟩
        have h := congrFun hfn (π₁.symm i)
        simpa [Function.comp] using h.symm
      · rintro ⟨j, rfl⟩
        refine ⟨π₁ (π₂.symm j), ?_⟩
        have h := congrFun hfn (π₂.symm j)
        simpa [Function.comp] using h
    subst hK
    refine Prod.ext rfl (Equiv.ext fun i => K₁.injective_toTuple ?_)
    exact congrFun hfn i
  · rintro ⟨t, ht⟩
    let s : Finset (Fin n) := Finset.univ.image t
    have hcard : s.card = r := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    let K : MultiIdx n r := ⟨s, hcard⟩
    have hmem : ∀ i : Fin r, ∃ j : Fin r, K.toTuple j = t i := fun i =>
      (K.mem_iff_exists_toTuple (t i)).mp (Finset.mem_image_of_mem t (Finset.mem_univ i))
    choose g hg using hmem
    have hginj : Function.Injective g := fun i₁ i₂ hgi =>
      ht (by rw [← hg i₁, ← hg i₂, hgi])
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨⟨K, π⟩, Subtype.ext (funext fun i => hg i)⟩

theorem det_submatrix_comp_perm {r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin r → Fin n) (k : Fin r → Fin n) (π : Equiv.Perm (Fin r)) :
    (A.submatrix i (k ∘ π)).det =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (A.submatrix i k).det := by
  have hsub : A.submatrix i (k ∘ π) = ((A.submatrix i k).transpose.submatrix π id).transpose := by
    ext a b
    rfl
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]

/-- Cauchy–Binet formula for `(A * B)` on strictly increasing multi-indices `I, I' : MultiIdx n r`. -/
theorem det_submatrix_mul_multiIdx {r : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (I I' : MultiIdx n r) :
    ((A * B).submatrix I.toTuple I'.toTuple).det =
      ∑ K : MultiIdx n r,
        (A.submatrix I.toTuple K.toTuple).det * (B.submatrix K.toTuple I'.toTuple).det := by
  classical
  have hexp : ((A * B).submatrix I.toTuple I'.toTuple).det =
      ∑ t : Fin r → Fin n,
        (A.submatrix I.toTuple t).det * ∏ a : Fin r, B (t a) (I'.toTuple a) := by
    rw [Matrix.det_apply]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ a : Fin r, ∑ k : Fin n, A (I.toTuple (σ a)) k * B k (I'.toTuple a)) =
        ∑ t : Fin r → Fin n,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ a : Fin r, A (I.toTuple (σ a)) (t a)) * (∏ a : Fin r, B (t a) (I'.toTuple a)) := by
      intro σ
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  let term : (Fin r → Fin n) → ℂ := fun t =>
    (A.submatrix I.toTuple t).det * ∏ a : Fin r, B (t a) (I'.toTuple a)
  have hvanish : ∀ t : Fin r → Fin n, ¬ Function.Injective t → term t = 0 := by
    intro t hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a₁, a₂, hta, hne⟩ := hnot
    have hd0 : (A.submatrix I.toTuple t).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hta])
    simp [term, hd0]
  have hfilt : (∑ t : Fin r → Fin n, term t) =
      ∑ t : {t : Fin r → Fin n // Function.Injective t}, term t.1 := by
    calc (∑ t : Fin r → Fin n, term t)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin r → Fin n => Function.Injective t), term t := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : Function.Injective t
            · simp [ht]
            · simp [ht, hvanish t ht]
      _ = ∑ t : {t : Fin r → Fin n // Function.Injective t}, term t.1 :=
            Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) term
  rw [hfilt, ← (multiIdxPermEquivInj n r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hK : ∀ π : Equiv.Perm (Fin r),
      term (multiIdxPermEquivInj n r (K, π)).1 =
        (A.submatrix I.toTuple K.toTuple).det *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ a : Fin r, B (K.toTuple (π a)) (I'.toTuple a)) := by
    intro π
    have hval : (multiIdxPermEquivInj n r (K, π)).1 = K.toTuple ∘ π := rfl
    simp only [term, hval, det_submatrix_comp_perm, Function.comp_apply]
    ring
  simp_rw [hK, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

/-- Functorial `(p,q)` exterior-power map induced by `A, B : Matrix (Fin n) (Fin n) ℂ` on
`FormFiber n p q`. -/
noncomputable def exteriorMap (A B : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    FormFiber n p q :=
  FormFiber.ofCoeff fun I J =>
    ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      FormFiber.coeff f I' J' *
        (A.submatrix I'.toTuple I.toTuple).det *
        (B.submatrix J'.toTuple J.toTuple).det

@[simp] theorem exteriorMap_one (f : FormFiber n p q) :
    exteriorMap (1 : Matrix (Fin n) (Fin n) ℂ) 1 f = f := by
  apply FormFiber.ext
  intro I J
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, det_submatrix_one_toTuple]
  rw [Fintype.sum_eq_single I (fun I' hI' => by simp [hI'])]
  rw [Fintype.sum_eq_single J (fun J' hJ' => by simp [hJ'])]
  simp

theorem mul_sum_mul_sum {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (P : α → ℂ) (Q : β → ℂ) :
    c * (∑ i : α, P i) * (∑ j : β, Q j) = ∑ i : α, ∑ j : β, c * P i * Q j := by
  have h1 : c * (∑ i : α, P i) = ∑ i : α, c * P i := Finset.mul_sum _ _ _
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

theorem exteriorMap_comp (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    exteriorMap A₂ B₂ (exteriorMap A₁ B₁ f) = exteriorMap (A₁ * A₂) (B₁ * B₂) f := by
  apply FormFiber.ext
  intro I₀ J₀
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, det_submatrix_mul_multiIdx]
  calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' * (A₁.submatrix I'.toTuple I.toTuple).det *
            (B₁.submatrix J'.toTuple J.toTuple).det) *
          (A₂.submatrix I.toTuple I₀.toTuple).det *
          (B₂.submatrix J.toTuple J₀.toTuple).det)
      = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' *
            ((A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            ((B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
    _ = ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          FormFiber.coeff f I' J' *
            ((A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            ((B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) :=
          sum_formIdx_comm _
    _ = ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' *
            (∑ I : MultiIdx n p,
              (A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            (∑ J : MultiIdx n q,
              (B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) := by
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
          exact (mul_sum_mul_sum _ _ _).symm

end CauchyBinet

/-! ## Pointwise orthonormal frames and frame coefficients -/

section PointwiseFrame

variable {n p q : ℕ}

/-- Matrix `M_{ia} = (L_a)_i` whose `a`-th column is the vector `L a ∈ ℂⁿ`. -/
def frameMatrix (L : Fin n → Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i a => L a i

/-- Pointwise `G`-orthonormality of an `n`-tuple `L = (L_1, …, L_n)` of vectors in `T^{1,0}_z`:
`g(L_a, L_b) = δ_{ab}`. -/
def IsOrthonormalAt (G : Matrix (Fin n) (Fin n) ℂ) (L : Fin n → Cn n) : Prop :=
  ∀ a b : Fin n, metricInnerAt G (L a) (L b) = if a = b then 1 else 0

@[simp] theorem frameMatrix_coord : frameMatrix (Cn.e : Fin n → Cn n) = 1 := by
  ext i a
  simp [frameMatrix, Cn.e, Matrix.one_apply]

theorem map_conj_one : (1 : Matrix (Fin n) (Fin n) ℂ).map conj = 1 := by
  ext i a
  by_cases hia : i = a <;> simp [Matrix.one_apply, hia]

theorem isOrthonormalAt_one_coord : IsOrthonormalAt (1 : Matrix (Fin n) (Fin n) ℂ) Cn.e := by
  intro a b
  rw [metricInnerAt_one]
  rw [Fintype.sum_eq_single a]
  · by_cases hab : a = b <;> simp [Cn.e, hab]
  · intro j hja
    simp [Cn.e, hja]

theorem isOrthonormalAt_iff_matrix (G : Matrix (Fin n) (Fin n) ℂ) (L : Fin n → Cn n) :
    IsOrthonormalAt G L ↔
      (frameMatrix L).transpose * G * (frameMatrix L).map conj = 1 := by
  have hentry : ∀ a b : Fin n,
      ((frameMatrix L).transpose * G * (frameMatrix L).map conj) a b =
        metricInnerAt G (L a) (L b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, frameMatrix,
      metricInnerAt]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro h
    ext a b
    rw [hentry a b, h a b, Matrix.one_apply]
  · intro h a b
    rw [← hentry a b, congrFun (congrFun h a) b, Matrix.one_apply]

theorem IsOrthonormalAt.det_frameMatrix_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    (frameMatrix L).det ≠ 0 := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalAt.det_G_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    G.det ≠ 0 := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalAt.inv_G_eq {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    G⁻¹ = (frameMatrix L).map conj * (frameMatrix L).transpose := by
  set M := frameMatrix L
  have hm : M.transpose * G * M.map conj = 1 := (isOrthonormalAt_iff_matrix G L).mp h
  have hdetMT : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]
    exact h.det_frameMatrix_ne_zero.isUnit
  have hdetG : IsUnit G.det := h.det_G_ne_zero.isUnit
  calc G⁻¹
      = G⁻¹ * ((M.transpose)⁻¹ * M.transpose) := by
          rw [Matrix.nonsing_inv_mul _ hdetMT, Matrix.mul_one]
    _ = G⁻¹ * (M.transpose)⁻¹ * 1 * M.transpose := by
          simp [Matrix.mul_assoc]
    _ = G⁻¹ * (M.transpose)⁻¹ * (M.transpose * G * M.map conj) * M.transpose := by
          rw [hm]
    _ = G⁻¹ * ((M.transpose)⁻¹ * M.transpose) * G * M.map conj * M.transpose := by
          simp only [Matrix.mul_assoc]
    _ = (G⁻¹ * G) * M.map conj * M.transpose := by
          rw [Matrix.nonsing_inv_mul _ hdetMT, Matrix.mul_one]
    _ = M.map conj * M.transpose := by
          rw [Matrix.nonsing_inv_mul _ hdetG, Matrix.one_mul]

theorem IsOrthonormalAt.transpose_inv_G_eq {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    (G⁻¹).transpose = frameMatrix L * (frameMatrix L).conjTranspose := by
  rw [h.inv_G_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

/-- [pde:def:frame-coefficients] Pointwise frame coefficients `(f_{I,J})` of a covector
`f = ∑' f^E_{I',J'} dz_{I'} ∧ dz̄_{J'} ∈ Λ^{p,q}_z` in the dual coframe `ω_1, …, ω_n` of
`L = (L_1, …, L_n)`:
`f_{I,J} = ∑'_{I', J'} f^E_{I',J'} det(M_{I', I}) det(M̄_{J', J})`, where `M_{ia} = (L_a)_i`.
When `L` is `G`-orthonormal, `f_{I,J} = ⟨f, ω_I ∧ ω̄_J⟩_g` and `|f|_g^2 = ∑' |f_{I,J}|^2`. -/
noncomputable def frameCoeff (L : Fin n → Cn n) (f : FormFiber n p q) : FormFiber n p q :=
  exteriorMap (frameMatrix L) ((frameMatrix L).map conj) f

/-- Reconstruction of the Euclidean covector `f = ∑' c_{I,J} ω_I ∧ ω̄_J` from its frame
coefficients `c : FormFiber n p q` via `(frameMatrix L)⁻¹`. -/
noncomputable def ofFrameCoeff (L : Fin n → Cn n) (c : FormFiber n p q) : FormFiber n p q :=
  exteriorMap (frameMatrix L)⁻¹ ((frameMatrix L)⁻¹.map conj) c

/-- Orthonormal-basis Hermitian inner product on coefficient space `FormFiber n p q`,
**linear in the first slot**: `orthoInner c d = ∑'_{I,J} c_{I,J} conj(d_{I,J})`. -/
noncomputable def orthoInner (c d : FormFiber n p q) : ℂ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, FormFiber.coeff c I J * conj (FormFiber.coeff d I J)

/-- Antisymmetric extension `f_{I, J}` of frame coefficients to arbitrary tuples
`tI : Fin p → Fin n`, `tJ : Fin q → Fin n` (`pde:def:frame-coefficients`). -/
noncomputable def frameTupleCoeff (L : Fin n → Cn n) (f : FormFiber n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) : ℂ :=
  FormFiber.tupleCoeff (frameCoeff L f) tI tJ

/-- Prepended-index frame coefficient `f_{I, jK}` (`|K| = q - 1`, returning `0` at `q = 0` or
`j ∈ K`). -/
noncomputable def framePrependBar (L : Fin n → Cn n) (f : FormFiber n p q)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) : ℂ :=
  FormFiber.prependBar (frameCoeff L f) I j K

@[simp] theorem frameCoeff_zero (L : Fin n → Cn n) :
    frameCoeff L (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [frameCoeff, exteriorMap]

theorem frameCoeff_add (L : Fin n → Cn n) (f₁ f₂ : FormFiber n p q) :
    frameCoeff L (f₁ + f₂) = frameCoeff L f₁ + frameCoeff L f₂ := by
  apply FormFiber.ext
  intro I J
  simp only [frameCoeff, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

theorem frameCoeff_smul (L : Fin n → Cn n) (a : ℂ) (f : FormFiber n p q) :
    frameCoeff L (a • f) = a • frameCoeff L f := by
  apply FormFiber.ext
  intro I J
  simp only [frameCoeff, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

@[simp] theorem frameCoeff_coord (f : FormFiber n p q) :
    frameCoeff Cn.e f = f := by
  simp [frameCoeff]

/-- Change of frame (`pde:lem:Hq-eigen`): if `frameMatrix L' = frameMatrix L * U`, then
`frameCoeff L' f = exteriorMap U (U.map conj) (frameCoeff L f)`. -/
theorem frameCoeff_mul_matrix {L L' : Fin n → Cn n} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : frameMatrix L' = frameMatrix L * U) (f : FormFiber n p q) :
    frameCoeff L' f = exteriorMap U (U.map conj) (frameCoeff L f) := by
  unfold frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, ← hU]

theorem ofFrameCoeff_frameCoeff {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0)
    (f : FormFiber n p q) :
    ofFrameCoeff L (frameCoeff L f) = f := by
  unfold ofFrameCoeff frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet.isUnit, map_conj_one,
    exteriorMap_one]

theorem frameCoeff_ofFrameCoeff {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0)
    (c : FormFiber n p q) :
    frameCoeff L (ofFrameCoeff L c) = c := by
  unfold ofFrameCoeff frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet.isUnit, map_conj_one,
    exteriorMap_one]

private theorem sum_four_factor
    (P : MultiIdx n p → MultiIdx n p → ℂ)
    (Q : MultiIdx n q → MultiIdx n q → ℂ)
    (fc hc : MultiIdx n p → MultiIdx n q → ℂ) :
    (∑ I : MultiIdx n p, ∑ I' : MultiIdx n p, ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
      (∑ A : MultiIdx n p, P I A * conj (P I' A)) *
        (∑ B : MultiIdx n q, Q J B * conj (Q J' B)) *
        fc I J * conj (hc I' J')) =
    ∑ A : MultiIdx n p, ∑ B : MultiIdx n q,
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, fc I J * P I A * Q J B) *
        conj (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, hc I' J' * P I' A * Q J' B) := by
  have hlhs :
      (∑ I : MultiIdx n p, ∑ I' : MultiIdx n p, ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
        (∑ A : MultiIdx n p, P I A * conj (P I' A)) *
          (∑ B : MultiIdx n q, Q J B * conj (Q J' B)) *
          fc I J * conj (hc I' J')) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        ∑ A : MultiIdx n p, ∑ B : MultiIdx n q,
          (fc I J * P I A * Q J B) * conj (hc I' J' * P I' A * Q J' B) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I' _ =>
      Finset.sum_congr rfl fun J' _ => ?_
    have hmul : (∑ A : MultiIdx n p, P I A * conj (P I' A)) *
        (∑ B : MultiIdx n q, Q J B * conj (Q J' B)) * fc I J * conj (hc I' J') =
        (fc I J * conj (hc I' J')) * (∑ A : MultiIdx n p, P I A * conj (P I' A)) *
          (∑ B : MultiIdx n q, Q J B * conj (Q J' B)) := by ring
    rw [hmul, mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    simp only [map_mul]
    ring
  rw [hlhs]
  have hcomm :
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        ∑ A : MultiIdx n p, ∑ B : MultiIdx n q,
          (fc I J * P I A * Q J B) * conj (hc I' J' * P I' A * Q J' B)) =
      ∑ A : MultiIdx n p, ∑ B : MultiIdx n q, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          (fc I J * P I A * Q J B) * conj (hc I' J' * P I' A * Q J' B) := by
    trans (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ A : MultiIdx n p, ∑ B : MultiIdx n q,
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        (fc I J * P I A * Q J B) * conj (hc I' J' * P I' A * Q J' B))
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_formIdx_comm _
    · exact sum_formIdx_comm _
  rw [hcomm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  simp only [map_sum]
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Finset.mul_sum]

/-- Parseval / isometry identity (`pde:def:frame-coefficients`): in any `G`-orthonormal frame `L`,
`⟨f, h⟩_g = ∑'_{I,J} (frameCoeff L f)_{I,J} conj((frameCoeff L h)_{I,J})`. -/
theorem fiberMetricInner_eq_orthoInner_frameCoeff {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f h : FormFiber n p q) :
    fiberMetricInner G f h = orthoInner (frameCoeff L f) (frameCoeff L h) := by
  let P : MultiIdx n p → MultiIdx n p → ℂ := fun I A =>
    ((frameMatrix L).submatrix I.toTuple A.toTuple).det
  let Q : MultiIdx n q → MultiIdx n q → ℂ := fun J B =>
    (((frameMatrix L).map conj).submatrix J.toTuple B.toTuple).det
  have hdet1 : ∀ I I' : MultiIdx n p,
      ((G⁻¹).transpose.submatrix I.toTuple I'.toTuple).det =
        ∑ A : MultiIdx n p, P I A * conj (P I' A) := by
    intro I I'
    rw [hL.transpose_inv_G_eq, det_submatrix_mul_multiIdx]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, RCLike.star_def]
  have hdet2 : ∀ J J' : MultiIdx n q,
      ((G⁻¹).submatrix J.toTuple J'.toTuple).det =
        ∑ B : MultiIdx n q, Q J B * conj (Q J' B) := by
    intro J J'
    rw [hL.inv_G_eq, det_submatrix_mul_multiIdx]
    refine Finset.sum_congr rfl fun B _ => ?_
    congr 1
    have htr : (frameMatrix L).transpose = ((frameMatrix L).map conj).conjTranspose := by
      ext a i
      simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [htr, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, RCLike.star_def]
  unfold fiberMetricInner orthoInner
  simp_rw [hdet1, hdet2]
  have hfc : ∀ A B, FormFiber.coeff (frameCoeff L f) A B =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, FormFiber.coeff f I J * P I A * Q J B := by
    intro A B
    simp [frameCoeff, exteriorMap, P, Q]
  have hhc : ∀ A B, FormFiber.coeff (frameCoeff L h) A B =
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, FormFiber.coeff h I' J' * P I' A * Q J' B := by
    intro A B
    simp [frameCoeff, exteriorMap, P, Q]
  simp_rw [hfc, hhc]
  exact sum_four_factor P Q (FormFiber.coeff f) (FormFiber.coeff h)

theorem fiberMetricNormSq_eq_norm_sq_frameCoeff {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f : FormFiber n p q) :
    fiberMetricNormSq G f = ‖frameCoeff L f‖ ^ 2 := by
  rw [fiberMetricNormSq, fiberMetricInner_eq_orthoInner_frameCoeff hL f f, FormFiber.norm_sq_eq]
  unfold orthoInner
  have h : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff (frameCoeff L f) I J * conj (FormFiber.coeff (frameCoeff L f) I J)) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ((‖FormFiber.coeff (frameCoeff L f) I J‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]

end PointwiseFrame

/-! ## Creation and annihilation operators (`ē_j`, `ῑ_j`) and adjointness -/

section CreationAnnihilation

variable {n p q : ℕ}

/-- Creation operator `ē_j` in frame-coefficient space (`ω̄_j ∧ ·`). -/
noncomputable def createBarCoeff (j : Fin n) (c : FormFiber n p q) : FormFiber n p (q + 1) :=
  FormFiber.ofCoeff fun I J =>
    if hj : j ∈ J.1 then
      koszulSign p * wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erase J j hj)
    else 0

/-- Annihilation operator `ῑ_j` in frame-coefficient space (`(ῑ_j c)_{I, K} = (-1)^p c_{I, jK}`,
returning `0` at `q = 0`). -/
noncomputable def annihilateBarCoeff (j : Fin n) (c : FormFiber n p q) : FormFiber n p (q - 1) :=
  FormFiber.ofCoeff fun I K => koszulSign p * FormFiber.prependBar c I j K

/-- Degree-indexed `(p, q + 1) → (p, q)` wrapper for `annihilateBarCoeff`. -/
noncomputable abbrev annihilateBarCoeffSucc (j : Fin n) (c : FormFiber n p (q + 1)) :
    FormFiber n p q :=
  annihilateBarCoeff j c

/-- Creation operator `ē_j f = ω̄_j ∧ f : Λ^{p,q}_z → Λ^{p,q+1}_z` wrt a frame `L`. -/
noncomputable def createBar (L : Fin n → Cn n) (j : Fin n) (f : FormFiber n p q) :
    FormFiber n p (q + 1) :=
  ofFrameCoeff L (createBarCoeff j (frameCoeff L f))

/-- Annihilation operator `ῑ_j f = ē_j^* f : Λ^{p,q}_z → Λ^{p,q-1}_z` wrt a frame `L`. -/
noncomputable def annihilateBar (L : Fin n → Cn n) (j : Fin n) (f : FormFiber n p q) :
    FormFiber n p (q - 1) :=
  ofFrameCoeff L (annihilateBarCoeff j (frameCoeff L f))

theorem createBarCoeff_coeff_of_mem (j : Fin n) (c : FormFiber n p q)
    (I : MultiIdx n p) {J : MultiIdx n (q + 1)} (hj : j ∈ J.1) :
    FormFiber.coeff (createBarCoeff j c) I J =
      koszulSign p * wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erase J j hj) := by
  simp [createBarCoeff, hj]

theorem createBarCoeff_coeff_of_notMem (j : Fin n) (c : FormFiber n p q)
    (I : MultiIdx n p) {J : MultiIdx n (q + 1)} (hj : j ∉ J.1) :
    FormFiber.coeff (createBarCoeff j c) I J = 0 := by
  simp [createBarCoeff, hj]

/-- `annihilateBarCoeff j` is the `orthoInner`-adjoint of `createBarCoeff j`. -/
theorem orthoInner_createBarCoeff_left (j : Fin n) (g : FormFiber n p q)
    (f : FormFiber n p (q + 1)) :
    orthoInner (createBarCoeff j g) f = orthoInner g (annihilateBarCoeff j f) := by
  simp only [orthoInner, annihilateBarCoeff, FormFiber.coeff_ofCoeff, FormFiber.prependBar,
    prependCoeff_succ]
  refine Finset.sum_congr rfl fun I _ => ?_
  let F : Fin n → MultiIdx n (q + 1) → ℂ := fun k J =>
    FormFiber.coeff (createBarCoeff k g) I J * conj (FormFiber.coeff f I J)
  have hlhs : (∑ J : MultiIdx n (q + 1),
      FormFiber.coeff (createBarCoeff j g) I J * conj (FormFiber.coeff f I J)) =
      ∑ J : MultiIdx n (q + 1), ∑ k ∈ J.1, if k = j then F k J else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hj : j ∈ J.1
    · rw [Finset.sum_ite_eq' J.1 j]
      simp [hj, F]
    · have h0 : (∑ k ∈ J.1, if k = j then F k J else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : k ≠ j := fun hkj => hj (hkj ▸ hk)
          simp [hne]
      rw [h0, createBarCoeff_coeff_of_notMem j g I hj, zero_mul]
  rw [hlhs, MultiIdx.sum_mem_eq_sum_insert (fun k J => if k = j then F k J else 0)]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hsumK : (∑ k : Fin n,
      if hk : k ∉ K.1 then if k = j then F k (MultiIdx.insert k K hk) else 0 else 0) =
      if hj : j ∉ K.1 then F j (MultiIdx.insert j K hj) else 0 := by
    calc _ = ∑ k : Fin n,
          if k = j then (if hk : k ∉ K.1 then F k (MultiIdx.insert k K hk) else 0) else 0 :=
          Finset.sum_congr rfl fun k _ => by
            by_cases hk : k ∉ K.1 <;> by_cases hkj : k = j <;> simp [hk, hkj]
      _ = _ := by simp
  rw [hsumK]
  by_cases hj : j ∈ K.1
  · simp [hj]
  · simp only [hj, not_false_eq_true, ↓reduceDIte, F,
      createBarCoeff_coeff_of_mem j g I (MultiIdx.mem_insert_self j K hj),
      MultiIdx.erase_insert, MultiIdx.coe_insert, wedgeSign_insert_self,
      formCoeffExt_of_notMem _ hj, map_mul, conj_koszulSign, conj_wedgeSign]
    ring

/-- Adjointness in `pde:def:frame-coefficients`: when `IsOrthonormalAt G L`, `ῑ_j` is the exact
`⟨·, ·⟩_g`-adjoint of `ē_j`. -/
theorem fiberMetricInner_createBar_left {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (j : Fin n) (g : FormFiber n p q)
    (f : FormFiber n p (q + 1)) :
    fiberMetricInner G (createBar L j g) f = fiberMetricInner G g (annihilateBar L j f) := by
  have hdet := hL.det_frameMatrix_ne_zero
  rw [fiberMetricInner_eq_orthoInner_frameCoeff hL,
    fiberMetricInner_eq_orthoInner_frameCoeff hL]
  unfold createBar annihilateBar
  rw [frameCoeff_ofFrameCoeff hdet, frameCoeff_ofFrameCoeff hdet]
  exact orthoInner_createBarCoeff_left j (frameCoeff L g) (frameCoeff L f)

end CreationAnnihilation

/-! ## Form-level frame coefficients and `C^k(W ∩ Ω̄)` regularity -/

section FormFrame

variable {n p q : ℕ}

/-- Pointwise frame-coefficient form `z ↦ frameCoeff (L · z) (u z)` for a tuple of `(1,0)` vector
fields `L : Fin n → VField n`. -/
noncomputable def formFrameCoeff (L : Fin n → VField n) (u : PQForm n p q) : PQForm n p q :=
  fun z => frameCoeff (fun a => L a z) (u z)

/-- Individual `(I, J)` frame coefficient function `u_{I,J} : Cn n → ℂ` in frame `L`. -/
noncomputable def formFrameCoeffIJ (L : Fin n → VField n) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) : Cn n → ℂ :=
  PQForm.coeff (formFrameCoeff L u) I J

/-- Prepended frame coefficient function `u_{I, jK} : Cn n → ℂ` (`|K| = q - 1`) in frame `L`. -/
noncomputable def formFrameCoeffPrependBar (L : Fin n → VField n) (u : PQForm n p q)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) : Cn n → ℂ :=
  PQForm.prependBar (formFrameCoeff L u) I j K

/-- Reconstruction of a `(p,q)`-form from its frame-coefficient form `c` in frame `L`. -/
noncomputable def ofFormFrameCoeff (L : Fin n → VField n) (c : PQForm n p q) : PQForm n p q :=
  fun z => ofFrameCoeff (fun a => L a z) (c z)

@[simp] theorem formFrameCoeff_zero (L : Fin n → VField n) :
    formFrameCoeff L (0 : PQForm n p q) = 0 := by
  funext z
  exact frameCoeff_zero _

theorem formFrameCoeff_add (L : Fin n → VField n) (u₁ u₂ : PQForm n p q) :
    formFrameCoeff L (u₁ + u₂) = formFrameCoeff L u₁ + formFrameCoeff L u₂ := by
  funext z
  exact frameCoeff_add _ (u₁ z) (u₂ z)

theorem formFrameCoeff_smul (L : Fin n → VField n) (c : ℂ) (u : PQForm n p q) :
    formFrameCoeff L (c • u) = c • formFrameCoeff L u := by
  funext z
  exact frameCoeff_smul _ c (u z)

theorem contDiffOn_formFrameCoeff {k : WithTop ℕ∞} {W : Set (Cn n)} {L : Fin n → VField n}
    (hL : ∀ a : Fin n, ContDiffOn ℝ k (L a) W) {g : PQForm n p q}
    (hg : ContDiffOn ℝ k g W) :
    ContDiffOn ℝ k (formFrameCoeff L g) W := by
  rw [show ContDiffOn ℝ k (formFrameCoeff L g) W ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ k (PQForm.coeff (formFrameCoeff L g) IJ.1 IJ.2) W from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have hLa : ∀ (a i : Fin n), ContDiffOn ℝ k (fun z => L a z i) W := fun a i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL a) i
  have hgIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n q),
      ContDiffOn ℝ k (PQForm.coeff g I' J') W := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I', J')
  have hdet1 : ∀ I' : MultiIdx n p,
      ContDiffOn ℝ k (fun z => ((frameMatrix fun a => L a z).submatrix I'.toTuple I.toTuple).det) W := by
    intro I'
    have heq : (fun z => ((frameMatrix fun a => L a z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, L (I.toTuple r) z (I'.toTuple (σ r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hLa _ _)
  have hdet2 : ∀ J' : MultiIdx n q,
      ContDiffOn ℝ k
        (fun z => (((frameMatrix fun a => L a z).map conj).submatrix J'.toTuple J.toTuple).det) W := by
    intro J'
    have heq : (fun z => (((frameMatrix fun a => L a z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (L (J.toTuple r) z (J'.toTuple (σ r))) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
  have hc : PQForm.coeff (formFrameCoeff L g) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff g I' J' z *
          ((frameMatrix fun a => L a z).submatrix I'.toTuple I.toTuple).det *
          (((frameMatrix fun a => L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hgIJ I' J').mul (hdet1 I')).mul (hdet2 J')

/-- Regularity of frame coefficients (`pde:def:adapted-frame`): if `W` is open, `L` is smooth on
`W`, `k ≤ ∞`, and `u ∈ C^k(W ∩ Ω̄, Λ^{p,q})`, then `formFrameCoeff L u ∈ C^k(W ∩ Ω̄, Λ^{p,q})`. -/
theorem ckUpToBoundary_formFrameCoeff {k : WithTop ℕ∞} (hk : k ≤ ∞) {Ω W : Set (Cn n)}
    (hW : IsOpen W) {L : Fin n → VField n} (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) W)
    {u : PQForm n p q} (hu : CkUpToBoundary k Ω W u) :
    CkUpToBoundary k Ω W (formFrameCoeff L u) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hu
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hsub'' : W ∩ closure Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hLk : ∀ a : Fin n, ContDiffOn ℝ k (L a) U'' := fun a =>
    ((hL a).mono Set.inter_subset_left).of_le hk
  refine ⟨U'', formFrameCoeff L g, hU'', hsub'',
    contDiffOn_formFrameCoeff hLk (hg.mono Set.inter_subset_right), ?_⟩
  intro z hz
  simp only [formFrameCoeff, heq hz]

theorem smoothUpToBoundary_formFrameCoeff {Ω W : Set (Cn n)} (hW : IsOpen W)
    {L : Fin n → VField n} (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) W)
    {u : PQForm n p q} (hu : SmoothUpToBoundary Ω W u) :
    SmoothUpToBoundary Ω W (formFrameCoeff L u) :=
  ckUpToBoundary_formFrameCoeff le_rfl hW hL hu

end FormFrame

end Catlin.C87
