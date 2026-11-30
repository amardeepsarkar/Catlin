import Mathlib
import Catlin.C87.W5a.FrameCoeff

/-!
# Catlin.C87.W5a.Hq

The Levi–Hessian quadratic form `H_q(λ)` on `(p,q)`-forms (Definition 15.13, Catlin 1987,
(2.6)–(2.7), Theorem 2.2(ii), pp. 135–136):
* `leviMatrixAt`, `leviMatrixInFrame`: Hermitian matrix `λ_{j k̄}(z) = ∂∂̄λ(L_j, L̄_k)(z)`.
* `HqOfMatrix A c`: algebraic form `Re ∑'_{I, K} ∑_{j, k} A_{jk} c_{I, jK} conj(c_{I, kK})`.
* `Hq lam L z f` (`[c87:def:Hq]`): `HqOfMatrix (leviMatrixAt lam L z) (frameCoeff L f)` in an
  orthonormal basis `L` of `T^{1,0}_z`, proved equal to `Re ∑_{j,k} λ_{j k̄} ⟨ῑ_j f, ῑ_k f⟩_g`
  (`Hq_eq_sum_annihilateBar`) and vanishing at `q = 0` (`Hq_zero_deg`).
* `HqInFrame`, `HqForm`, and boundary-aware `leviMatrixClosureAt`, `HqClosure` (for `C^2(Ω̄)`
  weights in `W5d`).
* `canonicalFrame G`: explicit `G`-orthonormal basis of `T^{1,0}_z` when `G.PosDef` (reducing to
  `Cn.e` at `G = 1`), yielding positive definiteness of `fiberMetricNormSq G` and frame-free
  `HqMetric`, `Setting.Hq`, `Setting.HqForm`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87

section HqDefinitions

variable {n p q : ℕ}

/-- Pointwise `n × n` Levi–Hessian matrix `λ_{j k̄}(z) = ∂∂̄λ(L_j, L̄_k)(z)` wrt vectors
`L : Fin n → Cn n`. -/
noncomputable def leviMatrixAt (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => leviAt (cplx lam) z (L j) (L k)

/-- Frame-level `n × n` Levi–Hessian matrix `λ_{j k̄}(z) = ∂∂̄λ(L_j(z), L̄_k(z))` wrt vector fields
`L : Fin n → VField n`. -/
noncomputable def leviMatrixInFrame (lam : Cn n → ℝ) (L : Fin n → VField n) (z : Cn n) :
    Matrix (Fin n) (Fin n) ℂ :=
  leviMatrixAt lam (fun j => L j z) z

/-- Boundary-aware `n × n` Levi–Hessian matrix on `Ω̄` evaluated via `dzClosure`/`dzbarClosure`
(for one-sided `C^2(Ω̄)` weights in `W5d`). -/
noncomputable def leviMatrixClosureAt (Ω : Set (Cn n)) (lam : Cn n → ℝ) (L : Fin n → Cn n)
    (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k =>
    ∑ a : Fin n, ∑ b : Fin n,
      dzClosure Ω a (dzbarClosure Ω b (cplx lam)) z * L j a * conj (L k b)

/-- Algebraic quadratic form `Re ∑'_{|I|=p, |K|=q-1} ∑_{j,k} A_{jk} c_{I, jK} conj(c_{I, kK})`
for a matrix `A` and frame-coefficient vector `c : FormFiber n p q`. Vanishes at `q = 0`. -/
noncomputable def HqOfMatrix (A : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p q) : ℝ :=
  (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
    A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K)).re

/-- [c87:def:Hq] The functional `H_q(λ)(z, f)` for a real function `λ`, a pointwise basis
`L : Fin n → Cn n` of `T^{1,0}_z`, and `f ∈ Λ^{p,q}_z`:
`H_q(λ)(z, f) = Re ∑'_{|I|=p} ∑'_{|K|=q-1} ∑_{j,k} λ_{j k̄}(z) f_{I, jK} conj(f_{I, kK})`,
where `f_{I, J} = (frameCoeff L f)_{I, J}`. -/
noncomputable def Hq (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n) (f : FormFiber n p q) : ℝ :=
  HqOfMatrix (leviMatrixAt lam L z) (frameCoeff L f)

/-- Pointwise `H_q(λ)(z, f)` wrt a tuple of `(1,0)` vector fields `L : Fin n → VField n`. -/
noncomputable def HqInFrame (lam : Cn n → ℝ) (L : Fin n → VField n) (z : Cn n)
    (f : FormFiber n p q) : ℝ :=
  Hq lam (fun j => L j z) z f

/-- Form-level `H_q(λ)(u) : z ↦ H_q(λ)(z, u(z))` (`c87:def:Hq`). -/
noncomputable def HqForm (lam : Cn n → ℝ) (L : Fin n → VField n) (u : PQForm n p q) : Cn n → ℝ :=
  fun z => HqInFrame lam L z (u z)

/-- Boundary-aware `H_q(λ)(z, f)` on `S.Ω` using `leviMatrixClosureAt S.Ω`. -/
noncomputable def HqClosure (S : Setting n) (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n)
    (f : FormFiber n p q) : ℝ :=
  HqOfMatrix (leviMatrixClosureAt S.Ω lam L z) (frameCoeff L f)

@[simp] theorem HqOfMatrix_zero_deg (A : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p 0) :
    HqOfMatrix A c = 0 := by
  simp [HqOfMatrix, FormFiber.prependBar]

@[simp] theorem Hq_zero_deg (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n)
    (f : FormFiber n p 0) : Hq lam L z f = 0 := by
  simp [Hq]

@[simp] theorem Hq_zero_right (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n) :
    Hq lam L z (0 : FormFiber n p q) = 0 := by
  cases q with
  | zero => exact Hq_zero_deg lam L z 0
  | succ r =>
    have hp0 : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
        FormFiber.prependBar (0 : FormFiber n p (r + 1)) I j K = 0 := by
      intro I j K
      by_cases hj : j ∈ K.1
      · simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
      · simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
    simp [Hq, HqOfMatrix, hp0]

@[simp] theorem Hq_coord (lam : Cn n → ℝ) (z : Cn n) (f : FormFiber n p q) :
    Hq lam Cn.e z f = HqOfMatrix (leviMatrixAt lam Cn.e z) f := by
  simp [Hq]

/-- `leviMatrixAt lam L z` is Hermitian whenever `∂_b ∂̄_a λ(z) = ∂̄_a ∂_b λ(z)` (Schwarz's theorem). -/
theorem isHermitian_leviMatrixAt {lam : Cn n → ℝ} {z : Cn n}
    (hcomm : ∀ a b : Fin n, dz b (dzbar a (cplx lam)) z = dzbar a (dz b (cplx lam)) z)
    (L : Fin n → Cn n) :
    (leviMatrixAt lam L z).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, leviMatrixAt, leviAt_def,
    RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hcplx : (fun y => conj (cplx lam y)) = cplx lam := by
    funext y; simp [cplx]
  have hba : conj (dz b (dzbar a (cplx lam)) z) = dz a (dzbar b (cplx lam)) z := by
    rw [hcomm a b, conj_dzbar, show (fun x => conj (dz b (cplx lam) x)) = dzbar b (cplx lam) from ?_]
    funext y
    rw [conj_dz, hcplx]
  rw [hba]
  ring

theorem HqOfMatrix_eq_sum_annihilateBarCoeff (A : Matrix (Fin n) (Fin n) ℂ)
    (c : FormFiber n p q) :
    HqOfMatrix A c =
      (∑ j : Fin n, ∑ k : Fin n,
        A j k * orthoInner (annihilateBarCoeff j c) (annihilateBarCoeff k c)).re := by
  unfold HqOfMatrix
  congr 1
  simp only [orthoInner, annihilateBarCoeff, FormFiber.coeff_ofCoeff, map_mul, conj_koszulSign]
  calc (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K))
      = ∑ I : MultiIdx n p, ∑ j : Fin n, ∑ k : Fin n, ∑ K : MultiIdx n (q - 1),
          A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          have hk2 : koszulSign p * koszulSign p = 1 := koszulSign_mul_self p
          linear_combination
            -A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K) * hk2

/-- Agreement of the two formulas in `c87:def:Hq` when `IsOrthonormalAt G L`:
`H_q(λ)(z, f) = Re ∑_{j,k} λ_{j k̄}(z) ⟨ῑ_j f, ῑ_k f⟩_g`. -/
theorem Hq_eq_sum_annihilateBar {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (lam : Cn n → ℝ) (z : Cn n) (f : FormFiber n p q) :
    Hq lam L z f =
      (∑ j : Fin n, ∑ k : Fin n,
        leviMatrixAt lam L z j k *
          fiberMetricInner G (annihilateBar L j f) (annihilateBar L k f)).re := by
  have hdet := hL.det_frameMatrix_ne_zero
  rw [Hq, HqOfMatrix_eq_sum_annihilateBarCoeff]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [fiberMetricInner_eq_orthoInner_frameCoeff hL]
  unfold annihilateBar
  rw [frameCoeff_ofFrameCoeff hdet, frameCoeff_ofFrameCoeff hdet]

end HqDefinitions

/-! ## Canonical `G`-orthonormal frame, metric positivity, and frame-free `HqMetric` -/

section CanonicalFrame

variable {n p q : ℕ}

/-- Canonical `G`-orthonormal basis of `T^{1,0}_z` for a positive definite Hermitian matrix `G`,
returning `Cn.e` at `G = 1` and rescaled conjugate eigenvectors of `G` in general. -/
noncomputable def canonicalFrame (G : Matrix (Fin n) (Fin n) ℂ) : Fin n → Cn n :=
  open Classical in
  if G = 1 then Cn.e
  else if hG : G.PosDef then
    let b := hG.isHermitian.eigenvectorBasis
    let μ := hG.isHermitian.eigenvalues
    fun a => ((Real.sqrt (μ a))⁻¹ : ℂ) • Cn.mk fun j => conj (b a j)
  else Cn.e

@[simp] theorem canonicalFrame_one : canonicalFrame (1 : Matrix (Fin n) (Fin n) ℂ) = Cn.e := by
  simp [canonicalFrame]

/-- Every positive definite `n × n` Hermitian matrix `G` admits a `G`-orthonormal basis
(`canonicalFrame G`). -/
theorem isOrthonormalAt_canonicalFrame {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    IsOrthonormalAt G (canonicalFrame G) := by
  classical
  by_cases h1 : G = 1
  · subst h1
    simpa using isOrthonormalAt_one_coord
  · have hc : canonicalFrame G =
        let b := hG.isHermitian.eigenvectorBasis
        let μ := hG.isHermitian.eigenvalues
        fun a => ((Real.sqrt (μ a))⁻¹ : ℂ) • Cn.mk fun j => conj (b a j) := by
      simp [canonicalFrame, h1, hG]
    rw [hc]
    set b := hG.isHermitian.eigenvectorBasis
    set μ := hG.isHermitian.eigenvalues
    let L₀ : Fin n → Cn n := fun a => Cn.mk fun j => conj (b a j)
    have hmul : ∀ (c j : Fin n), (∑ k : Fin n, G j k * b c k) = (μ c : ℂ) * b c j := by
      intro c j
      have heig := congrFun (hG.isHermitian.mulVec_eigenvectorBasis c) j
      simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using heig
    have hL0 : ∀ a c : Fin n,
        metricInnerAt G (L₀ a) (L₀ c) = (μ c : ℂ) * inner ℂ (b a) (b c) := by
      intro a c
      unfold metricInnerAt
      have hlhs : (∑ j : Fin n, ∑ k : Fin n, G j k * L₀ a j * conj (L₀ c k)) =
          ∑ j : Fin n, conj (b a j) * ∑ k : Fin n, G j k * b c k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [L₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rw [hlhs]
      simp_rw [hmul c]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change conj (b a j) * ((μ c : ℂ) * b c j) = (μ c : ℂ) * (b c j * conj (b a j))
      ring
    have hb_inner : ∀ a c : Fin n, inner ℂ (b a) (b c) = if a = c then 1 else 0 := by
      intro a c
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, b.orthonormal.1 a]
        norm_num
      · simp [hac, b.orthonormal.2 hac]
    have hμ_pos : ∀ a : Fin n, 0 < μ a := by
      intro a
      have hba_ne : b a ≠ 0 := by
        intro h0
        have hn := b.orthonormal.1 a
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hL0_ne : L₀ a ≠ 0 := by
        intro h0
        apply hba_ne
        apply Cn.ext
        intro j
        have hj : conj (b a j) = 0 := congrArg (fun v : Cn n => v j) h0
        exact (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hj
      have hpos := metricNormSqAt_pos hG hL0_ne
      unfold metricNormSqAt at hpos
      rw [hL0 a a, hb_inner a a] at hpos
      simpa using hpos
    intro a c
    rw [metricInnerAt_smul_left, metricInnerAt_smul_right, hL0 a c, hb_inner a c]
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte, mul_one, ← Complex.ofReal_inv, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (μ a))⁻¹ * ((Real.sqrt (μ a))⁻¹ * μ a) = 1 := by
        have hpos := hμ_pos a
        calc (Real.sqrt (μ a))⁻¹ * ((Real.sqrt (μ a))⁻¹ * μ a)
            = ((Real.sqrt (μ a) * Real.sqrt (μ a))⁻¹) * μ a := by
                rw [← mul_assoc, ← mul_inv]
          _ = (μ a)⁻¹ * μ a := by rw [Real.mul_self_sqrt hpos.le]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      rw [hsq, Complex.ofReal_one]
    · simp [hac]

/-- Positive semidefiniteness of `fiberMetricNormSq G` when `G.PosDef` (zero axioms!). -/
theorem fiberMetricNormSq_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : 0 ≤ fiberMetricNormSq G f := by
  rw [fiberMetricNormSq_eq_norm_sq_frameCoeff (isOrthonormalAt_canonicalFrame hG) f]
  exact sq_nonneg _

theorem fiberMetricNormSq_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : fiberMetricNormSq G f = 0 ↔ f = 0 := by
  have hL := isOrthonormalAt_canonicalFrame hG
  rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL f, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h0
    rw [← ofFrameCoeff_frameCoeff hL.det_frameMatrix_ne_zero f, h0]
    apply FormFiber.ext
    intro I J
    simp [ofFrameCoeff, exteriorMap]
  · rintro rfl
    exact frameCoeff_zero _

/-- Basis-independent `HqMetric G lam z f` computed in `canonicalFrame G`. -/
noncomputable def HqMetric (G : Matrix (Fin n) (Fin n) ℂ) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p q) : ℝ :=
  Hq lam (canonicalFrame G) z f

namespace Setting

/-- Metric-intrinsic `H_q(λ)(z, f)` on `S : Setting n` (computed in `canonicalFrame (S.G z)`). -/
noncomputable def Hq (S : Setting n) (lam : Cn n → ℝ) (z : Cn n) (f : FormFiber n p q) : ℝ :=
  HqMetric (S.G z) lam z f

/-- Metric-intrinsic form-level `H_q(λ)(u) : Cn n → ℝ` on `S : Setting n`. -/
noncomputable def HqForm (S : Setting n) (lam : Cn n → ℝ) (u : PQForm n p q) : Cn n → ℝ :=
  fun z => S.Hq lam z (u z)

theorem l2NormSq_nonneg (S : Setting n) (u : PQForm n p q) : 0 ≤ S.l2NormSq u := by
  refine MeasureTheory.integral_nonneg_of_ae ?_
  have hsub : S.Ω ⊆ S.Nhd := S.sub_Nhd
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  exact fiberMetricNormSq_nonneg (S.posDef_G z (hsub hz)) (u z)

theorem weightedNormSq_nonneg (S : Setting n) (φ : Cn n → ℝ) (u : PQForm n p q) :
    0 ≤ S.weightedNormSq φ u := by
  refine MeasureTheory.integral_nonneg_of_ae ?_
  have hsub : S.Ω ⊆ S.Nhd := S.sub_Nhd
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  exact mul_nonneg (fiberMetricNormSq_nonneg (S.posDef_G z (hsub hz)) (u z))
    (Real.exp_pos _).le

end Setting

end CanonicalFrame

end Catlin.C87
