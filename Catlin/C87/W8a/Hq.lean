import Catlin.C87.W8a.Setting
import Catlin.C87.W5d.OneSidedC2
import Catlin.C87.W7a1.StandingData

/-!
# Catlin.C87.W8a.Hq

Smooth Hermitian metric data, single-slice quadratic form `Q_A`, eigenvalue sum `𝔪_q(λ)(z)`, and
the degree-`q` Levi–Hessian form `H_q(λ)(z; f)` for Catlin 1987, §9
(blueprint convention `c87:aux:W8-Hq`, Convention 33.2, Catlin 1987, (9.1), p. 182):

* `MetricData S`: smooth positive definite Hermitian metric `G` on an open neighbourhood
  `Nhd ⊇ closure S.U₀` with norm-comparison constants `0 < c_g ≤ 1 ≤ C_g` satisfying
  `c_g ‖s‖ ≤ ‖s‖_z ≤ C_g ‖s‖` on `S.U₀`, plus `MetricData.euclidean` and constructive
  `MetricData.ofSmoothPosDef` (computing `(c_g, C_g)` by compactness).
* `QA A c`: single-slice quadratic form `Re ∑'_{|K|=q-1} ∑_{j,k} A_{jk} c_{jK} conj(c_{kK})` on
  `c : MultiIdx n q → ℂ`, satisfying `HqOfMatrix A f = ∑_I QA A (FormFiber.coeff f I)` and
  rank-one nonnegativity `QA_rankOne_nonneg` (`c87:aux:W8-Hq-elementary` (c)).
* `Hq G lam z f` (`[c87:aux:W8-Hq]`): reducible abbreviation for W5's `Catlin.C87.HqMetric G lam z f`
  (`= Catlin.C87.Hq lam (canonicalFrame G) z f`), together with basis-explicit `HqBasis`,
  `mq G q lam z` (`𝔪_q(λ)(z)`), and `HqGe G q lam z B` (``H_q(λ)(z) ≥ B'').
* Equivalences `HqGe_iff_QA`, `HqGe_iff_degZero`, `HqGe_iff_fixed_p` (`p ≤ n`), and bridges to
  `Catlin.C87.Setting` (`W5a`) and `oneSidedC2` / `Setting.oneSidedHq` (`W5d`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder Topology

namespace Catlin.C87.W8

/-! ## 1. Single-slice quadratic form `Q_A` -/

section SliceForm

variable {n p q : ℕ}

/-- Single-slice quadratic form `Q_A(c) := Re ∑'_{|K|=q-1} ∑_{j,k} A_{jk} c_{jK} conj(c_{kK})`
for `A : Matrix (Fin n) (Fin n) ℂ` and `c : MultiIdx n q → ℂ` (`c87:aux:W8-Hq`). Vanishes at
`q = 0` via `Catlin.prependCoeff`. -/
noncomputable def QA (A : Matrix (Fin n) (Fin n) ℂ) (c : MultiIdx n q → ℂ) : ℝ :=
  (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
    A j k * prependCoeff c j K * conj (prependCoeff c k K)).re

@[simp] theorem QA_zero_deg (A : Matrix (Fin n) (Fin n) ℂ) (c : MultiIdx n 0 → ℂ) :
    QA (q := 0) A c = 0 := by
  simp [QA]

@[simp] theorem QA_zero_right (A : Matrix (Fin n) (Fin n) ℂ) :
    QA A (0 : MultiIdx n q → ℂ) = 0 := by
  simp [QA]

theorem QA_add_matrix (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (c : MultiIdx n q → ℂ) :
    QA (A₁ + A₂) c = QA A₁ c + QA A₂ c := by
  unfold QA
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.add_apply]
  ring

theorem QA_real_smul_matrix (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (c : MultiIdx n q → ℂ) :
    QA ((α : ℂ) • A) c = α * QA A c := by
  unfold QA
  have hsum :
      (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        ((α : ℂ) • A) j k * prependCoeff c j K * conj (prependCoeff c k K)) =
      (α : ℂ) * ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        A j k * prependCoeff c j K * conj (prependCoeff c k K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Complex.re_ofReal_mul]

/-- Slice decomposition `H_q(A; f) = ∑_{|I|=p} Q_A(f_{I, ·})` (`c87:aux:W8-Hq`). -/
theorem HqOfMatrix_eq_sum_QA (A : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    HqOfMatrix A f = ∑ I : MultiIdx n p, QA A (FormFiber.coeff f I) := by
  unfold HqOfMatrix QA FormFiber.prependBar
  rw [Complex.re_sum]

/-- Rank-one identity `Q_B(c) = ∑_{|K|=q-1} ‖∑_j v_j c_{jK}‖²` when `B_{jk} = v_j conj(v_k)`
(`c87:aux:W8-Hq-elementary` (c)). -/
theorem QA_rankOne_eq_sum_norm_sq (v : Cn n) (c : MultiIdx n q → ℂ) :
    QA (Matrix.of fun j k => v j * conj (v k)) c =
      ∑ K : MultiIdx n (q - 1), ‖∑ j : Fin n, v j * prependCoeff c j K‖ ^ 2 := by
  unfold QA
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  set z : ℂ := ∑ j : Fin n, v j * prependCoeff c j K
  have hz :
      (∑ j : Fin n, ∑ k : Fin n,
        (Matrix.of fun j k => v j * conj (v k)) j k *
          prependCoeff c j K * conj (prependCoeff c k K)) =
      z * conj z := by
    dsimp [z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul]
    ring
  rw [hz, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem QA_rankOne_nonneg (v : Cn n) (c : MultiIdx n q → ℂ) :
    0 ≤ QA (Matrix.of fun j k => v j * conj (v k)) c := by
  rw [QA_rankOne_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end SliceForm

/-! ## 2. Primary convention `Catlin.C87.W8.Hq`, `mq`, and `HqGe` (`c87:aux:W8-Hq`) -/

/-- [c87:aux:W8-Hq] Metric-intrinsic degree-`q` Levi–Hessian quadratic form `H_q(λ)(z; f)` on
`(p, q)`-covectors `f ∈ Λ^{p,q}_z` with respect to the Hermitian metric matrix `G`, unfolding
definitionally to W5's `Catlin.C87.HqMetric G lam z f = Catlin.C87.Hq lam (canonicalFrame G) z f`
(Convention 33.2, Catlin 1987, (9.1), p. 182). -/
noncomputable abbrev Hq {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (lam : Cn n → ℝ)
    (z : Cn n) (f : FormFiber n p q) : ℝ :=
  Catlin.C87.HqMetric G lam z f

/-- Basis-explicit degree-`q` Levi–Hessian `H_q(λ)(z; f)` in a pointwise `(1,0)` basis
`L : Fin n → Cn n`, unfolding definitionally to W5's `Catlin.C87.Hq` (`c87:def:Hq`,
`c87:aux:W8-Hq`). -/
noncomputable abbrev HqBasis {n p q : ℕ} (lam : Cn n → ℝ) (L : Fin n → Cn n) (z : Cn n)
    (f : FormFiber n p q) : ℝ :=
  Catlin.C87.Hq lam L z f

/-- Sum `𝔪_q(λ)(z)` of the `q` smallest eigenvalues of `(λ_{jk}(z))` in a basis `L`
(`c87:aux:W8-Hq`, reusing `Catlin.sumSmallestEig`). -/
noncomputable def mqBasis {n : ℕ} (L : Fin n → Cn n) (q : ℕ) (lam : Cn n → ℝ) (z : Cn n) : ℝ :=
  sumSmallestEig (leviMatrixAt lam L z) q

/-- Metric-intrinsic sum `𝔪_q(λ)(z)` of the `q` smallest eigenvalues of `(λ_{jk}(z))` computed in
`canonicalFrame G` (`c87:aux:W8-Hq`). -/
noncomputable def mq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) (lam : Cn n → ℝ)
    (z : Cn n) : ℝ :=
  mqBasis (canonicalFrame G) q lam z

/-- Convention 33.2 shorthand ``H_q(λ)(z) ≥ B'': `H_q(λ)(z; f) ≥ B |f|_G²` for all `(p, q)`-covectors
`f ∈ Λ^{p,q}_z` (`c87:aux:W8-Hq`). -/
def HqGe {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) (lam : Cn n → ℝ) (z : Cn n)
    (B : ℝ) : Prop :=
  ∀ (p : ℕ) (f : FormFiber n p q), B * fiberMetricNormSq G f ≤ Hq G lam z f

section HqAPI

variable {n p q : ℕ}

@[simp] theorem Hq_zero_deg (G : Matrix (Fin n) (Fin n) ℂ) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p 0) :
    Hq G lam z f = 0 :=
  Catlin.C87.Hq_zero_deg lam (canonicalFrame G) z f

@[simp] theorem Hq_zero_right (G : Matrix (Fin n) (Fin n) ℂ) (lam : Cn n → ℝ) (z : Cn n) :
    Hq G lam z (0 : FormFiber n p q) = 0 :=
  Catlin.C87.Hq_zero_right lam (canonicalFrame G) z

@[simp] theorem mq_zero_q (G : Matrix (Fin n) (Fin n) ℂ) (lam : Cn n → ℝ) (z : Cn n) :
    mq G 0 lam z = 0 :=
  sumSmallestEig_zero _

/-- Bridge to `Setting.Hq` of `Catlin.C87.W5a.Hq`: `W8.Hq (S₅.G z)` is definitionally `S₅.Hq`. -/
theorem Hq_eq_w5_settingHq (S₅ : Catlin.C87.Setting n) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p q) :
    Hq (S₅.G z) lam z f = S₅.Hq lam z f := rfl

/-- Monotonicity of `HqGe` in the lower bound `B` when `G.PosDef`. -/
theorem HqGe_mono {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {q : ℕ}
    {lam : Cn n → ℝ} {z : Cn n} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (h : HqGe G q lam z B₂) : HqGe G q lam z B₁ :=
  fun p' f => (mul_le_mul_of_nonneg_right hB (fiberMetricNormSq_nonneg hG f)).trans (h p' f)

/-- Equivalence of `HqGe G q lam z B` (for `G.PosDef`) with the single-slice bound on `QA`. -/
theorem HqGe_iff_QA {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (q : ℕ)
    (lam : Cn n → ℝ) (z : Cn n) (B : ℝ) :
    HqGe G q lam z B ↔
      ∀ c : MultiIdx n q → ℂ,
        B * (∑ J : MultiIdx n q, ‖c J‖ ^ 2) ≤
          QA (leviMatrixAt lam (canonicalFrame G) z) c := by
  have hL := isOrthonormalAt_canonicalFrame hG
  have hdet := hL.det_frameMatrix_ne_zero
  let A := leviMatrixAt lam (canonicalFrame G) z
  constructor
  · intro h c
    let c₀ : FormFiber n 0 q := FormFiber.ofCoeff fun _ J => c J
    let f₀ : FormFiber n 0 q := ofFrameCoeff (canonicalFrame G) c₀
    have hfc : frameCoeff (canonicalFrame G) f₀ = c₀ :=
      frameCoeff_ofFrameCoeff hdet c₀
    have hnorm : fiberMetricNormSq G f₀ = ∑ J : MultiIdx n q, ‖c J‖ ^ 2 := by
      rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL f₀, hfc, FormFiber.norm_sq_eq,
        Fintype.sum_unique]
      rfl
    have hHq : Hq G lam z f₀ = QA A c := by
      change HqOfMatrix A (frameCoeff (canonicalFrame G) f₀) = QA A c
      rw [hfc, HqOfMatrix_eq_sum_QA, Fintype.sum_unique]
      rfl
    have h0 := h 0 f₀
    rwa [hnorm, hHq] at h0
  · intro hQA p' f
    let c := frameCoeff (canonicalFrame G) f
    rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL f]
    change B * ‖c‖ ^ 2 ≤ HqOfMatrix A c
    rw [FormFiber.norm_sq_eq, Finset.mul_sum, HqOfMatrix_eq_sum_QA]
    exact Finset.sum_le_sum fun I _ => hQA (FormFiber.coeff c I)

/-- For any fixed holomorphic degree `p ≤ n`, `HqGe G q lam z B` is equivalent to the `p`-form
bound `∀ f : FormFiber n p q, B * fiberMetricNormSq G f ≤ Hq G lam z f` (connecting W8's
degree-free `HqGe` to W5d's `(p, q)`-form `IsThm22WeightFamily`). -/
theorem HqGe_iff_fixed_p {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {p : ℕ} (hp : p ≤ n)
    (q : ℕ) (lam : Cn n → ℝ) (z : Cn n) (B : ℝ) :
    HqGe G q lam z B ↔
      ∀ f : FormFiber n p q, B * fiberMetricNormSq G f ≤ Hq G lam z f := by
  constructor
  · intro h f
    exact h p f
  · intro hp_bound
    rw [HqGe_iff_QA hG]
    intro c
    have hcard : 0 < Fintype.card (MultiIdx n p) := by
      rw [card_multiIdx]
      exact Nat.choose_pos hp
    obtain ⟨I₀⟩ := Fintype.card_pos_iff.mp hcard
    have hL := isOrthonormalAt_canonicalFrame hG
    have hdet := hL.det_frameMatrix_ne_zero
    let cp : FormFiber n p q := FormFiber.ofCoeff fun I J => if I = I₀ then c J else 0
    let fp : FormFiber n p q := ofFrameCoeff (canonicalFrame G) cp
    have hfc : frameCoeff (canonicalFrame G) fp = cp :=
      frameCoeff_ofFrameCoeff hdet cp
    have hf := hp_bound fp
    rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL fp, hfc, FormFiber.norm_sq_eq] at hf
    change B * (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖FormFiber.coeff cp I J‖ ^ 2) ≤
      HqOfMatrix (leviMatrixAt lam (canonicalFrame G) z) (frameCoeff (canonicalFrame G) fp) at hf
    rw [hfc, HqOfMatrix_eq_sum_QA] at hf
    have hnorm_sum :
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖FormFiber.coeff cp I J‖ ^ 2) =
          ∑ J : MultiIdx n q, ‖c J‖ ^ 2 := by
      rw [Finset.sum_eq_single I₀]
      · simp [cp]
      · intro I _ hne
        simp [cp, hne]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ I₀))
    have hQA_sum :
        (∑ I : MultiIdx n p, QA (leviMatrixAt lam (canonicalFrame G) z) (FormFiber.coeff cp I)) =
          QA (leviMatrixAt lam (canonicalFrame G) z) c := by
      rw [Finset.sum_eq_single I₀]
      · have heq : FormFiber.coeff cp I₀ = c := by
          funext J; simp [cp]
        rw [heq]
      · intro I _ hne
        have heq0 : FormFiber.coeff cp I = 0 := by
          funext J; simp [cp, hne]
        rw [heq0, QA_zero_right]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ I₀))
    rwa [hnorm_sum, hQA_sum] at hf

/-- `HqGe G q lam z B` holds across all holomorphic degrees `p` iff it holds at `p = 0`. -/
theorem HqGe_iff_degZero {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (q : ℕ)
    (lam : Cn n → ℝ) (z : Cn n) (B : ℝ) :
    HqGe G q lam z B ↔
      ∀ f : FormFiber n 0 q, B * fiberMetricNormSq G f ≤ Hq G lam z f :=
  HqGe_iff_fixed_p hG (Nat.zero_le n) q lam z B

end HqAPI

/-! ## 3. Metric bundle `MetricData S` and bridges to `W5a` / `W5d` -/

/-- Bundled smooth Hermitian metric `G` on an open neighbourhood `Nhd ⊇ closure S.U₀` with
Euclidean norm-comparison constants `0 < c_g ≤ 1 ≤ C_g` (`c87:aux:W8-Hq`, Convention 33.2). -/
structure MetricData {n : ℕ} (S : Setting n) where
  /-- Open neighbourhood `Nhd ⊇ closure S.U₀` carrying `G`. -/
  Nhd : Set (Cn n)
  isOpen_Nhd : IsOpen Nhd
  closure_U₀_sub : closure S.U₀ ⊆ Nhd
  /-- Smooth positive definite Hermitian matrix `G(z) = (G_{ab}(z))_{a,b}`. -/
  G : Cn n → Matrix (Fin n) (Fin n) ℂ
  smooth_G : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) Nhd
  posDef_G : ∀ z ∈ Nhd, (G z).PosDef
  /-- Lower Euclidean comparison constant `c_g ∈ (0, 1]` on `U₀`. -/
  c_g : ℝ
  /-- Upper Euclidean comparison constant `C_g ≥ 1` on `U₀`. -/
  C_g : ℝ
  c_g_pos : 0 < c_g
  c_g_le_one : c_g ≤ 1
  one_le_C_g : 1 ≤ C_g
  /-- `c_g ‖s‖ ≤ ‖s‖_z` for all `z ∈ U₀`, `s ∈ ℂⁿ`. -/
  norm_lower : ∀ z ∈ S.U₀, ∀ s : Cn n, c_g * ‖s‖ ≤ metricNormAt (G z) s
  /-- `‖s‖_z ≤ C_g ‖s‖` for all `z ∈ U₀`, `s ∈ ℂⁿ`. -/
  norm_upper : ∀ z ∈ S.U₀, ∀ s : Cn n, metricNormAt (G z) s ≤ C_g * ‖s‖

namespace MetricData

variable {n : ℕ} {S : Setting n}

/-- Pointwise Hermitian inner product `g_z(s, t) = ∑_{a,b} G_{ab}(z) s_a conj(t_b)`. -/
def inner (M : MetricData S) (z s t : Cn n) : ℂ :=
  metricInnerAt (M.G z) s t

/-- Pointwise squared norm `‖s‖_z² = ∑_{a,b} G_{ab}(z) s_a conj(s_b) ∈ ℝ`. -/
def normSq (M : MetricData S) (z s : Cn n) : ℝ :=
  metricNormSqAt (M.G z) s

/-- Pointwise metric norm `‖s‖_z = √(‖s‖_z²)`. -/
noncomputable def norm (M : MetricData S) (z s : Cn n) : ℝ :=
  metricNormAt (M.G z) s

/-- Metric-scoped `H_q(λ)(z; f)` at the standing degree `S.q` (`c87:aux:W8-Hq`). -/
noncomputable abbrev Hq {p : ℕ} (M : MetricData S) (lam : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p S.q) : ℝ :=
  W8.Hq (M.G z) lam z f

/-- Metric-scoped eigenvalue sum `𝔪_q(λ)(z)` at `S.q` (`c87:aux:W8-Hq`). -/
noncomputable abbrev mq (M : MetricData S) (lam : Cn n → ℝ) (z : Cn n) : ℝ :=
  W8.mq (M.G z) S.q lam z

/-- Metric-scoped lower bound predicate ``H_q(λ)(z) ≥ B'' at `S.q` (`c87:aux:W8-Hq`). -/
abbrev HqGe (M : MetricData S) (lam : Cn n → ℝ) (z : Cn n) (B : ℝ) : Prop :=
  W8.HqGe (M.G z) S.q lam z B

theorem U₀_sub_Nhd (M : MetricData S) : S.U₀ ⊆ M.Nhd :=
  subset_closure.trans M.closure_U₀_sub

theorem posDef_on_U₀ (M : MetricData S) {z : Cn n} (hz : z ∈ S.U₀) : (M.G z).PosDef :=
  M.posDef_G z (M.U₀_sub_Nhd hz)

theorem C_g_pos (M : MetricData S) : 0 < M.C_g :=
  lt_of_lt_of_le zero_lt_one M.one_le_C_g

theorem c_g_le_C_g (M : MetricData S) : M.c_g ≤ M.C_g :=
  M.c_g_le_one.trans M.one_le_C_g

theorem normSq_eq_sq_norm (M : MetricData S) {z : Cn n} (hz : z ∈ M.Nhd) (s : Cn n) :
    M.normSq z s = (M.norm z s) ^ 2 :=
  (Real.sq_sqrt (metricNormSqAt_nonneg (M.posDef_G z hz) s)).symm

theorem normSq_lower (M : MetricData S) {z : Cn n} (hz : z ∈ S.U₀) (s : Cn n) :
    M.c_g ^ 2 * ‖s‖ ^ 2 ≤ M.normSq z s := by
  rw [M.normSq_eq_sq_norm (M.U₀_sub_Nhd hz) s, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg M.c_g_pos.le (norm_nonneg s)) (M.norm_lower z hz s) 2

theorem normSq_upper (M : MetricData S) {z : Cn n} (hz : z ∈ S.U₀) (s : Cn n) :
    M.normSq z s ≤ M.C_g ^ 2 * ‖s‖ ^ 2 := by
  have hnn : 0 ≤ M.norm z s := Real.sqrt_nonneg _
  rw [M.normSq_eq_sq_norm (M.U₀_sub_Nhd hz) s, ← mul_pow]
  exact pow_le_pow_left₀ hnn (M.norm_upper z hz s) 2

/-- Standard Euclidean metric `G = 1` on `ℂⁿ` (`c_g = 1`, `C_g = 1`). -/
noncomputable def euclidean (S : Setting n) : MetricData S where
  Nhd := Set.univ
  isOpen_Nhd := isOpen_univ
  closure_U₀_sub := Set.subset_univ _
  G := fun _ => 1
  smooth_G := fun _ _ => contDiffOn_const
  posDef_G := fun _ _ => Matrix.PosDef.one
  c_g := 1
  C_g := 1
  c_g_pos := zero_lt_one
  c_g_le_one := le_rfl
  one_le_C_g := le_rfl
  norm_lower := by
    intro z _ s
    have hsq : metricNormSqAt (1 : Matrix (Fin n) (Fin n) ℂ) s = ‖s‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      unfold metricNormSqAt metricInnerAt
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
      · intro k _ hkj
        have hjk : j ≠ k := hkj.symm
        simp [hjk]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    unfold metricNormAt
    rw [hsq, Real.sqrt_sq (norm_nonneg s), one_mul]
  norm_upper := by
    intro z _ s
    have hsq : metricNormSqAt (1 : Matrix (Fin n) (Fin n) ℂ) s = ‖s‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      unfold metricNormSqAt metricInnerAt
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
      · intro k _ hkj
        have hjk : j ≠ k := hkj.symm
        simp [hjk]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    unfold metricNormAt
    rw [hsq, Real.sqrt_sq (norm_nonneg s), one_mul]

private theorem metricNormAt_real_smul (G : Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr : 0 ≤ r) (u : Cn n) :
    metricNormAt G (r • u) = r * metricNormAt G u := by
  have hsmul : (r • u : Cn n) = (r : ℂ) • u := by
    ext j; simp [Complex.real_smul]
  have hsq : metricNormSqAt G (r • u) = r ^ 2 * metricNormSqAt G u := by
    unfold metricNormSqAt
    rw [hsmul, metricInnerAt_smul_left, metricInnerAt_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
  unfold metricNormAt
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Constructive `MetricData S` from any smooth positive definite Hermitian matrix `G` on an open
set `Nhd ⊇ closure S.U₀` (computing `c_g, C_g` by compactness of `closure S.U₀ × S^{2n-1}`). -/
noncomputable def ofSmoothPosDef (S : Setting n) {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    (hcl : closure S.U₀ ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hsmooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) Nhd)
    (hpos : ∀ z ∈ Nhd, (G z).PosDef) : MetricData S :=
  let K : Set (Cn n × Cn n) := closure S.U₀ ×ˢ Metric.sphere (0 : Cn n) 1
  have hK_comp : IsCompact K := S.isCompact_closure_U₀.prod (isCompact_sphere (0 : Cn n) 1)
  have he₀ : Cn.e ⟨0, S.n_pos⟩ ∈ Metric.sphere (0 : Cn n) 1 := by
    simp [Cn.e]
  have hK_ne : K.Nonempty := ⟨(S.z₀, Cn.e ⟨0, S.n_pos⟩), subset_closure S.z₀_mem_U₀, he₀⟩
  let φ : Cn n × Cn n → ℝ := fun p => metricNormAt (G p.1) p.2
  have hφ_cont : ContinuousOn φ K := by
    have hinner : ContinuousOn (fun p : Cn n × Cn n => metricInnerAt (G p.1) p.2 p.2) K := by
      unfold metricInnerAt
      refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
      have hGab : ContinuousOn (fun p : Cn n × Cn n => G p.1 a b) K :=
        (hsmooth a b).continuousOn.comp continuous_fst.continuousOn (fun p hp => hcl hp.1)
      have hpa : Continuous (fun p : Cn n × Cn n => p.2 a) :=
        ((EuclideanSpace.proj a : Cn n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp continuous_snd
      have hpb : Continuous (fun p : Cn n × Cn n => conj (p.2 b)) :=
        Complex.continuous_conj.comp
          (((EuclideanSpace.proj b : Cn n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp continuous_snd)
      exact (hGab.mul hpa.continuousOn).mul hpb.continuousOn
    exact Real.continuous_sqrt.comp_continuousOn (Complex.continuous_re.comp_continuousOn hinner)
  let pMin := Classical.choose (hK_comp.exists_isMinOn hK_ne hφ_cont)
  have hpMin : pMin ∈ K ∧ IsMinOn φ K pMin :=
    Classical.choose_spec (hK_comp.exists_isMinOn hK_ne hφ_cont)
  let pMax := Classical.choose (hK_comp.exists_isMaxOn hK_ne hφ_cont)
  have hpMax : pMax ∈ K ∧ IsMaxOn φ K pMax :=
    Classical.choose_spec (hK_comp.exists_isMaxOn hK_ne hφ_cont)
  have hφ_pMin_pos : 0 < φ pMin := by
    have hp2_ne : pMin.2 ≠ 0 := by
      intro h0
      have hsph := hpMin.1.2
      simp [h0] at hsph
    exact Real.sqrt_pos.mpr (metricNormSqAt_pos (hpos pMin.1 (hcl hpMin.1.1)) hp2_ne)
  { Nhd := Nhd
    isOpen_Nhd := hNhd
    closure_U₀_sub := hcl
    G := G
    smooth_G := hsmooth
    posDef_G := hpos
    c_g := min 1 (φ pMin)
    C_g := max 1 (φ pMax)
    c_g_pos := lt_min zero_lt_one hφ_pMin_pos
    c_g_le_one := min_le_left _ _
    one_le_C_g := le_max_left _ _
    norm_lower := by
      intro z hz s
      by_cases hs : s = 0
      · subst hs; simp [metricNormAt, metricNormSqAt]
      · have hns_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
        let u : Cn n := ‖s‖⁻¹ • s
        have hu_sph : u ∈ Metric.sphere (0 : Cn n) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hns_pos.ne']
        have hzu : (z, u) ∈ K := ⟨subset_closure hz, hu_sph⟩
        have hs_eq : s = ‖s‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hns_pos.ne']
        have hhom : metricNormAt (G z) s = ‖s‖ * φ (z, u) := by
          conv_lhs => rw [hs_eq]
          rw [metricNormAt_real_smul (G z) hns_pos.le u]
        have hmin_le : min 1 (φ pMin) ≤ φ (z, u) :=
          (min_le_right 1 (φ pMin)).trans (hpMin.2 hzu)
        rw [hhom, mul_comm ‖s‖]
        exact mul_le_mul_of_nonneg_right hmin_le hns_pos.le
    norm_upper := by
      intro z hz s
      by_cases hs : s = 0
      · subst hs; simp [metricNormAt, metricNormSqAt]
      · have hns_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
        let u : Cn n := ‖s‖⁻¹ • s
        have hu_sph : u ∈ Metric.sphere (0 : Cn n) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hns_pos.ne']
        have hzu : (z, u) ∈ K := ⟨subset_closure hz, hu_sph⟩
        have hs_eq : s = ‖s‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hns_pos.ne']
        have hhom : metricNormAt (G z) s = ‖s‖ * φ (z, u) := by
          conv_lhs => rw [hs_eq]
          rw [metricNormAt_real_smul (G z) hns_pos.le u]
        have hle_max : φ (z, u) ≤ max 1 (φ pMax) :=
          (hpMax.2 hzu).trans (le_max_right 1 (φ pMax))
        rw [hhom, mul_comm ‖s‖]
        exact mul_le_mul_of_nonneg_right hle_max hns_pos.le }

end MetricData

/-! ## 4. Bridges with `W7a1` (`StandingData`) and `W5d` (`oneSidedC2` / `oneSidedHq`) -/

section Bridges

variable {n : ℕ}

/-- Build a W8 `Setting n` from `S₇ : Catlin.C87.StandingData n` whenever `S₇.U₀` is bounded. -/
def Setting.ofStandingData (S₇ : Catlin.C87.StandingData n)
    (hbdd : Bornology.IsBounded S₇.U₀) : Setting n where
  q := S₇.q
  hq_pos := S₇.one_le_q
  hq_le := S₇.q_le_n
  Ω := S₇.Ω
  z₀ := S₇.z₀'
  U₀ := S₇.U₀
  isBounded_U₀ := hbdd
  z₀_mem_U₀ := S₇.z₀'_mem_U₀
  z₀_mem_frontier := S₇.z₀'_mem_frontier
  r := S₇.r
  isDefiningOn := S₇.isDefiningOn
  leviPscOn := S₇.leviPscOn

/-- Any `C^2` real function `lam` on an open set `O ⊇ U ∩ closure Ω` (`U` open) belongs to
`Catlin.C87.oneSidedC2 Ω U` (`pde:def:W5-one-sided`, used in `W8c` `c87:aux:W8-normalize`). -/
theorem mem_oneSidedC2_of_contDiffOn_nhd {Ω U O : Set (Cn n)} (hU : IsOpen U) (hO : IsOpen O)
    (hsub : U ∩ closure Ω ⊆ O) {lam : Cn n → ℝ} (hlam : ContDiffOn ℝ 2 lam O) :
    lam ∈ oneSidedC2 Ω U := by
  have hUΩ_sub : U ∩ Ω ⊆ O :=
    (Set.inter_subset_inter_right U subset_closure).trans hsub
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ lam) O :=
    hlam.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ lam)) O :=
    (hf1.fderiv_of_isOpen hO (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  exact ⟨hU, hlam.mono hUΩ_sub, hlam.continuousOn.mono hsub,
    ⟨fderiv ℝ lam, hf1.continuousOn.mono hsub, fun _ _ => rfl⟩,
    ⟨fderiv ℝ (fderiv ℝ lam), hf2.mono hsub, fun _ _ => rfl⟩⟩

/-- When `lam` is `C^2` on an open set `O ⊇ U ∩ closure S₅.Ω` (`U` open), W5d's
`S₅.oneSidedHq lam z f` equals W8's `Hq (S₅.G z) lam z f` at every `z ∈ U ∩ closure S₅.Ω`
(`W8c` `c87:aux:W8-normalize` ↔ `W5d` `IsThm22WeightFamily`). -/
theorem oneSidedHq_eq_Hq_of_contDiffOn_nhd {p q : ℕ} (S₅ : Catlin.C87.Setting n)
    {U O : Set (Cn n)} (hU : IsOpen U) (hO : IsOpen O) (hsub : U ∩ closure S₅.Ω ⊆ O)
    {lam : Cn n → ℝ} (hlam : ContDiffOn ℝ 2 lam O) {z : Cn n} (hz : z ∈ U ∩ closure S₅.Ω)
    (f : FormFiber n p q) :
    S₅.oneSidedHq lam z f = Hq (S₅.G z) lam z f := by
  have hUO : IsOpen (U ∩ O) := hU.inter hO
  have hzUO : z ∈ U ∩ O := ⟨hz.1, hsub hz⟩
  have hmat :
      oneSidedLeviMatrixAt S₅.Ω lam (canonicalFrame (S₅.G z)) z =
        leviMatrixAt lam (canonicalFrame (S₅.G z)) z := by
    ext j k
    simp only [oneSidedLeviMatrixAt, oneSidedLeviAt, leviMatrixAt, leviAt_def, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [oneSidedDzDzbar_eq_of_ext S₅.isOpen_Ω hUO (hlam.mono Set.inter_subset_right)
      (fun _ _ => rfl) a b hzUO hz.2]
  simp only [Catlin.C87.Setting.oneSidedHq, oneSidedHqMetric, oneSidedHq, Hq, HqMetric,
    Catlin.C87.Hq, hmat]

end Bridges

end Catlin.C87.W8
